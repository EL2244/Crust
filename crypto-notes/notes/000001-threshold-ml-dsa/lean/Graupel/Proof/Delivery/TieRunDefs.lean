import Graupel.Proof.Delivery.TiePlan
import Graupel.Proof.Delivery.TieRunBase
/-! # Graupel: the run with random functions at fixed answers

At fixed answers of the random functions, the reduction's run is a run of the honest parties with primitives that read
those answers. The keys of the parties then name their pairs, so that each key finds its answers. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A key that names a pair of parties in its first two bytes. -/
def pairKey (c : Party × Party) : Key := fun i =>
  if i.val = 0 then Fin.ofNat 256 c.1.val else if i.val = 1 then Fin.ofNat 256 c.2.val else 0
def keyPair (k : Key) : Party × Party := (Fin.ofNat 128 (k 0).val, Fin.ofNat 128 (k 1).val)
theorem keyPair_pairKey (c : Party × Party) : keyPair (pairKey c) = c := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := c
  simp only [keyPair, pairKey, Prod.mk.injEq]
  constructor <;> apply Fin.ext <;> simp [Fin.ofNat, Nat.mod_eq_of_lt (show a < 256 by omega),
    Nat.mod_eq_of_lt (show b < 256 by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
/-- The primitives of the run at fixed answers hP of the random functions. A pair with a corrupt party keeps the PRF under
its key from K. -/
def fixedPrims (C : Finset Party) (K : Party × Party → Key) (hP : (c : PrfCall) → c.Ans) : Primitives E :=
  ⟨F.hash, fun k x => if (keyPair k).1 ∈ C ∨ (keyPair k).2 ∈ C then F.prf (K (keyPair k)) x else hP (keyPair k, x)⟩
/-- The dealer's output for the keys and higher coefficients, with keys that name pairs. -/
def dealtAt (κ : Keys) (co : Fin (T - 1) → RQ) : Dealt :=
  ⟨κ.table, F.hash (.sharing κ.table.toPublished T N), fun i => ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • co k,
    pairKey⟩
/-- The calls of random functions get the answers hP. -/
def settleCalls (hP : (c : PrfCall) → c.Ans) : (c : Calls) → Prog Oracle Oracle.Ans c.Ans
  | .inl c => pure (hP c)
  | .inr z => call z
/-- The run of the plain probe at fixed answers hP of the random functions. -/
def eRun (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt) (hP : (c : PrfCall) → c.Ans) :
    Prog Oracle Oracle.Ans Bool := do
  let κ ← keyGen; let co ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let y ← (firstRounds F T N κ.table.pk t I msg).serve (hostOf F (fixedPrims F C K hP) T N) ((dealtAt F T N κ co).start F C, ())
  (plainProbe F T N κ t y.1 y.2.1 a).via (settleCalls hP)

/-- A program below the run at each fixed answers is below the plain probe with random functions. -/
def PlainGe : Prop := Honestly fun E F T N C t I msg => ∀ a (P : Prog Calls Calls.Ans Bool), N ≤ 128 → a ∈ I →
  (∀ g : (c : Calls) → c.Ans, fixed g P true ≤
    fixed (fun z => g (.inr z)) (eRun F T N C t I msg a fun c => g (.inl c)) true) →
  (lazy laws P (fun _ => none) true).toReal ≤ rfPlain F T N C t I msg a
/-- The short program is below the run at each fixed answers. -/
def ShortLe : Prop := Honestly fun E F T N C t I msg => ∀ a, N ≤ 128 → a ∈ I → ∀ g : (c : Calls) → c.Ans,
  fixed g (shortRun F T N t msg a) true ≤
    fixed (fun z => g (.inr z)) (eRun F T N C t I msg a fun c => g (.inl c)) true
end Graupel.Luck.Tie
