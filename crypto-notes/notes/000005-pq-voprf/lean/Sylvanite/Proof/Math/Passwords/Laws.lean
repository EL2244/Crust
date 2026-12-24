import Sylvanite.Spec.Math.Passwords.Laws
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Uc.Functionality
/-!
The setting of the password proofs: private random functions, keyed hashing, and the facts about the oracle that
differ between classical and quantum adversaries, with their costs for classical adversaries.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc

variable {O : Type} [Fintype O] [Nonempty O]

section
variable {Q : Type} {R : Q → Type} (M : Model Q R) {P α : Type} {RP : P → Type} [DecidableEq P]
  [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

/-- Runs a program whose game oracle is a private random function. -/
noncomputable def runP (c : M.Adv P RP α) : PMF α :=
  M.run (Prod.fst <$> serve (fun p L => Comp.coin (ro (unif RP) p L)) c [])
end

variable (M : Model X (RX O))

/-- One block of the hash function. -/
def blk {P : Type} {RP : P → Type} (s : Bytes) : M.Adv P RP Block :=
  alone (hon (Comp.ask (R := RX O) (.inl s)))

/-- Keyed hashing: `(u, r)` is answered by the hash of `ins r a`, where `a` is the secret named `u`. -/
def keyed {U Rest A P : Type} {RP : P → Type} (ins : Rest → A → Bytes) :
    ∀ q : (M.E ⊕ X) ⊕ ((U × Rest) ⊕ P), M.Adv (U ⊕ P) (SumR (fun _ => A) RP)
      (SumR (SumR M.RE (RX O)) (SumR (fun _ => Block) RP) q)
  | .inl q => alone (Comp.ask q)
  | .inr (.inl (u, r)) => do
    let a : A ← Model.call (RG := SumR (fun _ => A) RP) (.inl u)
    blk M (ins r a)
  | .inr (.inr p) => Model.call (RG := SumR (fun _ => A) RP) (.inr p)

/-- The cost of each law, for `T` oracle queries. -/
structure Loss where
  keys : (T N : ℕ) → ℝ≥0∞ → ℝ≥0∞
  coll : (T : ℕ) → ℝ≥0∞
  search : (T : ℕ) → ℝ≥0∞ → ℝ≥0∞
  /-- The probability of an event under hashes keyed with one secret, from that under a private function. -/
  one : (T : ℕ) → (lam a : ℝ≥0∞) → ℝ≥0∞

structure Laws (L : Loss) : Prop where
  /-- Hashes keyed with secrets of which the part `π` is hard to guess are a private random function. -/
  keys : ∀ {U Rest A K P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) (π : A → K) (lam : ℝ≥0∞)
    (_ : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
    (_ : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
    (c : M.Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α) (T N : ℕ),
    Hashes c T → Calls c (Sum.elim (fun _ => 1) fun _ => 0) N →
    Close (L.keys T N lam) (runP M (c.subst (keyed M ins))) (runP M c)
  /-- The same when a string rarely holds the secret and a call rarely shares its string. -/
  keys' : ∀ {U Rest A P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) (lam : ℝ≥0∞)
    (_ : ∀ s, Pr (PMF.uniformOfFintype A) (fun a => ∃ r, ins r a = s) ≤ lam)
    (_ : ∀ r, Pr (PMF.uniformOfFintype A) (fun a => ∃ r', r' ≠ r ∧ ins r' a = ins r a) ≤ lam)
    (c : M.Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α) (T N : ℕ),
    Hashes c T → Calls c (Sum.elim (fun _ => 1) fun _ => 0) N →
    Close (L.keys (T + N) N lam) (runP M (c.subst (keyed M ins))) (runP M c)
  /-- The same for an event that is rare under the private function. -/
  amp : ∀ {U Rest A P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) (lam : ℝ≥0∞)
    (_ : ∀ s, Pr (PMF.uniformOfFintype A) (fun a => ∃ r, ins r a = s) ≤ lam)
    (_ : ∀ r, Pr (PMF.uniformOfFintype A) (fun a => ∃ r', r' ≠ r ∧ ins r' a = ins r a) ≤ lam)
    (c : M.Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α) (T N : ℕ),
    Hashes c T → Calls c (Sum.elim (fun _ => 1) fun _ => 0) N → ∀ E,
    Pr (runP M (c.subst (keyed M ins))) E ≤ (2 : ℕ) * Pr (runP M c) E + L.one (T + N) ((N + 1) * lam) 0
  /-- Both forms when there are at most `J + 1` secrets. -/
  fin : ∀ {U Rest A P α : Type} {RP : P → Type} [DecidableEq U] [Fintype U] [DecidableEq Rest] [DecidableEq P]
    [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) (lam : ℝ≥0∞)
    (_ : ∀ s, Pr (PMF.uniformOfFintype A) (fun a => ∃ r, ins r a = s) ≤ lam)
    (_ : ∀ r, Pr (PMF.uniformOfFintype A) (fun a => ∃ r', r' ≠ r ∧ ins r' a = ins r a) ≤ lam)
    (c : M.Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α) (T N J : ℕ), Fintype.card U ≤ J + 1 →
    Hashes c T → Calls c (Sum.elim (fun _ => 1) fun _ => 0) N →
    Close (L.keys (T + N) J lam) (runP M (c.subst (keyed M ins))) (runP M c) ∧ ∀ E,
      Pr (runP M (c.subst (keyed M ins))) E ≤ (2 : ℕ) * Pr (runP M c) E + L.one (T + N) ((J + 1) * lam) 0
  /-- Two strings with the same first `digestBytes` bytes. -/
  coll : ∀ {P : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (c : M.Adv P RP (Bytes × Bytes)) (T : ℕ), Hashes c T →
    runP M (do
      let s ← c
      let b ← blk M s.1
      let b' ← blk M s.2
      pure (decide (s.1 ≠ s.2 ∧ first num(digestBytes) b = first num(digestBytes) b'))) true ≤ L.coll T
  /-- A string whose hash lies in a sparse set that was fixed beforehand. -/
  search : ∀ {P : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (good : Bytes → Block → Prop) (lam : ℝ≥0∞) (_ : ∀ s, Pr (PMF.uniformOfFintype Block) (good s) ≤ lam)
    (c : M.Adv P RP Bytes) (T : ℕ), Hashes c T →
    Pr (runP M (do let s ← c; let b ← blk M s; pure (s, b))) (fun o => good o.1 o.2) ≤ L.search T lam

/-- Classical adversaries. -/
noncomputable def Loss.rom : Loss where
  keys T N lam := T * ((N + 1) * lam) + (N + 1) ^ 2 * lam
  coll T := (T + 2) ^ 2 / 2 ^ num(digestBits)
  search T lam := (T + 1) * lam
  one T lam a := a + T * lam

end Sylvanite.Pw
