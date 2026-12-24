import Graupel.Proof.Top.KeyWorld
import Graupel.Statement.OneMore.Game
import Graupel.Statement.Reductions.Outer
open Common
/-! # Graupel: the first reductions for one-more unforgeability

Two valid signatures with one commitment w₁ solve MSIS. Otherwise the layer packing checks the signatures and writes them,
each with its w₁, into one string, which the later layers carry in the place of a commitment hash. -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)

/-! ## A list of signatures as one string -/
/-- The high bits w₁ of a commitment. -/
abbrev High := Vec 6 (ZMod 16)
/-- 1,536 bytes for w₁, 48 for the commitment hash, three for each of the 1,280 coefficients of z, and 1,536 for the hints. -/
abbrev Entry := Fin 6960 → Fin 256
/-- One signature with its w₁, as bytes. -/
def encode (e : High × Sig) : Entry := fun i =>
  if h : i.val < 1536 then .ofNat 256 (e.1 ⟨i, h⟩).val
  else if i.val < 1584 then e.2.ct.getD (i.val - 1536) 0
  else if h : i.val < 5424 then .ofNat 256 ((e.2.z ⟨(i - 1584) / 3, by omega⟩).val / 256 ^ ((i.val - 1584) % 3))
  else if e.2.h ⟨i - 5424, by omega⟩ then 1 else 0
/-- The inverse of `encode` on signatures whose hash has 48 bytes. -/
def decode (b : Entry) : High × Sig :=
  (fun i => (b ⟨i, by omega⟩).val, ⟨List.ofFn fun i : Fin 48 => b ⟨1536 + i, by omega⟩,
    fun i => ∑ k : Fin 3, ((b ⟨1584 + 3 * i + k, by omega⟩).val * 256 ^ k.val : ℕ), fun i => b ⟨5424 + i, by omega⟩ = 1⟩)
/-- A list of signatures with their commitments, as one string. -/
def pack (l : List (High × Sig)) : Bytes := l.flatMap fun e => List.ofFn (encode e)
/-- The list that a string holds. -/
def unpack (b : Bytes) : List (High × Sig) :=
  List.ofFn fun k : Fin (b.length / 6960) => decode fun i => b.getD (6960 * k + i) 0

/-! ## The layers -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ)
/-- The first n signatures, each with the verdict of the stock verifier and the commitment that it recomputes. -/
def marked {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (pk : PK) (a : Many) : M (List (Prop × High × Sig)) :=
  (a.2.2.take n).mapM fun s => do pure (← accepts hash 55 pk a.2.1 s, (← recompute hash pk a.2.1 s).2.1, s)
/-- The layer passes every move on. It packs the signatures if all are valid and their commitments differ. -/
def packing : Layer (Given E) (Moves F T N) Many (Given E) (Moves F T N) (Forgery types) where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1.pk)
  host x pk := (·, pk) <$> call (R := Two (Moves F T N) Nothing) (Sum.inl x)
  last a pk := (fun m => ⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩) <$>
    marked n (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) pk a
/-- The dealer, for a given seed of the matrix. -/
def dealAt (ρ : Key) : Prog Oracle Oracle.Ans (Table × (Party → State E)) := do
  let seed ← sample (unif Key)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let table : Table := ⟨⟨ρ, _root_.Common.image A s, seed, b, b'⟩, A, a, a'⟩
  let c ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure (table, fun i => ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N),
    ringElement ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k,
    fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩)
/-- The reduction's own oracles, with the given matrix at the given seed. -/
def planted (a : Rho × Mat) : (z : Oracle) → Prog (Bytes ⊕ Oracle) (Two (fun _ => Out) Oracle.Ans) z.Ans
  | .expandA ρ => if ρ = a.1 then pure a.2 else call (Sum.inr (Oracle.expandA ρ))
  | z => call (Sum.inr z)
/-- The reduction to MSIS runs the real game on the given matrix, and subtracts two responses with one commitment. -/
def toMsis : Layer (Given E) (Moves F T N) Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × Config (scheme F T N) × Unit
  Z := Oracle
  V := Oracle.Ans
  ν := Oracle.dist
  first a := (fun d => ((d.1, fun i => if i ∈ C then some (d.2 i) else none), a,
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, ())) <$> (dealAt F T N a.1).via (planted a)
  host x s := (fun r => (r.1, s.1, r.2)) <$> hosting F T N (planted s.1)
    (fun p y u => (·, u) <$> (primitives F p.keys y).via (planted s.1)) x s.2
  last a s := (fun m =>
    let x := ((m ×ˢ m).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z).elim 0 fun e => e.1.2.2.z - e.2.2.2.z
    (x, -s.1.2.app x)) <$> marked n (fun x => planted s.1 (.H x)) s.2.1.log.pub.pk a
/-- The key is protected, and the string holds more signatures than there are answered attempts. -/
def More (w : Log (scheme F T N)) (f : Forgery types) : Prop :=
  (model F T N).Protects w true f.origin ∧ answered F T N w f.origin f.msg < (unpack f.sig.ct).length
/-- The reduction to the PRF, with this test as its verdict. -/
def toPrf : Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  { Graupel.toPrf F T N .answered C with last := fun f g => pure (decide (More F T N g.1.log f)) }
end Graupel.OneMore
