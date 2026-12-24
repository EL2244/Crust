import Graupel.Proof.RowsSpec
import Graupel.Reshare.Statement.ZeroRows
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.LockRows
open Common Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Function Graupel.Proof.Rows
open Graupel (RQ)
open Graupel.RingOk (X zeta7 zeta11)
open Graupel.Proof.Sign (Holder Premises)

def Maps : Prop := ∀ r ∈ allRows, ∀ m, r.kind = .moved m → ∃ σ : RingSk ≃+* RingSk, (∀ v, RingSk.image m v = σ (RingSk.element v)) ∧
  σ (RingSk.ofOk X) = RingSk.ofOk X ^ m.1 ∧ σ RingSk.zeta5 = RingSk.zeta5 ^ 2 ^ m.2.1 ∧ σ (RingSk.ofOk zeta7) = RingSk.ofOk zeta7 ^ 3 ^ m.2.2.1 ∧
  σ (RingSk.ofOk zeta11) = RingSk.ofOk zeta11 ^ 2 ^ m.2.2.2
def Phases : Prop := ∀ r ∈ allRows, IsUnit (RingSk.reduce r.Q Rows.tp) ∧ ∀ x s γ,
  (∀ b, r.kind = .seed b → RingSk.reduce r.Q Rows.tp * r.payload x s γ = RingSk.reduce r.Q (RingSk.element (x.2 b)) ∧
    ∀ x' e, RingSk.element (x.2 b) = RingSk.element (x'.2 b) + Rows.tp * e → r.payload x s γ = r.payload x' s γ + RingSk.reduce r.Q e) ∧
  ∀ i, r.kind = .sbar i → RingSk.reduce r.Q Rows.tp ^ 4 * r.payload x s γ = RingSk.reduce r.Q (RingSk.element (keyRowSum i s))

def Gadget : Prop := (lockModulus = Q * lockSpecial ∧ digitPrimes 0 ++ digitPrimes 1 = chainPrimes.take 6) ∧
  (∀ v v', LockRing.element v = LockRing.element v' ↔ ∀ p ∈ lockPrimes, ∀ i, v i ≡ v' i [ZMOD p]) ∧ (∀ y, LockRing.element (LockRing.centred y) = y) ∧
  (∀ v, (∀ i, 2 * |v i| < (lockModulus : ℤ)) → LockRing.centred (LockRing.element v) = v) ∧
  ∀ g < 2, ∀ p ∈ lockPrimes, lockGadget g ≡ (if p ∈ digitPrimes g then lockSpecial else 0) [MOD p]
def Placed : Prop := ∀ D, Reshare.ZeroRows.Low (lockInRows D) ∧ ((∀ i, 240 ≤ i.val % 256 → D i = 0) → lockColumns (lockInRows D) = D)
def Payloads : Prop := ∀ E x (κ : Holder) (y : Coefficients), let f := (fill E).fed x κ y
  (∀ (k : Fin 5) (h g : Fin 2), f.2.2.2 ⟨4 * k + 2 * h + g, by omega⟩ = lockGadget g * LockRing.element (lockInRows (κ.D k)) * LockRing.element y ^ h.val) ∧
  (∀ i, f.1 i = rowsUnderOk[i].payload x (κ.s.1, 0) 0) ∧ f.2.1 = ringElement (padded κ.s.1) * roundedQuotient q ∧ zeroRows f = 0

def ring (c : Vec 60 (ZMod Q)) : RQ := ringElement fun i => (c i).val
def Holds (y : Coefficients) (D : ℕ → Coefficients) (c0 c1 : rowsOk.R) (k : Fin 5) (e : Fin 4 → Coefficients) : Prop := ∀ j : Fin 4,
  c0.2.2.2 ⟨4 * k + j, by omega⟩ + c1.2.2.2 ⟨4 * k + j, by omega⟩ * LockRing.element y =
    lockGadget (j % 2) * LockRing.element (D (j / 2)) * LockRing.element y ^ (j.val / 2) + LockRing.element (e j)
def Keeps (y D : Coefficients) (c0 c1 : rowsOk.R) (k : Fin 5) : Prop := ∀ ct, ∃ u, Bind.norm u ≤ 2 ^ (-110.09 : ℝ) * Q ∧
  ring (gswProduct c0 c1 k ct).1 + ring (gswProduct c0 c1 k ct).2 * ringElement y = ringElement D * (ring ct.1 + ring ct.2 * ringElement y) + ringElement u
def Switched : Prop := ∀ y D c0 c1 k e, (∀ i, |y i| ≤ 1) → (∀ j, Bind.norm (e j) ≤ 42200) →
  Holds y (fun _ => D) c0 c1 k e → Keeps y D c0 c1 k

def Counts : Prop := (rowsUnderSk.length = 42 ∧ rowsUnderSk.countP (·.kind = .square) = 6 ∧ rowsUnderSk.countP (·.kind.move.isSome) = 27 ∧
    (∀ b, rowsUnderSk.countP (·.kind = .seed b) = 1) ∧ (∀ i, rowsUnderSk.countP (·.kind = .sbar i) = 1) ∧
    rowsUnderSk.countP (·.kind = .gamma) = 1) ∧
  ((switchingKeys.filterMap (·.1.move)).length = 6 ∧ (switchingKeys.filterMap (·.1.move)).Nodup) ∧
  (Bits chainPrimes.prod 928.55 928.6 ∧ (∃ r ∈ rowsUnderSk, r.Q = chainPrimes.prod) ∧ ∀ r ∈ rowsUnderSk, r.Q ∣ chainPrimes.prod) ∧
  rowsUnderOk.length = 6 ∧ (∀ r ∈ rowsUnderOk, r.Q = lockModulus) ∧ Bits lockModulus 226.4 226.45 ∧ Bits Q 166.8 166.85

structure All where (S : Parts) (w : Fin 3 → Parts) (s : Pair) (γ : Gamma) (S2 : Coefficients) (D : Fin 5 → LockSecret)
def All.put (x y : All) : Name → All
  | .S => { x with S := y.S } | .w => { x with w := y.w } | .s => { x with s := y.s } | .γ => { x with γ := y.γ }
  | .S2 => { x with S2 := y.S2 } | .D => { x with D := y.D }
def Reads {α : Type} (f : All → α) (n : Name) : Prop := ∃ x y : All, f (x.put y n) ≠ f x
def Cycle : Prop := (∀ r ∈ allRows, ∀ n, Reads (fun x => r.payload (x.S, x.w) x.s x.γ) n ↔ n = r.kind.target) ∧
  (∀ n, Reads (fun x => payloadSk (x.S, x.w) x.s x.γ) n ↔ n ≠ .S2 ∧ n ≠ .D) ∧
  (∀ n, Reads (fun x => payloadOkKey (x.S, x.w) x.s.1 + payloadOkLock x.D) n ↔ n = .S ∨ n = .s ∨ n = .D) ∧
  (∀ n, Reads (fun x => payloadOkMoved x.D) n ↔ n = .D) ∧
  ∀ a, let c0 (x : All) := rowsSk.body a (x.S, x.w) (payloadSk (x.S, x.w) x.s x.γ); ¬ Reads c0 .S2 ∧ ¬ Reads c0 .D
end Graupel.Proof.Two.Rows
