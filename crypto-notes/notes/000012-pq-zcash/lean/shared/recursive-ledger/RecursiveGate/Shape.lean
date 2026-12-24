import RecursiveGate.Interface
import RecursiveGate.ListLevels
import WideChildText.WideVerifierRun
/-! A shape is a FUNCTION of the words under the key (certificates are searched by the test, not supplied), and its test. -/
namespace RecursiveGate
open RecursiveVerifier List NodeText.WideChildren
instance (n D A m B H) : Decidable (CorrAgreeCount.Cert n D A m B H) := by unfold CorrAgreeCount.Cert; infer_instance
/-- the largest agreement that the queries allow beside e / 2^192, the list size, the least MCA bound found -/
def crt (x : Lq) (k e : ℕ) : Ln := let t := x.t; let n := t * 2 ^ x.d; let D := k - 1
  let a := (range 33).foldr (fun b a => let c := a + 2 ^ b; if c ≤ n ∧ ((c - 1) ^ t * 2 ^ 192 + e * n ^ t) * 2 ^ 132 ≤ 2 ^ x.g * (n ^ t * 2 ^ 192) then c else a) 0
  let y := (range 4000).foldl (fun y i => let m := i / 2 + 1; let B := m * a / D - i % 2
    let H := max ((n * m + 3 * (m * a) * B * (B + 1) - (D * B * (B + 1) * (2 * B + 1) + n * m ^ 3)) / (6 * (B + 1) * (m * a) - (3 * n * m * (m + 1) + 3 * D * B * (B + 1)))) (max B m); let b := CorrAgreeCount.bound n D a B H
    if b < y.1 ∧ CorrAgreeCount.Cert n D a m B H then (b, m, B, H) else y) (2 ^ 64, 0, 0, 0)
  ⟨x.R, x.d, t, x.g, k, x.m, a, n * (a - D) / (a ^ 2 - n * D), y.1, y.2.1, y.2.2.1, y.2.2.2⟩
/-- k, z = dimension and position bits of the fixed level -/
def lvOf (k z : ℕ) : List Lq → List Ln
  | [] => []
  | x :: l => let r := lvOf k z l; crt x (k * 2 ^ (x.m - z)) (r.head?.elim x.t (·.L * (x.t + 1))) :: r
def shOf (e : Array ℕ) : Shp ⊕ Shw := let p := spOf e; let L := lvOf (e[6]! % 2 ^ 32) (mJ e) (lqOf e); let a := L.headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let s : Shp := ⟨p.zk, p.nb, p.R, p.ns, p.H, p.k0, p.d0, p.t0, p.g0, p.kk, p.d1, p.t1, p.g1, p.r, e[lastE e + 5]!, p.mm, p.mh, p.mq, p.li, a.a, a.L, a.B, a.cm, a.cb, a.cH⟩
  if e[8]! = 7 then .inr ⟨s, a, L.tail⟩ else .inl s
/-- the words of a shape -/
def code (dm : ℕ) (x : Shp ⊕ Shw) : List ℕ := let s := x.elim id (·.s); let l := x.elim (fun s => [s.k0, s.d0, s.t0, s.g0]) fun w => (w.l0 :: w.ls).flatMap fun n => [n.R, n.d, n.t, n.g]
  [s.nb, s.R, 1, 2 + s.zk.toNat, 8 * s.zk.toNat, 1, dm * 2 ^ 32 + 2 ^ s.mm * s.H, l.length / 4 + 1] ++ l ++ [s.kk, s.d1, s.t1, s.g1, s.r + 1, s.As, s.mm]
/-- sizes that the verifiers' texts rely on -/
def Sz (x : Shp ⊕ Shw) : Prop := x.elim NodeText.Fit fun w => 0 < w.s.H ∧ 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R
instance : ∀ x, Decidable (Sz x) | .inl s => inferInstanceAs (Decidable (NodeText.Fit s)) | .inr _ => inferInstanceAs (Decidable (_ ∧ _))
instance : ∀ x : Shp ⊕ Shw, Decidable (x.elim Shp.ok Shw.ok)
  | .inl s => by unfold Sum.elim Shp.ok Shp.qk; dsimp only; infer_instance
  | .inr w => by unfold Sum.elim Shw.ok Shp.qk; dsimp only; infer_instance
/-- The test: every word is read back, every round errs by 2^-132 at most (the first part bounds the time and the range of mp) -/
def shB (e : Array ℕ) : Bool := (e.all (· % 2 ^ 32 ≤ 16384) && (spOf e).mq ≤ (spOf e).mh + 1 && (lqOf e).all fun x => x.d ≤ 24 ∧ x.t ≤ 256 ∧ x.m ≤ 28) && let x := shOf e; code (e[6]! / 2 ^ 32) x = e.toList ∧ x.elim Shp.ok Shw.ok ∧ Sz x
variable {e : Array ℕ}
theorem shB_ok (h : shB e = true) : code (e[6]! / 2 ^ 32) (shOf e) = e.toList ∧ (shOf e).elim Shp.ok Shw.ok ∧ Sz (shOf e) := of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
theorem shOf_s (e) : let s := (shOf e).elim id (·.s); (shOf e).isRight = decide (e[8]! = 7) ∧ NodeText.sp s (e[6]! / 2 ^ 32) = spOf e ∧ s.nb = e[0]! ∧ (e[8]! ≤ 8 → s.zb = zbE e) := by
  have : e[8]! ≤ 8 → (if decide (e[3]! % 2 = 1) = true then 2 ^ e[8]! else 0) = zbE e := fun l => by
    unfold zbE; generalize e[8]! = a at l; rcases Nat.mod_two_eq_zero_or_one e[3]! with u | u <;> rw [u] <;> interval_cases a <;> rfl
  unfold shOf; dsimp only; split <;> exact ⟨by simp [*], rfl, rfl, this⟩
theorem shB_8 (h : shB e = true) : e[8]! ≤ 8 := by have := (shB_ok h).2.2; unfold shOf at this; dsimp only at this; split at this; omega; exact this.1.trans_le (by decide)
theorem lq_lv (k z) : ∀ l, (lvOf k z l).map lq = l | [] => rfl | _ :: l => congrArg _ (lq_lv k z l)
theorem shOf_w {w} (h : shOf e = .inr w) : lq w.l0 = (lqOf e).headD ⟨0, 0, 0, 0, 0⟩ ∧ w.ls.map lq = (lqOf e).tail := by
  unfold shOf at h; dsimp only at h; split at h <;> cases h; cases lqOf e; exacts [⟨rfl, rfl⟩, ⟨rfl, lq_lv ..⟩]
#print axioms shB_ok
#print axioms shOf_s
end RecursiveGate
