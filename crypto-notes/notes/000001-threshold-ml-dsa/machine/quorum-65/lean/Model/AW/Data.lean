import Model.AW.True
import Model.AW.Hit
/-! What funL grants to eta. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg PW.Fm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo phNo HBat.v HBat.z bShare
variable {N : Nat} {k : FKey} {B : HBat} {V : Views}

theorem zero1_poly {F : Type} [Field F] (pt : Id → F) {f : Nat} {C : List Id} (h : C.length ≤ f) (c : Nat → F) : IsPoly (f + 1) (zero1 pt f C c) := by
  have e : zero1 pt f C c = fun x => MM.lsum (List.range (f - C.length)) fun r => c r * (x ^ (r + 1) * ell pt C x) := funext fun x => by
    unfold zero1; rw [← MM.lsum_mul_left]; exact MM.lsum_congr fun r _ => by grind
  rw [e]
  exact IsPoly.lsum fun r hr => (((IsPoly.pow (r + 1)).mul (ell_isPoly pt C)).smul _).mono (by have := List.mem_range.1 hr; omega)
theorem full_ok (h : V.Ok B) (u : Us N) (s : StS) (b m d) : (s.full k u B.f b m d V).Ok B := by
  have hi : ∀ i n, pv ≤ n → ((famB B.f m V).vis u (true, b) i).p n = (V.a i).p n := fun i n c => by
    have z : (mskB V).1 n = false := by
      simp only [mskB]
      rw [if_pos (show xb ≤ n by unfold xb; unfold pv at c; omega), h.ins.2 n c, _root_.decide_eq_false (by unfold pv at c; omega)]; rfl
    simp only [Fam.vis, famB, Sec.add, zeroAt, z]; exact add0 _
  refine ⟨h.sets, h.vt, h.ins, fun n a c => ?_, fun i p l q x n a c => ?_⟩
  · obtain ⟨g, g1, g2, g3⟩ := h.fit n a c
    simp only [StS.full, Fam.vis, famB, Sec.add, zeroAt]
    split
    · exact ⟨fun x => g x + zero1 ptP B.f V.C _ x, g1.add (zero1_poly ptP h.sets.2.2.2.2.1 _), fun i m => congrArg (· + _) (g2 i m),
        by simp only [g3, zero1]; grind⟩
    · exact ⟨g, g1, fun i m => (add0 _).trans (g2 i m), g3⟩
  · simp only [StS.full, ownAt, farAt]
    rw [hi _ _ (by unfold pv pd; omega), hi _ _ (by unfold pv pd; omega)]; exact h.zero i p l q x n a c
theorem data_fit (h : V.Ok B) (rg : ∀ t c, (B.d.nonceKit t).r c < 16291530649) (I cs) (lv : ∀ y ∈ V.rows I cs, V.live (y.2.1 / 2) = true) {j : Nat}
    (hj : j < 3) (o : sOf (chalIxOf k B V I cs) j / 3 = j) :
    Fit ptP B.f B.H ((dataOf (V.out k B) (V.key k) I cs (V.opens k B I cs) (chalIxOf k B V I cs)).x j) (cOf (sOf (chalIxOf k B V I cs) j)) := by
  have lt : ∀ y ∈ V.rows I cs, y.2.1 < 160 := fun y m => Al.side_lt h I cs _ (List.mem_map_of_mem m)
  have bt : ∀ c ∈ (V.rows I cs).map fun x => B.bit k x.1 x.2.1 x.2.2, c = 0 ∨ c = 1 := fun c q => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 q
    simp only [HBat.bit, Sig.iv]; split <;> simp
  obtain ⟨g, g1, g2, g3⟩ := Al.fit_x h I ⟨cs, (V.rows I cs).map fun x => B.v k x.1 x.2.1 x.2.2, none,
    bOf ((V.rows I cs).map fun x => B.bit k x.1 x.2.1 x.2.2), fun _ _ => 0, fun _ _ _ => 0⟩ j
  refine ⟨g, g1, fun i m => Eq.trans ?_ (g2 i m), g3.trans (bits_of bt hj o)⟩
  simp only [dataOf, if_pos o, PW.xOf, Views.opens, List.zip_map', List.map_map]
  rw [← bOf_lc]
  exact congrArg (bOf · j) (List.map_congr_left fun x q => (bShare_lc' _ _ _ _ (fun n c => out_low k B V i c) _ (by have := lt x q; show x.2.1 < 200; omega)).trans
    (congrArg (_ + · * _) (hid_b' k B _ _ _ ⟨by have := lt x q; omega, lv x q⟩ (rg _ _))))
/-- A place reads its own late values only. -/
theorem prv_slice (H : List Id) (t : Ix → FP) (i : Id) : prv V H (slice i t) i = prv V H t i := by
  have a : ∀ l j n, rdS (slice i t) (.inl ()) l i j n = rdS t (.inl ()) l i j n ∧ rdS (slice i t) (.inl ()) l j i n = rdS t (.inl ()) l j i n :=
    fun l j n => by simp only [rdS, slice, true_or, or_true, if_true, and_self]
  refine sec_ext (fun n => ?_) fun _ => rfl
  simp only [prv, Sec.add, privAt, keyAmong, rowAt, a]
/-- The key that work reads is the stored true share. -/
theorem key_full (u : Us N) (s : StS) (f b m d i) : (s.full k u f b m d V).key k i = (stored (kindOf m) (s.tru k u m i) d).sec :=
  sec_ext (fun n => by simp only [StS.full, Views.key, Sec.add, Sec.sub]; grind) fun n => by simp only [StS.full, Views.key, Sec.add, Sec.sub]; grind
theorem open_chalIx {y : Data} {g : Nat} (h : g < 6) : y.Open g ↔ y.js = some g := by
  have n1 : (1 : FP) ≠ 0 := by decide
  have n2 : (2 : FP) ≠ 0 := by decide
  unfold Data.Open cf pos PW.sgn
  rw [if_pos h, if_pos h]
  cases y.js with
  | none => simp only [sOf, reduceCtorEq, iff_false]; unfold cOf; grind
  | some c => simp only [sOf, Option.some.injEq]; unfold cOf; grind

end E2E.AW
