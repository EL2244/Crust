import MoulinHelped.Proof.Findings.Deal
import MoulinHelped.Proof.Packed.CheckSum
import MoulinHelped.Proof.Packed.FindRunDeal
import MoulinHelped.Proof.Packed.StopChainAlg
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.Tru
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Packed.Check MoulinHelped.Packed.Halt MoulinHelped.Packed.Halt.Chn
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N F : ℕ}

theorem deg_cat (n : ℕ × ℕ) {a b : ℕ → Vals} (ha : Deg F a) (hb : Deg F b) : Deg F fun e => cat n (a e) (b e) :=
  ((ha.map (cutL n)).add (hb.map ⟨⟨cat n 0, fun x y => by rw [← cat_add, add_zero]⟩, fun c x => by
    rw [RingHom.id_apply, ← cat_smul, smul_zero]⟩)).of_eq fun e => funext fun i => by
      simp only [Pi.add_apply, cutL_apply, cut, cat, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> split_ifs <;> simp
theorem narrow_quad (v : Vals) (m e : ℕ) : narrow (quad v m, (wide (skip (0, e) v)).2) = cut (8, 16) (skip (m, e) v) := by
  rw [← narrow_wide]; rfl
theorem narrow_quad' (v : Vals) (m : ℕ) : narrow (quad v m, 0) = cut (8, 0) (skip (m, 0) v) := by
  funext i
  simp only [narrow, quad, wide, cut, ofCoords, LinearEquiv.apply_symm_apply, nth_eq, map_zero]
  ext <;> simp
def Deg4 (F : ℕ) (g : ℕ → Kp) : Prop := ∀ c, Deg F fun e => ((coords (g e) c, 0) : Twin)
theorem deg4_pw {g : ℕ → Kp} (h : Pw F g) : Deg4 F g := fun c => by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨fun k => (coords (p.coeff k) c, 0), fun e => ?_⟩
  have pow (m : ℕ) : p.coeff m * (e : Kp) ^ m = (e : Moulin.Fp) ^ m • p.coeff m := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  simp only [he, Polynomial.eval_eq_sum_range' (by omega : p.natDegree < F + 1), pow, map_sum, map_smul, curve]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]
theorem deg4_quad {g : ℕ → Vals} (h : Deg F g) (m : ℕ) : Deg4 F fun e => quad (g e) m := fun c =>
  (deg_fst (deg_at h (m + c))).of_eq fun e => by simp [quad, wide, skip]
theorem deg_three {x y z : ℕ → Kp} (hx : Deg4 F x) (hy : Deg4 F y) (hz : Deg4 F z) :
    Deg F fun e => ofP (flatten (nth ![x e, y e, z e])) := deg_pi fun n => by
  rcases (by omega : n / 8 = 0 ∨ n / 8 = 1 ∨ n / 8 = 2 ∨ 3 ≤ n / 8) with h | h | h | h
  · exact (hx (.ofNat 8 n)).of_eq fun e => by simp [ofP, flatten, h, nth_eq]
  · exact (hy (.ofNat 8 n)).of_eq fun e => by simp [ofP, flatten, h, nth_eq]
  · exact (hz (.ofNat 8 n)).of_eq fun e => by simp [ofP, flatten, h, nth_eq]
  · exact (Deg.zero F).of_eq fun e => by simp [ofP, flatten, nth_eq, not_lt.2 h]; rfl
theorem fit_deg (ht : Ok t) {s : Finset (Party G)} (hs : s ⊆ t.parties) (hc : F + 1 ≤ #s) {l : Party G → Vals} {g : ℕ → Vals}
    (hg : Deg F g) (hl : ∀ j ∈ s, l j = g (G.point j)) : ∃ p, fit G.point s F l = some p ∧ ∀ e, curve F p e = g e := by
  obtain ⟨c, hc'⟩ := hg
  obtain ⟨p, hp⟩ := fit_of_curve (c := c) fun j hj => (hl j hj).trans (hc' _)
  refine ⟨p, hp, fun e => ?_⟩
  rw [hc', curve, curve]
  exact sum_congr rfl fun k hk => by
    rw [fit_unique ((point_injOn_old ht).mono hs) (fun a _ => (ht.setup.1 a).2) hc hp (fun j hj => (hl j hj).trans (hc' _)) k
      (by simp at hk; omega)]

variable (ht : Ok t) (hz : Sized t) (T : TrueUpTo t γ o N) {c : Bool → ℕ → Vals}
  (hc : ∀ b, ∀ j ∈ dealtTo t b, pointsOf t o b j = curve (degree t b) (c b) (G.point j))
include ht hc
theorem along_curve (b : Bool) (e : ℕ) : along t (pointsOf t o) e b = fun n => (curve (degree t b) (c b) e n).1 :=
  funext fun n => along_of ht (deg_at (.of_curve _ _) n) (fun j hj => by rw [hc b j hj]) e
theorem vals_along {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) : vals t j (o j) b = along t (pointsOf t o) (G.point j) b := by
  rw [along_curve ht hc, ← hc b j hj]; rfl
theorem values_kept : values t (pointsOf t o) true = fun n => (curve t.f (c true) 0 n).1 :=
  (funext (curves_values ht _).2.1).symm.trans (along_curve ht hc true 0)
include hz T
theorem listed_deg {n : ℕ} (h2 : 2 ≤ n) (hN : n ≤ N) {x : Vals → Vals} (hx : Deg t.f fun e => x (curve t.f (c true) e))
    (hs : ∀ j ∈ t.dealers.toFinset, (said t γ o n j).entry j = x (pointsOf t o true j)) :
    (fit G.point t.dealers.toFinset t.f (γ n).list).isSome ∧ listed t γ n = x (curve t.f (c true) 0) := by
  have card := (dealers_card ht.setup ht.task)
  rw [if_pos (Task.new_packed ht.packed)] at card
  obtain ⟨p, hp, e⟩ := fit_deg ht (dealers_subset t) (by omega) (l := (γ n).list) hx fun j hj => by
    rw [(T.sums n h2 hN).2 j (dealers_subset t hj), hs j hj, hc true j (mem_seats.2 (hz.sizes.2.2.2.2.2.2.2.1 hj))]; rfl
  exact ⟨by rw [hp]; rfl, by rw [listed, hp, Option.getD_some, ← curve_zero t.f p, e]⟩
theorem list_one {n m : ℕ} (h2 : 2 ≤ n) (hN : n ≤ N)
    (hs : ∀ j ∈ t.dealers.toFinset, (said t γ o n j).entry j = narrow (ch t (vals t j (o j)) true m, 0)) :
    (fit G.point t.dealers.toFinset t.f (γ n).list).isSome ∧ (wide (listed t γ n)).1 = ch t (values t (pointsOf t o)) true m := by
  obtain ⟨a, b⟩ := listed_deg ht hz T hc h2 hN (x := fun v => narrow (quad v (top t true + m), 0))
    ((((Deg.of_curve _ _).map (skipL _)).map (cutL _)).of_eq fun e => (narrow_quad' _ _).symm) hs
  exact ⟨a, by rw [b, wide_narrow, ch, values_kept ht hc]; rfl⟩
theorem list_first (hN : 12 ≤ N) : (fit G.point t.dealers.toFinset t.f (γ 12).list).isSome ∧
    (course t γ).σ = ch t (values t (pointsOf t o)) true 8 := by
  obtain ⟨a, b⟩ := listed_deg ht hz T hc (by omega) hN (x := fun v => cat (8, 0) (narrow (quad v (top t true + 0), 0))
      (narrow (quad v (top t true + 8), (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) v)).2)))
    (deg_cat _ ((((Deg.of_curve t.f (c true)).map (skipL (top t true + 0, 0))).map (cutL (8, 0))).of_eq fun e => (narrow_quad' _ _).symm)
      ((((Deg.of_curve t.f (c true)).map (skipL (top t true + 8, 2816 * t.candidates + t.macCount.2 + 16))).map (cutL (8, 16))).of_eq
        fun e => (narrow_quad _ _ _).symm)) fun j hj => if_pos hj
  exact ⟨a, by rw [show (course t γ).σ = quad (listed t γ 12) 8 from rfl, b, quad_tail, quad_narrow, ch, values_kept ht hc]; rfl⟩
omit ht hz hc in
theorem sum_quad {n len e : ℕ} (h2 : 2 ≤ n) (hN : n ≤ N) {x : Party G → ℕ → Kp} (he : 8 * e + 8 ≤ len)
    (hs : ∀ j, (said t γ o n j).sum = cut (len, 0) (ofP (flatten (x j)) + padOver j t.parties (o j).streams (.opening (.ofNat 32 n)))) :
    quad (γ n).sum (8 * e) = ∑ j ∈ t.parties, x j e := by
  have pad := Find.pads_cancel_of (o := o) T.keys (.opening (.ofNat 32 n))
  have q (u : Party G → Vals) : quad (∑ j ∈ t.parties, u j) (8 * e) = ∑ j ∈ t.parties, quad (u j) (8 * e) := by
    simp only [quad, ← skipL_apply, map_sum, wide_sum, Prod.fst_sum]
  rw [(T.sums n h2 hN).1]
  simp only [hs, ← cutL_apply, ← map_sum, sum_add_distrib, pad, add_zero]
  rw [cutL_apply, quad_cut _ he, q]
  exact sum_congr rfl fun j _ => quad_quads _ _
omit T in
theorem fields_along {y : Course} (L : Lists t y) {j : Party G} (hj : j ∈ t.parties) (e : ℕ) :
    field2 t y (vals t j (o j)) j e = field2 t y (along t (pointsOf t o) (G.point j)) j e ∧
    field4 t y (vals t j (o j)) j e = field4 t y (along t (pointsOf t o) (G.point j)) j e := by
  have a := vals_along ht hc (b := false) (mem_seats.2 hj)
  by_cases hD : j ∈ t.dealers.toFinset
  · have b := vals_along ht hc (b := true) (mem_seats.2 (hz.sizes.2.2.2.2.2.2.2.1 hD))
    rw [show vals t j (o j) = along t (pointsOf t o) (G.point j) from funext fun d => by cases d <;> assumption]
    exact ⟨rfl, rfl⟩
  · simp only [field2, field4, weightIn, if_neg hD, Prod.fst_zero, zero_smul, c₁_plain L a, c₃_plain L a, and_self]
theorem gap_true (hs : Summed) (hcm : Complete) (hN : 15 ≤ N) (L : Lists t (course t γ))
    (M : Met t (values t (pointsOf t o)) (checked t γ) (spent t γ)) (hσ : (course t γ).σ ≠ 0) :
    gap5 t (course t γ) (values t (pointsOf t o)) = 0 := by
  have A := hs G t ht _ _ _ L (curves_values ht (pointsOf t o))
  have r2 : 2 * (plan t).k1 - 2 ≤ 6400 := hz.check.2.1.2.2
  have r4 : 2 * ((plan t).k2 + 1) - 2 ≤ 6400 := hz.check.2.2.1.2.2
  refine hcm G t ht _ _ L M hσ (fun e he => ?_) fun e he => ?_
  · rw [nth_eq, dif_pos (by omega), ← (A e).1, ← sum_congr rfl fun j hj => (fields_along ht hz hc L hj e).1]
    exact sum_quad T (e := e) (n := 13) (len := 16 * (plan t).k1 - 16) (by omega) (by omega) (by omega) fun _ => rfl
  · rw [nth_eq, dif_pos (by omega), ← (A e).2, ← sum_congr rfl fun j hj => (fields_along ht hz hc L hj e).2]
    exact sum_quad T (e := e) (n := 15) (len := 16 * ((plan t).k2 + 1) - 16) (by omega) (by omega) (by omega) fun _ => rfl
theorem test_gate (hN : 17 ≤ N) (L : Lists t (course t γ)) (gap : gap5 t (course t γ) (values t (pointsOf t o)) = 0) :
    Test t γ 17 := by
  set y := course t γ
  set V := values t (pointsOf t o)
  have c5 {v v' : Dealt} (h : v' false = v false) (x : ℕ) : c₅ t y v' x = c₅ t y v x := by rw [c₅, c₅, c₃_plain L h]
  have c5' {v v' : Dealt} (h : v' true = v true) : c₅' t y v' = c₅' t y v := by rw [c₅', c₅', c₃'_kept L h, mask4_congr h]
  have aff : ClaimAffine fun v => c₅' t y v := folded_affine _ (c₃'_affine t y) (fun _ => Packed.Check.ch_affine t _ _) _ _
  have l17 {j : Party G} (hj : j ∈ t.parties) : (γ 17).list j = gate t y j (o j) := ((T.sums 17 (by omega) hN).2 j hj).trans (if_pos hj)
  have hk : t.slots - 1 ≤ deg t := by unfold deg; omega
  obtain ⟨p, hp, ep⟩ := fit_deg ht subset_rfl (F := deg t) (by have := hz.sizes; omega) (l := fun j => cut (24, 0) ((γ 17).list j))
    ((deg_three (deg4_pw (Pw.folded_x (plan t).fourth (c₃x_pw (t := t) y (deg t) c) 0 0 y.r₂ 0))
      (deg4_pw (Pw.folded_y (plan t).fourth (c₃y_pw y (deg t) c hk) 0 0 y.r₂ 0))
      (deg4_quad ((Deg.of_curve (deg t) (c false)).map (fitVecL t y.r₀ false)) 0)).map (cutL (24, 0))) fun j hj => by
        have a : vals t j (o j) false = onCurve (deg t) c (G.point j) false :=
          (vals_along ht hc (mem_seats.2 hj)).trans (along_curve ht hc false _)
        rw [l17 hj, gate, cut_cat, c5 a, fitOf_eq, show points t j (o j) false = _ from hc false j (mem_seats.2 hj), ← fitVecL_apply]; rfl
  obtain ⟨w, hw, ew⟩ := fit_deg ht (t.holders_subset) (F := t.f) (by have := hz.sizes; omega) (l := fun j => skip (24, 0) ((γ 17).list j))
    (deg_cat (24, 0) (deg_three (deg4_pw (Pw.affine (aff.1 0) t.f c)) (deg4_pw (Pw.affine (aff.2.1 0) t.f c))
      (deg4_pw (Pw.affine aff.2.2 t.f c))) ((Deg.of_curve t.f (c true)).map (fitVecL t y.r₀ true))) fun j hj => by
        have a : vals t j (o j) true = onCurve t.f c (G.point j) true :=
          (vals_along ht hc (mem_seats.2 hj)).trans (along_curve ht hc true _)
        rw [l17 (t.holders_subset hj), gate, skip_cat, if_pos hj, c5' a, fitOf_eq,
          show points t j (o j) true = _ from hc true j (mem_seats.2 hj)]; rfl
  have z : onCurve t.f c 0 true = V true := (values_kept ht hc).symm
  have kk (i : ℕ) (hi : i < 3) : quad (w 0) (8 * i) = nth ![(c₅' t y V).x 0, (c₅' t y V).y 0, (c₅' t y V).z] i := by
    rw [← curve_zero t.f w, ew, quad_head _ _ (by omega), quad_quads]
    simp only [c5' z]
  have ss (s) (hs : s ∈ range t.slots) : quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8 =
      (c₅ t y (atSlot t V s) (slotAt s)).x 0 * (c₅ t y (atSlot t V s) (slotAt s)).y 0 := by
    have a : atSlot t V s false = onCurve (deg t) c (slotAt s) false :=
      (funext ((curves_values ht _).2.2 s (mem_range.1 hs))).symm.trans (along_curve ht hc false _)
    rw [ep, cutL_apply, quad_cut _ (by omega), quad_cut _ (by omega), c5 a]
    exact congrArg₂ _ (quad_quads _ 0) (quad_quads _ 1)
  have e0 : quad (w 0) 0 = (c₅' t y V).x 0 := kk 0 (by omega)
  have e1 : quad (w 0) 8 = (c₅' t y V).y 0 := kk 1 (by omega)
  have e2 : quad (w 0) 16 = (c₅' t y V).z := kk 2 (by omega)
  simp only [Test, Nat.reduceEqDiff, if_false, if_true, decide_eq_true_eq]
  refine ⟨p, hp, w, hw, ?_⟩
  rw [sum_congr rfl fun s hs => by rw [ss s hs], e0, e1, e2]
  rw [gap5, InnerProduct.gap, Nat.Ico_zero_eq_range, sum_range_one] at gap
  linear_combination -gap
end MoulinHelped.Packed.Tru
