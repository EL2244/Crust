import CoordinatorProg.SiftA
import CoordinatorProg.SiftB
/-! The contract of decoding. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Out Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]

section
variable {pt : Place → Zp p} {X G : List Place} {e : Place → List (Zp p)} {d need n t : Nat}
/-- G is a part of X that holds the entries on each family that is near. -/
def Hold (pt : Place → Zp p) (d need n : Nat) (X : List Place) (e : Place → List (Zp p)) (G : List Place) : Prop :=
  G.Sublist X ∧ ∀ g, Near pt d need n X e g → ∀ i ∈ X, e i = tab n (g · (pt i)) → i ∈ G
theorem sf_get {α : Type} {u : Nat → α} {z : α} (ht : t < n) : (tab n u).getD t z = u t := by
  simp [tab, List.getD_eq_getElem?_getD, ht]
theorem sf_count (hX : Distinct pt X) {g} (k : Near pt d need n X e g) {H : List Place} (h : ∀ i ∈ X, e i = tab n (g · (pt i)) → i ∈ H) :
    X.length + d < 2 * H.length ∧ need ≤ H.length := by
  obtain ⟨-, a, b⟩ := k
  have z := fun (P : Place → Bool) (s : X.filter P ⊆ H) => (hX.nodup.sublist List.filter_sublist).length_le_of_subset s
  refine ⟨Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ (z _ fun i hi => ?_)), Nat.le_trans b (z _ fun i hi => ?_)⟩ <;>
    exact h i (List.mem_filter.1 hi).1 (@_root_.of_decide_eq_true _ (_) (List.mem_filter.1 hi).2)
theorem sf_round (hX : Distinct pt X) (h : Hold pt d need n X e G) (ht : t < n) (no : ¬ Cons pt d G fun i => (e i).getD t 0) {u : Place → Zp p}
    (hu : ∀ g, IsPoly (d + 1) g → G.length + d < 2 * (G.filter fun i => (e i).getD t 0 = g (pt i)).length →
      ∀ i ∈ G, (u i ≠ 0 ↔ (e i).getD t 0 = g (pt i))) :
    Hold pt d need n X e (G.filter (u · ≠ 0)) ∧ ((G.filter (u · ≠ 0)).length = G.length → Hold pt d need n X e []) := by
  have key : ∀ g, Near pt d need n X e g → ∀ i ∈ G, (u i ≠ 0 ↔ (e i).getD t 0 = g t (pt i)) := fun g k => hu _ (k.1 t) (by
    have := (sf_count hX k (H := G.filter fun i => (e i).getD t 0 = g t (pt i)) fun i hi z =>
      List.mem_filter.2 ⟨h.2 g k i hi z, _root_.decide_eq_true (by rw [z, sf_get ht])⟩).1
    have := h.1.length_le
    omega)
  refine ⟨⟨List.filter_sublist.trans h.1, fun g k i hi z => List.mem_filter.2 ⟨h.2 g k i hi z,
    _root_.decide_eq_true ((key g k i (h.2 g k i hi z)).2 (by rw [z, sf_get ht]))⟩⟩, fun l => ⟨List.nil_sublist _, fun g k _ _ _ => (no ?_).elim⟩⟩
  exact ⟨g t, k.1 t, fun i hi => (key g k i hi).1 (_root_.of_decide_eq_true (List.length_filter_eq_length_iff.1 l i hi))⟩
theorem sf_none (hX : Distinct pt X) (h : Hold pt d need n X e G) (no : ¬ (X.length + d < 2 * G.length ∧ need ≤ G.length)) :
    decode pt d need n X e = none := decode_none.2 fun ⟨g, k⟩ => no (sf_count hX k (h.2 g k))
theorem sf_some (hX : Distinct pt X) (he : ∀ i ∈ X, (e i).length = n) (h : Hold pt d need n X e G)
    (ok : X.length + d < 2 * G.length ∧ need ≤ G.length) (fit : ∀ t, t < n → Cons pt d G fun i => (e i).getD t 0) :
    let c := fun y => tab n fun t => interp pt (G.take (d + 1)) (fun i => (e i).getD t 0) y
    decode pt d need n X e = some c ∧ ∀ i ∈ X, (e i = c (pt i) ↔ i ∈ G) := by
  intro c
  have hG : Distinct pt G := hX.subset (hX.nodup.sublist h.1) h.1.subset
  have lt : d < G.length := by have := h.1.length_le; omega
  have on : ∀ i ∈ G, e i = c (pt i) := fun i hi => (eq_tab (he i (h.1.subset hi))).trans (tab_ext.2 fun t ht => by
    rw [lp_cons_take hG lt (fit t ht), interp_pt hG _ hi])
  have k : Near pt d need n X e fun t => interp pt (G.take (d + 1)) fun i => (e i).getD t 0 :=
    near_of hG.nodup h.1.subset (fun t => (interp_isPoly (hG.take _).nodup _).mono (List.length_take_le ..)) on ok.1 ok.2
  exact ⟨decode_finds hX k, fun i hi => ⟨h.2 _ k i hi, on i⟩⟩
theorem Grid.take {a : Vec} (h : Grid a G n e) {m : Nat} (hm : m ≤ G.length) : Grid (slice a 0 (m * n)) (G.take m) n e := by
  rw [Grid, show (G.take m).length = m by simp; omega]
  refine (IsV.slice h (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hm)).congr fun z hz => ?_
  rw [Nat.zero_add, lp_pos_take (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz)) hm]
end

/-- The result is 0 if nothing is decoded. Else the family stands in the first rows, and the first r points are those of the entries on it. -/
theorem sift_spec (hp : Md p) {pt : Place → Zp p} {X : List Place} {e : Place → List (Zp p)} {a x : Vec} {d need n : Nat}
    (hX : Distinct pt X) (h0 : ∀ i ∈ X, pt i ≠ 0) (hl : X.length ≤ 128) (he : ∀ i ∈ X, (e i).length = n) (hn : n ≤ 1280) (hd : d < 128)
    (hx : IsPts x pt X) (ha : Grid a X n e) : r_sift.Does O [d, need, n, p] [a, x] fun r out =>
      Bnd (out 0) p ∧ Bnd (out 1) p ∧ r ≤ X.length ∧ (r = 0 ↔ decode pt d need n X e = none) ∧ ∀ c, decode pt d need n X e = some c →
        Found pt d n c (out 0) (out 1) ∧ ∀ i ∈ X, (e i = c (pt i) ↔ ∃ k, k < r ∧ rd (out 1) k = (pt i).val) := by
  have sx := hx.size
  have sa := ha.size
  have sm : X.length * n ≤ 128 * 1280 := Nat.mul_le_mul hl hn
  vc_start
  vc
  vc_for Bnd a p ∧ Bnd x p ∧ ∃ G : List Place, G.length = m ∧ Hold pt d need n X e G ∧ Grid (slice a 0 (m * n)) G n e ∧ IsPts (slice x 0 m) pt G ∧
    ((r = 0 ∧ (m + i ≤ X.length ∨ ¬ (X.length + d < 2 * m ∧ need ≤ m))) ∨
      (r = m ∧ (X.length + d < 2 * m ∧ need ≤ m) ∧ ∀ t, t < n → Cons pt d G fun i => (e i).getD t 0))
  · subst hm
    exact ⟨ha.bnd, hx.bnd, X, rfl, ⟨.refl _, fun _ _ _ h _ => h⟩, by rw [slice_all sa]; exact ha, by rw [slice_all sx]; exact hx,
      .inl ⟨rfl, .inl (Nat.le_refl _)⟩⟩
  · obtain ⟨ba, bx, G, lG, hH, gA, gX, st⟩ := inv
    have le := hH.1.length_le
    have mn : m * n ≤ X.length * n := Nat.mul_le_mul_right _ (by omega)
    have hG : Distinct pt G := hX.subset (hX.nodup.sublist hH.1) hH.1.subset
    vc_split
    · vc_call miss_spec O hp gX hG gA (by omega) (by omega) hn
      vc_split
      · vc
        exact ⟨ba, bx, G, lG, hH, gA, gX, .inr ⟨rfl, ⟨hc_0.1.2, hc_0.2⟩, h_r_miss.2.1 hc⟩⟩
      · have ht : t < n := by omega
        vc_call fun (w : Vec) (z : w.size = G.length) => wb_spec O hp gX hG (fun i hi => h0 i (hH.1.subset hi)) gA z (by omega) hn ht hd
        obtain ⟨u, uw, hu⟩ := h_r_wb
        obtain ⟨k1, k2⟩ := sf_round hX hH ht (h_r_miss.2.2 ht) hu
        vc_call keep_spec O hp gX gA uw (by omega) hn
        vc
        obtain ⟨lc, b1, b2, g1, g2⟩ := h_r_keep
        have cl : c ≤ G.length := lc ▸ List.length_filter_le ..
        have cn : c * n ≤ m_1 * n := Nat.mul_le_mul_right _ (by omega)
        refine ⟨ba.splice b1, bx.splice b2, ?_⟩
        split at hm <;> subst hm
        · exact ⟨[], rfl, k2 (by omega), ⟨size_slice (by omega), fun z h => by simp at h⟩, ⟨size_slice (by omega), nofun⟩,
            .inl ⟨hc_0.1.1, .inr (by omega)⟩⟩
        · rw [slice_splice_in (by omega) (by omega) (by omega), slice_splice_in (by omega) (by omega) (by omega)]
          exact ⟨_, lc.symm, k1, g1, g2, .inl ⟨hc_0.1.1, .inl (by omega)⟩⟩
    · vc
      exact ⟨ba, bx, G, lG, hH, gA, gX, st.imp_left fun z => ⟨z.1, .inr fun k => hc ⟨⟨z.1, k.1⟩, k.2⟩⟩⟩
  · vc
    obtain ⟨ba, bx, G, rfl, hH, gA, gX, st⟩ := inv
    have le := hH.1.length_le
    rcases st with ⟨rfl, st⟩ | ⟨rfl, ok, fit⟩
    · have z := sf_none hX hH (by omega)
      exact ⟨ba, bx, Nat.zero_le _, ⟨fun _ => z, fun _ => rfl⟩, fun c k => nomatch z.symm.trans k⟩
    obtain ⟨z, on⟩ := sf_some hX he hH ok fit
    have hG : Distinct pt G := hX.subset (hX.nodup.sublist hH.1) hH.1.subset
    have m1 : (d + 1) * n ≤ G.length * n := Nat.mul_le_mul_right _ (by omega)
    have m2 : G.length * n ≤ X.length * n := Nat.mul_le_mul_right _ le
    refine ⟨ba, bx, le, ⟨fun k => by omega, fun k => nomatch z.symm.trans k⟩, fun c k => ?_⟩
    cases z.symm.trans k
    have t1 := gX.lp_take (m := d + 1) (by omega)
    have t2 := gA.take (m := d + 1) (by omega)
    rw [slice_slice (by omega)] at t1 t2
    refine ⟨⟨by omega, by omega, _, e, hG.take _, by rw [List.length_take]; omega, t1, t2, fun _ => rfl⟩, fun i hi => (on i hi).trans ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
      refine ⟨k, hk, ?_⟩
      rw [← getElem!_pos G k hk, ← gX.get hk, rd_slice_lt hk, Nat.zero_add]
    · rintro ⟨k, hk, y⟩
      have v := gX.get hk
      rw [rd_slice_lt hk, Nat.zero_add, y] at v
      rw [hX.inj i hi _ (hH.1.subset (lp_pos_mem hk)) (val_inj v)]
      exact lp_pos_mem hk
end Threshold.JPf
