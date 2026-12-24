-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopChainAlg`.
import MoulinHelped.Adaptive.Static.Proof.Packed.StopChainProd
import MoulinHelped.Adaptive.Static.Proof.Packed.StopPlan
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt.Chn
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem mem_all {K : Type} {_ : Fintype K} {p : K → Prop} {_ : DecidablePred p} {r : K} : r ∈ univ.filter p ↔ p r := by simp
theorem lists (h : Shaped t γ) : Lists t (course t γ) := by
  have l3 := h.lengths.2.1
  have l4 := h.lengths.2.2.1 4 (by decide)
  have l5 := h.lengths.2.2.1 5 (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, h.checked, fun x hx => ?_⟩
  · show ((checked t γ).map (·.pairs.length)).sum + polysPerUnit t + 1 ≤ max _ _
    rw [h.products.1]; exact le_max_left _ _
  · show products (spent t γ) ≤ max _ _
    rw [h.products.2]; exact le_max_right _ _
  · show _ ≤ (checked t γ).length
    have e : List.range' 3 9 = [3, 4, 5] ++ List.range' 6 6 := rfl
    simp only [checked, e, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, l3, l4, l5, shown_4,
      shown_5, zeroed_4]
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have m {u : Affine} (hu : KeptOnly t (place t true 7) u) : KeptOnly t (place t true 11) u := fun v v' e =>
      hu v v' fun n hn => e n (hn.trans_le (place_mono t true (by omega)))
    have k := h.spent z.1 (List.fst_mem_of_mem_zipIdx hz)
    exact ⟨m k.1, fun p hp => ⟨m (k.2 p hp).1, m (k.2 p hp).2⟩⟩
theorem skip_zero (v : Vals) : skip (0, 0) v = v := by funext n; simp [skip]
theorem quad_zero (v : Vals) : quad v 0 = (wide v).1 := by rw [quad, skip_zero]
theorem quad_sub (u v : Vals) (n : ℕ) : quad (u - v) n = quad u n - quad v n := by
  rw [quad, ← skipL_apply, map_sub, wide_sub]; rfl
theorem quad_head (A B : Vals) {n m : ℕ} (h : m + 8 ≤ n) : quad (cat (n, 0) A B) m = quad A m :=
  quad_ext fun c hc => if_pos (show m + c < n by omega)
theorem quad_tail (A B : Vals) : quad (cat (8, 0) A B) 8 = quad B 0 := quad_ext fun c _ => by
  show (if 8 + c < 8 then _ else (B (8 + c - 8)).1) = _
  rw [if_neg (by omega), show 8 + c - 8 = 0 + c by omega]
theorem quad_cut (A : Vals) {n m : ℕ} (h : m + 8 ≤ n) : quad (cut (n, 0) A) m = quad A m :=
  quad_ext fun c hc => if_pos (show m + c < n by omega)
theorem wide_cat (A B : Vals) : (wide (cat (8, 0) A B)).2 = (wide B).2 :=
  congrArg coordsq.symm (funext fun c => by simp [cat])
theorem test16 (h : Test t γ 16) : (fit G.point t.dealers.toFinset t.f (γ 16).list).isSome := by
  simp only [Test, Nat.reduceEqDiff, if_false, if_true, decide_eq_true_eq] at h
  exact h.1
theorem test17 (h : Test t γ 17) : ∃ p ∈ fit G.point t.parties (deg t) fun j => cut (24, 0) ((γ 17).list j),
    ∃ w ∈ fit G.point t.holders t.f fun j => skip (24, 0) ((γ 17).list j), ∑ s ∈ range t.slots, (course t γ).σ ^ (s + 1) *
      (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) + quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16 := by
  simpa only [Test, Nat.reduceEqDiff, if_false, if_true, decide_eq_true_eq] using h
def Listed (t : Task G) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) : Prop :=
  ∀ j ∈ t.parties \ G.corrupt, ∀ n ∈ Icc 12 17, (sentAt t γ j n).lists → (γ n).list j = ((sentAt t γ j n).body (o j)).entry j

variable (ho : Ok t) (hS : Sized t) (x : Bool → Party G → Vals)
include ho hS
theorem listed_eq {n : ℕ} (h : (fit G.point t.dealers.toFinset t.f (γ n).list).isSome) {X : Party G → Vals}
    (hX : ∀ j ∈ t.dealers.toFinset, j ∉ G.corrupt → (γ n).list j = X j) : listed t γ n = MoulinMajority.through G.point (core t true) X 0 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  have b {j : Party G} (hj : j ∈ core t true) := core_base ho.setup ho.task ho.packed hS hj
  rw [listed, hc, Option.getD_some, ← curve_zero t.f c]
  exact interp ho.setup (core_on ho true) (core_card ho.setup ho.task hS true) (fun j hj => fit_spec hc j (b hj))
    (fun j hj => hX j (b hj) (core_sub hj).2) 0
omit ho hS in
theorem ch_total (n : ℕ) : ch t (values t x) true n =
    ∑ a ∈ core t true, (weight G.point (core t true) a 0).1 • ch t (fun b n => (x b a n).1) true n :=
  quad_through (core t true) (x true) 0 (top t true + n)
theorem fits (hP : FitP t x) (hQ : FitQ t x) (b : Bool) : ∃ c, ∀ j ∈ dealtTo t b, j ∉ G.corrupt →
    cut (place t b 11, (count t b).2 - 16) (x b j) = curve (degree t b) c (G.point j) := by
  obtain ⟨c, hc⟩ := through_isCurve (core_card ho.setup ho.task hS b) fun a => cutL (place t b 11, (count t b).2 - 16) (x b a)
  refine ⟨c, fun j hj hC => ?_⟩
  rw [← hc, through_mapL, cutL_apply]
  funext n
  refine Prod.ext (if_congr Iff.rfl rfl rfl |>.trans ?_) (if_congr Iff.rfl rfl rfl |>.trans ?_) <;> simp only [cut] <;> split_ifs with h
  · exact sub_eq_zero.1 (hP b j hj hC n h)
  · rfl
  · cases b
    · simp [count] at h
    · exact sub_eq_zero.1 (hQ j hj hC n h)
  · rfl
variable {o : Party G → PartyState G} (hg : Goes t γ 17) (hL : Listed t γ o)
include hg hL
theorem coins_eq : let x : Bool → Party G → Vals := fun b j => points t j (o j) b; let y := course t γ; let V := values t x
    y.σ ≠ 0 ∧ y.r₀.1 = ch t V true 0 ∧ y.σ = ch t V true 8 ∧ y.r₀.2 = coinQ t x ∧ y.r₁ = ch t V true 16 ∧ y.r₂ = ch t V true 24 := by
  intro x y V
  have hD {j : Party G} (hj : j ∈ t.dealers.toFinset) (hC : j ∉ G.corrupt) : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨dealers_subset t hj, hC⟩
  have t12 : (fit G.point t.dealers.toFinset t.f (γ 12).list).isSome ∧ y.σ ≠ 0 := hg 12 (by omega)
  have t14 : (fit G.point t.dealers.toFinset t.f (γ 14).list).isSome := hg 14 (by omega)
  have t16 : (fit G.point t.dealers.toFinset t.f (γ 16).list).isSome := test16 (hg 16 (by omega))
  have l12 := listed_eq ho hS t12.1 (X := fun j => cat (8, 0) (narrow (ch t (vals t j (o j)) true 0, 0))
    (narrow (ch t (vals t j (o j)) true 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (x true j))).2))) fun j hj hC =>
      (hL j (hD hj hC) 12 (by decide) (decide_eq_true hj)).trans (if_pos hj)
  have l14 := listed_eq ho hS t14 (X := fun j => narrow (ch t (vals t j (o j)) true 16, 0)) fun j hj hC =>
    (hL j (hD hj hC) 14 (by decide) (decide_eq_true hj)).trans (if_pos hj)
  have l16 := listed_eq ho hS t16 (X := fun j => narrow (ch t (vals t j (o j)) true 24, 0)) fun j hj hC =>
    (hL j (hD hj hC) 16 (by decide) (decide_eq_true hj)).trans (if_pos hj)
  have r0 : y.r₀.1 = ch t V true 0 := by
    show (wide (listed t γ 12)).1 = _
    rw [← quad_zero, l12, quad_through, ch_total]
    exact sum_congr rfl fun a _ => by rw [quad_head _ _ le_rfl, quad_narrow]; rfl
  have rσ : y.σ = ch t V true 8 := by
    show quad (listed t γ 12) 8 = _
    rw [l12, quad_through, ch_total]
    exact sum_congr rfl fun a _ => by rw [quad_tail, quad_narrow]; rfl
  have rq : y.r₀.2 = coinQ t x := by
    show (wide (listed t γ 12)).2 = _
    rw [← skip_zero (listed t γ 12), l12, wideq_through, coinQ, wideq_through]
    refine sum_congr rfl fun a _ => congrArg _ ?_
    rw [skip_zero, wide_cat, wide_narrow]
  have r1 : y.r₁ = ch t V true 16 := by
    show (wide (listed t γ 14)).1 = _
    rw [← quad_zero, l14, quad_through, ch_total]
    exact sum_congr rfl fun a _ => by rw [quad_narrow]; rfl
  have r2 : y.r₂ = ch t V true 24 := by
    show (wide (listed t γ 16)).1 = _
    rw [← quad_zero, l16, quad_through, ch_total]
    exact sum_congr rfl fun a _ => by rw [quad_narrow]; rfl
  exact ⟨t12.2, r0, rσ, rq, r1, r2⟩
theorem gate_eq (hl : Lists t (course t γ)) :
    let x : Bool → Party G → Vals := fun b j => points t j (o j) b; let y := course t γ; let V := values t x
    (∀ j ∈ dealtTo t false, j ∉ G.corrupt → quad (fitVec t y.r₀ false (err t x false j)) 0 = 0) ∧
      (∀ j ∈ dealtTo t true, j ∉ G.corrupt → fitVec t y.r₀ true (err t x true j) = 0) ∧ gap5 t y V = 0 := by
  intro x y V
  obtain ⟨p, hp, w, hw, test⟩ := test17 (hg 17 le_rfl)
  have l17 {j : Party G} (hj : j ∈ t.parties) (hC : j ∉ G.corrupt) : (γ 17).list j = gate t y j (o j) :=
    (hL j (mem_sdiff.2 ⟨hj, hC⟩) 17 (by decide) (decide_eq_true hj)).trans (if_pos hj)
  have cp (e : ℕ) := interp ho.setup (core_on ho false) (core_card ho.setup ho.task hS false)
    (fun j hj => fit_spec hp j (seats_old (core_sub hj).1)) (fun _ _ => rfl) e
  have cw (e : ℕ) := interp ho.setup (core_on ho true) (core_card ho.setup ho.task hS true)
    (fun j hj => fit_spec hw j (mem_seats.1 (core_sub hj).1)) (fun _ _ => rfl) e
  have wide' {j : Party G} (hj : j ∈ dealtTo t false) (hC : j ∉ G.corrupt) (i : ℕ) (hi : i < 3) : quad (cut (24, 0) ((γ 17).list j)) (8 * i) =
      nth ![(c₅ t y (vals t j (o j)) (G.point j)).x 0, (c₅ t y (vals t j (o j)) (G.point j)).y 0,
        quad (fitVec t y.r₀ false (x false j)) 0] i := by
    rw [quad_cut _ (by omega), l17 (seats_old hj) hC, gate, quad_head _ _ (by omega), quad_quads]; rfl
  have kept' {j : Party G} (hj : j ∈ dealtTo t true) (hC : j ∉ G.corrupt) : skip (24, 0) ((γ 17).list j) = cat (24, 0) (ofP (flatten
      (nth ![(c₅' t y (vals t j (o j))).x 0, (c₅' t y (vals t j (o j))).y 0, (c₅' t y (vals t j (o j))).z]))) (fitVec t y.r₀ true (x true j)) := by
    rw [l17 (seats_old hj) hC, gate, skip_cat]; exact if_pos (mem_seats.1 hj)
  have errP {j : Party G} (hj : j ∈ dealtTo t false) (hC : j ∉ G.corrupt) : quad (fitVec t y.r₀ false (err t x false j)) 0 = 0 := by
    have e := congrArg (quad · (8 * 2)) ((fit_spec hp j (seats_old hj)).trans (cp (G.point j)))
    simp only [quad_through] at e
    rw [wide' hj hC 2 (by omega), sum_congr rfl fun a ha => by rw [wide' (core_sub ha).1 (core_sub ha).2 2 (by omega)]] at e
    rw [err, ← fitVecL_apply, map_sub, ← through_mapL, quad_sub, quad_through, sub_eq_zero]
    exact e
  have errK {j : Party G} (hj : j ∈ dealtTo t true) (hC : j ∉ G.corrupt) : fitVec t y.r₀ true (err t x true j) = 0 := by
    have e := congrArg (skipL (24, 0)) ((fit_spec hw j (mem_seats.1 hj)).trans (cw (G.point j)))
    rw [← through_mapL, skipL_apply, kept' hj hC, skip_cat] at e
    rw [err, ← fitVecL_apply, map_sub, ← through_mapL, sub_eq_zero]
    refine e.trans (sum_congr rfl fun a ha => congrArg _ ?_)
    simp only [skipL_apply]
    rw [kept' (core_sub ha).1 (core_sub ha).2, skip_cat]; rfl
  have gap : gap5 t y V = 0 := by
    have kk (i : ℕ) (hi : i < 3) : quad (w 0) (8 * i) = ∑ a ∈ core t true, (weight G.point (core t true) a 0).1 •
        nth ![(c₅' t y (vals t a (o a))).x 0, (c₅' t y (vals t a (o a))).y 0, (c₅' t y (vals t a (o a))).z] i := by
      rw [← curve_zero t.f w]
      refine (congrArg (quad · (8 * i)) (cw 0)).trans ((quad_through _ _ _ _).trans (sum_congr rfl fun a ha => ?_))
      rw [kept' (core_sub ha).1 (core_sub ha).2, quad_head _ _ (by omega), quad_quads]
    have ss (s : ℕ) (i : ℕ) (hi : i < 3) := (congrArg (quad · (8 * i)) (cp (slotAt s))).trans ((quad_through _ _ _ _).trans
      (sum_congr rfl fun a ha => congrArg _ (wide' (core_sub ha).1 (core_sub ha).2 i hi)))
    obtain ⟨k0, k1, k2⟩ := c₅'_total hl ho hS x
    have e0 : quad (w 0) 0 = (c₅' t y V).x 0 := (kk 0 (by omega)).trans k0
    have e1 : quad (w 0) 8 = (c₅' t y V).y 0 := (kk 1 (by omega)).trans k1
    have e2 : quad (w 0) 16 = (c₅' t y V).z := (kk 2 (by omega)).trans k2
    have es : ∑ s ∈ range t.slots, y.σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) =
        ∑ s ∈ range t.slots, y.σ ^ (s + 1) * ((c₅ t y (atSlot t V s) (slotAt s)).x 0 * (c₅ t y (atSlot t V s) (slotAt s)).y 0) :=
      sum_congr rfl fun s hs => by
        obtain ⟨a, b⟩ := c₅_slot hl ho hS x (mem_range.1 hs)
        rw [← a, ← b]
        exact congrArg _ (congrArg₂ _ (ss s 0 (by omega)) (ss s 1 (by omega)))
    rw [es, e0, e1, e2] at test
    rw [gap5, InnerProduct.gap, ← test, Nat.Ico_zero_eq_range, sum_range_one]
    ring
  exact ⟨fun _ => errP, fun _ => errK, gap⟩
end MoulinHelped.Adaptive.Packed.Halt.Chn
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Moulin.Proof MoulinHelped.Adaptive.Packed.Halt.Chn
attribute [local irreducible] instFintypeF4 instFintypeF8
theorem badOfChecked (F : StopFacts) : BadOfChecked := by
  intro G t ho d o hd hg hL hns
  subst hd
  have hS := F.sizes G d.task ho
  have hl := lists (F.shapes G d.task ho d.reply (hg 3 (by omega)))
  obtain ⟨t12, r0, rσ, rq, r1, r2⟩ := coins_eq ho hS hg hL
  obtain ⟨errP, errK, gap⟩ := gate_eq ho hS hg hL hl
  set t := d.task
  set γ := d.reply
  set x : Bool → Party G → Vals := fun b j => points t j (o j) b
  set y := course t γ
  set V := values t x
  by_cases hP : FitP t x
  swap
  · refine ⟨0, by omega, ?_⟩
    show _ ∈ bad0 t x γ
    rw [bad0, if_neg hP, mem_product, ← r0]
    refine ⟨mem_all.2 fun b j hj hC => ?_, mem_univ _⟩
    rw [fitVec_fst]
    cases b
    · exact errP j hj hC
    · rw [errK j hj hC, quad_zero, wide_zero]; rfl
  by_cases hQ : FitQ t x
  swap
  · refine ⟨3, by omega, ?_⟩
    show _ ∈ badQ t x
    rw [badQ, if_neg hQ, ← rq]
    refine mem_all.2 fun j hj hC => ?_
    rw [fitVec_snd, errK j hj hC, wide_zero]; rfl
  have hm : ¬ Met t V y.l y.l' := fun h => hns ⟨fits ho hS x hP hQ, h⟩
  rcases (F.weighed G t ho y V hl).2.2.2 hm t12 gap with h | h | h
  · refine ⟨0, by omega, ?_⟩
    show _ ∈ bad0 t x γ
    rw [bad0, if_pos hP, ← r0, ← rσ]
    have h' := mem_all.1 h
    exact mem_all.2 h'
  · refine ⟨1, by omega, ?_⟩
    show _ ∈ Bad1 t (upTo t γ 1) V
    rw [← r1]
    have h' := mem_all.1 h
    exact mem_all.2 h'
  · refine ⟨2, by omega, ?_⟩
    show _ ∈ Bad2 t (upTo t γ 2) V
    rw [← r2]
    have h' := mem_all.1 h
    exact mem_all.2 h'
end MoulinHelped.Adaptive.Packed.Halt
