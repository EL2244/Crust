import Refine.SeedEngineFirm.Proof.Fit.Wide
/-! # The search for the greatest set that fits, for any ring -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
open Polynomial (eval)

/-- The weights of the members of P at the point a. -/
def sharesAt (t : keys.Terms) (P : Finset ℕ) (a : Weights) (j : ℕ) : Weights :=
  prodOn (P.erase j) fun l => (a - holderAt (degreeOf t) l) * (holderAt (degreeOf t) j - holderAt (degreeOf t) l)⁻¹
/-- No place under n differs, or one does, and if the ring allows it the result names it. -/
def Gap (bad : ℕ → Prop) (n : ℕ) (Exact : Prop) : Option Usize → Prop
  | none => ∀ i < n, ¬ bad i
  | some p => ∃ i < n, bad i ∧ (Exact → i = p.val)
/-- The vectors of a ring, read as rows of len values in B. -/
structure Chart (t : keys.Terms) (ring : program.Ring) (count : Usize) (B : Type) [CommRing B] where
  x : ℕ → B
  pick : Weights → B
  len : ℕ
  Exact : Prop
  Has : store.Data → (ℕ → B) → Prop
  Shows : Vec → (ℕ → B) → Prop
  apart : Apart x (range t.n.val)
  holder : ∀ j, pick (holderAt (degreeOf t) j) = x j
  has : ∀ d y, IsVec (degreeOf t) (degreeOf t) ring count.val d y → y.There → ∃ u, Has d u ∧ Shows y u
  lie : ∀ S y (v : ℕ → ℕ → B), S < 2 ^ t.n.val → (∀ l ∈ members S, Shows (y l) (v l)) →
    (Lie t ring count.val S y ↔ ∀ i < len, Curve x t.f.val (members S) (v · i))
  through : ∀ a (H U : U32) (d : Slice store.Data) (v : ℕ → ℕ → B), Setting t (ring = .Residue) a H.val U.val → 0 < (listed H.val).length →
    List.Forall₂ (fun z l => Has z (v l)) d.val (listed H.val) → firm.fit.through t ring count H d U a ⦃ r =>
      Has r (fun i => lagr x (members U.val) (pick (pointAt t a)) (v · i)) ∧ ∀ y, (∀ l ∈ members U.val, Shows (y l) (v l)) →
        IsVec (degreeOf t) (degreeOf t) ring count.val r (combine ring count.val (members U.val) (sharesAt t (members U.val) (pointAt t a)) y) ⦄
  differs : ∀ a b u v, Has a u → Has b v → firm.fit.differs ring count a b ⦃ Gap (fun i => u i ≠ v i) len Exact ⦄
/-- The field of one value, with its ring. -/
structure Lane (t : keys.Terms) (fd : firm.fit.Field) (A : Type) [_root_.Field A] extends Laws fd A where
  ring : program.Ring
  chart : Chart t ring 1#usize A
  short : chart.len = 1
  lane : firm.fit.Field.lane fd = ok ring
  point : ∀ j : Usize, j.val < t.n.val → firm.fit.Field.holder fd j ⦃ r => Is r (chart.x j.val) ⦄
  single : ∀ a y, Is a y → firm.fit.Field.single fd a ⦃ d => chart.Has d fun _ => y ⦄
variable {t : keys.Terms} {ring : program.Ring} {count : Usize} {A B : Type} [CommRing B] [_root_.Field A] {fd : firm.fit.Field}
  (C : Chart t ring count B) (N : Lane t fd A) {v : ℕ → ℕ → B}

def Chart.Fits (v : ℕ → ℕ → B) (S : Finset ℕ) : Prop := ∀ i < C.len, Curve C.x t.f.val S (v · i)
/-- values gives one value for each member of a part that does not fit. They do not fit, but those of each set that fits do. -/
def Valued : Prop := ∀ (H T : U32) (d : Slice store.Data) (v : ℕ → ℕ → B) (p : Usize), H.val < 2 ^ t.n.val → members T.val ⊆ members H.val →
  2 * t.f.val < #(members T.val) → List.Forall₂ (fun z l => C.Has z (v l)) d.val (listed H.val) →
  Gap (fun i => ¬ Curve C.x t.f.val (members T.val) (v · i)) C.len C.Exact (some p) → firm.fit.values t (ring, count) H d T p ⦃ y =>
    ∃ u, List.Forall₂ (fun a l => N.Is a (u l)) y.val (listed T.val) ∧ ¬ Curve N.chart.x t.f.val (members T.val) u ∧
      ∀ S ⊆ members T.val, C.Fits v S → Curve N.chart.x t.f.val S u ⦄

theorem members_less (U V : U32) : members (U &&& ~~~V).val = members U.val \ members V.val := by
  ext i
  simp only [mem_members, mem_sdiff, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]
  have : (~~~V).val.testBit i = (decide (i < 32) && !V.val.testBit i) := BitVec.getLsbD_not (x := V.bv) (i := i)
  rw [this]
  by_cases c : i < 32 <;> simp [c]
theorem panel_spec (h : Valid t) (U : U32) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (k : ∀ P : U32, members P.val = ((listed U.val).take (t.f.val + 1)).toFinset → Panel t.f.val (members P.val) (members U.val) → f P ⦃ post ⦄) :
    (do let i ← t.f + 1#usize; let P ← firm.fit.first U i; f P) ⦃ post ⦄ := by
  have := sizes h
  have := @usize_big
  step as ⟨i, hi⟩
  step with first_spec U i as ⟨P, hP⟩
  rw [hi] at hP
  exact k P hP (hP ▸ first_panel ..)

theorem gap_spec (h : Valid t) (H T : U32) (d : Slice store.Data) (hH : H.val < 2 ^ t.n.val) (hT : members T.val ⊆ members H.val)
    (hd : List.Forall₂ (fun z l => C.Has z (v l)) d.val (listed H.val)) :
    firm.fit.gap t ring count H d T ⦃ Gap (fun i => ¬ Curve C.x t.f.val (members T.val) (v · i)) C.len C.Exact ⦄ := by
  unfold firm.fit.gap
  step as ⟨all, ha⟩
  refine panel_spec h T fun P _ hP => ?_
  have ln : all.val.length = (listed H.val).length := by rw [← ha, nats_length]
  have ap := C.apart.mono (hT.trans (members_range hH))
  unfold firm.fit.gap_loop
  refine find_loop _ (fun i => (listed H.val)[i]! ∈ members T.val ∧ ∃ c < C.len,
    lagr C.x (members P.val) (C.x (listed H.val)[i]!) (v · c) ≠ v (listed H.val)[i]! c) _ _ (fun i it it' hi e => ?_)
    (fun it it' e => by simp [firm.fit.gap_loop.body, e]) fun k c hc => not_not.2 ((curve_iff ap hP).2 fun j hj => ?_)
  · have hi : i.val < all.val.length := by simpa using hi
    have e' : (all.val[i.val]!).val = (listed H.val)[i.val]! := by rw [nats_bang, ha]
    have m := listed_at (ln ▸ hi)
    have q := along_at hd (ln ▸ hi)
    simp only [firm.fit.gap_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi, firm.fit.off, Std.lift,
      slice_at d i (hd.length_eq ▸ ln ▸ hi), bind_assoc_eq]
    rw [← e'] at m q ⊢
    generalize all.val[i.val]! = l at m q ⊢
    have lt := (mem_members.1 m).1
    step as ⟨a, ea⟩
    have c := bit_one ea rfl
    have mm : (T &&& ~~~P).val.testBit l.val = true ↔ l.val ∈ members T.val \ members P.val := by rw [← members_less, mem_members]; simp [lt]
    split <;> rename_i z
    · rw [bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨rfl, fun ⟨k1, p, _, k2⟩ => k2 (lagr_node (ap.mono hP.1) ?_)⟩)
      by_contra k3
      rw [z, mm.2 (mem_sdiff.2 ⟨k1, k3⟩)] at c
      cases c
    · have k1 : l.val ∈ members T.val := (mem_sdiff.1 (mm.1 (by
        by_contra k
        exact z (UScalar.eq_of_val_eq (by rw [c, Bool.eq_false_iff.2 k]; rfl))))).1
      simp only [bind_assoc_eq]
      step with C.through (.Holder l) H P d v ⟨h, members_lt hH m, hH, hP.1.trans hT, P.hBounds⟩ (by omega) hd as ⟨r, hr, _⟩
      step with C.differs _ _ _ _ hr q as ⟨o, ho⟩
      simp only [pointAt, C.holder] at ho
      cases o
      · exact (spec_ok _).2 (.inl ⟨rfl, fun ⟨_, p, hp, k2⟩ => ho p hp k2⟩)
      · obtain ⟨p, hp, k2, k3⟩ := ho
        exact (spec_ok _).2 (.inr ⟨_, rfl, p, hp, fun k => k2 ((curve_iff ap hP).1 k _ k1), k3⟩)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_listed'.2 (hT hj))
    have := k i (by simpa [ln] using hi)
    rw [getElem!_pos _ i hi] at this
    exact not_not.1 fun ne => this ⟨hj, c, hc, ne⟩

theorem on_spec (h : Valid t) (T P : U32) (d : Slice store.Data) {u : ℕ → A} (hT : T.val < 2 ^ t.n.val) (hP : members P.val ⊆ members T.val)
    (hd : List.Forall₂ (fun z l => N.chart.Has z fun _ => u l) d.val (listed T.val)) :
    firm.fit.on t N.ring T d P ⦃ r => members r.val = {l ∈ members T.val | lagr N.chart.x (members P.val) (N.chart.x l) u = u l} ⦄ := by
  unfold firm.fit.on firm.fit.on_loop
  step as ⟨all, ha⟩
  refine each_loop _ (fun L (g : U32) => members g.val = {l ∈ members T.val | l ∈ L → lagr N.chart.x (members P.val) (N.chart.x l) u = u l}) _ ha _
    (by simp) _ (by simp) ?_ ?_
  · intro i it it' g L h1 h2 h3 m e hg
    have q := along_at hd h3
    simp only [firm.fit.on_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i h1,
      slice_at d i (hd.length_eq ▸ h3)]
    rw [← h2] at q
    generalize all.val[i.val]! = l at m q ⊢
    step with N.chart.through (.Holder l) T P d (fun l _ => u l) ⟨h, members_lt hT m, hT, hP, P.hBounds⟩ (by omega) hd as ⟨r, hr, _⟩
    step with N.chart.differs _ _ _ _ hr q as ⟨o, ho⟩
    simp only [pointAt, N.chart.holder, N.short] at ho
    cases o
    · refine (spec_ok _).2 ⟨_, rfl, hg.trans (filter_congr fun j _ => ?_)⟩
      have := not_not.1 (ho 0 one_pos)
      simp only [List.mem_append, List.mem_singleton, or_imp]
      exact ⟨fun k => ⟨k, fun c => c ▸ this⟩, And.left⟩
    · obtain ⟨_, -, ne, -⟩ := ho
      have lt := (mem_members.1 m).1
      simp only [Option.isSome_some, if_true]
      step as ⟨a, ea⟩
      simp only [Std.lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [members_less, hg, shift_one lt ea]
      ext j
      simp only [mem_sdiff, mem_filter, mem_singleton, List.mem_append, List.mem_singleton, or_imp]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k => absurd k c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k => ne (k ▸ c k)⟩⟩
  · intro it it' g e hg
    simp only [firm.fit.on_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hg.trans (filter_congr fun j hj => by simp [mem_listed', hj])⟩
theorem singles_spec (y : Slice k.K) {u : ℕ → A} {T : ℕ} (hy : List.Forall₂ (fun a l => N.Is a (u l)) y.val (listed T)) :
    firm.fit.singles fd y ⦃ r => List.Forall₂ (fun z l => N.chart.Has z fun _ => u l) r.val (listed T) ⦄ := by
  unfold firm.fit.singles firm.fit.singles_loop
  have := @usize_big
  have := listed_le T
  have ln := hy.length_eq
  refine index_loop _ (fun i (r : alloc.vec.Vec store.Data) => List.Forall₂ (fun z l => N.chart.Has z fun _ => u l) r.val ((listed T).take i))
    _ _ _ _ (by simp) .nil ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < y.val.length := by simpa using hi
    simp only [firm.fit.singles_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at y i hi]
    step with N.single _ _ (along_at hy (ln ▸ hi)) as ⟨z, hz⟩
    step with alloc.vec.Vec.push_spec r z (by rw [hr.length_eq, List.length_take]; omega) as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, take_next (ln ▸ hi)]; exact List.rel_append hr (.cons hz .nil)⟩
  · intro it it' r e hr
    simp only [firm.fit.singles_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ln])] at hr⟩

/-- narrowed drops a member, and keeps each set of 2f + 1 or more that fits. -/
theorem narrowed_spec (h : Valid t) (of : firm.fit.Field.of t ring = ok fd) (V : Valued C N) (H T : U32) (d : Slice store.Data) (p : Usize)
    (hH : H.val < 2 ^ t.n.val) (hT : members T.val ⊆ members H.val) (h1 : 2 * t.f.val < #(members T.val)) (h2 : #(members T.val) ≤ 3 * t.f.val + 1)
    (hd : List.Forall₂ (fun z l => C.Has z (v l)) d.val (listed H.val))
    (hp : Gap (fun i => ¬ Curve C.x t.f.val (members T.val) (v · i)) C.len C.Exact (some p)) :
    firm.fit.narrowed t (ring, count) H d T p ⦃ r => members r.val ⊂ members T.val ∧
      ∀ S ⊆ members T.val, 2 * t.f.val < #S → C.Fits v S → S ⊆ members r.val ⦄ := by
  unfold firm.fit.narrowed
  have := sizes h
  have := @usize_big
  have inn := hT.trans (members_range hH)
  have ap := N.chart.apart.mono inn
  simp only [uncurry_apply_pair, of, bind_tc_ok]
  step as ⟨all, ha⟩
  have ln : all.len.val = #(members T.val) := by rw [vec_len_val, ← nats_length, ha, listed_length]
  step with V H T d v p hH hT h1 hd hp as ⟨u, y, y1, y2, y3⟩
  step with singles_spec N y.deref (by simpa using y1) as ⟨single, hs⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step with unmarked_spec (L := N.toLaws) t.f c all.deref y.deref (by simpa using ha) (by omega) (by simpa using y1)
    (fun j hj => N.point j (mem_range.1 (inn hj))) (by omega) as ⟨z, M, z1, z2⟩
  refine panel_spec h M fun P _ hP => ?_
  have sub : members P.val ⊆ members T.val := hP.1.trans (z1 ▸ filter_subset _ _)
  simp only [N.lane, bind_tc_ok]
  refine spec_mono (on_spec N h T P single.deref (lt_of_members T.hBounds inn) sub (by simpa using hs)) fun r hr => ?_
  rw [hr]
  refine ⟨filter_ssubset.2 ?_, fun S hS c1 c2 j hj => mem_filter.2 ⟨hS hj, ?_⟩⟩
  · by_contra k
    exact y2 ((curve_lagr hP.2.1).congr fun l hl => not_not.1 fun ne => k ⟨l, hl, ne⟩)
  · obtain ⟨g, g1, g2⟩ := y3 S hS c2
    have few := few_marked (d := t.f.val) (t := c.val) ap z
    have cP : #(members P.val) = t.f.val + 1 := hP.2.2.elim id fun e => by have := hP.2.1; rw [e, z1] at this ⊢; omega
    have sol := z2 (solvable g1 g2 hS (by omega)).choose (solvable g1 g2 hS (by omega)).choose_spec
    rw [lagr_eval (ap.mono sub) (g := g) (by omega) fun l hl => unmarked_true (ap.mono hS) hS g1 g2 (by omega) sol (sub hl)
      (by have := hP.1 hl; rw [z1] at this; exact (mem_filter.1 this).2), g2 j hj]
omit C N in
/-- The test of the counts. -/
theorem agree_test (t ring count) (H : U32) (d : Slice store.Data) : firm.fit.agree t ring count H d =
    if d.val.length = #(members H.val) then firm.fit.agree_loop t ring count H d H else ok none := by
  obtain ⟨a, e, ea⟩ := spec_imp_exists (count_members_spec H)
  have ec : (UScalar.cast .Usize a).val = a.val := U32.cast_Usize_val_eq a
  simp only [firm.fit.agree, e, Std.lift, bind_tc_ok, bne_iff_ne, ne_eq, ite_not]
  exact if_congr (by rw [UScalar.eq_equiv, ec, ea]; simp) rfl rfl
omit C N in
theorem agree_counted (t ring count) (H : U32) (d : Slice store.Data) (e : d.val.length = #(members H.val)) :
    firm.fit.agree t ring count H d = firm.fit.agree_loop t ring count H d H := by rw [agree_test, if_pos e]
/-- agree gives a set that fits and holds all others of 2f + 1 or more, or there is none. -/
theorem agree_spec (h : Valid t) (of : firm.fit.Field.of t ring = ok fd) (V : Valued C N) (H : U32) (d : Slice store.Data)
    (hH : H.val < 2 ^ t.n.val) (h2 : #(members H.val) ≤ 3 * t.f.val + 1) (hd : List.Forall₂ (fun z l => C.Has z (v l)) d.val (listed H.val)) :
    firm.fit.agree t ring count H d ⦃ r => (∀ G ∈ r, members G.val ⊆ members H.val ∧ 2 * t.f.val < #(members G.val) ∧ C.Fits v (members G.val)) ∧
      ∀ S ⊆ members H.val, 2 * t.f.val < #S → C.Fits v S → ∃ G ∈ r, S ⊆ members G.val ⦄ := by
  rw [agree_counted t ring count H d (hd.length_eq.trans (listed_length _))]
  unfold firm.fit.agree_loop
  have := sizes h
  have := @usize_big
  refine loop.spec_decr_nat (fun G : U32 => #(members G.val)) (fun G : U32 => members G.val ⊆ members H.val ∧
    ∀ S ⊆ members H.val, 2 * t.f.val < #S → C.Fits v S → S ⊆ members G.val) _ _ _ ?_ ⟨subset_rfl, fun S hS _ _ => hS⟩
  rintro G ⟨k1, k2⟩
  have := members_le G.val
  unfold firm.fit.agree_loop.body
  step as ⟨a, ea⟩
  have ec : (UScalar.cast .Usize a).val = a.val := U32.cast_Usize_val_eq a
  simp only [Std.lift, bind_tc_ok]
  step as ⟨b, eb⟩
  simp only [nums.1, ec, ea, eb]
  split <;> rename_i big
  · step with gap_spec C h H G d hH k1 hd as ⟨o, ho⟩
    cases o
    · exact (spec_ok _).2 ⟨by simpa using ⟨k1, big, fun i hi => not_not.1 (ho i hi)⟩, by simpa using k2⟩
    · step with narrowed_spec C N h of V H G d _ hH k1 big ((card_le_card k1).trans h2) hd ho as ⟨r, r1, r2⟩
      exact ⟨r1.subset.trans k1, fun S hS c1 c2 => r2 S (k2 S hS c1 c2) c1 c2, card_lt_card r1⟩
  · refine (spec_ok _).2 ⟨by simp, fun S hS c1 c2 => ?_⟩
    have := card_le_card (k2 S hS c1 c2)
    omega

end Refine.SeedEngineFirm.Proof.Fit
