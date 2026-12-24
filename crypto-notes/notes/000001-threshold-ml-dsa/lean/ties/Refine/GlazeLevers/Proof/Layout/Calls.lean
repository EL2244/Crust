import Refine.GlazeLevers.Proof.Layout.Raw
/-! # The calls on a layout -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical
open Glaze (Words64)
open GlazeLasting.Coin (push_loop push_one flatMap_one)

def Two (a : Std.Array Usize 2#usize) (y : ℕ × ℕ) : Prop := (a.val[0]!.val, a.val[1]!.val) = y
theorem twos_of {l u} (h : List.Forall₂ Two l u) : twos l = u := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [twos, List.map_cons] at ih ⊢; rw [ih]; exact congrArg (· :: _) e
theorem two_make (a b : Usize) : Two (Array.make 2#usize [a, b]) (a.val, b.val) := by simp [Two, Array.make]
theorem flatMap_keep {β : Type} (P : β → Prop) (f : ℕ → β) (l : List ℕ) : l.flatMap (fun i => if P (f i) then [f i] else []) = (l.map f).filter P := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P (f a) <;> simp [c, ih]

variable (w : Words64) {l : layout.Layout} {L : Layout} (h : LayoutIs l L)
theorem shape_of (h : LayoutIs l L) : Shape l L := ⟨h.shape, h.counts.1⟩
include h
theorem masks_spec : layout.Layout.impl.masks l ⦃ r => r.val = L.masks ⦄ := (spec_ok _).2 h.counts.1
theorem rounds_spec : l.rounds ⦃ r => r.val = L.rounds ⦄ := (spec_ok _).2 (by rw [h.shape]; simp [Layout.rounds])
theorem sevens_spec : l.sevens ⦃ r => r.val = L.masks / 2 ⦄ := by
  unfold layout.Layout.sevens
  step as ⟨r, hr⟩
  rw [hr, h.counts.1]
omit h in
theorem clone_eq : layout.Layout.Insts.CoreCloneClone.clone l = .ok l := by
  have c (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have k : class.Class.Insts.CoreCloneClone.clone l.class = ok l.class := rfl
  simp [layout.Layout.Insts.CoreCloneClone.clone, Std.lift, c, k]
include w
theorem coins_spec : l.coins ⦃ r => r.val = L.coins ⦄ := coins_raw w (shape_of h) h.fits.1
theorem sources_spec : l.sources ⦃ r => r.val = L.sources ⦄ := sources_raw w (shape_of h) h.fits.1
theorem squares_spec : l.squares ⦃ r => r.val = L.squares ⦄ := squares_raw w (shape_of h) h.fits.1
theorem source_spec (k i : Usize) (b : L.value k.val i.val < L.values) : l.source k i ⦃ r => r.val = L.source k.val i.val ⦄ := by
  have z := sizes h.fits.1
  have ls : l.slots.val.length = L.values := by simpa using congrArg List.length h.slots
  unfold layout.Layout.source
  step with value_raw w (shape_of h) h.fits.1 k i (by omega) as ⟨v, hv⟩
  step as ⟨r, hr⟩
  have := at_nats (l := l.slots.val) (i := v.val) (by omega)
  rw [h.slots, getElem!_pos _ _ (by simp; omega)] at this
  simp only [List.getElem_map, List.getElem_range] at this
  rw [Layout.source, ← hv, this, hr]
theorem mask_spec (k m : Usize) (hk : k.val < L.coins) (hm : m.val < L.masks) : l.mask k m ⦃ r => r.val = L.source k.val (L.sources + m.val) ⦄ := by
  have := big w; have z := sizes h.fits.1
  unfold layout.Layout.mask
  step with sources_spec w h as ⟨s, hs⟩
  step as ⟨i, hi⟩
  have := value_lt (L := L) (k := k.val) (i := i.val) (by omega) (by unfold Layout.squares; omega)
  exact spec_mono (source_spec w h k i (by omega)) fun r hr => by rw [hr, hi, hs]
theorem plain_spec (k : Usize) (hk : k.val < L.coins) : l.plain k ⦃ r => r.val = L.source k.val L.squares ⦄ := by
  unfold layout.Layout.plain
  step with squares_spec w h as ⟨s, hs⟩
  have := value_lt (L := L) (k := k.val) (i := s.val) (by omega) (by omega)
  exact spec_mono (source_spec w h k s (by omega)) fun r hr => by rw [hr, hs]
theorem mu_spec (b j : Usize) (hb : b.val < L.blocks) (hj : j.val < 4) : l.mu b j ⦃ r => r.val = L.mu b.val j.val ⦄ := by
  have := big w; have z := sizes h.fits.1; have := link_val
  unfold layout.Layout.mu
  step with coins_spec w h as ⟨c, hc⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e : i2.val = 4 * b.val + j.val := by rw [h2, h1, link_val]
  refine spec_mono (source_spec w h c i2 ?_) fun r hr => by rw [hr, hc, e, Layout.mu]
  rw [hc, e]; unfold Layout.value Layout.values; rw [Nat.add_mul]; omega
theorem spare_one (g lane i : Usize) (hg : g.val < L.groups) (hl : lane.val < 5) (hi : i.val ≤ L.squares) :
    l.spare g lane i ⦃ r => r.val = L.spare g.val lane.val i.val ⦄ := by
  have := big w; have z := sizes h.fits.1; have := link_val; have := lanes_val; have := h.fits.1.2.2.2.1
  have eb : L.blocks = l.blocks.val := by rw [h.shape]
  unfold layout.Layout.spare
  step with coins_spec w h as ⟨c, hc⟩
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  have e4 : i4.val = L.coins + 5 * g.val + lane.val := by rw [h4, h3, h2, hc, lanes_val]
  have e6 : i6.val = 4 * L.blocks + i.val := by rw [h6, h5, link_val, eb]
  have := value_lt (L := L) (k := i4.val) (i := i.val) (by omega) hi
  refine spec_mono (source_spec w h i4 i6 ?_) fun r hr => by rw [hr, e4, e6, Layout.spare]
  unfold Layout.value at this ⊢; omega
theorem spare_spec (g lane : Usize) (hg : g.val < L.groups) (hl : lane.val < 5) :
    (∀ i : Usize, i.val ≤ L.squares → l.spare g lane i ⦃ r => r.val = L.spare g.val lane.val i.val ⦄) ∧
      l.spare_plain g lane ⦃ r => r.val = L.spare g.val lane.val L.squares ⦄ := by
  refine ⟨fun i hi => spare_one w h g lane i hg hl hi, ?_⟩
  unfold layout.Layout.spare_plain
  step with squares_spec w h as ⟨s, hs⟩
  exact spec_mono (spare_one w h g lane s hg hl (by omega)) fun r hr => by rw [hr, hs]
omit w in
theorem crosses_at {x : ℕ} (hx : x < 16 * L.fours) : ∃ b : x < l.crosses.val.length,
    l.crosses.val[x].val = if L.Crossed (Layout.within x) then L.products.idxOf (Layout.within x) else Usize.max := by
  have lc : l.crosses.val.length = 16 * L.fours := by simpa using congrArg List.length h.crosses
  refine ⟨by omega, ?_⟩
  have := at_nats (l := l.crosses.val) (i := x) (by omega)
  rw [h.crosses, getElem!_pos _ _ (by simp; omega)] at this
  simpa only [List.getElem_map, List.getElem_range] using this.symm
theorem cross_spec (k s t : Usize) (hk : k.val < L.coins) (j : L.Joined s.val t.val) : l.cross k s t ⦃ r => r.val = L.cross k.val s.val t.val ⦄ := by
  have := big w; have z := sizes h.fits.1; have := degree_val; have vl := values_le h.fits.1; have pl := products_length h.fits.1
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := joined h.fits.1 hk j
  have v (i) (hi : i < L.sources) : L.value k.val i < L.values := by
    have := value_lt (L := L) (k := k.val) (i := i) (by omega) (by unfold Layout.squares; omega); omega
  unfold layout.Layout.cross
  step with source_spec w h k s (v _ a1) as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step with source_spec w h k t (v _ a2) as ⟨i1, h1⟩
  step as ⟨b, hb⟩
  have ea : a.val = L.source k.val s.val / 256 := by rw [ha, hi, degree_val]
  have eb : b.val = L.source k.val t.val / 256 := by rw [hb, h1, degree_val]
  rw [← ea, ← eb] at a3 a4 a5
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have e4 : i4.val = 4 * a.val + b.val % 4 := by rw [h4, h2, h3]
  obtain ⟨lt, ec⟩ := crosses_at h (e4 ▸ a3)
  step as ⟨i5, h5⟩
  have e5 : i5.val = L.products.idxOf (a.val, b.val) := by
    rw [show L.products.idxOf (a.val, b.val) = l.crosses.val[i4.val].val by rw [ec, e4, a4, if_pos a5], h5]; try simp [lt]
  have := List.idxOf_le_length (l := L.products) (a := (a.val, b.val))
  step as ⟨i6, h6⟩
  step with source_spec w h k s (v _ a1) as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨r, hr⟩
  rw [hr, h6, h8, h7, e5, degree_val, Layout.cross, ea, eb]
theorem plan_spec : l.plan ⦃ r =>
    r.class = L.cls ∧ r.samples.val = L.samples ∧ twos r.products.val = L.products ∧ r.last.val = L.last ∧ r.groups.val = L.groups ⦄ := by
  have := big w; have vl := values_le h.fits.1; have pl := products_length h.fits.1; have nv := none_val; obtain ⟨-, es, el⟩ := h.counts
  have lc : l.crosses.val.length = 16 * L.fours := by simpa using congrArg List.length h.crosses
  unfold layout.Layout.plan
  refine spec_bind (Pₘ := fun r => List.Forall₂ Two r.val ((List.range L.samples).map fun j => (j, j))) ?_ fun p h1 => ?_
  · unfold layout.Layout.plan_loop0
    refine spec_mono (push_loop Two (fun i => [(i, i)]) _ _ _ _ [] (by simp) .nil (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
    · intro i it it' v u _ hi nx hv hl
      simp only [layout.Layout.plan_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (push_one hv hl (two_make i i)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v nx
      simp only [layout.Layout.plan_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · simpa [List.map_eq_flatMap, es, List.range_eq_range'] using hr
  refine spec_bind (Pₘ := fun r => twos r.val = L.products) ?_ fun q h2 => (spec_ok _).2 ⟨by rw [h.shape], es, h2, el, by rw [h.shape]⟩
  unfold layout.Layout.plan_loop1
  refine spec_mono (push_loop Two (fun i => if L.Crossed (Layout.within i) then [Layout.within i] else []) _ _ _ _ _ (by simp) h1
    (fun i => by split <;> simp) (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro x it it' v u _ hx nx hv hl
    have hx : x.val < 16 * L.fours := by simpa [lc] using hx
    obtain ⟨lt, ec⟩ := crosses_at h hx
    simp only [layout.Layout.plan_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : i.val = l.crosses.val[x.val].val := by rw [hi]; try simp [lt]
    have := List.idxOf_le_length (l := L.products) (a := Layout.within x.val)
    by_cases c : L.Crossed (Layout.within x.val)
    · rw [if_pos c] at ec
      rw [if_pos (by simp only [bne_iff_ne]; intro e; rw [e, nv] at ei; omega)]
      step as ⟨i1, g1⟩; step as ⟨i2, g2⟩; step as ⟨i3, g3⟩; step as ⟨i4, g4⟩; step as ⟨i5, g5⟩
      refine spec_bind (push_one hv hl (y := Layout.within x.val) ?_) fun v' hv' => (spec_ok _).2 ⟨v', rfl, by simpa [c] using hv'⟩
      rw [show Layout.within x.val = (i1.val, i5.val) by rw [g1, g5, g3, g2, g4]; rfl]; exact two_make _ _
    · rw [if_neg c] at ec
      rw [if_neg (by simp only [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq (by rw [ei, ec, nv]))]
      exact (spec_ok _).2 ⟨v, rfl, by simpa [c] using hv⟩
  · intro it it' v nx
    simp only [layout.Layout.plan_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [twos_of hr, flatMap_keep L.Crossed Layout.within, Layout.products, List.range_eq_range' (n := 16 * L.fours)]; simp [lc]
theorem each_le (r : ℕ) : L.openings r ≤ 2 ^ 22 := by
  have z := sizes h.fits.1
  unfold Layout.openings
  refine (Nat.mul_le_mul z.2.2.2.2.2.2.2.2 (show _ ≤ 64 from ?_)).trans (by norm_num)
  split
  · rename_i c; rw [getElem!_pos L.asked r c]; exact h.fits.2.2 _ (List.getElem_mem _)
  · omega
theorem openings_spec (r : Usize) : l.openings r ⦃ x => x.val = L.openings r.val ⦄ := by
  have := big w; have b := each_le w h r.val
  have ep : L.per = l.per_block.val := by rw [h.shape]
  have ea : L.asked = nats l.asked.val := by rw [h.shape]
  unfold layout.Layout.openings
  step with rounds_spec h as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun x => x.val = if r.val < L.rounds then L.asked[r.val]! else 1) ?_ fun x hx => ?_
  · have : L.rounds = l.asked.val.length := by rw [Layout.rounds, ea, nats_length]
    split
    · have c : r.val < L.rounds := by scalar_tac
      step as ⟨y, hy⟩
      rw [if_pos c, ea, at_nats (by omega), hy]
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  · rw [Layout.openings, ← hx, ep] at b ⊢
    step as ⟨y, hy⟩
    exact hy

end Refine.GlazeLevers.Lay
