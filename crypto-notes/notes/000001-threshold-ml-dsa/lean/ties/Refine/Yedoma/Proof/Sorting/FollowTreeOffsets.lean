import Refine.Yedoma.Proof.Sorting.FollowTreeDown
import Refine.Yedoma.Proof.Sorting.FollowBase
/-! # The code follows the step that gives the offsets -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

/-- What the steps up the tree gave under each child of the root. -/
def Ups (s : Shape) (up : List (List (List (Counts W)) × Counts W)) : Prop :=
  ∀ z ∈ up, Levels s (2 ^ 14) z.1 ∧ Small (2 ^ 16) (2 ^ 14) z.2

theorem ups_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (counts : sort.Counts W)
    (wide : Usize) (hw : wide.val ≤ 6) (h : Small 1 (2 ^ 14) (cOf counts)) {up}
    (run : (List.range wide.val).mapM (fun root => G.upward (.of sh) ((cOf counts).child wide.val root)) s = some (up, t)) :
    sort.offsets_loop0 I ⟨0#usize, wide⟩ c sh.places sh.slots sh.inner sh.outer sh.levels sh.fans sh.caps sh.prefixes counts.wire
      counts.outer counts.start counts.stride counts.len wide (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ x =>
        x.2.1.val.map (fun v => cLists v.val) = up.map (·.1) ∧ x.2.2.val.map cOf = up.map (·.2) ∧ Ups (.of sh) up ∧ R x.1 t ⦄ := by
  have := usize_big
  unfold sort.offsets_loop0
  refine map_follows _ _ _ (fun x y t => x.2.1.val.map (fun v => cLists v.val) = y.map (·.1) ∧ x.2.2.val.map cOf = y.map (·.2) ∧
    Ups (.of sh) y ∧ R x.1 t) _ wide _ (by simp) run ⟨rfl, rfl, nofun, hR⟩ ?_ ?_
  · rintro i it it' ⟨c, below, totals⟩ y t z u hi e hlen ⟨h1, h2, h3, hR⟩ run
    have hi' : i.val < wide.val := by simpa using hi
    have l1 : below.val.length = i.val := by simpa [hlen] using congrArg List.length h1
    have l2 : totals.val.length = i.val := by simpa [hlen] using congrArg List.length h2
    rw [List.getElem_range] at run
    simp only [sort.offsets_loop0.body, e, bind_tc_ok]
    step with child_spec I.coremarkerCopyInst counts wide i (h.mono (by norm_num) le_rfl) hw hi' as ⟨ch, hch⟩
    step with upward_spec hT hR sh hs ch (hch ▸ (h.child hi').mono (by omega) le_rfl) (hch ▸ run) as ⟨sums, total, c', a1, a2, a3, a4, hR'⟩
    step as ⟨b1, hb1⟩
    step as ⟨t1, ht1⟩
    refine ⟨_, rfl, by simp [hb1, h1, ← a1], by simp [ht1, h2, ← a2], ?_, hR'⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [h3 x hx, List.mem_singleton.1 hx ▸ ⟨a3, a4⟩]
  · rintro it it' ⟨c, below, totals⟩ e hJ
    simp only [sort.offsets_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hJ⟩

theorem downs_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (wide : Usize)
    (hw : wide.val ≤ 6) (zeros : W) (below : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts W))))
    (first : alloc.vec.Vec (sort.Counts W)) (start : sort.Counts W) {up ends} (hb : below.val.map (fun v => cLists v.val) = up.map (·.1))
    (hu : Ups (.of sh) up) (hf : AllSmall (2 ^ 16) (2 ^ 14) (cOf start :: first.val.map cOf))
    (run : (List.range wide.val).mapM (m := Does σ) (fun root => do
      G.downward (.of sh) root (← entry (cOf start :: first.val.map cOf) root) (← entry (first.val.map cOf) root) (← entry up root).1 zeros) s =
        some (ends, t)) :
    sort.offsets_loop1 I ⟨0#usize, wide⟩ c sh.places sh.slots sh.inner sh.outer sh.levels sh.fans sh.caps sh.prefixes zeros below
      (alloc.vec.Vec.new _) first start ⦃ x => cLists x.2.val = ends ∧ Ends (.of sh) ends ∧ R x.1 t ⦄ := by
  have := usize_big
  unfold sort.offsets_loop1
  refine map_follows _ _ _ (fun x y t => cLists x.2.1.val = y ∧ (cOf start :: first.val.map cOf)[y.length]? = some (cOf x.2.2) ∧
    Ends (.of sh) y ∧ R x.1 t) _ wide _ (by simp) run ⟨rfl, rfl, nofun, hR⟩ ?_ ?_
  · rintro i it it' ⟨c, out, here⟩ y t z u hi e hlen ⟨h1, h2, h3, hR⟩ run
    have hi' : i.val < wide.val := by simpa using hi
    have l1 : out.val.length = i.val := by simpa [hlen, cLists] using congrArg List.length h1
    rw [List.getElem_range] at run
    simp only [run_bind, run_entry] at run
    obtain ⟨_, _, ⟨k1, e1⟩, _, _, ⟨k2, e2⟩, _, _, ⟨k3, e3⟩, run⟩ := run
    cases e1; cases e2; cases e3
    have k2' : i.val < first.val.length := by simpa using k2
    have k3' : i.val < below.val.length := by have := congrArg List.length hb; simp at this; omega
    have e1 : (cOf start :: first.val.map cOf)[i.val] = cOf here := by
      rw [hlen, List.getElem?_eq_getElem k1] at h2; exact Option.some.inj h2
    simp only [sort.offsets_loop1.body, e, bind_tc_ok]
    step as ⟨stop, hstop⟩
    step as ⟨v, hv⟩
    have e2 : (first.val.map cOf)[i.val] = cOf stop := by simp [hstop]
    have e3 : up[i.val].1 = cLists (alloc.vec.Vec.deref v).val := by
      have := List.getElem_of_eq hb (i := i.val) (by simpa using k3')
      simpa [hv] using this.symm
    rw [e1, e2, e3] at run
    step with downward_spec hT hR sh hs i here stop (alloc.vec.Vec.deref v) zeros (by omega) (e1 ▸ hf _ (List.getElem_mem _))
      (e2 ▸ hf _ (List.mem_cons_of_mem _ (List.getElem_mem _))) (e3 ▸ (hu _ (List.getElem_mem _)).1) run as ⟨d, c', a1, a2, a3, hR'⟩
    step as ⟨o, ho⟩
    step as ⟨n, hn⟩
    refine ⟨_, rfl, by simp [cLists, ho, ← h1, a1], by simp [hlen, hn, k2'], ?_, hR'⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [h3 x hx, List.mem_singleton.1 hx ▸ ⟨a2, a3⟩]
  · rintro it it' ⟨c, out, here⟩ e ⟨h1, -, h3, h4⟩
    simp only [sort.offsets_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h3, h4⟩

theorem offsets_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (counts : sort.Counts W)
    (h : Small 1 (2 ^ 14) (cOf counts)) {r} (run : G.offsets (.of sh) (cOf counts) s = some (r, t)) :
    sort.offsets I c sh counts ⦃ x c' => cOf x.1 = r.1 ∧ x.2 = r.2 ∧ R c' t ⦄ := by
  simp only [Gates.offsets, run_bind, run_entry, run_pure] at run
  obtain ⟨zeros, t1, r1, up, t2, r2, first, t3, r3, _, _, ⟨k0, e0⟩, one, t4, r4, ends, t5, r5, before, t6, r6, after, t7, r7,
    _, _, ⟨k1, e1⟩, gaps, t8, r8, e2⟩ := run
  cases e0; cases e1; cases e2
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  have hslots : sh.slots.val ≤ 32 := hs.slots.2
  unfold sort.offsets
  step as ⟨wide, hwide⟩
  have ew : (Shape.of sh).wide = wide.val := by rw [hwide]; exact nats_get (i := sh.levels.val) (by simp; omega)
  have hw : 1 ≤ wide.val ∧ wide.val ≤ 6 := ew ▸ hs.fans _ le_rfl
  simp only [ew] at r2 r5 k1 ⊢
  step with zeros_f hT hR r1 (n := counts.outer) rfl as ⟨z, c1, ez, h1⟩
  subst ez
  step with ups_spec hT h1 sh hs counts wide hw.2 h r2 as ⟨c2, below, totals, a1, a2, a3, h2⟩
  have lu : up.length = wide.val := by simpa using mapM_length r2
  have lt : totals.val.length = wide.val := by simpa [lu] using congrArg List.length a2
  step as ⟨s1, hs1⟩
  have es1 : nats s1.val = (Shape.of sh).prefixes := by simp [hs1, Shape.of]
  have ls1 : s1.val.length = 6 := by simp [hs1]
  step with prefixes_spec hT h2 (alloc.vec.Vec.deref totals) s1 (T := 2 ^ 16) (B := 2 ^ 14)
    (by rw [deref_val, a2]; intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact (a3 z hz).2) le_rfl (by simp; omega) (by simp; omega)
    (by rw [es1, ls1]; exact hs.prefixes) (by rw [deref_val, a2, es1]; exact r3) as ⟨f, c3, b1, b2, b3, h3⟩
  step as ⟨c4, hc4⟩
  have e4 : up[0].2 = cOf c4 := by
    have := List.getElem_of_eq a2 (i := 0) (by simp; omega)
    simpa [hc4] using this.symm
  have hsm : Small (2 ^ 16) (2 ^ 14) (cOf c4) := e4 ▸ (a3 _ (List.getElem_mem _)).2
  rw [e4] at r4 r5
  step with wire_f hT h3 r4 rfl (n := c4.outer) rfl as ⟨w, c5, ew', h5⟩
  subst ew'
  step as ⟨start, hstart⟩
  subst b1
  step with downs_spec hT h5 sh hs wide hw.2 z below f start a1 a3
    (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [hstart ▸ small_whole _ (by norm_num) hsm.outer le_rfl (by norm_num), b3 x hx])
    (by rw [hstart]; exact r5) as ⟨c6, en, d1, d2, h6⟩
  have le : en.val.length = wide.val := by have := mapM_length r5; rw [← d1] at this; simpa [cLists] using this
  step with lowest_spec I.coremarkerCopyInst sh (alloc.vec.Vec.deref en) (by rw [deref_val, d1]; exact d2) as ⟨v, hv⟩
  rw [deref_val, d1] at hv
  have lv : v.val.length ≤ 6 := by
    have := congrArg List.length hv
    have := List.length_filterMap_le (·[sh.levels.val]?) ends
    have := congrArg List.length d1
    simp [cLists] at *; omega
  step with entries_spec I.coremarkerCopyInst (alloc.vec.Vec.deref v) sh.slots z
    (by rw [deref_val, hv]; intro x hx; obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx; exact (d2 y hy).2 x (List.mem_of_getElem? e))
    (by simp; omega) (by omega) as ⟨v1, hv1⟩
  step with concat_f hT h6 r6 (l := alloc.vec.Vec.deref v1) (by rw [deref_val, hv1, deref_val, hv]; rfl) as ⟨b, c7, eb, h7⟩
  step with next_spec I.coremarkerCopyInst sh hs (alloc.vec.Vec.deref en) z (by rw [deref_val, d1]; exact d2) (by simp; omega) as ⟨v2, hv2⟩
  step with concat_f hT h7 r7 (l := alloc.vec.Vec.deref v2) (by rw [deref_val, hv2, deref_val, d1]) as ⟨a, c8, ea, h8⟩
  subst eb ea
  have lf : wide.val - 1 < f.val.length := by simpa using k1
  step as ⟨i, hi⟩
  step as ⟨c9, hc9⟩
  step with hT.xor c8 t7 b a h8 _ _ r8 as ⟨x, c10, ex, h10⟩
  exact ⟨by simp [hc9, hi], by rw [ex], h10⟩
end Refine.Yedoma.Proof.Sorting
