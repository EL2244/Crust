import Refine.Yedoma.Proof.Sorting.FollowTreeUp
/-! # The code follows the steps down the tree -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

theorem shifted_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (a b : sort.Counts W) (cap : Usize) (first : Bool) {B : ℕ}
    {r : Counts W} (ha : Small (2 ^ 16) B (cOf a)) (hb : Small (2 ^ 16) B (cOf b)) (hc : cap.val ≤ 63)
    (run : (if first then pure (cOf b) else G.convolve (cOf a) (cOf b) cap.val) s = some (r, t)) :
    sort.shifted I c a b cap first ⦃ x c' => cOf x = r ∧ Small (2 ^ 16) B r ∧ R c' t ⦄ := by
  unfold sort.shifted
  cases first
  · exact convolve_spec hT hR a b cap ha hb le_rfl hc run
  · cases run; simpa using ⟨hb, hR⟩

theorem spread_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (nodes : sort.Counts W) (l : Slice (sort.Counts W)) (cap : Usize)
    (first : Bool) (zeros : W) {B : ℕ} {r : Counts W} (hn : Small (2 ^ 16) B (cOf nodes)) (hl : AllSmall (2 ^ 16) B (l.val.map cOf))
    (hB : B ≤ 2 ^ 25) (hlen : l.val.length ≤ 6) (hc : cap.val ≤ 63)
    (run : G.spread (cOf nodes) (l.val.map cOf) cap.val first zeros s = some (r, t)) :
    sort.spread I c nodes l cap first zeros ⦃ x c' => cOf x = r ∧ Small (2 ^ 16) (B * 6) r ∧ R c' t ⦄ := by
  simp only [Gates.spread, run_bind, run_entry, run_pure] at run
  obtain ⟨m, t1, run1, _, _, ⟨hlast, e1⟩, w, t2, run2, e2⟩ := run
  cases e1; cases e2
  have := usize_big
  have hm := mapM_length run1
  rw [mapM_as_fold] at run1
  unfold sort.spread sort.spread_loop
  step as ⟨y, hy⟩
  refine spec_bind (list_follows _ _ _ (fun k x y t => x.2.val.map cOf = cOf nodes :: y ∧ y.length = k - 1 ∧ AllSmall (2 ^ 16) B y ∧ R x.1 t)
    (fun x => x.2.val.map cOf = cOf nodes :: m ∧ AllSmall (2 ^ 16) B m ∧ R x.1 t1) 1#usize _ _ (by simp) run1
    ⟨by simp [hy], rfl, nofun, hR⟩ ?_ ?_) ?_
  · rintro i it it' ⟨c, out⟩ y t z u h1 hi e ⟨ho, hlen', hs, hR⟩ hk run
    obtain ⟨v, u', run, e'⟩ := run_map.1 run
    cases e'
    have hi : i.val < l.val.length := by simpa using hi
    have h1 : 1 ≤ i.val := h1
    have hlo : out.val.length = y.length + 1 := by simpa using congrArg List.length ho
    simp only [sort.spread_loop.body, e, bind_tc_ok]
    step as ⟨k, hk'⟩
    step as ⟨b, hb⟩
    have eb : (l.val.map cOf).dropLast[i.val - (1#usize).val] = cOf b := by simp [hb, hk']
    rw [eb] at run
    step with shifted_spec hT hR nodes b cap first hn (hl _ (List.mem_map_of_mem (hb ▸ List.getElem_mem _))) hc run as ⟨n, c', hn', hsm, hR'⟩
    step as ⟨o, ho'⟩
    refine ⟨_, rfl, by simp [ho', ho, hn'], by simp [hlen']; omega, ?_, hR'⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [hs x hx, List.mem_singleton.1 hx ▸ hsm]
  · rintro it it' ⟨c, out⟩ e ⟨h1, -, h3, h4⟩
    simp only [sort.spread_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h3, h4⟩
  · rintro ⟨c1, all⟩ ⟨hall, hsm, hR1⟩
    dsimp only at hall hsm hR1
    have hs : AllSmall (2 ^ 16) B (cOf nodes :: m) := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [hn, hsm x hx]
    have hla : all.val.length = m.length + 1 := by simpa using congrArg List.length hall
    have hm' : m.length ≤ 5 := by simp at hm; omega
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    step as ⟨last, hlast'⟩
    have el : (cOf nodes :: m)[(cOf nodes :: m).length - 1] = cOf last := by
      simp only [← hall, hlast', List.getElem_map]; congr 2; simp [hi3]
    have hsl : Small (2 ^ 16) B (cOf last) := el ▸ hs _ (List.getElem_mem _)
    rw [el] at run2 ⊢
    step as ⟨len, hlen'⟩
    have elen : len.val = min (cap.val + 1) (cOf last).len := by rw [hlen', hi1]; rfl
    have h1 := hsl.1
    have h2 := hsl.2.1
    step with entries_spec I.coremarkerCopyInst (alloc.vec.Vec.deref all) len zeros
      (by rw [deref_val, hall]; exact fun x hx => (hs x hx).mono le_rfl hB) (by simp; omega) (by omega) as ⟨v, hv⟩
    step with hT.concat c1 t1 (alloc.vec.Vec.deref v) hR1 w t (by rw [deref_val, hv, deref_val, hall, elen]; exact run2) as ⟨w', c3, hw, hR3⟩
    have ho : nodes.outer.val ≤ B := hn.outer
    have hmul : nodes.outer.val * l.val.length ≤ B * 6 := Nat.mul_le_mul ho hlen
    step as ⟨i5, hi5⟩
    step as ⟨c4, hc4⟩
    subst hw
    refine ⟨by rw [hc4, hi5, elen]; simp [cOf], small_whole _ (by norm_num) (by simpa [cOf] using hmul) (by omega) (by omega), hR3⟩

theorem downward_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (root : Usize)
    (start stop : sort.Counts W) (l : Slice (alloc.vec.Vec (sort.Counts W))) (zeros : W) {r : List (Counts W)} (hroot : root.val < 6)
    (h1 : Small (2 ^ 16) (2 ^ 14) (cOf start)) (h2 : Small (2 ^ 16) (2 ^ 14) (cOf stop)) (hl : Levels (.of sh) (2 ^ 14) (cLists l.val))
    (run : G.downward (.of sh) root.val (cOf start) (cOf stop) (cLists l.val) zeros s = some (r, t)) :
    sort.downward I c sh root (start, stop) l zeros ⦃ x c' => x.val.map cOf = r ∧ r.length = sh.levels.val + 1 ∧
      AllSmall (2 ^ 16) (2 ^ 25) r ∧ R c' t ⦄ := by
  obtain ⟨⟨r1, r2⟩, t', run, e⟩ := run_map.1 run
  cases e
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  have hslots : 1 ≤ sh.slots.val ∧ sh.slots.val ≤ 32 := hs.slots
  have hll : l.val.length = sh.levels.val := by simpa [cLists, Shape.of] using hl.1
  unfold sort.downward sort.downward_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨cap, hcap⟩
  have ecap : min ((Shape.of sh).slots - 1) (Shape.of sh).prefixes[root.val]! = cap.val := by
    rw [hcap, hi, hi1, ← nats_get]; rfl
  rw [ecap] at run
  step as ⟨y, hy⟩
  refine range_follows _ _ (fun k x y t => cOf x.2.1 = y.1 ∧ x.2.2.val.map cOf = y.2 ∧ y.2.length = k + 1 ∧
    Small (2 ^ 16) (2 ^ 14 * 6 ^ k) y.1 ∧ AllSmall (2 ^ 16) (2 ^ 25) y.2 ∧ R x.1 t) _ sh.levels _ rfl run
    ⟨rfl, by simp [hy], rfl, h1, fun x hx => List.mem_singleton.1 hx ▸ h2.mono le_rfl (by norm_num), hR⟩ ?_ ?_
  · rintro k it it' ⟨c, here, out⟩ ⟨y1, y2⟩ t z u hk e ⟨rfl, rfl, hlen, hsm, hall, hR⟩ run
    have hk : k.val < sh.levels.val := hk
    simp only [run_bind, run_pure] at run
    obtain ⟨n, u', run, e2⟩ := run
    cases e2
    have hlen : out.val.length = k.val + 1 := by simpa using hlen
    have hpow : 2 ^ 14 * 6 ^ (k.val + 1) ≤ 2 ^ 25 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show k.val + 1 ≤ 4 by omega))).trans (by norm_num)
    have hpow' : 2 ^ 14 * 6 ^ k.val * 6 = 2 ^ 14 * 6 ^ (k.val + 1) := by ring
    have hone : 2 ^ 14 ≤ 2 ^ 14 * 6 ^ k.val := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [sort.downward_loop.body, e, bind_tc_ok]
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨v, hv⟩
    step as ⟨a3, ha3⟩
    have hin : a2.val < (cLists l.val).length := by simp [cLists]; omega
    have ev : (cLists l.val)[a2.val] = v.val.map cOf := by simp [cLists, hv]
    have ev' : (cLists l.val)[(Shape.of sh).levels - 1 - k.val]! = v.val.map cOf := by
      rw [show (Shape.of sh).levels - 1 - k.val = a2.val by show sh.levels.val - 1 - _ = _; omega, getElem!_pos (cLists l.val) a2.val hin, ev]
    have hv' := hl.2 a2.val hin
    rw [ev] at hv'
    have hf := (hs.fans a2.val (by show _ ≤ sh.levels.val; omega)).2
    have eb : decide (a3 = 0#usize) = decide (root.val + k.val = 0) := by
      rw [← ha3]; exact decide_eq_decide.2 ⟨fun h => by simp [h], fun h => by scalar_tac⟩
    step with spread_spec hT hR here (alloc.vec.Vec.deref v) cap (a3 = 0#usize) zeros hsm
      (by rw [deref_val]; exact fun x hx => (hv'.2 x hx).mono le_rfl hone) (by omega) (by have := hv'.1; rw [List.length_map] at this; rw [deref_val]; omega) (by omega)
      (by rw [deref_val, eb, ← ev']; exact run) as ⟨n', c', hn, hsm', hR'⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, hn, by simp [ho, hn], by simp [hlen], hpow' ▸ hsm', ?_, hR'⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [hall x hx, List.mem_singleton.1 hx ▸ hsm'.mono le_rfl (hpow' ▸ hpow)]
  · rintro it it' ⟨c, here, out⟩ e ⟨-, h2, h3, -, h5, h6⟩
    simp only [sort.downward_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h2, h3, h5, h6⟩

/-- The offsets under each child of the root. -/
def Ends (s : Shape) (l : List (List (Counts W))) : Prop := ∀ x ∈ l, x.length = s.levels + 1 ∧ AllSmall (2 ^ 16) (2 ^ 25) x

theorem lowest_spec (i : core.marker.Copy W) (sh : profile.Shape) (l : Slice (alloc.vec.Vec (sort.Counts W)))
    (h : Ends (.of sh) (cLists l.val)) :
    sort.lowest i sh l ⦃ r => r.val.map cOf = (cLists l.val).filterMap (·[sh.levels.val]?) ⦄ := by
  unfold sort.lowest sort.lowest_loop
  refine index_loop _ (fun k x => x.val.map cOf = (cLists (l.val.take k)).filterMap (·[sh.levels.val]?) ∧ x.val.length ≤ k) _ 0#usize _ _
    (by simp) (by simp [cLists]) ?_ ?_
  · rintro k it it' x hk e ⟨hx, hx'⟩
    have hk : k.val < l.val.length := by simpa using hk
    simp only [sort.lowest_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hlen : v.val.length = sh.levels.val + 1 := by
      have := (h (v.val.map cOf) (List.mem_map_of_mem (f := fun v : alloc.vec.Vec _ => v.val.map cOf) (hv ▸ List.getElem_mem hk))).1
      rwa [List.length_map] at this
    step as ⟨a, ha⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_, by simp [ho]; omega⟩
    rw [ho, List.map_append, hx, List.take_succ_eq_append_getElem hk, ← hv]
    simp [cLists, ha, hlen]
  · rintro it it' x e ⟨hx, -⟩
    simp only [sort.lowest_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩

/-- The runs of entry e under one child of the root. -/
def under (s : Shape) (e : ℕ) (zeros : W) (l : List (Counts W)) : List (Run W) :=
  ((List.range s.levels).filterMap fun i => l[s.levels - i]?.map fun c => c.entry e (c.outer / s.fans[i]!) zeros) ++
    (l.take 1).map (·.entry e 0 zeros)

theorem next_under_spec (i : core.marker.Copy W) (out : alloc.vec.Vec (W × Usize × Usize)) (sh : profile.Shape) (hs : Fine (.of sh))
    (l : Slice (sort.Counts W)) (e : Usize) (zeros : W) (hl : l.val.length = sh.levels.val + 1)
    (h : AllSmall (2 ^ 16) (2 ^ 25) (l.val.map cOf)) (ho : out.val.length < 2 ^ 20) :
    sort.next_under i out sh l e zeros ⦃ r => runs r.val = runs out.val ++ under (.of sh) e.val zeros (l.val.map cOf) ∧
      r.val.length ≤ out.val.length + 5 ⦄ := by
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  unfold sort.next_under sort.next_under_loop
  let J (k : ℕ) (x : alloc.vec.Vec (W × Usize × Usize)) := runs x.val = runs out.val ++ ((List.range k).filterMap fun i =>
      (l.val.map cOf)[sh.levels.val - i]?.map fun c => c.entry e.val (c.outer / (Shape.of sh).fans[i]!) zeros) ∧
      x.val.length = out.val.length + k
  refine spec_bind (index_loop _ J (J sh.levels.val) 0#usize _ _ (by simp) (by simp [J]) ?_ fun it it' x e' hx => ?_) ?_
  · rintro k it it' x hk e' ⟨hx, hx'⟩
    simp only [sort.next_under_loop.body, e', bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨m, hm⟩
    have em : (Shape.of sh).fans[k.val]! = m.val := by rw [hm]; exact nats_get (by simp; omega)
    have hf := (hs.fans k.val (by show _ ≤ sh.levels.val; omega)).1
    rw [em] at hf
    step as ⟨i3, hi3⟩
    step with entry_spec i a e i3 zeros (h _ (List.mem_map_of_mem (ha ▸ List.getElem_mem _))) (by rw [hi3]; exact Nat.div_le_self ..)
      as ⟨y, hy⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_, by simp [ho]; omega⟩
    have ea : (l.val.map cOf)[sh.levels.val - k.val]? = some (cOf a) := by
      rw [← hi1, List.getElem?_eq_getElem (by simp; omega)]; simp [ha]
    rw [ho, runs_append, hx, hy, List.range_succ, List.filterMap_append, List.append_assoc]
    simp only [List.filterMap_cons, ea, em, hi3, Option.map_some, List.filterMap_nil]; rfl
  · simp only [sort.next_under_loop.body, e', bind_tc_ok]
    exact ⟨_, rfl, hx⟩
  · rintro x ⟨hx, hx'⟩
    step as ⟨a, ha⟩
    step with entry_spec i a e 0#usize zeros (h _ (List.mem_map_of_mem (ha ▸ List.getElem_mem _))) (by simp) as ⟨y, hy⟩
    step as ⟨o, ho⟩
    refine ⟨?_, by simp [ho]; omega⟩
    have e1 : (l.val.map cOf).take 1 = [cOf a] := by
      rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp [ha]
    rw [ho, runs_append, hx, hy, under, e1, List.append_assoc]; rfl

theorem next_of_all_spec (i : core.marker.Copy W) (out : alloc.vec.Vec (W × Usize × Usize)) (sh : profile.Shape) (hs : Fine (.of sh))
    (l : Slice (alloc.vec.Vec (sort.Counts W))) (e : Usize) (zeros : W) (h : Ends (.of sh) (cLists l.val)) (hl : l.val.length ≤ 6)
    (ho : out.val.length < 2 ^ 19) :
    sort.next_of_all i out sh l e zeros ⦃ r => runs r.val = runs out.val ++ (cLists l.val).flatMap (under (.of sh) e.val zeros) ∧
      r.val.length ≤ out.val.length + 30 ⦄ := by
  unfold sort.next_of_all sort.next_of_all_loop
  refine index_loop _ (fun k x => runs x.val = runs out.val ++ (cLists (l.val.take k)).flatMap (under (.of sh) e.val zeros) ∧
    x.val.length ≤ out.val.length + 5 * k) _ 0#usize _ _ (by simp) (by simp [cLists]) ?_ ?_
  · rintro k it it' x hk e' ⟨hx, hx'⟩
    have hk : k.val < l.val.length := by simpa using hk
    simp only [sort.next_of_all_loop.body, e', bind_tc_ok]
    step as ⟨v, hv⟩
    have hv' := h _ (List.mem_map_of_mem (f := fun v => v.val.map cOf) (hv ▸ List.getElem_mem hk))
    step with next_under_spec i x sh hs (alloc.vec.Vec.deref v) e zeros (by simpa [Shape.of] using hv'.1) (by simpa only [deref_val] using hv'.2)
      (by omega) as ⟨o, ho, ho'⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [ho, hx, List.take_succ_eq_append_getElem hk, ← hv]
    simp [cLists]
  · rintro it it' x e' ⟨hx, hx'⟩
    simp only [sort.next_of_all_loop.body, e', bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx, by simp at hx'; omega⟩

theorem next_spec (i : core.marker.Copy W) (sh : profile.Shape) (hs : Fine (.of sh)) (l : Slice (alloc.vec.Vec (sort.Counts W)))
    (zeros : W) (h : Ends (.of sh) (cLists l.val)) (hl : l.val.length ≤ 6) :
    sort.next i sh l zeros ⦃ r => runs r.val = Counts.next (.of sh) (cLists l.val) zeros ⦄ := by
  have hslots : sh.slots.val ≤ 32 := hs.slots.2
  unfold sort.next sort.next_loop
  refine index_loop _ (fun k x => runs x.val = ((List.range k).flatMap fun e => (cLists l.val).flatMap (under (.of sh) e zeros)) ∧
    x.val.length ≤ 30 * k) _ 0#usize _ _ (by simp) (by simp [runs]) ?_ ?_
  · rintro k it it' x hk e ⟨hx, hx'⟩
    simp only [sort.next_loop.body, e, bind_tc_ok]
    step with next_of_all_spec i x sh hs l k zeros h hl (by omega) as ⟨o, ho, ho'⟩
    exact ⟨_, rfl, by rw [ho, hx]; simp [List.range_succ], by omega⟩
  · rintro it it' x e ⟨hx, -⟩
    simp only [sort.next_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
end Refine.Yedoma.Proof.Sorting
