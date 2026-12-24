import Refine.GlazeLevers.Proof.Layout.Raw
/-! # The values that no unit holds take the empty slots -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical
open Glaze (Words64)
open GlazeLasting.Coin (push_loop push_one flatMap_one)

theorem filter_at (P : ℕ → Bool) {k n : ℕ} (h : k < n) (p : P k) :
    ((List.range k).filter P).length < ((List.range n).filter P).length ∧ ((List.range n).filter P)[((List.range k).filter P).length]! = k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  rw [List.range_add, List.range_succ_eq_map, List.filter_append]
  simp [p]
theorem flatMap_filter (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) : l.flatMap (fun i => if P i then [] else [i]) = l.filter (fun i => ¬ P i) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P a <;> simp [c, ih]
theorem mem_of_lookup {x : List (ℕ × ℕ)} {u y : ℕ} (h : x.lookup u = some y) : (u, y) ∈ x := by
  induction x with
  | nil => simp at h
  | cons a x ih =>
    obtain ⟨a, b⟩ := a
    by_cases c : u = a
    · subst c; simp at h; simp [h]
    · rw [List.lookup_cons, show (u == a) = false by simpa using c] at h; exact List.mem_cons_of_mem _ (ih h)
theorem lookup_none_iff {x : List (ℕ × ℕ)} {u : ℕ} : x.lookup u = none ↔ u ∉ x.map (·.1) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨a, b⟩ := a
    by_cases c : u = a
    · subst c; simp
    · rw [List.lookup_cons, show (u == a) = false by simpa using c]; simpa [c] using ih

variable {L : Layout}
theorem empty_spec (taken : Slice Bool) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (hn : n ≤ 65536) (ht : taken.val = (List.range n).map fun s => decide (P s)) :
    layout.Layout.fill_loop0 ⟨0#usize, taken.len⟩ taken (alloc.vec.Vec.new Usize) ⦃ r => nats r.val = (List.range n).filter (fun s => ¬ P s) ⦄ := by
  have len : taken.val.length = n := by simp [ht]
  unfold layout.Layout.fill_loop0
  refine spec_mono (push_loop (fun (a : Usize) (b : ℕ) => a.val = b) (fun i => if P i then [] else [i]) _ _ _ _ [] (by simp) .nil
    (fun i => by split <;> simp) (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro i it it' v u _ hi nx hv hl
    have hi : i.val < taken.val.length := by simpa using hi
    simp only [layout.Layout.fill_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩
    have e : b = decide (P i.val) := by rw [hb]; simp [ht]
    by_cases c : P i.val
    · rw [if_pos (by simp [e, c])]; exact (spec_ok _).2 ⟨v, rfl, by simpa [c] using hv⟩
    · rw [if_neg (by simp [e, c])]
      exact spec_bind (push_one hv hl (y := i.val) rfl) fun v' hv' => (spec_ok _).2 ⟨v', rfl, by simpa [c] using hv'⟩
  · intro it it' v nx
    simp only [layout.Layout.fill_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [nats_of hr, flatMap_filter, List.range_eq_range']; simp [len]

theorem tail_spec (w : Words64) (h : L.Fits) (v empty late : alloc.vec.Vec Usize) (f : Usize) (pre : ℕ → ℕ) (he : nats empty.val = L.empty) (hl : nats late.val = L.late)
    (hf : f.val = L.empty.length - L.late.length) (hv : nats v.val = (List.range L.values).map pre) :
    layout.Layout.fill_loop3 ⟨0#usize, late.len⟩ v empty late f ⦃ r => r.val.length = L.values ∧
      ∀ u < L.values, r.val[u]!.val = if u ∈ L.late then L.slot u else pre u ⦄ := by
  have := big w; have rm := room h; have z := sizes h
  have le : empty.val.length = L.empty.length := by rw [← he, nats_length]
  have ll : late.val.length = L.late.length := by rw [← hl, nats_length]
  have lv : v.val.length = L.values := by simpa using congrArg List.length hv
  have lt : L.empty.length ≤ 65536 := (List.length_filter_le _ _).trans (by rw [List.length_range]; exact (values_le h).2.1)
  unfold layout.Layout.fill_loop3
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => x.val.length = L.values ∧ ∀ u < L.values, x.val[u]!.val = if u ∈ L.late.take k then L.slot u else pre u) _ _ _ _
    (by simp) ⟨lv, fun u hu => ?_⟩ ?_ ?_
  · have := at_nats (l := v.val) (i := u) (by omega)
    rw [hv] at this; simp [hu] at this
    simp [lv, hu, this]
  · rintro i it it' x hi nx ⟨lx, hx⟩
    have hi : i.val < late.val.length := by simpa using hi
    simp only [layout.Layout.fill_loop3.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have fi : f.val + i.val < empty.val.length ∧ f.val + i.val ≤ Usize.max := by omega
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have eb : b.val = L.late[i.val]! := by rw [← hl, at_nats hi, hb]; try simp [hi]
    have ea : a.val = L.slot b.val := by
      rw [eb, slot_late h _ (by omega), ← hf, ← hj, ← he, at_nats (by omega), ha]
    have mb : b.val ∈ L.late := by rw [eb, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
    have bl := late_lt h _ mb
    step as ⟨y, back, hy, hb'⟩
    refine ⟨_, rfl, by simp [hb', lx], fun u hu => ?_⟩
    have tk : u ∈ L.late.take (i.val + 1) ↔ u ∈ L.late.take i.val ∨ u = b.val := by
      rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem (by omega), eb, getElem!_pos _ _ (by omega)]; simp
    by_cases c : u = b.val
    · subst c; rw [if_pos (tk.2 (.inr rfl)), ← ea]; simp [hb', lx, hu]
    · have := hx u hu
      simp only [tk, c, or_false]; rw [← this]; simp [hb', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' x nx ⟨lx, hx⟩
    simp only [layout.Layout.fill_loop3.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, lx, fun u hu => ?_⟩
    rw [hx u hu, List.take_of_length_le (by simp; omega)]

theorem rest_spec (w : Words64) (h : L.Fits) (v empty : alloc.vec.Vec Usize) (he : nats empty.val = L.empty) (lv : v.val.length = L.values)
    (hv : ∀ u < L.values, v.val[u]!.val = if u ∈ L.late then L.slot u else (L.placed.lookup u).getD Usize.max) :
    layout.Layout.fill_loop4 ⟨0#usize, v.len⟩ v empty 0#usize ⦃ r => nats r.val = (List.range L.values).map L.slot ⦄ := by
  have := big w; have rm := room h; have z := sizes h; have nv := none_val; have vl := values_le h
  have le : empty.val.length = L.empty.length := by rw [← he, nats_length]
  let P : ℕ → Bool := fun v => decide (v ∉ L.placed.map (·.1) ∧ v ∉ L.late)
  have er : L.rest = (List.range L.values).filter P := rfl
  unfold layout.Layout.fill_loop4
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = L.values ∧ x.2.val = ((List.range k).filter P).length ∧
    ∀ u < L.values, x.1.val[u]!.val = if u < k then L.slot u else v.val[u]!.val) _ _ _ _ (by simp) ⟨lv, by simp, fun u hu => by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, n⟩ hi nx ⟨lx, hn, hx⟩
    have hi : i.val < L.values := by simpa [lv] using hi
    dsimp only at lx hn hx
    simp only [layout.Layout.fill_loop4.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ea : a.val = v.val[i.val]!.val := by
      have := hx _ hi; rw [if_neg (lt_irrefl _)] at this; rw [← this, ha]; try simp [lx, hi]
    rw [hv _ hi] at ea
    have sl := slot_lt h _ hi
    by_cases c : P i.val
    · obtain ⟨c1, c2⟩ : i.val ∉ L.placed.map (·.1) ∧ i.val ∉ L.late := by simpa only [P, decide_eq_true_eq] using c
      rw [if_neg c2, lookup_none_iff.2 c1, Option.getD_none] at ea
      obtain ⟨f1, f2⟩ := filter_at P hi c
      rw [← er, ← hn] at f1 f2
      rw [if_pos (UScalar.eq_of_val_eq (by rw [ea, nv]))]
      step as ⟨b, hb⟩
      have eb : b.val = L.slot i.val := by
        rw [← f2, slot_rest h _ f1, ← he, at_nats (by omega), hb]
      step as ⟨n1, h1⟩
      step as ⟨y, back, hy, hb'⟩
      refine ⟨_, rfl, by simp [hb', lx], by simp [List.range_succ, c, h1, hn], fun u hu => ?_⟩
      by_cases d : u = i.val
      · subst d; rw [if_pos (by omega), ← eb]; simp [hb', lx, hu]
      · have := hx u hu
        rw [show (if u < i.val + 1 then L.slot u else v.val[u]!.val) = if u < i.val then L.slot u else v.val[u]!.val by split_ifs <;> first | rfl | omega, ← this]
        simp [hb', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
    · have es : a.val = L.slot i.val := by
        by_cases c2 : i.val ∈ L.late
        · rwa [if_pos c2] at ea
        · rw [if_neg c2] at ea
          have c1 : i.val ∈ L.placed.map (·.1) := by by_contra c1; exact c (by simp only [P, decide_eq_true_eq]; exact ⟨c1, c2⟩)
          cases e : L.placed.lookup i.val with
          | none => exact absurd c1 (lookup_none_iff.1 e)
          | some y => rw [ea, e]; exact (slot_placed h _ (mem_of_lookup e)).symm
      rw [if_neg fun e => by rw [e, nv] at es; omega]
      refine (spec_ok _).2 ⟨_, rfl, lx, by simp [List.range_succ, c, hn], fun u hu => ?_⟩
      by_cases d : u = i.val
      · subst d; rw [if_pos (by omega), ← es, ha]; try simp [lx, hu]
      · rw [hx u hu]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨x, n⟩ nx ⟨lx, -, hx⟩
    dsimp only at lx hx
    simp only [layout.Layout.fill_loop4.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [lx]) fun u h1 h2 => ?_⟩
    have hu : u < L.values := by simpa using h2
    have := hx u hu
    rw [if_pos (by simpa [lv] using hu), getElem!_pos _ _ (by omega)] at this
    simp [nats, this]

theorem fill_spec (w : Words64) (l : layout.Layout) (L : Layout)
    (shape : L = ⟨l.per_block.val, l.blocks.val, l.groups.val, l.chain.val, l.index.val, l.tree, l.class, nats l.asked.val⟩) (hm : l.masks.val = L.masks) (h : L.Fits)
    (taken : Slice Bool) (ht : taken.val = (List.range (256 * L.samples)).map fun s => decide (s ∈ L.placed.map (·.2)))
    (hs : nats l.slots.val = (List.range L.values).map fun v => (L.placed.lookup v).getD Usize.max) :
    l.fill taken ⦃ r => ∃ v x, r = { l with slots := v, last := x } ∧ nats v.val = (List.range L.values).map L.slot ∧ x.val = L.last ⦄ := by
  have := big w; have rm := room h; have z := sizes h; have vl := values_le h; have s : Shape l L := ⟨shape, hm⟩
  have := link_val; have := degree_val; have ll := late_length (L := L)
  have eb : L.blocks = l.blocks.val := by rw [shape]
  have lt (v) (m : v ∈ L.late) : v < 2 ^ 32 := by have := late_lt h v m; omega
  unfold layout.Layout.fill
  step with empty_spec taken _ (· ∈ L.placed.map (·.2)) vl.2.1 ht as ⟨empty, he⟩
  have he : nats empty.val = L.empty := he
  step with coins_raw w s h as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun r => List.Forall₂ (fun (a : Usize) (b : ℕ) => a.val = b) r.val ((List.range L.coins).map (L.value · L.squares))) ?_ fun late h1 => ?_
  · unfold layout.Layout.fill_loop1
    refine spec_mono (push_loop (fun (a : Usize) (b : ℕ) => a.val = b) (fun i => [L.value i L.squares]) _ _ _ _ [] (by simp) .nil (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
    · intro i it it' v u _ hi nx hv hl
      simp only [layout.Layout.fill_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step with squares_raw w s h as ⟨q, hq⟩
      step with value_raw w s h i q (lt _ (by rw [hq]; exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))) as ⟨y, hy⟩
      exact spec_bind (push_one hv hl (hy.trans (by rw [hq]))) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v nx
      simp only [layout.Layout.fill_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · simpa [flatMap_one, hc, List.range_eq_range'] using hr
  step as ⟨n, hn⟩
  have hn : n.val = 4 * L.blocks := by rw [hn, link_val, eb]
  refine spec_bind (Pₘ := fun r => nats r.val = L.late) ?_ fun late1 h2 => ?_
  · unfold layout.Layout.fill_loop2
    refine spec_mono (push_loop (fun (a : Usize) (b : ℕ) => a.val = b) (fun i => [L.value L.coins i]) _ _ _ _ _ (by simp) h1 (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
    · intro i it it' v u _ hi nx hv hl
      simp only [layout.Layout.fill_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (coins_raw w s h) fun q hq => ?_
      refine spec_bind (value_raw w s h q i (lt _ (by rw [hq]; exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)))) fun y hy => ?_
      exact spec_bind (push_one hv hl (hy.trans (by rw [hq]))) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v nx
      simp only [layout.Layout.fill_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · rw [nats_of hr, flatMap_one, Layout.late, List.range_eq_range' (n := 4 * L.blocks)]; simp [hn]
  have le : empty.val.length = L.empty.length := by rw [← he, nats_length]
  have l1 : late1.val.length = L.late.length := by rw [← h2, nats_length]
  step as ⟨f, hf⟩
  have hf : f.val = L.empty.length - L.late.length := by simp [le, l1] at hf; omega
  step with tail_spec w h l.slots empty late1 f _ he h2 hf hs as ⟨v, lv, hv⟩
  step with rest_spec w h v empty he lv hv as ⟨v1, hv1⟩
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  refine ⟨_, _, rfl, hv1, ?_⟩
  have ea : a.val = L.empty[f.val]! := by rw [← he, at_nats (by omega), ha]
  rw [hx, ea, Layout.last, Layout.tail, ← hf]
  simp [*, List.getElem!_eq_getElem?_getD]

end Refine.GlazeLevers.Lay
