import Refine.SeedEngine.Proof.Full.Finish.Keep
import Refine.SeedEngine.Proof.Full.Runs.Place
import Refine.SeedEngine.Proof.Program.Finish.Settle
/-! # The places of regions and the lists of rounds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_nil vec_eq word_eq word_of_val most_le le_most most_append roundsOf)
open Build.Code (Late mem_at num num_lt num_inj num_eq rows pad_eq rows_pad rows_next)

section
variable (β : program.Unit → ℕ → ℕ)
/-- The places of the regions of a batch, where β counts the blocks of a region. -/
def endedBy (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => β H.unit H.len.val).sum
def startBy (done : List Region) (G : Region) : Usize := G.copy.elim (word (endedBy β done G.stream)) fun i => done[i.val]!.start
def placedBy (l : List Region) : List Region := l.foldl (init := []) fun done G => done ++ [{ G with start := startBy β done G }]
theorem placedBy_snoc (l : List Region) (G : Region) :
    placedBy β (l ++ [G]) = placedBy β l ++ [{ G with start := startBy β (placedBy β l) G }] := by
  unfold placedBy; rw [List.foldl_append]; rfl
theorem placedBy_length (l : List Region) : (placedBy β l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l G ih => rw [placedBy_snoc]; simp [ih]
theorem endedBy_snoc (l : List Region) (G : Region) (u : Use) :
    endedBy β (l ++ [G]) u = endedBy β l u + if G.copy = none ∧ G.stream = u then β G.unit G.len.val else 0 := by
  unfold endedBy; rw [List.filter_append]; by_cases h : G.copy = none ∧ G.stream = u <;> simp [h]
theorem endedBy_le (l : List Region) (h : ∀ G ∈ l, β G.unit G.len.val ≤ G.len.val + 1) (u : Use) :
    endedBy β (placedBy β l) u ≤ (l.map fun G => G.len.val + 1).sum := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l G ih =>
    rw [placedBy_snoc, endedBy_snoc]
    have := h G (by simp)
    have := ih fun H hH => h H (List.mem_append_left _ hH)
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> omega
end
def ended (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => blocks H.unit H.len.val).sum
def startOf (done : List Region) (G : Region) : Usize := G.copy.elim (word (ended done G.stream)) fun i => done[i.val]!.start
theorem placed_snoc (l : List Region) (G : Region) : placed (l ++ [G]) = placed l ++ [{ G with start := startOf (placed l) G }] :=
  placedBy_snoc blocks l G
theorem placed_length (l : List Region) : (placed l).length = l.length := placedBy_length blocks l
theorem ended_le (l : List Region) (u : Use) : ended (placed l) u ≤ (l.map fun G => G.len.val + 1).sum :=
  endedBy_le blocks l (fun _ _ => (blocks_le ..).trans (Nat.le_succ _)) u
theorem placeRegions_by [Mode] (W : Words64) (h : Firm c n) (β : program.Unit → ℕ → ℕ)
    (hβ : ∀ G ∈ c.plan.regions.val, β G.unit G.len.val = blocksOf G.unit G.len.val) (d : Program) (ed : d.plan.regions = c.plan.regions) :
    Program.place_regions d = ok { d with plan.regions := vec (placedBy β c.plan.regions.val) } := by
  have hn := h.small
  have hs := h.sums.2.1
  set l := c.plan.regions.val with hl
  have key : Program.place_regions_loop ⟨0#usize, c.plan.regions.len⟩ c.plan.regions (Array.repeat 6#usize 0#usize) = ok (vec (placedBy β l)) := by
    unfold Program.place_regions_loop
    refine eq_ok (index_loop _ (fun k (x : alloc.vec.Vec Region × Std.Array Usize 6#usize) => x.1.val = placedBy β (l.take k) ++ l.drop k ∧
      ∀ u, (x.2.val[num u]!).val = endedBy β (placedBy β (l.take k)) u) _ _ _ _ (by simp) ⟨by simp [placedBy, hl], fun u => by
        cases u <;> simp [endedBy, placedBy, num]⟩ ?_ ?_)
    · rintro i it it' ⟨v, ends⟩ hi e ⟨hv, he⟩
      have hi : i.val < l.length := by simpa using hi
      dsimp only at hv he
      have lp : (placedBy β (l.take i.val)).length = i.val := by rw [placedBy_length, List.length_take]; omega
      have lv : v.val.length = l.length := by rw [hv, List.length_append, lp, List.length_drop]; omega
      have at' : v.val[i.val]! = l[i.val] := by
        rw [hv, getElem!_pos _ _ (by rw [← hv, lv]; exact hi), List.getElem_append_right (by omega)]; simp [lp]
      have next (s : Usize) : v.val.set i.val { l[i.val] with start := s } =
          placedBy β (l.take i.val) ++ [{ l[i.val] with start := s }] ++ l.drop (i.val + 1) := by
        rw [hv, List.set_append_right _ _ (by omega), lp, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero]; simp
      have small : (v.val.set i.val { l[i.val] with start := startBy β (placedBy β (l.take i.val)) l[i.val] }).length < 2 ^ 32 := by
        have : l.length ≤ n := h.regions_le
        rw [List.length_set, lv]; omega
      obtain ⟨hu, -, hc, -⟩ := h.regions i.val hi
      rw [← region_eq hi] at hu hc
      simp only [Program.place_regions_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx v i (lv ▸ hi), idxMut v i (lv ▸ hi), at']
      rw [List.take_succ_eq_append_getElem hi, placedBy_snoc]
      cases hk : l[i.val].copy with
      | some first =>
        have hf : first.val < i.val := hc first hk
        simp only [idx v first (by omega), bind_tc_ok]
        have : v.val[first.val]! = (placedBy β (l.take i.val))[first.val]! := by
          rw [hv, getElem!_pos _ _ (by rw [← hv]; omega), List.getElem_append_left (by omega), getElem!_pos _ _ (by omega)]
        have st : startBy β (placedBy β (l.take i.val)) l[i.val] = v.val[first.val]!.start := by rw [startBy, hk, this]; rfl
        refine (spec_ok _).2 ⟨_, rfl, ?_, fun u => ?_⟩
        · dsimp only
          rw [← hk, ← st, vec_val small, next]
        · rw [endedBy_snoc, if_neg (by simp), he]; rfl
      | none =>
        have hb := endedBy_le β (l.take (i.val + 1)) (fun G hG => by
          have m := List.mem_of_mem_take hG
          rw [hβ G m]; exact (blocksOf_le (fits_of h G m).1 _).trans (Nat.le_succ _)) l[i.val].stream
        have hsub : ((l.take (i.val + 1)).map fun G => G.len.val + 1).sum ≤ (l.map fun G => G.len.val + 1).sum :=
          ((List.take_sublist ..).map _).sum_le_sum (by simp)
        rw [List.take_succ_eq_append_getElem hi, placedBy_snoc, endedBy_snoc, if_pos ⟨hk, rfl⟩] at hb
        rw [List.take_succ_eq_append_getElem hi] at hsub
        have hlen : l[i.val].len.val ≤ n := by
          have := List.single_le_sum (l := l.map fun G => G.len.val + 1) (by simp) _ (List.mem_map_of_mem (List.getElem_mem hi))
          omega
        have nv : (word (num l[i.val].stream)).val = num l[i.val].stream := word_val (by have := num_lt l[i.val].stream; omega)
        have nl : num l[i.val].stream < ends.val.length := by have := num_lt l[i.val].stream; simpa using this
        have rd : Array.index_usize ends (word (num l[i.val].stream)) = ok ends.val[num l[i.val].stream]! := by
          refine eq_ok (spec_mono (Array.index_usize_spec _ _ (by rw [nv]; exact nl)) fun x hx => ?_)
          rw [hx, getElem!_pos ends.val _ nl]; simp only [nv]
        obtain ⟨b, eb, hb'⟩ := spec_imp_exists (blocks_spec W l[i.val].unit l[i.val].len (bytes_le hu) (by omega))
        replace hb' := hb'.trans (hβ _ (List.getElem_mem hi)).symm
        obtain ⟨a, ea, ha⟩ := spec_imp_exists (Array.update_spec ends (word (num l[i.val].stream))
          (word ((ends.val[num l[i.val].stream]!).val + b.val)) (by rw [nv]; exact nl))
        dsimp only at hb
        have sm : (ends.val[num l[i.val].stream]!).val + b.val < 2 ^ 32 := by rw [he, hb']; omega
        simp only [lift, num_eq W, bind_tc_ok, rd, eb, add_eq _ _ sm, ea]
        have st : startBy β (placedBy β (l.take i.val)) l[i.val] = ends.val[num l[i.val].stream]! := by
          rw [startBy, hk, ← he]; simp
        refine (spec_ok _).2 ⟨_, rfl, ?_, fun u => ?_⟩
        · dsimp only
          rw [← hk, ← st, vec_val small, next]
        · dsimp only
          rw [endedBy_snoc, ha, Array.set_val_eq, nv]
          by_cases eu : l[i.val].stream = u
          · subst eu
            rw [if_pos ⟨rfl, rfl⟩, getElem!_pos (ends.val.set _ _) _ (by simpa using nl), List.getElem_set_self, word_val sm, he, hb']
          · have : num l[i.val].stream ≠ num u := fun x => eu (num_inj x)
            have nu : num u < ends.val.length := by have := num_lt u; simpa using this
            rw [if_neg (by simp [eu]), getElem!_pos (ends.val.set _ _) _ (by simpa using nu), List.getElem_set_ne this, ← he u,
              getElem!_pos ends.val (num u) nu]; rfl
    · rintro it it' ⟨v, ends⟩ e ⟨hv, -⟩
      simp only [Program.place_regions_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, vec_eq ?_⟩
      simpa [← hl] using hv
  unfold Program.place_regions
  simp only [ed, key, bind_tc_ok]
theorem placeRegions_eq (W : Words64) (h : Firm c n) :
    Program.place_regions c = ok { c with plan.regions := vec (placed c.plan.regions.val) } :=
  placeRegions_by W h blocks (fun G hG => by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
    have := (h.regions r hr).1
    rw [← region_eq hr] at this
    exact (blocks_of (this.imp id (.imp id (·.resolve_right (nomatch ·.1)))) _).1.symm) c rfl

theorem rounds_eq (h : Firm c n) (hl : Late c) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (hw : c.plan.weighed.val ≤ n)
    (hv : v.val = List.replicate c.plan.weighed.val (vec [])) :
    Program.finish_loop4 ⟨0#usize, c.plan.steps.len⟩ c.plan.steps v = ok (vec (rows c.plan c.plan.steps.val.length (roundsOf c))) := by
  have hn := h.small
  have hs := h.steps_le
  unfold Program.finish_loop4
  refine eq_ok (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec Usize)) =>
    x.val = rows c.plan k (max c.plan.weighed.val (most ((c.plan.steps.val.take k).map (·.round.val))))) _ _ _ _ (by simp) ?_ ?_ ?_)
  · rw [hv]
    refine (List.eq_replicate_iff.2 ⟨by simp [rows], fun x hx => ?_⟩).symm
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · intro i it it' x hi e hx
    have hi : i.val < c.plan.steps.val.length := by simpa using hi
    have hm : step c.plan i.val ∈ c.plan.steps.val := mem_at hi
    have r1 := hl _ hm
    have r2 := (h.steps _ hm).1
    obtain ⟨R, hR⟩ : ∃ R, R = max c.plan.weighed.val (most ((c.plan.steps.val.take i.val).map (·.round.val))) := ⟨_, rfl⟩
    rw [← hR] at hx
    have Rn : R ≤ n := hR ▸ max_le hw (most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact (h.steps s (List.mem_of_mem_take hs)).1)
    have Rp : ∀ p < i.val, (step c.plan p).round.val ≤ R := fun p hp => hR ▸ le_max_of_le_right (le_most (List.mem_map.2 ⟨step c.plan p, by
        rw [← step_eq (by omega)]; exact List.mem_take_iff_getElem.2 ⟨p, by simp; omega, rfl⟩, rfl⟩))
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (pad_eq x (step c.plan i.val).round (by omega))
    rw [hx, show (rows c.plan i.val R).length = R by simp [rows], rows_pad _ _ _ _ Rp] at hy
    have ly : y.val.length = max R (step c.plan i.val).round.val := by simp [hy, rows]
    have wv : (word ((step c.plan i.val).round.val - 1)).val = (step c.plan i.val).round.val - 1 := word_val (by omega)
    have row : (y.val[(step c.plan i.val).round.val - 1]!).val.length + 1 < 2 ^ 32 := by
      rw [getElem!_pos _ _ (by omega)]
      simp only [hy, rows, List.getElem_map]
      have : (((List.range i.val).filter fun p => (step c.plan p).round.val = (List.range' 1 (max R (step c.plan i.val).round.val))[
          (step c.plan i.val).round.val - 1]'(by simp; omega)).map word).length ≤ i.val := by
        rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
      rw [vec_val (by omega)]; omega
    have e1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) c.plan.steps i = ok (step c.plan i.val) := idx _ _ hi
    simp only [Program.finish_loop4.body, e, bind_tc_ok, uncurry_apply_pair, e1, ey, sub_eq (step c.plan i.val).round 1#usize (by simp; omega),
      show (1#usize : Usize).val = 1 from rfl, idxMut y _ (show (word ((step c.plan i.val).round.val - 1)).val < y.val.length by omega), wv,
      push_eq _ _ row]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [vec_val (by rw [List.length_set]; omega), hy]
    conv_lhs => rw [← word_of_val i]
    rw [word_val (n := i.val) (by omega), rows_next _ _ _ (by omega) r1, List.take_succ_eq_append_getElem hi, List.map_append,
      most_append, step_eq hi, hR, max_assoc]
    simp [most]
  · intro it it' x e hx
    simp only [Program.finish_loop4.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, vec_eq ?_⟩
    simpa [roundsOf] using hx

end Refine.SeedEngine.Batch.Full.Code
