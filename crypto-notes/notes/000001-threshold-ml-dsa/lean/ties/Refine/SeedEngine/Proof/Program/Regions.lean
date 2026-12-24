import Refine.SeedEngine.Proof.Program.Shape.Form
/-! # The places of regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

/-! ## Regions -/
def num : Use → ℕ | .Source => 0 | .Mask => 1 | .Blind => 2 | .Release => 3 | .RunMask => 4 | .RunBlind => 5
theorem num_lt (u : Use) : num u < 6 := by cases u <;> simp [num]
theorem num_inj {u v : Use} (h : num u = num v) : u = v := by cases u <;> cases v <;> simp_all [num]
theorem num_eq (W : Words64) (u : Use) : IScalar.hcast .Usize (read_discriminant u) = word (num u) := by
  apply word_eq
  rw [IScalar.hcast_val_eq, show UScalarTy.Usize.numBits = 64 from W]
  cases u <;> simp [read_discriminant, program.Use.read_discriminant, num]
def ended (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => blocksOf H.unit H.len.val).sum
def startOf (done : List Region) (G : Region) : Usize := G.copy.elim (word (ended done G.stream)) fun i => done[i.val]!.start
theorem placed_snoc (l : List Region) (G : Region) : placed (l ++ [G]) = placed l ++ [{ G with start := startOf (placed l) G }] := by
  unfold placed; rw [List.foldl_append]; rfl
theorem placed_length (l : List Region) : (placed l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l G ih => rw [placed_snoc]; simp [ih]
theorem ended_snoc (l : List Region) (G : Region) (u : Use) :
    ended (l ++ [G]) u = ended l u + if G.copy = none ∧ G.stream = u then blocksOf G.unit G.len.val else 0 := by
  unfold ended; rw [List.filter_append]; by_cases h : G.copy = none ∧ G.stream = u <;> simp [h]
theorem ended_le (l : List Region) (hu : ∀ G ∈ l, unitBytes G.unit ≤ 8) (u : Use) : ended (placed l) u ≤ (l.map fun G => G.len.val + 1).sum := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l G ih =>
    rw [placed_snoc, ended_snoc]
    have ih := ih fun H h => hu H (List.mem_append_left _ h)
    have : blocksOf G.unit G.len.val ≤ G.len.val + 1 := by
      have := Nat.mul_le_mul_right G.len.val (hu G (by simp))
      unfold blocksOf; split
      · have := Nat.mul_le_mul_right ((G.len.val + 2) / 3) (hu G (by simp)); omega
      · omega
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> omega
theorem placeRegions_eq (W : Words64) (h : Sound c n) :
    Program.place_regions c = ok { c with plan.regions := vec (placed c.plan.regions.val) } := by
  have hn := h.small
  have hs := h.sums.2.1
  set l := c.plan.regions.val with hl
  have key : Program.place_regions_loop ⟨0#usize, c.plan.regions.len⟩ c.plan.regions (Array.repeat 6#usize 0#usize) = ok (vec (placed l)) := by
    unfold Program.place_regions_loop
    refine eq_ok (index_loop _ (fun k (x : alloc.vec.Vec Region × Std.Array Usize 6#usize) => x.1.val = placed (l.take k) ++ l.drop k ∧
      ∀ u, (x.2.val[num u]!).val = ended (placed (l.take k)) u) _ _ _ _ (by simp) ⟨by simp [placed, hl], fun u => by
        cases u <;> simp [ended, placed, num]⟩ ?_ ?_)
    · rintro i it it' ⟨v, ends⟩ hi e ⟨hv, he⟩
      have hi : i.val < l.length := by simpa using hi
      dsimp only at hv he
      have lp : (placed (l.take i.val)).length = i.val := by rw [placed_length, List.length_take]; omega
      have lv : v.val.length = l.length := by rw [hv, List.length_append, lp, List.length_drop]; omega
      have at' : v.val[i.val]! = l[i.val] := by
        rw [hv, getElem!_pos _ _ (by rw [← hv, lv]; exact hi), List.getElem_append_right (by omega)]; simp [lp]
      have next (s : Usize) : v.val.set i.val { l[i.val] with start := s } =
          placed (l.take i.val) ++ [{ l[i.val] with start := s }] ++ l.drop (i.val + 1) := by
        rw [hv, List.set_append_right _ _ (by omega), lp, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero]; simp
      have small : (v.val.set i.val { l[i.val] with start := startOf (placed (l.take i.val)) l[i.val] }).length < 2 ^ 32 := by
        have : l.length ≤ n := h.regions_le
        rw [List.length_set, lv]; omega
      obtain ⟨hu, -, -, hc⟩ := h.regions i.val hi
      rw [← region_eq hi] at hu hc
      simp only [Program.place_regions_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx v i (lv ▸ hi), idxMut v i (lv ▸ hi), at']
      rw [List.take_succ_eq_append_getElem hi, placed_snoc]
      cases hk : l[i.val].copy with
      | some first =>
        have hf : first.val < i.val := hc first hk
        simp only [idx v first (by omega), bind_tc_ok]
        have : v.val[first.val]! = (placed (l.take i.val))[first.val]! := by
          rw [hv, getElem!_pos _ _ (by rw [← hv]; omega), List.getElem_append_left (by omega), getElem!_pos _ _ (by omega)]
        have st : startOf (placed (l.take i.val)) l[i.val] = v.val[first.val]!.start := by rw [startOf, hk, this]; rfl
        refine (spec_ok _).2 ⟨_, rfl, ?_, fun u => ?_⟩
        · dsimp only
          rw [← hk, ← st, vec_val small, next]
        · rw [ended_snoc, if_neg (by simp), he]; rfl
      | none =>
        have hb := ended_le (l.take (i.val + 1)) (fun G hG => by
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hG)
          have := (h.regions r hr).1.2
          rwa [← region_eq hr] at this) l[i.val].stream
        have hsub : ((l.take (i.val + 1)).map fun G => G.len.val + 1).sum ≤ (l.map fun G => G.len.val + 1).sum :=
          ((List.take_sublist ..).map _).sum_le_sum (by simp)
        rw [List.take_succ_eq_append_getElem hi, placed_snoc, ended_snoc, if_pos ⟨hk, rfl⟩] at hb
        rw [List.take_succ_eq_append_getElem hi] at hsub
        have hlen : l[i.val].len.val ≤ n := by
          have := List.single_le_sum (l := l.map fun G => G.len.val + 1) (by simp) _ (List.mem_map_of_mem (List.getElem_mem hi))
          omega
        have nv : (word (num l[i.val].stream)).val = num l[i.val].stream := word_val (by have := num_lt l[i.val].stream; omega)
        have nl : num l[i.val].stream < ends.val.length := by have := num_lt l[i.val].stream; simpa using this
        have rd : Array.index_usize ends (word (num l[i.val].stream)) = ok ends.val[num l[i.val].stream]! := by
          refine eq_ok (spec_mono (Array.index_usize_spec _ _ (by rw [nv]; exact nl)) fun x hx => ?_)
          rw [hx, getElem!_pos ends.val _ nl]; simp only [nv]
        obtain ⟨b, eb, hb'⟩ := spec_imp_exists (blocks_spec W l[i.val].unit l[i.val].len hu.2 (by omega))
        obtain ⟨a, ea, ha⟩ := spec_imp_exists (Array.update_spec ends (word (num l[i.val].stream))
          (word ((ends.val[num l[i.val].stream]!).val + b.val)) (by rw [nv]; exact nl))
        dsimp only at hb
        have sm : (ends.val[num l[i.val].stream]!).val + b.val < 2 ^ 32 := by rw [he, hb']; omega
        simp only [lift, num_eq W, bind_tc_ok, rd, eb, add_eq _ _ sm, ea]
        have st : startOf (placed (l.take i.val)) l[i.val] = ends.val[num l[i.val].stream]! := by
          rw [startOf, hk, ← he]; simp
        refine (spec_ok _).2 ⟨_, rfl, ?_, fun u => ?_⟩
        · dsimp only
          rw [← hk, ← st, vec_val small, next]
        · dsimp only
          rw [ended_snoc, ha, Array.set_val_eq, nv]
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
  simp only [key, bind_tc_ok]

end Refine.SeedEngine.Batch.Build.Code
