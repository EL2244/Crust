import Refine.SeedEngine.Proof.Full.Base
import Refine.SeedEngine.Proof.Full.Keeps
/-! # The places of the regions of a run -/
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
open Build (word_val vec_val word_eq most_append most_le)
open Build.Code (useEq_eq pairEq_eq familyEq_eq word_wide)

theorem blocksOf_le {u : program.Unit} (hu : unitBytes u ≤ 8) (len : ℕ) : blocksOf u len ≤ len := by
  have := Nat.mul_le_mul hu (show (if u = .Short then (len + 2) / 3 else len) ≤ len by split <;> omega)
  unfold blocksOf; omega
theorem blocks_eq (W : Words64) {u : program.Unit} (hu : unitBytes u ≤ 8) (len : Usize) (hl : len.val < 2 ^ 32) :
    program.Unit.blocks u len = ok (word (blocksOf u len.val)) := eq_ok (spec_mono (blocks_spec W u len hu (by omega)) fun _ => word_eq)
theorem bytes_le [M : Mode] {u : program.Unit} (h : u = .Word ∨ u = .String ∨ u = .Short ∨ M.firm = true ∧ ∃ k, Numbered k u) : unitBytes u ≤ 8 := by
  rcases h with rfl | rfl | rfl | ⟨-, k, b, rfl, e⟩ <;> simp only [unitBytes] <;> (try split_ifs at e) <;> omega
/-- A region that ends in the range where it starts. -/
def Fits (H : Region) : Prop := unitBytes H.unit ≤ 8 ∧ H.len.val < 2 ^ 32 ∧ H.start.val % 2 ^ 32 + H.len.val < 2 ^ 32
/-- The stream of runs that a region turns to. -/
def inRuns (G : Region) : Use := if G.stream = .Mask then .RunMask else .RunBlind
theorem firstBlock_eq (W : Words64) (l : Slice Region) (i : Usize) (hi : i.val < l.val.length) (h1 : ∀ H ∈ l.val.take i.val, Fits H)
    (h2 : l.val[i.val]!.«name».2.val < 2 ^ 32) (h3 : ∀ j ∈ l.val[i.val]!.copy, j.val < i.val) :
    runs.first_block l i (inRuns l.val[i.val]!) = ok (turned (l.val.take i.val) l.val[i.val]!).start := by
  have := umax W
  have w64 : System.Platform.numBits = 64 := W
  unfold runs.first_block turned
  rw [sidx _ _ hi, bind_tc_ok]
  generalize l.val[i.val]! = G at *
  rw [show (if G.stream = .Mask then Use.RunMask else .RunBlind) = inRuns G from rfl]
  generalize inRuns G = u
  cases e : G.copy with
  | some k =>
    have := h3 k e
    simp only [sidx l k (by omega), bind_tc_ok, Option.elim_some, Build.getElem!_prefix (i := k.val) (List.take_prefix i.val l.val) (by simp; omega)]
  | none =>
  simp only [Build.Code.unitEq_eq, bind_tc_ok, lift, unc, Option.elim_none]
  refine eq_ok ?_
  have b1 := Bool.toNat_le (decide (G.unit = .String))
  have b2 := Bool.toNat_le (decide (G.unit = .Short))
  rw [← UScalar.cast_fromBool_val_eq .Usize] at b1 b2
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  refine spec_bind (Pₘ := fun b : Bool => a4.val + 3 * b.toNat = rangeOf G) ?_ fun b hb => ?_
  · simp only [UScalar.cast_fromBool_val_eq] at e1 e2
    rw [e4, e3, e2, e1, rangeOf]
    cases G.unit <;> simp
  have := Bool.toNat_le b
  rw [← UScalar.cast_fromBool_val_eq .Usize] at this hb
  step as ⟨a5, e5⟩
  step as ⟨a6, e6⟩
  step as ⟨s, es⟩
  have es : s.val = 2 ^ 32 * (rangeOf G % 2 ^ 32) := by
    rw [es, e6, e5, hb, Nat.shiftLeft_eq, Usize.size, Usize.numBits, UScalarTy.numBits, W]
    omega
  have top := Nat.mod_lt (rangeOf G) (show 0 < 2 ^ 32 by norm_num)
  generalize rangeOf G % 2 ^ 32 = k at *
  unfold runs.first_block_loop
  refine index_loop _ (fun j (x : Usize) => x.val / 2 ^ 32 = k ∧ x.val = max (2 ^ 32 * k) (most (((l.val.take j).filter fun H =>
    H.stream = u ∧ H.«name» = G.«name» ∧ H.start.val / 2 ^ 32 = k).map fun H => H.start.val + blocksOf H.unit H.len.val)))
    _ _ _ _ (by simp) ⟨by omega, by simp [es]⟩ (fun j it it' x hj e ⟨g1, g2⟩ => ?_) fun it it' x e hx => ?_
  · have hj' : j.val < l.val.length := by omega
    have t : l.val.take (j.val + 1) = l.val.take j.val ++ [l.val[j.val]!] := by
      rw [List.take_succ_eq_append_getElem hj', getElem!_pos l.val _ hj']
    obtain ⟨d1, d2, d3⟩ := h1 l.val[j.val]! ((List.take_sublist_take_left hj).subset (by rw [t]; simp))
    simp only [runs.first_block_loop.body, e, bind_tc_ok, unc, sidx _ _ hj', useEq_eq, pairEq_eq, decide_eq_true_eq, t,
      List.filter_append, List.map_append, most_append]
    generalize l.val[j.val]! = H at *
    have d4 := blocksOf_le d1 H.len.val
    by_cases q1 : H.stream = u
    swap
    · rw [if_neg q1]; exact (spec_ok _).2 ⟨_, rfl, g1, by simpa [q1] using g2⟩
    by_cases q2 : H.«name» = G.«name»
    swap
    · rw [if_pos q1, if_neg q2]; exact (spec_ok _).2 ⟨_, rfl, g1, by simpa [q2] using g2⟩
    rw [if_pos q1, if_pos q2]
    step as ⟨y1, f1⟩
    step as ⟨y2, f2⟩
    rw [Nat.shiftRight_eq_div_pow] at f1 f2
    split <;> rename_i q3
    · have q3 : H.start.val / 2 ^ 32 = k := by rw [← f1, q3, f2, g1]
      refine spec_bind (blocks_spec W _ _ d1 (by omega)) fun y3 f3 => ?_
      step as ⟨y4, f4⟩
      step as ⟨y5, f5⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [List.filter_cons_of_pos (by exact decide_eq_true ⟨q1, q2, q3⟩), f5, g2, f4, f3, max_assoc]; simp [most]
    · refine (spec_ok _).2 ⟨_, rfl, g1, ?_⟩
      rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact fun q => q3 (UScalar.eq_of_val_eq (by omega)))]
      simpa using g2
  · simp only [runs.first_block_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, word_eq hx.2⟩

section
variable (τ : List Region → Region → Region)
/-- The regions up to number k, after those from number g on have turned. -/
def turnedTo (all : List Region) (g k : ℕ) : List Region :=
  ((all.drop g).take (k - g)).foldl (fun done G => done ++ [τ done G]) (all.take g)
theorem fold_prefix (l done : List Region) : done <+: l.foldl (fun done G => done ++ [τ done G]) done ∧
    (l.foldl (fun done G => done ++ [τ done G]) done).length = done.length + l.length := by
  induction l generalizing done with
  | nil => simp
  | cons x l ih => exact ⟨(List.prefix_append ..).trans (ih _).1, by rw [List.foldl_cons, (ih _).2]; simp; omega⟩
theorem turnedTo_length {all : List Region} {g k : ℕ} (h1 : g ≤ k) (h2 : k ≤ all.length) : (turnedTo τ all g k).length = k := by
  rw [turnedTo, (fold_prefix ..).2]; simp; omega
omit τ in
theorem news_succ {all : List Region} {g k : ℕ} (h1 : g ≤ k) (h2 : k < all.length) :
    (all.drop g).take (k + 1 - g) = (all.drop g).take (k - g) ++ [all[k]!] := by
  rw [show k + 1 - g = k - g + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega), getElem!_pos all _ h2]
  simp [show g + (k - g) = k by omega]
theorem turnedTo_succ {all : List Region} {g k : ℕ} (h1 : g ≤ k) (h2 : k < all.length) :
    turnedTo τ all g (k + 1) = turnedTo τ all g k ++ [τ (turnedTo τ all g k) all[k]!] := by
  rw [turnedTo, news_succ h1 h2, List.foldl_append]; rfl
theorem turnedTo_prefix (all : List Region) (g k : ℕ) :
    turnedTo τ all g k <+: (all.drop g).foldl (fun done G => done ++ [τ done G]) (all.take g) := by
  conv_rhs => rw [← List.take_append_drop (k - g) (all.drop g), List.foldl_append]
  exact (fold_prefix ..).1
/-- place, where τ turns a region. -/
def placeBy (c : Program) : Program :=
  let new := c.plan.regions.val.drop c.growth.regions.val
  need { c with plan.regions := vec (new.foldl (fun done G => done ++ [τ done G]) (c.plan.regions.val.take c.growth.regions.val)) }
    (∀ G ∈ new, G.stream ≠ .Source ∧ G.family = .All ∧ G.also.val = 0)
end
theorem fits_of [Mode] (h : Firm c n) : ∀ H ∈ c.plan.regions.val, Fits H := fun H hH => by
  have hs := h.small
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hH
  have x := h.regions r hr
  have y := h.sums.2.1
  have z := List.le_sum_of_mem (List.mem_map_of_mem (f := fun G : Region => G.len.val + 1) hH)
  have v := ((List.take_sublist (r + 1) c.plan.regions.val).map fun G : Region => G.len.val + 1).sum_le_sum fun _ _ => Nat.zero_le _
  rw [List.take_succ_eq_append_getElem hr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at v
  simp only [region, getElem!_pos c.plan.regions.val r hr] at x
  exact ⟨bytes_le x.1, by omega, by have := x.2.2.2.1.2; omega⟩
theorem place_with [M : Mode] (W : Words64) (h : Firm c n) (τ : List Region → Region → Region)
    (hτ : ∀ done G, τ done G = { G with stream := inRuns G, apart := true, start := (τ done G).start }) (k : Firm (placeBy τ c) n)
    (hx : ∀ (s : Slice Region) (i : Usize), i.val < s.val.length → s.val.take i.val <+: (placeBy τ c).plan.regions.val →
      s.val[i.val]! = region c.plan i.val → i.val < c.plan.regions.val.length → let G := s.val[i.val]!
      runs.first_block s i (inRuns G) = ok (τ (s.val.take i.val) G).start) :
    runs.Program.place c = ok (placeBy τ c) := by
  have hs := h.small
  have hl := h.regions_le
  have hg := h.grown.2.2.2.1
  have whole : (placeBy τ c).plan.regions.val = (c.plan.regions.val.drop c.growth.regions.val).foldl (fun done G => done ++ [τ done G])
    (c.plan.regions.val.take c.growth.regions.val) := vec_val (by rw [(fold_prefix ..).2]; simp; omega)
  unfold runs.Program.place runs.Program.place_loop
  refine range_eq _ (fun k => need { c with plan.regions := vec (turnedTo τ c.plan.regions.val c.growth.regions.val k ++ c.plan.regions.val.drop k) }
    (∀ G ∈ (c.plan.regions.val.drop c.growth.regions.val).take (k - c.growth.regions.val), G.stream ≠ .Source ∧ G.family = .All ∧ G.also.val = 0))
    _ _ _ _ (by simpa using hg) ?_ ?_ ?_
  · rw [need_true _ (by simp)]; simp [turnedTo]
  · intro i it it' h1 h2 e
    have h2 : i.val < c.plan.regions.val.length := by simpa using h2
    have len := turnedTo_length τ h1 h2.le
    have pre : turnedTo τ c.plan.regions.val c.growth.regions.val i.val <+: (placeBy τ c).plan.regions.val := whole ▸ turnedTo_prefix ..
    generalize hd : turnedTo τ c.plan.regions.val c.growth.regions.val i.val = done at len pre
    have hv : (vec (done ++ c.plan.regions.val.drop i.val)).val = _ := vec_val (by simp; omega)
    have hi : i.val < (vec (done ++ c.plan.regions.val.drop i.val)).val.length := by rw [hv]; simp; omega
    have get : (done ++ c.plan.regions.val.drop i.val)[i.val]! = c.plan.regions.val[i.val]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right len.le, len, Nat.sub_self, List.getElem?_drop, Nat.add_zero,
        ← List.getElem!_eq_getElem?_getD]
    have tk : (done ++ c.plan.regions.val.drop i.val).take i.val = done := by rw [← len]; simp
    have fx := hx (vec (done ++ c.plan.regions.val.drop i.val)).deref i (by simpa using hi) (by rwa [deref_val, hv, tk])
      (by rw [deref_val, hv, get]; rfl) h2
    simp only [deref_val, hv, get, tk] at fx
    simp only [runs.Program.place_loop.body, e, bind_tc_ok, uncurry_apply_pair, runs.Program.place_region, Build.need_plan, idx _ i hi,
      idxMut _ i hi, hv, get, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, useEq_eq, familyEq_eq, need_eq, runs.in_runs]
    rw [show (if decide (c.plan.regions.val[i.val]!.stream = .Mask) = true then ok Use.RunMask else ok Use.RunBlind : Result Use) =
      ok (inRuns c.plan.regions.val[i.val]!) by
        unfold inRuns; by_cases q : c.plan.regions.val[i.val]!.stream = .Mask <;> simp only [q, decide_true, decide_false, if_true, if_false,
          Bool.false_eq_true]]
    simp only [bind_tc_ok, fx, turnedTo_succ τ h1 h2, hd, news_succ h1 h2]
    refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (ext' ?_ rfl rfl rfl rfl rfl ?_)
    · have st (y : Region) : (done ++ c.plan.regions.val.drop i.val).set i.val y = done ++ [y] ++ c.plan.regions.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons h2, List.set_append_right _ _ len.le, len, Nat.sub_self, List.set_cons_zero, List.append_assoc]; rfl
      simp only [st, ← hτ]; rfl
    · clear fx whole get tk hi hv hx
      generalize c.plan.regions.val[i.val]! = G
      generalize List.take _ _ = l
      have : ((∀ H ∈ l, H.stream ≠ .Source ∧ H.family = .All ∧ H.also.val = 0) ∧ (G.stream ≠ .Source ∧ G.family = .All) ∧ G.also = 0#u32) ↔
          ∀ H ∈ l ++ [G], H.stream ≠ .Source ∧ H.family = .All ∧ H.also.val = 0 := by
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and (p := fun H => H ∈ l → _), forall_eq, and_assoc,
          UScalar.eq_equiv (x := G.also)]
        rfl
      simp only [Build.Code.need_refused, ← this, Bool.and_eq_true, decide_eq_true_eq, not_and_or, or_assoc, ne_eq]
  · intro it it' e
    simp only [runs.Program.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine congrArg (fun x => ok (ControlFlow.done x)) ?_
    unfold placeBy turnedTo
    simp [List.take_of_length_le]
theorem place_eq [Mode] (W : Words64) (h : Firm c n) : runs.Program.place c = ok (place c) := by
  refine place_with W h turned (fun _ _ => rfl) h.place fun s i hi p e lt => ?_
  obtain ⟨-, x1, x2, -⟩ := h.regions i.val lt
  have := h.small
  have := topRange_of x1
  have : topRange n ≤ 4 * n := by unfold topRange; split <;> omega
  exact firstBlock_eq W s i hi (fun H hH => fits_of h.place H (p.subset hH)) (by rw [e]; omega) (e ▸ x2)

end Refine.SeedEngine.Batch.Full.Code
