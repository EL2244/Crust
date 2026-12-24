import Refine.LargeEngine.Proof.Framed.Nodes
/-! # The extra columns modulo q -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {F : Frame} {x : supply.Frame}

theorem q_ne : Ring.Q ≠ .Huge := by simp
theorem residue_spec [Fact Words64] {nodes «at» : Slice Element} {N : List (Pt .Q)} {y : Pt .Q} (hN : AreElems .Q nodes.val N)
    (hy : AreElems .Q «at».val [y]) (cap : N.length ≤ 512) {u : Slice (Usize × Element)} {U : Unknown .Q}
    (hu : List.Forall₂ (IsEntry .Q) u.val U) (lt : ∀ e ∈ U, e.1 < N.length) :
    supply.residue nodes «at» u ⦃ r => IsScalar .Q r (coord .Q (U.map fun e => weightAt N y e.1 * e.2).sum 0) ⦄ := by
  have l := hu.length_eq
  unfold supply.residue supply.residue_loop
  refine spec_bind (points.lagrange_spec _ q_ne _ _ _ _ hN hy cap (by simp)) fun w hw => ?_
  have lw : (weightTable N [y]).length = N.length := by simp [weightTable_length]
  rw [map_sum_range U _ (0, 0), ← l, ← zero_add (Finset.sum ..)]
  refine add_loop (fun s g => IsScalar .Q s (coord .Q g 0)) _ _ u.len _ _ (coord_zero (ρ := .Q) 0 ▸ scalar_zero .Q)
    (fun k it it' o g hk nx ho => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.residue_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  swap; · exact (spec_ok _).2 rfl
  have hk : k.val < U.length := by simpa [l] using hk
  obtain ⟨e1, e2⟩ := forall₂_at hu hk (0, 0)
  have hs : (U.getD k.val (0, 0)).1 < N.length := lt _ (List.getD_eq_getElem _ _ hk ▸ List.getElem_mem hk)
  rw [← e1] at hs ⊢
  have e3 := elems_at hw (lw ▸ hs)
  have e4 := weightTable_at N [y] (r := 0) (by simp) hs
  rw [zero_mul, zero_add, List.getD_cons_zero] at e4
  simp only [sget u k (by omega), unc, bind_tc_ok, vget w u.val[k.val]!.1 (by rw [elems_length hw]; omega),
    aget (n := 8#usize) _ 0#usize (by simp)]
  refine spec_bind (lawsQ.mul q_ne _ _ _ _ (elem_at (e4 ▸ e3) (by simp)) (elem_at e2 (by simp))) fun _ h =>
    spec_bind (lawsQ.add q_ne _ _ _ _ ho h) fun _ h => (spec_ok _).2 ⟨_, rfl, h.congr ?_⟩
  rw [coord_add]
  conv_rhs => rw [eq_coord_Q (weightAt ..), coord_scale]
  push_cast; rfl

/-- One column is taken or left, where the test reads a single unknown. -/
def stepQ (F : Frame) (T : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  if ((F.unknown .Q).length = 1 ∧ i + 1 < F.others ∧ T = [] → (F.row .Q (i, 0) 0 : ZMod q) ≠ 0) ∧ T.length < (F.unknown .Q).length
  then T ++ [(i, 0)] else T
theorem turn_one {α : Type} {d : ℕ} (hd : d = 1) (row : α → ℕ → ℤ) (y : α) : turnOf q d row [] y = if (row y 0 : ZMod q) ≠ 0 then [y] else [] := by
  subst hd
  refine if_congr ?_ rfl rfl
  simp [funext_iff]
theorem extra_Q (h : F.Informed .Q) (pos : 1 ≤ F.others) : (List.range F.others).foldl (stepQ F) [] = F.extra .Q := by
  have cols : F.columns .Q = (List.range F.others).map (·, 0) := by simp [Frame.columns, coords, List.map_eq_flatMap]
  by_cases one : (F.unknown .Q).length = 1
  · let turn := turnOf q (F.unknown .Q).length (F.row .Q)
    have full {T : List (ℕ × ℕ)} (ne : T ≠ []) (i : ℕ) : stepQ F T i = T ∧ turn T (i, 0) = T :=
      have : ¬ T.length < (F.unknown .Q).length := by have := List.length_pos_iff.2 ne; omega
      ⟨if_neg fun c => this c.2, turnOf_full this _⟩
    have first (k : ℕ) (hk : k < F.others) : (List.range k).foldl (stepQ F) [] = ((List.range k).map (·, 0)).foldl turn [] := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.foldl_concat, List.map_singleton, List.foldl_concat, ← ih (by omega)]
        by_cases z : (List.range k).foldl (stepQ F) [] = []
        · rw [z]
          exact (if_congr (by simp [one, hk]) rfl rfl).trans (turn_one one ..).symm
        · rw [(full z k).1, (full z k).2]
    obtain ⟨k, e⟩ : ∃ k, F.others = k + 1 := ⟨F.others - 1, by omega⟩
    have len := h.length
    have ex : F.extra .Q = turn ((List.range k).foldl (stepQ F) []) (k, 0) := by
      rw [first k (by omega), Frame.extra, independentOf_eq, cols, e, List.range_succ, List.map_append, List.foldl_append]; rfl
    rw [ex] at len ⊢
    rw [e, List.range_succ, List.foldl_concat]
    by_cases z : (List.range k).foldl (stepQ F) [] = []
    · rw [z] at len ⊢
      rw [show turn [] (k, 0) = _ from turn_one one ..] at len ⊢
      rw [stepQ, if_pos ⟨fun c => by omega, by simp [one]⟩, if_pos fun c => by simp [c, one] at len]; rfl
    · rw [(full z k).1, (full z k).2]
  · have : F.extra .Q = (F.columns .Q).take (F.unknown .Q).length := by
      by_cases z : (F.unknown .Q).length = 0
      · rw [z, List.take_zero, ← List.length_eq_zero_iff, h.length, z]
      · exact h.first (.inr (.inr ⟨rfl, by omega⟩))
    rw [this, cols, ← take_fold, List.foldl_map]
    congr 1
    funext T i
    exact if_congr (by simp [one]) rfl rfl
theorem pick_residues_spec [Fact Words64] (hx : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val) (tame : Tame F.t .Q F.κ)
    (he : x.extra.val = []) : supply.Frame.pick_residues x F.t ⦃ r => Head r F ∧ r.left = x.left ∧
      r.extra.val.map pairOf = (List.range F.others).foldl (stepQ F) [] ⦄ := by
  have := sizes v
  have big := @usize_big
  have cap : (F.unknown .Q).length ≤ 2048 := unknowns_le v tame _
  unfold supply.Frame.pick_residues
  simp only [hx.1, kind_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = F.t ∧ AreElems .Q r.2.val (F.last .Q)) ?_ ?_
  · unfold Frame.last
    by_cases g : F.κ = .Gate
    · rw [decide_eq_true g, if_pos rfl, if_pos g]
      step as ⟨i, e⟩
      exact spec_bind (holder_head hx v hs i (by omega)) fun j hj => spec_bind (weights_spec v q_ne j (hj ▸ holder_lt v _)) fun l hl =>
        (spec_ok _).2 ⟨rfl, by rwa [hj, e] at hl⟩
    · rw [decide_eq_false g, if_neg g]; exact (spec_ok _).2 ⟨rfl, .nil⟩
  rintro ⟨_, last⟩ ⟨rfl, hla⟩
  refine spec_bind (unknowns_spec v tame _ (F.last .Q) fun g => ⟨by simpa using hla, by simp [Frame.last, g, weightsOf, slotsAt]⟩) fun us hu =>
    spec_bind (nodes_spec hx v hs) ?_
  rintro ⟨nodes, rest⟩ ⟨hl, hr⟩
  have lr : rest.len.val = F.others := by simpa using (elems_length hr).trans rest_length
  have lr' : rest.val.length = F.others := by simpa using lr
  have lu : us.len.val = (F.unknown .Q).length := by simpa [Frame.unknown] using hu.length_eq
  have ln := Informs.nodes_length (σ := .Q) (F := F)
  refine spec_bind ?_ fun r hr => (spec_ok _).2 ⟨⟨rfl, hx.2⟩, rfl, hr⟩
  unfold supply.Frame.pick_residues_loop
  refine index_loop _ (fun k (e : alloc.vec.Vec (Usize × Usize)) => e.val.map pairOf = (List.range k).foldl (stepQ F) []) _ _ _ _ (by simp)
    (by simp [he]) ?_ ?_
  · intro i it it' e hi nx p
    rw [List.range_succ, List.foldl_concat, ← p]
    simp only [supply.Frame.pick_residues_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun r => r.1 = it' ∧ (r.2 = true ↔ (F.unknown .Q).length = 1 ∧ i.val + 1 < F.others ∧ e.val.map pairOf = [])) ?_ ?_
    · split
      · rename_i c
        have c : (F.unknown .Q).length = 1 := lu ▸ (eq_val _ _).1 c
        step as ⟨i2, e2⟩
        split
        · rename_i c'
          step as ⟨b, eb⟩
          simpa [c, eb, ← e2, ← lr] using fun _ => c'
        · rename_i c'
          simpa [c, ← e2, ← lr] using fun h => absurd h (by simpa using c')
      · rename_i c
        exact (spec_ok _).2 ⟨rfl, by simp [show (F.unknown .Q).length ≠ 1 from fun e => c ((eq_val _ _).2 (lu.trans e))]⟩
    rintro ⟨_, tested⟩ ⟨rfl, ht⟩
    refine spec_bind (Pₘ := fun s : U64 => s.val ≠ 0 ↔ (tested = true → (F.row .Q (i.val, 0) 0 : ZMod q) ≠ 0)) ?_ fun s hs => ?_
    · cases tested
      · simp
      · obtain ⟨t1, t2, -⟩ := ht.1 rfl
        rw [if_pos rfl]
        step as ⟨i2, e2⟩
        step as ⟨s1, e3, _⟩
        simp only [vget' us 0#usize (by simp at lu ⊢; omega), bind_tc_ok]
        refine spec_mono (residue_spec (y := pointAt F.t .Q (F.holder (F.free + i.val))) (by simpa using hl) ?_ (by omega)
          (by simpa using forall₂_at hu (i := 0) (by exact t1 ▸ Nat.one_pos) []) fun a ha => ?_) fun r h => ?_
        · rw [e3, List.slice, e2, Nat.add_sub_cancel_left, List.take_one_drop_eq_of_lt_length (by omega), ← rest_at (by omega)]
          exact .cons (by simpa [bang (show i.val < rest.val.length by omega)] using elems_at hr (i := i.val) (by rw [rest_length]; omega)) .nil
        · have := unknowns_slot tame (F.last .Q) _ (List.getElem_mem (show 0 < _ from t1 ▸ Nat.one_pos)) a
            (by simpa [show 0 < (unknowns F.t .Q F.κ (F.last .Q)).length from t1 ▸ Nat.one_pos] using ha)
          omega
        · rw [row_eq (coords_pos _), if_neg fun c => by have := c.2; omega]
          have e : ((r.val : ℤ) : ZMod q) = ((coord .Q (((F.unknown .Q).getD 0 []).map fun e => F.weight .Q i.val e.1 * e.2).sum 0 : ℤ) :
            ZMod q) := h.2
          rw [← e, Int.cast_natCast, Ne, Ne, ZMod.natCast_eq_zero_iff]
          exact not_congr ⟨fun z => by simp [z], fun z => Nat.eq_zero_of_dvd_of_lt z h.1⟩
    rw [ht] at hs
    unfold stepQ
    split
    · rename_i c
      have c := hs.1 ((bne_val _ _).1 c)
      dsimp only
      split
      · rename_i c'
        have c' : e.val.length < (F.unknown .Q).length := by simpa [← lu] using c'
        exact spec_bind (alloc.vec.Vec.push_spec e _ (by omega)) fun e' ee => (spec_ok _).2 ⟨_, rfl, by
          rw [if_pos ⟨c, by simpa using c'⟩, ee, List.map_append]; rfl⟩
      · rename_i c'
        exact (spec_ok _).2 ⟨_, rfl, (if_neg fun h => c' (by simpa [← lu] using h.2)).symm⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, (if_neg fun h => c ((bne_val s 0#u64).2 (hs.2 h.1))).symm⟩
  · intro it it' e nx p
    simp only [supply.Frame.pick_residues_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lr ▸ p⟩

end Refine.LargeEngine.Proof.Frames
