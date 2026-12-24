import Refine.FrazilRobust.Proof.Rows.Base
import Refine.FrazilRobust.Proof.List.Tale
/-! # The case on the sums of (Z1) -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open Refine.SeedEngineFirm (birthBytes)
open Refine.SeedEngineFirm.Proof (list_loop)
open Refine.SeedEngine.Proof (minusF_spec isF_zero)

theorem sent_lt {y : Tale} {i d} (h : y.sentUnder i = some d) : i < y.released := by
  obtain ⟨s, e, -⟩ := Option.map_eq_some_iff.1 h
  exact lt_of_lt_of_le (by simpa using List.find?_some e) (Tale.releasedIn_le y (s.2 + 1))
theorem minus_all (v : Slice seed_engine.fq.F) (h : RedF v.val) :
    case.lanes_loop ⟨0#usize, v.len⟩ v (alloc.vec.Vec.new _) ⦃ r => elsF r.val = (elsF v.val).map (-·) ∧ RedF r.val ⦄ := by
  unfold case.lanes_loop
  refine spec_mono (list_loop _ elF (fun i => -elF v.val[i]!) (Red ·.val) _ _ rfl ?_ ?_) fun r ⟨e, q⟩ => ⟨?_, q⟩
  · intro i it it' x hi e lx
    have hi : i.val < v.val.length := by simpa using hi
    have := v.property
    simp only [case.lanes_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat v i hi]
    refine spec_bind (minusF_spec _ _ isF_zero.1 (h _ (List.getElem_mem hi))) fun f hf => ?_
    step as ⟨x', hx⟩
    exact ⟨_, _, rfl, hx, by rw [hf.2, isF_zero.2, zero_sub, getElem!_pos v.val _ hi], hf.1⟩
  · intro it it' x e
    simp [case.lanes_loop.body, e]
  · rw [elsF, e, elsF, List.map_map]
    exact map_range _ _ _ fun i hi => by rw [getElem!_pos v.val _ hi]; rfl
theorem lanes_spec (W : Words64) {g : Group} (hp : Robust g.profile) (t : Terms) (j : Usize) (s : story.Story) (i : Usize) (v : Slice U8)
    (sums : Slice seed_engine.fq.F) (hy : (tale s).Told g 0) (hs : RedF sums.val) :
    Runs IsCase (case.lanes (g, t, j) s (i, v) sums) (lanesShadow g t j.val (tale s) i.val (bytes v.val) (elsF sums.val)) := by
  have := huge W
  have z := Lists.small_counts hy.toSized
  obtain ⟨sheet, e⟩ := new_returns t j none
  simp only [runs_iff, case.lanes, lanesShadow, uncurry_apply_pair, e, bind_tc_ok, sheetOn_eq e, List.foldlM_cons, List.foldlM_nil, bind_pure, Entry.on]
  refine .step (sent_under W s (by omega) i) fun o ho => ?_
  rcases o with _ | d
  · rw [← ho]
    exact .clear nofun fun _ e => by cases e; simp
  have lt := sent_lt ho.symm
  have l1 : i.val < s.positions.val.length := by have := hy.seats.1; simp only [tale_eq, List.length_map] at this z lt; omega
  have l2 : i.val < s.hashes.val.length := by have := hy.hashes.1; simp only [tale_eq, List.length_map] at this z lt; omega
  have es : (tale s).seats[i.val]! = seatOf s.positions.val[i.val] := by simp [tale_eq, l1]
  obtain ⟨u, eu, -⟩ := (hy.seats.2 _ (List.mem_map_of_mem (List.getElem_mem l1))).1
  have hu := (hy.signers.2.2 u (List.mem_of_getElem? eu)).1
  rw [← ho]
  refine .clear (fun _ e => ?_) nofun
  cases e
  simp only [vix, vat _ i l1, vat _ i l2, bind_tc_ok, es, show (tale s).hashes[i.val]! = bytes s.hashes.val[i.val].val by simp [tale_eq, l2]] at eu ⊢
  rcases ea : s.positions.val[i.val].attempt with ⟨a, b⟩
  simp only [seatOf, pairIn, ea, uncurry_apply_pair, elsF, List.length_map, bytes_length] at eu ⊢
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Proof.lanes_on hp.tabled)
  simp only [en, bind_tc_ok, ← hn]
  refine .test (fun ⟨c1, c2⟩ => ?_) fun c => by split_ifs <;> first | simp | exact absurd ⟨by scalar_tac, by scalar_tac⟩ c
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), ← elsF, ← word_of (x := sums.len) (by simp)]
  refine .step (minus_all sums hs) fun r ⟨r1, r2⟩ => ?_
  rw [dataF_of r2 r1]
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.1 (show s.sources.val[a.val]? = some u from eu)
  refine on_sheet (took _) fun x => .pure ?_
  simp only [lift, bind_tc_ok, vat s.sources a la, ea, Option.mem_def.1 eu, Option.elim_some]
  refine spec_bind (extend_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega)) fun c1 h1 => spec_bind (extend_spec _ _ (by simp [h1, alloc.slice.Slice.into_vec]; omega))
    fun c2 h2 => spec_bind (extend_spec _ _ (by simp [h2, h1, alloc.slice.Slice.into_vec]; omega)) fun c3 h3 =>
    spec_bind ((SeedEngineFirm.Proof.births_holds W).2.1 _ (by rw [body_length hu]; omega)).1 fun u hu' => spec_bind (extend_spec _ _ ?_) fun c4 h4 => (spec_ok _).2 ⟨?_, rfl⟩
  · have := congrArg List.length hu'
    rw [birth_length, body_length hu, bytes_length] at this
    simp [h3, h2, h1, alloc.slice.Slice.into_vec]; omega
  · rw [low8, low8, show le 1 2 = [byte 2#u8] from rfl]
    simp [h4, h3, h2, h1, hu', alloc.slice.Slice.into_vec, case.LANES]

end Refine.FrazilRobust.Proof.Shadow
