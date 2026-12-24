import Refine.MoulinMajorityFull.Proof.ProgramRoundLand
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
open Refine.MoulinMajorityFull.Prog.Node (PointIs Fills)
variable {c : program.Program} {m : Prog}

theorem extend_spec {T : Type} (ci : core.clone.Clone T) (hc : ∀ x, ci.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice ci v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  have e : Slice.clone ci.clone s = ok s := by
    obtain ⟨s', e1, e2⟩ := spec_imp_exists (Slice.clone_spec (clone := ci.clone) (s := s) (fun x _ => hc x))
    rw [e1, ← e2]
  split
  · next s' h' =>
    simp only [e] at h'
    have hs : s = s' := by cases h'; rfl
    subst hs
    simp
  · next h' => simp [e] at h'
  · next h' => simp [e] at h'
theorem fp_clone (x : field.Fp) : field.Fp.Insts.CoreCloneClone.clone x = ok x := by
  simp [field.Fp.Insts.CoreCloneClone.clone]

theorem alike_points {c d : program.Program} (hA : Alike d c) (P : secret.Secret (alloc.vec.Vec field.Fp)) :
    Alike { d with points := P } c := ⟨hA.terms, hA.inputs, hA.maps, hA.lists, hA.bounds, hA.kept, hA.follows⟩

theorem land_loop_spec {c d : program.Program} {m : Prog} {s : List Fp} (h : Is c m) (hd : m.follows = false) (hA : Alike d c)
    (hV : d.values.val.map fpOf = m.values ++ s) (hVc : ∀ x ∈ d.values.val, FpOk x) (hpre : m.PreLand s)
    (nodes : alloc.vec.Vec program.Node) (hN : nodes.val = c.nodes.val) (hL : Landing d m (m.land s) c.nodes.val) :
    Program.receive_loop ⟨0#usize, alloc.vec.Vec.len nodes⟩ d nodes ⦃ d' =>
      Landing d' m (m.land s) [] ∧ ∃ P, d' = { d with points := P } ⦄ := by
  unfold Program.receive_loop
  refine Loop.range_loop _ nodes.val.length (fun j (dj : program.Program) => ∃ P, dj = { d with points := P } ∧
      Landing dj m (m.land s) (c.nodes.val.drop j)) _ _ _ (by simp) (by simp) ⟨d.points, rfl, by simpa using hL⟩ ?_ ?_
  · intro i it it' dj hi e ⟨P, hP, hLj⟩
    unfold Program.receive_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have hi' : i.val < c.nodes.val.length := by rw [← hN]; exact hi
    have hi'' : i.val < alloc.vec.Vec.length nodes := hi
    step as ⟨n, hn⟩
    have hn' : n = c.nodes.val[i.val] := by rw [hn]; simp [hN]
    subst hn'
    have hdrop : c.nodes.val.drop i.val = c.nodes.val[i.val] :: c.nodes.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi'
    rw [hdrop] at hLj
    have hsort : ∀ n' ∈ c.nodes.val.drop (i.val + 1), c.nodes.val[i.val].out.val + c.nodes.val[i.val].len.val ≤ n'.out.val := by
      intro n' hn''
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn''
      rw [List.getElem_drop]
      exact List.pairwise_iff_getElem.1 h.nodes.2.1 _ _ hi' (by simp at hj; omega) (by omega)
    have hAj : Alike dj c := by rw [hP]; exact alike_points hA P
    have hVj : dj.values.val.map fpOf = m.values ++ s := by rw [hP]; exact hV
    have hVcj : ∀ x ∈ dj.values.val, FpOk x := by rw [hP]; exact hVc
    refine spec_bind (land_node h hd hAj hVj hVcj hpre (h.nodes.1 _ (List.getElem_mem _)) hsort hLj) ?_
    rintro d' ⟨hL', P', hP'⟩
    simp only [WP.spec_ok]
    exact ⟨d', rfl, P', by rw [hP', hP], hL'⟩
  · intro it dj e ⟨P, hP, hLj⟩
    unfold Program.receive_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    rw [← hN, List.drop_length] at hLj
    exact ⟨_, rfl, hLj, P, hP⟩

theorem land_loop_follower (d : program.Program) (hf : d.follows.val = 1) (nodes : alloc.vec.Vec program.Node) :
    Program.receive_loop ⟨0#usize, alloc.vec.Vec.len nodes⟩ d nodes ⦃ d' => d' = d ⦄ := by
  unfold Program.receive_loop
  refine Loop.range_loop _ nodes.val.length (fun _ (dj : program.Program) => dj = d) _ _ _ (by simp) (by simp) rfl ?_ ?_
  · intro i it it' dj hi e hdj
    subst hdj
    unfold Program.receive_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have hi'' : i.val < alloc.vec.Vec.length nodes := hi
    step as ⟨n, hn⟩
    step with Node.evaluate_follower dj n hf as ⟨d', hd'⟩
    rw [hd']
  · intro it dj e hdj
    unfold Program.receive_loop.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp [hdj]

theorem landing_start {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) (s : List Fp) (d : program.Program)
    (hp : pts d = pts c) : Landing d m (m.land s) c.nodes.val := by
  obtain ⟨hl, hw⟩ := h.points hd
  refine ⟨by rw [hp, hl], fun w hww => ⟨fun hno v => ?_, fun hyes => ?_⟩⟩
  · have hn : m.wait w = false := by
      cases e : m.wait w
      · rfl
      · obtain ⟨n, hn, hr⟩ := (h.nodes.2.2 w).1 e
        exact absurd hr (hno n hn)
    obtain ⟨hok, hval, -⟩ := hw w hww
    have hlt : w < (pts c).length := by rw [hl]; exact hww
    refine ⟨(pts c)[w], by rw [hp]; exact List.getElem?_eq_getElem hlt, ?_, ?_⟩
    · rw [← List.getD_eq_getElem _ 0#u64 hlt]; exact hok
    · rw [← List.getD_eq_getElem _ 0#u64 hlt, hval hn, land_path]
  · have hn : m.wait w = true := (h.nodes.2.2 w).2 hyes
    obtain ⟨hok, -, hz⟩ := hw w hww
    have hlt : w < (pts c).length := by rw [hl]; exact hww
    have hz' := hz hn
    refine ⟨(pts c)[w], by rw [hp]; exact List.getElem?_eq_getElem hlt, ?_, ?_⟩
    · rw [← List.getD_eq_getElem _ 0#u64 hlt]; exact hok
    · rw [← List.getD_eq_getElem _ 0#u64 hlt]
      show ((((pts c).getD w 0#u64).val : ℕ) : Fp) = 0
      rw [hz']; simp

end Refine.MoulinMajorityFull.Prog.Round
