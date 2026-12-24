import Refine.MoulinMajorityFull.Proof.ProgramRoundLand2
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
open Refine.MoulinMajorityFull.Prog.Node (PointIs Fills)
variable {c : program.Program} {m : Prog}

theorem isW_of_eq {c d : program.Program} (hb : d.bounds = c.bounds) (hl : d.lists = c.lists) {w : program.Wires} {v : Wv}
    (h : IsW c w v) : IsW d w v := by
  have e1 : top d = top c := by funext j; simp [top, hb]
  simp only [IsW, e1, hb, hl] at h ⊢
  exact h

theorem land_is (h : Is c m) (sums : Slice field.Fp) (pre : m.PreLand (sums.val.map fpOf))
    (v : alloc.vec.Vec field.Fp) (hVf : v.val.map fpOf = m.values ++ sums.val.map fpOf)
    (hVc : ∀ x ∈ v.val, FpOk x) (P : secret.Secret (alloc.vec.Vec field.Fp)) (hP : m.follows = true → P = c.points)
    (hL : m.follows = false → Landing { c with points := P } m (m.land (sums.val.map fpOf)) []) :
    Is { c with
        points := P, received := alloc.vec.Vec.len c.claims, nodes := alloc.vec.Vec.new program.Node,
        terms := alloc.vec.Vec.new program.Term, inputs := alloc.vec.Vec.new (program.Wires × program.By),
        maps := alloc.vec.Vec.new program.Mapping, floor := core.num.Usize.MAX, values := v }
      (m.land (sums.val.map fpOf)) := by
  have hpre : m.values.length + (sums.val.map fpOf).length = m.count := pre
  refine {
    follows := h.follows
    signs := h.signs
    dealt := h.dealt
    taken := h.taken
    wires := h.wires
    room := h.room
    sizes := ⟨h.sizes.1, by simp, by simp, by simp, by simp⟩
    lists := h.lists
    kept := h.kept
    values := ⟨hVf, hVc⟩
    claims := h.claims
    count := h.count
    shown := by show (m.values ++ sums.val.map fpOf).length ≤ m.count; simp only [List.length_append] at hpre ⊢; omega
    recs := fun r hr => ?_
    products := h.products
    landed := ⟨by simp, ?_⟩
    ready := fun _ _ => ?_
    used := h.used
    nodes := ⟨by simp, by simp, fun w => by simp [Prog.land]⟩
    floor := by simp
    points := fun hd => ?_
    follower := fun hf => ?_
    wide := h.wide }
  · obtain ⟨r1, r2, r3, r4, r5⟩ := h.recs r hr
    exact ⟨r1, r2, r3, r4, fun w hw => ⟨isW_of_eq rfl rfl (r5 w hw).1, (r5 w hw).2⟩⟩
  · have e := congrArg List.length h.claims
    simp only [List.length_map] at e
    simp [Prog.land, e]
  · simp [Prog.land]
  · have hL' := hL hd
    refine ⟨hL'.1, fun w hw => ?_⟩
    obtain ⟨x, hx, hok, -⟩ := (hL'.2 w hw).1 (fun _ hn => by cases hn) (fun _ => 0)
    have hg : (pts { c with points := P }).getD w 0#u64 = x := by rw [List.getD_eq_getElem?_getD, hx]; rfl
    refine ⟨by simp only [pts] at hg ⊢; rw [hg]; exact hok, fun _ v' => ?_, fun e => by simp [Prog.land] at e⟩
    obtain ⟨y, hy, -, hyv⟩ := (hL'.2 w hw).1 (fun _ hn => by cases hn) v'
    rw [hx] at hy; cases hy
    simp only [pts] at hg ⊢; rw [hg, hyv]; rfl
  · obtain ⟨e1, e2⟩ := h.follower hf
    exact ⟨by simp only [pts]; rw [hP hf]; exact e1, e2⟩

theorem land_frame (h : Is c m) (sums : Slice field.Fp) (hc : ∀ x ∈ sums.val, FpOk x) (pre : m.PreLand (sums.val.map fpOf)) :
    c.receive sums ⦃ c' => Is c' (m.land (sums.val.map fpOf)) ∧ Ext c c' ∧ c'.claims = c.claims ∧
      c'.received.val = c.claims.val.length ⦄ := by
  unfold Program.receive
  have hpre : m.values.length + (sums.val.map fpOf).length = m.count := pre
  have hvl : c.values.val.length = m.values.length := by rw [← h.values.1, List.length_map]
  have hcu : c.count.val ≤ Usize.max := by scalar_tac
  have hroom : c.values.val.length + sums.val.length ≤ Usize.max := by
    rw [hvl]; simp only [List.length_map] at hpre; rw [h.count] at hcu; omega
  step with extend_spec field.Fp.Insts.CoreCloneClone fp_clone c.values sums hroom as ⟨v, hv⟩
  have hlenv : (alloc.vec.Vec.len v) = c.count := by
    apply UScalar.eq_of_val_eq
    have e : v.val.length = m.count := by rw [hv, List.length_append, hvl]; simp only [List.length_map] at hpre; omega
    rw [alloc.vec.Vec.len_val, h.count]; exact e
  simp only [hlenv, massert, if_true, bind_tc_ok]
  have hdef : (alloc.vec.Vec.Insts.CoreDefaultDefault program.Node).default = ok (alloc.vec.Vec.new program.Node) := by
    simp [alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  step with core.mem.take_spec _ c.nodes _ hdef as ⟨nodes, v1, hpq⟩
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  have hVf : v.val.map fpOf = m.values ++ sums.val.map fpOf := by rw [hv, List.map_append, h.values.1]
  have hVc : ∀ x ∈ v.val, FpOk x := by
    intro x hx; rw [hv, List.mem_append] at hx; exact hx.elim (h.values.2 x) (hc x)
  cases hf : m.follows
  · step with land_loop_spec (d := { c with
          received := alloc.vec.Vec.len c.claims, nodes := alloc.vec.Vec.new _, floor := core.num.Usize.MAX, values := v }) h hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hVf hVc pre c.nodes rfl
      (landing_start h hf _ _ rfl) as ⟨d', hL', P, hP⟩
    subst hP
    exact ⟨land_is h sums pre v hVf hVc P (fun e => by rw [hf] at e; cases e) (fun _ => hL'), ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩,
      rfl, by simp⟩
  · have hfo : c.follows.val = 1 := by have := h.follows; rw [hf] at this; exact this
    step with land_loop_follower { c with
          received := alloc.vec.Vec.len c.claims, nodes := alloc.vec.Vec.new _, floor := core.num.Usize.MAX, values := v }
      hfo c.nodes as ⟨d', hd'⟩
    subst hd'
    exact ⟨land_is h sums pre v hVf hVc c.points (fun _ => rfl) (fun e => by rw [hf] at e; cases e), ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩,
      rfl, by simp⟩

theorem land_spec (h : Is c m) (sums : Slice field.Fp) (hc : ∀ x ∈ sums.val, FpOk x) (pre : m.PreLand (sums.val.map fpOf)) :
    c.receive sums ⦃ c' => Is c' (m.land (sums.val.map fpOf)) ∧ Ext c c' ⦄ :=
  spec_mono (land_frame h sums hc pre) fun _ z => ⟨z.1, z.2.1⟩

end Refine.MoulinMajorityFull.Prog.Round
