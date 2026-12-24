import Refine.Glaze.Proof.Prove.Leaf
/-! # Prove -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rules
theorem prove_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (seed : Seed) :
    Runs (p.prove g K 0#i64 msg seed) ((poolOf p).prove O (setting g) (keyOf K) (bytes msg.val) (bytes seed.val)) (Gave text) := by
  have hw := S.words
  have hmax := hw.max
  have G := h.good
  have keep (e : session.Abort) : Gave text (.Err e, p) (.error (abort e), poolOf p) := ⟨rfl, rfl, h.words⟩
  have lt : p.set.val.length < 2 ^ 16 := by simpa [poolOf] using G.set.2.2.1
  have et : (poolOf p).set.length = p.set.len.val := by simp [poolOf]
  unfold session.Pool.prove Pool.prove Pool.called
  refine Runs.step (spec_mono (reader_new_spec msg hm) ?_)
  rintro r ⟨-, -, hr⟩
  refine Runs.step (spec_mono (array_spec hr 32#usize) ?_)
  rintro ⟨r1, r2⟩ h1
  rcases parsed_cases h1 with ⟨e1, rfl⟩ | ⟨_, s1, id, e1, rfl, rfl, l1⟩
  · rw [all_none (by rw [parse_bind, show (Parse.take 32).run _ = none from e1]; rfl)]
    simp only [tries]
    exact Runs.ok (keep _)
  replace e1 : (Parse.take 32).run _ = _ := e1
  simp only [tries]
  refine Runs.step (spec_mono (u16_spec l1) ?_)
  rintro ⟨r3, r4⟩ h2
  rcases parsed_cases h2 with ⟨e2, rfl⟩ | ⟨_, s2, b0, e2, rfl, rfl, l2⟩
  · rw [all_none (by simp only [parse_bind, e1, e2, Option.bind_eq_bind, Option.bind_some, Option.bind_none])]
    simp only [tries]
    exact Runs.ok (keep _)
  simp only [tries]
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step (spec_mono (u16_spec l2) ?_)
  rintro ⟨r5, r6⟩ h3
  rcases parsed_cases h3 with ⟨e3, rfl⟩ | ⟨_, s3, k0, e3, rfl, rfl, l3⟩
  · rw [all_none (by simp only [parse_bind, e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.bind_none])]
    simp only [tries]
    exact Runs.ok (keep _)
  simp only [tries]
  refine Runs.step ?_; step as ⟨k, hk⟩
  refine Runs.step (spec_mono (fps_spec hw l3 p.set.len (by simp; omega)) ?_)
  rintro ⟨r7, r8⟩ h4
  rcases parsed_cases h4 with ⟨e4, rfl⟩ | ⟨sent', s4, sent, e4, rfl, hsent, l4⟩
  · rw [all_none (by simp only [parse_bind, et, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some, Option.bind_none])]
    simp only [tries]
    exact Runs.ok (keep _)
  simp only [tries]
  have eb : b0.val = b.val := by rw [hb]; simp
  have ek : k0.val = k.val := by rw [hk]; simp
  rw [all_some (x := (bytes id.val, b.val, k.val, sent')) (s' := s4)
    (by simp only [parse_bind, et, e1, e2, e3, e4, eb, ek, Option.bind_eq_bind, Option.bind_some]; rfl)]
  refine Runs.step (spec_mono (done_spec l4) ?_)
  rintro _ rfl
  by_cases e5 : s4 = []
  swap
  · simp only [if_neg e5, tries]
    exact Runs.ok (keep _)
  simp only [if_pos e5, tries, ok_bind, array_ne, Pool.names]
  have eid : bytes id.val = (poolOf p).id ↔ id = p.id :=
    ⟨fun e => Std.Array.ext _ _ (bytes_injective e), fun e => by rw [e]; rfl⟩
  by_cases c1 : id = p.id
  swap
  · rw [need_neg (fun c => c1 (eid.1 c.1)), err_bind, if_pos (by simp [c1])]
    exact Runs.ok (keep _)
  rw [if_neg (by simp [c1])]
  by_cases c2 : b.val < p.blocks.val
  swap
  · rw [need_neg (fun c => c2 c.2), err_bind, if_pos (by simpa using c2)]
    exact Runs.ok (keep _)
  rw [need_pos ⟨eid.2 c1, c2⟩, ok_bind, if_neg (by simpa using c2)]
  by_cases c3 : k.val < g.per_block.val
  swap
  · rw [need_neg (p := k.val < (setting g).perBlock) c3, err_bind, if_pos (by simpa using c3)]
    exact Runs.ok (keep _)
  rw [need_pos (p := k.val < (setting g).perBlock) c3, ok_bind, if_neg (by simpa using c3)]
  have n0 : p.state.val.length = p.blocks.val := by simpa [poolOf] using G.each.2.2
  refine Runs.step ?_; step as ⟨x, hx⟩
  have ex : (poolOf p).state[b.val]! = blockOf x := by rw [hx]; exact Rules.map_get _ (by omega)
  have gx := G.state b.val c2
  have wx : BlockWords x := hx ▸ h.words.state _ (List.getElem_mem _)
  rw [ex] at gx ⊢
  rcases x with _ | _ | ⟨drawn, bd⟩ | _ | _
  case Bound =>
    simp only [blockOf, alloc.vec.Vec.is_empty, bind_tc_ok]
    obtain ⟨live, dr, -, sc⟩ := gx
    by_cases c4 : bd.picks.val = []
    · rw [need_neg (by simp [boundOf, c4]), err_bind, if_neg (by simp [c4])]
      exact Runs.ok (keep _)
    have c5 : (boundOf bd).picks ≠ [] := by simpa [boundOf] using c4
    rw [need_pos c5, ok_bind, if_pos (by simpa using c4)]
    refine Runs.step ?_; step as ⟨xb, hx3, hback⟩
    obtain ⟨x3, back⟩ := xb
    dsimp only at hx3 hback
    obtain rfl : x3 = .Bound drawn bd := by rw [hx3, hx]
    simp only [tries]
    have nd : drawn.val.length = g.per_block.val := by simpa [drawnOf, setting] using dr.1
    refine Runs.step ?_; step as ⟨d, hd⟩
    have ed : (drawnOf drawn.val)[k.val]! = (latentOf d.latent, nonceOf d.nonce) := by rw [hd]; exact Rules.map_get _ (by omega)
    have md : (latentOf d.latent, nonceOf d.nonce) ∈ drawnOf drawn.val :=
      List.mem_map_of_mem (f := fun x : session.Drawn => (latentOf x.latent, nonceOf x.nonce)) (hd ▸ List.getElem_mem _)
    have hv : (back .Used).val = p.state.val.set b.val .Used := by rw [hback]; simp
    have run := open_leaf_runs S h b k d.latent.rho bd sent.deref seed c2 c3 (S.shaped.radius _ (dr.2 _ md).1).2 live
      (sc.resolve_left c5) wx (by rw [deref_val]; exact hsent.1)
      (by have := elements_length e4; have := hsent.length; simp at *; omega)
    rw [deref_val, hsent.2] at run
    refine (?_ : Runs _ (Run.keep _ (_ >>= _)) _)
    rw [Run.keep, run_bind, ed, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
    refine Runs.bind run ?_
    intro made y _ hy
    have wv := words_put h.words b .Used _ hv trivial
    have hw1 := wipe_spec hw g { p with state := back .Used } b wv
      (by have : p.block_seeds.val.val.length = p.blocks.val := by simpa [poolOf, strs] using G.each.1
          exact lt_of_lt_of_eq c2 this.symm)
      (by have : p.coins.val.length = p.blocks.val * g.per_block.val := by simpa [poolOf, setting] using G.attempts.1
          simp only [alloc.vec.Vec.length, this]; exact Nat.mul_le_mul_right _ c2)
      (by simpa [poolOf] using G.attempts.2.1) (by simpa [poolOf, owned] using G.attempts.2.2)
    refine Runs.step (spec_mono hw1 ?_)
    rintro p1 ⟨e6, w1, e7⟩
    rw [put_used p b .Used _ hv] at e6
    rcases made with ⟨out, links⟩ | e <;> rcases y with e' | y
    · exact hy.elim
    · obtain ⟨y1, y2, y3⟩ := hy
      simp only [tries]
      refine Runs.some ?_
      step as ⟨d1, _, hd1, _⟩
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.new, tries]
      have n1 : p1.state.val.length = p.blocks.val := by rw [e7]; simp [hv, n0]
      step as ⟨_, back1, _, hback1⟩
      have hv1 : (back1 (.Proved ⟨d1.nonce.y⟩ links bd k sent)).val = p1.state.val.set b.val (.Proved ⟨d1.nonce.y⟩ links bd k sent) := by
        rw [hback1]; simp
      refine ⟨congrArg Except.ok y1, ?_, words_put w1 b _ _ hv1 ⟨y3, wx, hsent.1⟩⟩
      rw [put_used p1 b _ _ hv1, e6, wipe_put, hd1, ← hd]
      simp only [blockOf, y2, hsent.2, nonceOf]
    · simp only [tries]
      exact Runs.ok ⟨congrArg Except.error hy, e6, w1⟩
    · exact hy.elim
  all_goals
    simp only [blockOf, bind_tc_ok, Bool.false_eq_true, if_false]
    exact Runs.ok (keep _)

end Refine.Glaze
