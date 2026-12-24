import Refine.GlazeLasting.Statement.Strings
import Refine.GlazeJoined.Proof.Blocks
import Refine.GlazeJoined.Proof.Base.Trees
import Refine.GlazeJoined.Proof.Base.Toss
import Refine.GlazeJoined.Proof.Base.Pack
/-! # The strings that signers and the coordinator both form -/
noncomputable section
namespace Refine.GlazeLasting.Strings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Runs Words64 Holds Canon cshake fp fourOf text two four Named draw_new_spec two_bytes draws drawF)
open GlazeJoined (Words Digest Padded cut wire_digest_spec four_bytes)
open GlazeLasting.Relation (Short leafOf LeafOk)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs

theorem short_val : strings.SHORT.val = 48 := by simp [strings.SHORT]
theorem short_fits : 1 ≤ strings.SHORT.val ∧ strings.SHORT.val ≤ 64 := by rw [short_val]; omega
theorem named (l : String) (h : l ∈ ["glaze-joined/toss-commit", "glaze-joined/toss", "glaze-lasting/link", "glaze-lasting/content", "glaze-lasting/first-view",
    "glaze-lasting/second-view", "glaze-lasting/tossed-lanes", "glaze-lasting/label", "glaze-lasting/positions"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

/-! ## Calls whose code is that of glaze-joined at 48 bytes -/
theorem fixed_eq : strings.fixed = glaze_joined.blocks.fixed := rfl
theorem pre_loop_eq : strings.pre_loop = glaze_joined.blocks.pre_loop := rfl
theorem shorts_eq : strings.shorts = glaze_joined.blocks.shorts strings.SHORT := rfl
theorem packed_eq : strings.packed = glaze_joined.blocks.packed strings.SHORT := rfl
theorem depth_eq : strings.depth = glaze_joined.blocks.depth := rfl
theorem root_and_path_eq : strings.root_and_path = glaze_joined.blocks.root_and_path strings.SHORT := rfl
theorem climb_eq : strings.climb = glaze_joined.blocks.climb strings.SHORT := rfl
theorem node_eq : strings.node = glaze_joined.blocks.node strings.SHORT := rfl
theorem verified_eq : strings.verified = glaze_joined.blocks.verified := rfl
theorem front_eq : Glaze.Argument.used strings.SHORT.val = front := by rw [short_val]; rfl

theorem runs_map {α β γ : Type} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun a y => R a (g y)) : Runs x (s.map g) R := by
  unfold Glaze.Runs at *
  cases s <;> exact h
theorem pre_holds (f : glaze.latent.Fixed) (e : Fp) (mu : Std.Array Fp 4#usize) (h1 : f.a.length = 257) (h2 : ∀ v ∈ f.a.val, |v.val| < 2 ^ 31)
    (h3 : f.j.val < 256) (h4 : f.j2.val < 256) (hw : Words (e :: mu.val)) :
    strings.pre f e mu ⦃ r => leafOf r = ⟨ints f.a.val, (f.j.val, f.j2.val), fp e, fourOf mu⟩ ∧ LeafOk r ⦄ := by
  have h1 : f.a.val.length = 257 := h1
  have loop : strings.pre_loop ⟨0#usize, 257#usize⟩ f (Array.repeat 257#usize 0#i32) ⦃ r => r.1 = f ∧ ints r.2.val = ints f.a.val ⦄ := by
    unfold strings.pre_loop
    refine index_loop _ (fun k (v : Std.Array I32 257#usize) => ints (v.val.take k) = ints (f.a.val.take k)) _ _ _ _ (by simp) (by simp [ints]) ?_ ?_
    · intro t it it' v ht g hv
      have ht : t.val < 257 := ht
      simp only [strings.pre_loop.body, g, bind_tc_ok]
      step as ⟨y, ey⟩; step as ⟨z, ez⟩; step as ⟨w, ew⟩
      have b := h2 y (ey ▸ List.getElem_mem _)
      rw [abs_lt] at b
      have ez' : z.val = y.val := by
        rw [ez, IScalar.cast_val_eq, Int.bmod_def]
        simp only [IScalarTy.I32_numBits_eq, IScalarTy.I64_numBits_eq, show min 32 64 = 32 from rfl]; split_ifs <;> omega
      refine ⟨_, rfl, ?_⟩
      rw [ew, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by simpa using ht),
        List.take_succ_eq_append_getElem (by omega), ← ey]
      simp only [ints, List.map_append] at hv ⊢
      rw [hv]; simp [ez']
    · intro it it' v g hv
      simp only [strings.pre_loop.body, g, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [h1])] at hv⟩
  unfold strings.pre
  step with loop as ⟨g, v, hf, hv⟩
  subst hf
  step as ⟨u, eu⟩; step as ⟨u', eu'⟩
  refine ⟨?_, hw⟩
  simp only [leafOf, hv, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [show u.val = g.j.val by scalar_tac, show u'.val = g.j2.val by scalar_tac]
theorem shorts_holds (b : Slice U8) : strings.shorts b ⦃ r => List.Forall₂ Short r.val (cut 48 (b.length / 48) (bytes b.val)) ⦄ := by
  rw [shorts_eq]
  refine spec_mono (GlazeJoined.shorts_spec _ short_fits b) fun r h => ?_
  rw [short_val] at h
  refine List.forall₂_iff_get.2 ⟨h.length_eq, fun i l1 l2 => ⟨(List.forall₂_iff_get.1 h).2 i l1 l2, ?_⟩⟩
  have : i < b.length / 48 := by simpa [cut] using l2
  simp only [List.get_eq_getElem, cut, List.getElem_map, List.getElem_range, List.length_take, List.length_drop, bytes_length]
  simp only [Slice.length] at this
  omega
theorem lambda_holds (t : Digest) (a : Usize) : Runs (strings.lambda t a) (lambda cshake (bytes t.val) a.val) fun r y => fourOf r = y ∧ Words r.val := by
  unfold strings.lambda strings.lambda_loop
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, four_bytes] at hd
  rw [lambda, GlazeJoined.drawF_eq]
  generalize Glaze.stream cshake _ _ = f at hd
  refine runs_map (Runs.draws_loop _ _ (fun xs j (s : glaze.draw.Draw × Std.Array Fp 4#usize) => Gives s.1 f j ∧ Holds (s.2.val.take xs.length) xs)
    (fun (r : Std.Array Fp 4#usize) y => fourOf r = four y.1 ∧ Words r.val) 4#usize _ 0 ⟨hd, by simp [Holds]⟩ ?_ ?_)
  · rintro k it it' ⟨s, o⟩ xs j hk e hx ⟨h1, h3⟩
    dsimp only at h1 h3
    have hk : k.val < 4 := hk
    simp only [strings.lambda_loop.body, e, bind_tc_ok]
    rw [← Option.bind_fun_some (GlazeJoined.oneF f j)]
    refine GlazeJoined.one_runs s h1 _ _ _ fun x d1 j1 c g => ?_
    refine Runs.step ?_; step as ⟨b, hb⟩
    refine Runs.ok ⟨_, rfl, g, ?_⟩
    rw [List.length_append, List.length_singleton, hx, hb, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
      List.getElem?_set_self (by simpa using hk), ← hx]
    exact ⟨fun w m => (List.mem_append.1 m).elim (h3.1 w) fun m => by simpa [List.mem_singleton.1 m] using c, by rw [List.map_append, h3.2]; rfl⟩
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨h1, h3⟩
    simp only [strings.lambda_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [hx])] at h3
    exact ⟨_, rfl, by rw [fourOf, h3.2], h3.1⟩
theorem numbers_spec (set : Slice Usize) (h : set.length < 2 ^ 30) (v : alloc.vec.Vec U8) (hv : v.val = []) :
    strings.content_loop ⟨0#usize, set.len⟩ set v ⦃ r => text r = (nats set.val).flatMap two ∧ r.val.length = 2 * set.val.length ⦄ := by
  unfold strings.content_loop
  have := @usize_big
  refine index_loop _ (fun k r => text r = ((nats set.val).take k).flatMap two ∧ r.val.length = 2 * k) _ _ _ _ (by simp) (by simp [text, hv]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < set.val.length := by simpa using hi
    have h : set.val.length < 2 ^ 30 := h
    simp only [strings.content_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_, by rw [ew, List.length_append, h2]; simp; omega⟩
    rw [text, ew, bytes_append, ← text, h1, to_slice_val, two_bytes, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ex]
    simp [nats]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [strings.content_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1, by simpa using h2⟩

theorem claim : Claim := fun w64 => {
  fixed := fun c seed k h => fixed_eq ▸ GlazeJoined.fixed_runs w64 c h seed k
  pre := pre_holds
  shorts := shorts_holds
  packed := fun x h => packed_eq ▸ spec_mono (GlazeJoined.packed_spec _ short_fits w64 x h) fun _ h => front_eq ▸ h.1
  depth := fun n h => depth_eq ▸ GlazeJoined.depth_spec w64 n (by omega)
  rootAndPath := fun c x i hc h1 h2 => by
    have := GlazeJoined.root_and_path_spec _ short_fits c hc w64 x i ⟨h1, h2⟩
    rw [front_eq, short_val] at this
    exact root_and_path_eq ▸ spec_mono this fun ⟨_, _⟩ h => h
  climb := fun c leaf i p hc => by
    have := GlazeJoined.climb_spec _ short_fits c hc leaf i p
    rw [front_eq, short_val] at this
    exact climb_eq ▸ this
  node := fun c b r hc => by
    have := GlazeJoined.node_spec _ short_fits c hc b r
    rw [front_eq, short_val] at this
    exact node_eq ▸ spec_mono this fun _ h => ⟨h, Glaze.Argument.read_length ..⟩
  verified := fun place size t h1 h2 h3 h4 => verified_eq ▸ GlazeJoined.verified_spec place size t ⟨h1, h3, by omega, by omega⟩
  tossCommit := fun sid i x h => by
    unfold strings.toss_commit
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
    simpa only [tossCommit, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes] using hr
  tossSeed := fun g n d x h1 h2 => by
    unfold strings.toss_seed
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
    simpa only [tossSeed, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] using hr
  lambda := lambda_holds
  content := fun sid t b set mu d h => by
    unfold strings.content
    have := @usize_big
    have h' : set.len.val < 2 ^ 30 := by simpa using h
    step as ⟨n, hn⟩
    step with numbers_spec set h _ (with_capacity_val n) as ⟨v, v1, v2⟩
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp [v2]; scalar_tac)) fun r hr => ?_
    simpa only [content, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, four_bytes, deref_val, show bytes v.val = _ from v1] using hr
  firstView := fun c l k g x v hv h => by
    unfold strings.first_view
    simp only [lift, bind_tc_ok]
    step with GlazeJoined.put_fps_spec x v hv (by omega) as ⟨p, p1, p2⟩
    have lv : v.length < 2 ^ 16 := by rw [← hv.length]; exact h
    have p2 : p.val.length = (44 * v.length + 7) / 8 := p2
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp [p2]; omega)) fun r hr => ?_
    simpa only [firstView, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes, deref_val, show bytes p.val = _ from p1] using hr
  secondView := fun f a b c h1 h2 h3 => by
    unfold strings.second_view
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
    simpa only [secondView, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] using hr
  tossedLanes := fun sid b v x h => by
    unfold strings.tossed_lanes
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
    simpa only [tossedLanes, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, four_bytes] using hr
  label := fun v => by
    unfold strings.label
    simp only [lift, bind_tc_ok]
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp)) fun r hr => ?_
    simpa only [label, parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] using hr }

end Refine.GlazeLasting.Strings
