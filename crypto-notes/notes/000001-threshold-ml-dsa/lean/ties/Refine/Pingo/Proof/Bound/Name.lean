import Refine.Pingo.Proof.Bound.Answer
/-! # Name -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family}

theorem needs (c : Prop) (e) : Yields (need c e) fun _ => c := fun s r h => by
  rw [run_need] at h; split at h
  · assumption
  · cases h
/-- Name of the plain form reads its fresh bytes for the reply alone, and it takes requests of one length. -/
theorem opens_swap (K : Signer Γ) (most f g s) : (Pingo.opens K most g s).run = (Pingo.opens K most f s).run.map (Except.map fun y =>
    (let x := read (stream cshake "pingo/fresh" [g]) 0 32; (x, y.1.2.1, .named s x), y.2)) := by
  simp only [Pingo.opens, run_bind, run_get, run_take, run_num, run_done, run_need, run_pure, Option.bind_eq_bind, Option.bind_some]
  repeat' first | rfl | contradiction | split
theorem opens_length (K : Signer Γ) (most f s y) (h : (Pingo.opens K most f s).run = some (.ok y)) : s.length = 2 * Γ.row.T + 4 := by
  rw [Pingo.opens, run_bind, run_get, Option.bind_eq_bind, Option.bind_some] at h
  dsimp only at h
  refine (show Yields _ fun _ => s.length = 2 * Γ.row.T + 4 from ?_) _ _ h
  refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then (needs _ _) fun _ g => .pure ?_
  rw [g.1]; simp [request, two_length, List.length_flatMap, mul_comm, Function.comp_def]

theorem name_step [Keys] [Kind] (hw : Words64) (key : key.bound.Key) (hf : key.form = if Kind.late then .Late else .Bound) {K : Signer Γ} (hk : IsKey key.inner.val K) (O live)
    (request : Slice U8) (most : engine.Layout) (fresh) : Runs (session.bound.Pool.name key request most fresh)
      (opens K (most.blocks.val, most.attempts.val) (bytes key.build.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ (0 < y.1.2.1.1 * y.1.2.1.2 ∧ y.1.2.1.1 * y.1.2.1.2 ≤ 2 ^ 16 ∧ y.1.2.1.1 < 2 ^ 16 ∧ y.1.2.1.2 < 2 ^ 16) ∧
        Stands { K with blocks := y.1.2.1.1, size := y.1.2.1.2 } O live key.inner.val r.1 y.1.2.2) := by
  have f := row_facts hk.row.1
  unfold session.bound.Pool.name opens
  simp only [run_bind, run_get, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length]
  refine Runs.step (spec_mono (split_spec request) fun o ho => ?_)
  rcases o with _ | ⟨head, _⟩
  · rw [if_neg (by have : request.val.length < 32 := ho; omega)]
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]; exact Runs.ok rfl
  obtain ⟨o1, o2, -⟩ := ho
  dsimp only at o2
  rw [if_pos o1, ← bytes_take, ← o2]
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreCloneClone.clone, arc_deref]
  have run := Pingo.name_step (laws hw) hw key.inner hk O live head most (Std.Array.repeat 64#usize 0#u8)
  have sw := opens_swap K (most.blocks.val, most.attempts.val) (bytes (Std.Array.repeat 64#usize 0#u8).val) [] (bytes head.val)
  have e (s : Bytes) : ExceptT.run ((fun r => (r.1, s)) <$> Pingo.opens K (most.blocks.val, most.attempts.val) [] (bytes head.val)) =
      (Pingo.opens K (most.blocks.val, most.attempts.val) [] (bytes head.val)).run.map (Except.map fun r => (r.1, s)) := by
    rw [ExceptT.run_map]; rfl
  rw [e, sw, Option.map_map, Option.bind_map]
  refine Runs.bind run ?_
  rintro (⟨pl, _⟩ | a) (a' | y) hy g <;> first | exact g.elim | skip
  swap
  · cases (show a = a' from g)
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨-, g1, g2, g3, -⟩ := g
  have ln := opens_length _ _ _ _ _ hy
  refine Runs.some ?_
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, lift]
  have l1 := get_of_map hk.pairs
  have l2 := get_of_map hk.set.1
  have pj := hk.set.2
  have jT := K.j.2
  step as ⟨own, h1⟩
  step as ⟨party, h2⟩
  step as ⟨a, h3⟩
  refine spec_bind (bytes_spec (laws hw) _ (named' "pingo/fresh" (by simp)) _ (by simp)) fun z hz => ?_
  have e1 : bytes own.val = K.pair K.j := by rw [h1, ← l1.2 K.j (by omega)]; simp [pj]
  have e2 : party.val = K.party K.j := by rw [h2, ← l2.2 K.j (by omega)]; simp [pj]
  have ez : bytes z.val = read (stream cshake "pingo/fresh" [K.pair K.j, two (K.party K.j), bytes key.build.val, bytes fresh.val]) 0 32 := by
    rw [hz]; simp [Rust.parts, e1, h3, e2]
  simp only [ct.open, bind_tc_ok, to_vec_eq, hf, pingo.key.bound.Form.Insts.CoreCmpPartialEqForm.eq, spec_ok]
  refine ⟨by simpa using ez, g1.1, g1.2.1, g1.2.2.1, g1.2.2.2, ⟨g2, g3, rfl, ez, ?_⟩, by
    cases Kind.late
    · exact decide_eq_false fun e => by
        have := congrArg IScalar.val e
        simp [read_discriminant, pingo.key.bound.Form.read_discriminant] at this
    · exact decide_eq_true rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rw [bytes_length, o2, List.length_take] at ln
  show (bytes request.val).length < _
  rw [bytes_length]; omega

end Bound
end Refine.Pingo
