import Refine.MoulinMajorityFull.Proof.PartyParts
import Refine.MoulinMajorityFull.Proof.TaskRead
open Common MoulinMajority
open _root_.Rust moulin_majority_full.task
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
open Refine.MoulinMajorityFull.Early (span_loop stepsSize)
section
variable {b : Slice U8} {l : Slice hash.Span} {more : List Bytes} (tries : U8) (roster : Array U8 64#usize)
theorem key_generation_norm {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [1], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.key_generation tries roster b l ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [1], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ MoulinMajority.counted a.parties = p4 ∧ [] = p5 ∧ [] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, -, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    obtain ⟨rfl, rfl, rfl⟩ : x = none ∧ y = none ∧ z = none := by simpa using c
    exact ⟨h, by simpa using e⟩
  unfold task.Task.key_generation
  dsimp only
  split
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain rfl : more = [] := List.length_eq_zero_iff.1 (by ((try simp only [Code.nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => ?_
  step as ⟨e, he⟩
  split
  swap
  · exact (spec_ok _).2 (fun _ h => by cases h)
  next yes =>
  obtain rfl : p5 = [] := by rw [← e5, show s5.val = [] by simpa [yes] using he]; rfl
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => spec_bind (rising_spec s4) fun o ho => ?_
  rw [e4] at ho
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain ⟨hs, rfl⟩ := risingIn_eq_some.1 ho.symm
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (fun _ h _ => by cases h; exact ⟨rfl, by simp [alloc.vec.Vec.len]⟩)
theorem batch_norm {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [2], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.batch tries roster b l ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [2], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ MoulinMajority.counted a.parties = p4 ∧ p5.length = 64 ∧ ∃ y, y.length = 64 ∧ [y] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, long, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    cases x <;> cases y <;> cases z <;> simp at c long e
    exact ⟨h, e.1, e.2.1 ▸ long.1, _, long.2, e.2.2⟩
  unfold task.Task.batch
  dsimp only
  split
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain ⟨p6, rfl⟩ := List.length_eq_one_iff.1 (show more.length = 1 by ((try simp only [Code.nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => spec_bind (rising_spec s4) fun o ho => ?_
  rw [e4] at ho
  rcases o with _ | v <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain ⟨hs, rfl⟩ := risingIn_eq_some.1 ho.symm
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (digest_spec s5) fun o h5 => ?_
  rcases o with _ | x <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  refine part_bind hp _ (by simp) fun s6 (e6 : _ = p6) => spec_bind (digest_spec s6) fun o h6 => ?_
  rcases o with _ | y <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (fun _ h _ => by cases h; exact ⟨rfl, by simp [alloc.vec.Vec.len]⟩)
theorem resharing_norm {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [3], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    Task.resharing tries roster b l ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := by
  have ll := hp.length
  have known : ∀ a : Asked, a.Fits → a.parts = [version, [3], [Rust.byte tries], bytes roster.val, p4, p5] ++ more →
      Rising a.parties ∧ widened a.parties = p4 ∧ p5.length = 64 ∧ ∃ y z, y.length = 64 ∧ z.length = 64 ∧ [y, z] = more := by
    rintro ⟨k, t, r, s, x, y, z, q⟩ ⟨-, h, long, c, hq⟩ e
    simp only [Asked.parts, List.cons_append, List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, -, -, e⟩ := e
    obtain rfl : q = none := by simpa using hq
    cases x <;> cases y <;> cases z <;> simp at c long e
    exact ⟨h, e.1, e.2.1 ▸ long.1, _, _, long.2.1, long.2.2, e.2.2⟩
  unfold Task.resharing
  dsimp only
  split
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain ⟨p6, p7, rfl⟩ := List.length_eq_two.1 (show more.length = 2 by ((try simp only [Code.nums] at *) <;> omega))
  refine part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => wide_bind s4 (fun no => ?_) fun v hs e => ?_
  · exact (spec_ok _).2 (fun _ h => by cases h)
  refine part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (digest_spec s5) fun o h5 => ?_
  rcases o with _ | x <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  refine part_bind hp _ (by simp) fun s6 (e6 : _ = p6) => spec_bind (digest_spec s6) fun o h6 => ?_
  rcases o with _ | y <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  refine part_bind hp _ (by simp) fun s7 (e7 : _ = p7) => spec_bind (digest_spec s7) fun o h7 => ?_
  rcases o with _ | z <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 (fun _ h _ => by cases h; exact ⟨rfl, by simp [alloc.vec.Vec.len]⟩)
theorem packed_norm' {p4 p5} (hp : Parts (bytes b.val) l.val ([version, [4], [Rust.byte tries], bytes roster.val, p4, p5] ++ more)) :
    task.Task.packed tries roster b l ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ :=
  spec_mono (Code.packed_spec tries roster hp) fun o h t ht hk => by
    subst ht
    have e := h.2
    simp only [Asked.parts, asked, List.cons_append, List.cons.injEq] at e
    exact absurd (by cases hkk : t.kind <;> simp_all [kindNo]) hk
end

theorem task_read_norm' (b : Slice U8) : task.Task.read b ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := by
  have short : ∀ a : Asked, a.Fits → ShortParts a.parts := fun a h p hp => ((Asked.parts_le h).2 p hp).trans_lt (by decide)
  unfold task.Task.read
  step as ⟨o, ho⟩
  rcases o with _ | l <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact (spec_ok _).2 (fun _ h => by cases h)
  obtain ⟨p, hp, hs, -, he⟩ := ho
  have ll := hp.length
  have fail : ∀ _x : Prop, (ok none : Result (Option task.Task)) ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ :=
    fun _ => (spec_ok _).2 (fun _ h => by cases h)
  split
  · exact fail True
  obtain ⟨p0, p1, p2, p3, p4, p5, more, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 more, p = [p0, p1, p2, p3, p4, p5] ++ more := by
    match p, (show 6 ≤ p.length by ((try simp only [Code.nums] at *) <;> omega)) with
    | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  have known : ∀ a : Asked, a.parts = [p0, p1, p2, p3, p4, p5] ++ more → version = p0 ∧ [a.kind] = p1 ∧ [a.attempts] = p2 ∧ a.committee = p3 :=
    fun a e => by
      simp only [Asked.parts, List.cons_append, List.cons.injEq] at e
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩
  refine vec_part_bind hp _ (by simp) fun s0 (e0 : _ = p0) => ?_
  rw [shared_ne, bind_tc_ok, vb_version, e0]
  split
  · next ne => exact fail True
  next v0 =>
  obtain rfl : p0 = version := by simpa using v0
  refine vec_part_bind hp _ (by simp) fun s1 (e1 : _ = p1) => spec_bind (byte_spec s1) fun o h1 => ?_
  rcases o with _ | k <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail True
  refine vec_part_bind hp _ (by simp) fun s2 (e2 : _ = p2) => spec_bind (byte_spec s2) fun o h2 => ?_
  rcases o with _ | t <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail True
  refine vec_part_bind hp _ (by simp) fun s3 (e3 : _ = p3) => spec_bind (digest_spec s3) fun o h3 => ?_
  rcases o with _ | r <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail True
  obtain rfl : p1 = [Rust.byte k] := e1.symm.trans h1
  obtain rfl : p2 = [Rust.byte t] := e2.symm.trans h2
  obtain rfl : p3 = bytes r.val := e3.symm.trans (congrArg bytes (show r.val = _ from h3).symm)
  rw [← Code.deref_val l] at hp
  split
  · exact key_generation_norm t r hp
  · exact batch_norm t r hp
  · exact resharing_norm t r hp
  · exact packed_norm' t r hp
  · exact fail True
theorem task_read_normal (b : Slice U8) : task.Task.read b ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := task_read_norm' b
end Refine.MoulinMajorityFull
