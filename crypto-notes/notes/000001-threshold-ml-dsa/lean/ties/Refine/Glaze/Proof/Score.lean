import Refine.Glaze.Proof.Score.Loop
/-! # Score -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rules
theorem score_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (seed : Seed) :
    Runs (p.score g K 0#i64 msg seed) (Run.keep (poolOf p) ((poolOf p).score O (setting g) (keyOf K) (bytes msg.val) (bytes seed.val))) (Gave text) := by
  have hw := S.words
  have hmax := hw.max
  have G := h.good
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have keep (e : session.Abort) : Gave text (.Err e, p) (.error (abort e), poolOf p) := ⟨rfl, rfl, h.words⟩
  have lt : p.set.val.length < 2 ^ 16 := by simpa [poolOf] using G.set.2.2.1
  have et : (poolOf p).set.length = p.set.len.val := by simp [poolOf]
  unfold session.Pool.score Pool.score Run.keep
  refine Runs.step (spec_mono (reader_new_spec msg hm) ?_)
  rintro r ⟨-, -, hr⟩
  refine Runs.step (spec_mono (array_spec hr 32#usize) ?_)
  rintro ⟨r1, r2⟩ h1
  rcases parsed_cases h1 with ⟨e1, rfl⟩ | ⟨_, s1, id, e1, rfl, rfl, l1⟩
  · rw [all_none (by rw [parse_bind, show (Parse.take 32).run _ = none from e1]; rfl), run_err]
    simp only [tries]
    exact Runs.ok (keep _)
  replace e1 : (Parse.take 32).run _ = _ := e1
  simp only [tries]
  refine Runs.step (spec_mono (u16_spec l1) ?_)
  rintro ⟨r3, r4⟩ h2
  rcases parsed_cases h2 with ⟨e2, rfl⟩ | ⟨_, s2, b0, e2, rfl, rfl, l2⟩
  · rw [all_none (by simp only [parse_bind, e1, e2, Option.bind_eq_bind, Option.bind_some, Option.bind_none]), run_err]
    simp only [tries]
    exact Runs.ok (keep _)
  simp only [tries]
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step (spec_mono (arrays_spec hw l2 32#usize p.set.len (by simp; omega)) ?_)
  rintro ⟨r5, r6⟩ h3
  rcases parsed_cases h3 with ⟨e3, rfl⟩ | ⟨_, s3, seeds, e3, rfl, rfl, l3⟩
  · replace e3 : (Parse.many 32 _).run _ = _ := e3
    rw [all_none (by simp only [parse_bind, et, e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.bind_none]), run_err]
    simp only [tries]
    exact Runs.ok (keep _)
  replace e3 : (Parse.many 32 _).run _ = _ := e3
  simp only [tries]
  have eb : b0.val = b.val := by rw [hb]; simp
  rw [all_some (x := (bytes id.val, b.val, strs seeds.val)) (s' := s3)
    (by simp only [parse_bind, et, e1, e2, e3, eb, Option.bind_eq_bind, Option.bind_some]; rfl)]
  refine Runs.step (spec_mono (done_spec l3) ?_)
  rintro _ rfl
  by_cases e5 : s3 = []
  swap
  · simp only [if_neg e5, tries, run_err]
    exact Runs.ok (keep _)
  simp only [if_pos e5, tries, run_ok, array_ne, Pool.names]
  have eid : bytes id.val = (poolOf p).id ↔ id = p.id :=
    ⟨fun e => Std.Array.ext _ _ (bytes_injective e), fun e => by rw [e]; rfl⟩
  by_cases c1 : id = p.id
  swap
  · rw [need_neg (fun c => c1 (eid.1 c.1)), run_err, if_pos (by simp [c1])]
    exact Runs.ok (keep _)
  rw [if_neg (by simp [c1])]
  by_cases c2 : b.val < p.blocks.val
  swap
  · rw [need_neg (fun c => c2 c.2), run_err, if_pos (by simpa using c2)]
    exact Runs.ok (keep _)
  rw [need_pos ⟨eid.2 c1, c2⟩, run_ok, if_neg (by simpa using c2), eid.2 c1]
  have n0 : p.state.val.length = p.blocks.val := by simpa [poolOf] using G.each.2.2
  refine Runs.step ?_; step as ⟨x, hx⟩
  have ex : (poolOf p).state[b.val]! = blockOf x := by rw [hx]; exact Rules.map_get _ (by omega)
  have gx := G.state b.val c2
  rw [ex] at gx ⊢
  rcases x with _ | _ | ⟨drawn, bd⟩ | _ | _
  case Bound =>
    obtain ⟨-, dr, ⟨bo, -⟩, -⟩ := gx
    simp only [blockOf, session.Pool.scores, alloc.vec.Vec.is_empty, tries]
    by_cases c4 : bd.picks.val = []
    swap
    · rw [need_neg (by simpa [boundOf] using c4), run_err, if_neg (by simpa using c4)]
      simp only [tries]
      exact Runs.ok (keep _)
    rw [need_pos (by simp [boundOf, c4]), run_ok, if_pos (by simp [c4]), S.computes.H]
    simp only [bind_assoc]
    have ls : seeds.val.length = p.set.val.length := by simpa [strs] using (many_length e3).1
    have op := opened_spec S p b bd seeds.deref lt (by simpa [boundOf, poolOf, strs] using bo) (by simpa using ls)
    rw [deref_val] at op
    refine Runs.step (spec_mono op ?_)
    generalize (poolOf p).opens _ _ = u
    generalize openSums cshake _ _ _ _ _ _ = w
    rintro (opened | e) hr
    swap
    · simp only [tries]
      rcases u with e' | _
      · rw [run_err]; exact Runs.ok ⟨congrArg Except.error hr, rfl, h.words⟩
      · rcases w with _ | w
        · exact Runs.ok ⟨congrArg Except.error hr, rfl, h.words⟩
        · exact hr.elim
    rcases u with e' | _
    · exact hr.elim
    rcases w with _ | w
    · exact hr.elim
    obtain ⟨rfl, o1, o2⟩ := hr
    simp only [tries, orElse, Option.elim, run_ok, bind_assoc]
    refine Runs.step (spec_mono (steer_all_spec S bd.mu opened.deref p.set.len (by simpa using lt) (by simpa using o1)
      (by simpa using o2)) fun ps y3 => ?_)
    rw [deref_val, vec_len_val] at y3
    refine Runs.step ?_; step as ⟨i, hi⟩
    refine Runs.step ?_; step as ⟨me, hme⟩
    refine Runs.step ?_; step as ⟨t0, ht0⟩
    refine Runs.step ?_; step as ⟨t1, ht1⟩
    refine Runs.step ?_; step as ⟨t2, ht2⟩
    refine Runs.step ?_; step as ⟨i1, hi1⟩
    refine Runs.step ?_; step as ⟨a, ha⟩
    refine Runs.step ?_; step as ⟨t3, ht3⟩
    refine Runs.step ?_; step as ⟨t4, ht4⟩
    have v4 : t4.val = [t0, t1, t2, t3] := by rw [ht4]; simp
    refine Runs.step (spec_mono (draw_new_spec (named "glaze/score" (by simp)) t4 (by
      rw [v4, ht0, ht1, ht2, ht3]; simp)) fun d hd => ?_)
    have ep : parts t4.val = [bytes seed.val, (poolOf p).id, two (keyOf K).id, two b.val] := by
      rw [v4, ht0, ht1, ht2, ht3]
      simp only [parts, List.map_cons, List.map_nil, to_slice_val, two_cast _ _ _ hi hme, two_cast _ _ _ hi1 ha]; rfl
    rw [ep] at hd
    have c6 : p.coins.val.length = p.blocks.val * g.per_block.val := by simpa [poolOf, setting] using G.attempts.1
    have run := scores_loop_runs S p.coins b drawn.deref ps d hd (lt_trans c2 G.blocks.2.1)
      (c6 ▸ Nat.mul_le_mul_right _ c2) h.words.coins (by rw [deref_val]; exact dr) y3 (by simpa using o1) fun x hx => by
        obtain ⟨z, -, hz⟩ := List.mem_map.1 hx
        exact S.shaped.steer _ _ _ x hz
    rw [deref_val] at run
    rw [run_bind, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, show (poolOf p).set.length = p.set.val.length by simp [poolOf]]
    refine Runs.bind run ?_
    rintro ⟨xs, fit⟩ (e | ⟨ys, j⟩) - hy
    · obtain ⟨rfl, rfl⟩ : fit = false ∧ e = .nobody := hy
      simp only [tries, Bool.false_eq_true, if_false]
      exact Runs.ok (keep _)
    obtain ⟨rfl, y1, y2⟩ : fit = true ∧ Holds xs.val ys ∧ xs.val.length = g.per_block.val := hy
    simp only [tries, if_true]
    refine Runs.some ?_
    have fb : session.FP_BYTES.val = 6 := by simp [session.FP_BYTES]
    step as ⟨n, hn⟩
    step with put_fps_spec hw (alloc.vec.Vec.with_capacity U8 n) xs.deref (by rw [deref_val]; exact y1.1) (by simp; omega) as ⟨out, ho⟩
    step as ⟨x3, back, hx3, hback⟩
    obtain rfl : x3 = .Bound drawn bd := by rw [hx3, hx]
    have hv : (back (.Bound drawn { bd with picks := ps, scores := xs })).val =
        p.state.val.set b.val (.Bound drawn { bd with picks := ps, scores := xs }) := by rw [hback]; simp
    simp only [spec_ok]
    refine ⟨congrArg Except.ok ?_, ?_, words_put h.words b _ _ hv y1.1⟩
    · rw [ho, deref_val, y1.2]; rfl
    · rw [put_used p b _ _ hv]
      simp only [blockOf, boundOf, y1.2, y3]
  all_goals
    simp only [blockOf, tries]
    exact Runs.ok (keep _)

end Refine.Glaze
