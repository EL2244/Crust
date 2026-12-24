import Refine.GlazeLasting.Proof.Late
/-! # Rules for loops, places and rotations -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust GlazeLasting GlazeLasting.Late Classical
open Glaze (Runs Vec)
open GlazeLasting.Sign (Run)
open glaze_lasting.error (Abort)
attribute [local irreducible] Glaze.Runs

theorem residual (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := GlazeLasting.Late.residual T e
theorem named_statement : Glaze.Named (Rust.toStr "glaze-samples/statement") "glaze-samples/statement" :=
  ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
/-- A matrix that stretches no vector by more than 8,450 has no long row. -/
theorem short_rows {y : List ℤ} (h : ∀ a : ℕ → ℤ, ∑ t ∈ Finset.range 257, (∑ j ∈ Finset.range 257, y[257 * t + j]! * a j) ^ 2 ≤
    8450 ^ 2 * ∑ j ∈ Finset.range 257, a j ^ 2) : ∀ t < 257, ∑ i ∈ Finset.range 257, |y[257 * t + i]!| ≤ 2 ^ 19 := fun t ht => by
  have a := h fun j => Int.sign y[257 * t + j]!
  have b := Finset.single_le_sum (f := fun s => (∑ j ∈ Finset.range 257, y[257 * s + j]! * Int.sign y[257 * t + j]!) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 ht)
  have c : ∑ j ∈ Finset.range 257, Int.sign y[257 * t + j]! ^ 2 ≤ 257 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    rcases Int.sign_trichotomy y[257 * t + j]! with e | e | e <;> rw [e] <;> norm_num
  simp only [Int.mul_sign_self, Int.natCast_natAbs] at b
  exact (abs_le_of_sq_le_sq' (b := 2 ^ 19) (by nlinarith) (by norm_num)).2

theorem later_ne {place size i : ℕ} (h : place < size) (hi : i + 1 < size) : (place + 1 + i) % size ≠ place := by
  by_cases c : place + 1 + i < size
  · rw [Nat.mod_eq_of_lt c]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem verified_ne {place size T j : ℕ} (h : place < size) (hT : T ≤ size) (m : j ∈ GlazeJoined.verified place size T) : j ≠ place := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  have := List.mem_range'_1.1 hs
  by_cases c : place + size - s < size
  · rw [Nat.mod_eq_of_lt c]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem above (a b : Usize) : (UScalar.cast_fromBool .Usize (decide (a > b))).val = if b.val < a.val then 1 else 0 := by
  by_cases c : b.val < a.val
  · rw [decide_eq_true (by scalar_tac), if_pos c]; simp
  · rw [decide_eq_false (by scalar_tac), if_neg c]; simp

/-- A loop that pushes the value of each turn, and ends at the first refusal. -/
theorem each_runs {α β ι : Type} (body : Span × Vec α → Result (ControlFlow (Span × Vec α) (core.result.Result (Vec α) Abort))) (z : List ι) (f : ι → Run β)
    (R : α → β → Prop) (n : Usize) (hn : n.val = z.length)
    (hs : ∀ (i : Usize) it it' v (hi : i.val < z.length), nextOf it = ok (some i, it') → v.val.length = i.val → Runs (body (it, v)) (f z[i.val]).run fun r y =>
      match y with | .ok b => ∃ a v', r = .cont (it', v') ∧ v'.val = v.val ++ [a] ∧ R a b | .error e => r = .done (.Err e))
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done (.Ok v))) :
    Runs (loop body (⟨0#usize, n⟩, alloc.vec.Vec.new α)) (z.mapM f).run (Alike fun r y => List.Forall₂ R r.val y) := by
  have key : ∀ m (it : Span) v ys, it.end = n → it.start.val + m = z.length → v.val.length = it.start.val → List.Forall₂ R v.val ys →
      Runs (loop body (it, v)) ((z.drop it.start.val).mapM f >>= fun x => pure (ys ++ x)).run (Alike fun r y => List.Forall₂ R r.val y) := by
    intro m
    induction m with
    | zero =>
      intro it v ys h1 h2 _ h4
      obtain ⟨⟨o, it'⟩, nx, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn, List.drop_of_length_le (by omega), hd it it' v nx, bind_tc_ok, List.mapM_nil, pure_bind, List.append_nil]
      exact Glaze.Runs.ok h4
    | succ m ih =>
      intro it v ys h1 h2 h3 h4
      obtain ⟨⟨o, it'⟩, nx, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.mapM_cons, bind_assoc]
      refine try_run (hs _ it it' v (by omega) nx h3) ?_ ?_
      · rintro _ b ⟨a, v', rfl, ev, hr⟩
        have := ih it' v' (ys ++ [b]) (e2.trans h1) (by omega) (by simp [ev]; omega) (ev ▸ List.rel_append h4 (.cons hr .nil))
        simpa only [e1, bind_assoc, pure_bind, List.append_assoc, List.singleton_append] using this
      · rintro _ e rfl
        exact Glaze.Runs.ok rfl
  simpa using key _ ⟨0#usize, n⟩ (alloc.vec.Vec.new α) [] rfl (Nat.zero_add _) rfl .nil
theorem mapM_length {β ι : Type} {f : ι → Run β} {z : List ι} {y} (h : (z.mapM f).run = some (.ok y)) : y.length = z.length := by
  induction z generalizing y with
  | nil => cases h; rfl
  | cons x z ih =>
    rw [List.mapM_cons] at h
    revert h ih
    rcases f x with _ | _ | a <;> rcases z.mapM f with _ | _ | b <;> intro ih h <;> cases h
    exact congrArg (· + 1) (ih rfl)
theorem map_then {α β γ : Type} (f : β → γ) (x : Option α) (g : α → Option β) : (x >>= g).map f = x >>= fun a => (g a).map f := by cases x <;> rfl
theorem fold_places {τ ι : Type} (g : τ → ι × ℕ → Option τ) (z pre : List ι) (t : τ) : (z.zipIdx pre.length).foldlM g t =
    (List.range' pre.length z.length).foldlM (fun t i => (pre ++ z)[i]?.bind fun x => g t (x, i)) t := by
  induction z generalizing pre t with
  | nil => rfl
  | cons x z ih =>
    have := fun t => ih (pre ++ [x]) t
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp [List.zipIdx_cons, List.range'_succ, this]

end Refine.GlazeLevers.Late
