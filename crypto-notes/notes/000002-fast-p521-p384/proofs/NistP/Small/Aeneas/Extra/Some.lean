import NistP.Small.Aeneas.Extra.Main
import NistP.Small.Aeneas.Chain
/-! # The small functions of public.rs, and witnesses -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} {K : Kit C} {L : Usize}

/-- STATUS: drop writes zeros, for any number of secrets whose bytes a usize can count. -/
theorem secrets_drop {N : Usize} (x : curve.public.Secrets L N) (h : N.val * L.val ≤ Usize.max) : curve.public.Secrets.Insts.CoreOpsDropDrop.drop x ⦃ y => flat y.val = .replicate (N.val * L.val) 0#u8 ⦄ := by
  unfold curve.public.Secrets.Insts.CoreOpsDropDrop.drop system.wipe arch.escape
  step as ⟨s, back, hs, hb⟩
  have l : s.length = N.val := by simp [Slice.length, hs]
  refine spec_bind (flattened_mut_any s (l ▸ h)) fun ⟨o, b⟩ ⟨lo, k⟩ => ?_
  step*
  obtain ⟨a, e⟩ := k s2 s2_post
  rw [hb, Array.from_slice_val _ _ (a.trans l), e, s2_post1, ← l, ← lo]; rfl

/-- STATUS: copies and comparisons of claims; the sizes. -/
theorem claims_plain (x y : curve.public.Claim L) : curve.public.Claim.Insts.CoreCloneClone.clone x = .ok x ∧
    curve.public.Claim.Insts.CoreCmpPartialEqClaim.eq x y ⦃ b => b = true ↔ x = y ⦄ ∧ curve.public.EXTRA_WORDS.val = 8200 ∧ curve.public.ROOM_WORDS ⦃ n => n.val = 33792 ⦄ := by
  refine ⟨rfl, ?_, by simp only [global_simps]; rfl, by simp only [global_simps]; step*⟩
  have e (a b : Std.Array U8 L) := array_eq core.cmp.PartialEqU8 (fun a b => by simp [core.cmp.PartialEqU8]) a b
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [curve.public.Claim.Insts.CoreCmpPartialEqClaim.eq, point_eq, e, bind_tc_ok, decide_eq_true_eq]
  split_ifs <;> simp [*]

/-- STATUS: each claim lies in a group. -/
theorem grouped {α} (l : List α) : ∀ a ∈ l, ∃ j < (l.length + 82) / 83, a ∈ group l j := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have between (f : ℕ → ℕ) (z : f 0 ≤ i) : ∀ n, i < f n → ∃ j < n, f j ≤ i ∧ i < f (j + 1)
    | 0, h => absurd h (by omega)
    | n + 1, h => by
      induction n with
      | zero => exact ⟨0, by omega, z, h⟩
      | succ n ih => exact (Nat.lt_or_ge i (f (n + 1))).elim (fun q => (ih q).imp fun _ => And.imp_left (by omega)) fun q => ⟨n + 1, by omega, q, h⟩
  have g : 0 < (l.length + 82) / 83 := by omega
  obtain ⟨j, hj, a, b⟩ := between (groupAt l.length) (by simp [groupAt]) ((l.length + 82) / 83) (by
    have := Nat.mod_lt l.length g; have := Nat.div_add_mod' l.length ((l.length + 82) / 83); simp only [groupAt]; omega)
  exact ⟨j, hj, List.mem_iff_getElem.2 ⟨i - groupAt l.length j, by simp [group]; omega, by simp [group, Nat.add_sub_cancel' a]⟩⟩

theorem extended_some (h : Extensible K L) {c : curve.Curve L} (m : Made K c) : ∃ e : curve.public.Extra L, e.of = c ∧ Extended K e ∧ Replies (C := C) e := by
  obtain ⟨w, -, -⟩ := spec_imp_exists work_new
  obtain ⟨⟨r, _⟩, -, q⟩ := spec_imp_exists (h.1 c m (.from (.replicate 8200 0#u64) (by simp only [List.length_replicate]; scalar_tac)) w)
  cases r
  · exact ⟨_, q.2.1, q.2.2, h.2 _ q.2.2⟩
  · simp only [Slice.length, Slice.from_val, List.length_replicate, lt_self_iff_false] at q

/-- STATUS: check_point needs no call of extend. -/
theorem check_point_made (h : Extensible K L) {c : curve.Curve L} (m : Made K c) (w point) :
    curve.public.Curve.check_point c w point ⦃ y => Extra.Answer C 0 [] [] [] (half point 0) (half point 1) 7 [status y.1] ⦄ :=
  let ⟨_, e, _, r⟩ := extended_some h m; e ▸ r.multiplies.check_point w point

/-- STATUS: witness.  For the word 0 every build makes both curves and extends them, and the further calls answer, with no premise. -/
theorem further_zero : (∃ e : curve.public.Extra 48#usize, Extended (at384 0#u32) e ∧ Replies (C := P384) e) ∧ ∃ e : curve.public.Extra 66#usize, Extended (at521 0#u32) e ∧ Replies (C := P521) e :=
  have h : WorksFurther 0#u32 := further_unassisted (by simp)
  let ⟨⟨_, a, _⟩, _, b, _⟩ := works_zero.some
  ⟨(extended_some h.1 a).imp fun _ => And.right, (extended_some h.2 b).imp fun _ => And.right⟩

end NistP.Small.Aeneas
