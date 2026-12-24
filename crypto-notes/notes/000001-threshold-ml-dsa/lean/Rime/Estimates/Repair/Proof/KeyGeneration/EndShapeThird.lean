import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeUp
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (p : Description G) (i : Party G) (m : ℕ)
theorem led_nodup (i : Party G) : (dealtBy i).Nodup := (parts_nodup G).filter _
section
variable {Q ι κ σ α : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
theorem few_mapM_mem {l : List ι} {g : ι → OptionT (Prog Q R) α} (h : ∀ i ∈ l, Few c 0 (g i)) : Few c n (l.mapM g) :=
  Few.mono (by simpa [Few] using calls_optionMapM (l := l) fun i hi => h i hi) (Nat.zero_le n)
theorem few_zipOnce {l : List ι} (d : l.Nodup) (x : ι) {ys : List κ} {g : ι × κ → OptionT (Prog Q R) α}
    (h : ∀ i y, i ≠ x → Few c 0 (g (i, y))) (h' : ∀ y, Few c n (g (x, y))) : Few c n ((l.zip ys).mapM g) := by
  induction l generalizing ys with
  | nil => exact few_pure _
  | cons a l ih =>
    cases ys with
    | nil => exact few_pure _
    | cons y ys =>
      rw [List.zip_cons_cons, List.mapM_cons]
      obtain ⟨m, d⟩ := List.nodup_cons.1 d
      by_cases e : a = x
      · subst e
        exact few_first (h' y) fun _ => few_first (few_mapM_mem fun p hp => h p.1 p.2 fun e => m (e ▸ (List.of_mem_zip hp).1))
          fun _ => few_pure _
      · exact few_then (h a y e) fun _ => few_first (ih d) fun _ => few_pure _
theorem few_foldlM_zero {l : List ι} {f : σ → ι → OptionT (Prog Q R) σ} (h : ∀ t, ∀ a ∈ l, Few c 0 (f t a)) (t : σ) :
    Few c n (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact few_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact few_then (h t a (by simp)) fun t' => ih (fun t b hb => h t b (by simp [hb])) t'
theorem few_foldlM {l : List ι} (d : l.Nodup) {P : ι → Prop} (u : ∀ a b, P a → P b → a = b)
    {f : σ → ι → OptionT (Prog Q R) σ} (h : ∀ t a, ¬ P a → Few c 0 (f t a)) (h' : ∀ t a, Few c n (f t a)) (t : σ) :
    Few c n (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact few_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    obtain ⟨m, d⟩ := List.nodup_cons.1 d
    by_cases e : P a
    · exact few_first (h' t a) fun t' => few_foldlM_zero (fun t b hb => h t b fun pb => m (u a b e pb ▸ hb)) t'
    · exact few_then (h t a e) fun t' => ih d t'
end
theorem lead_of_led {C : PieceSet G} {a : Party G} (h : C ∈ dealtBy a) : dealer C = some a := by
  simpa [dealtBy] using (List.mem_filter.1 h).2
theorem few_third (V₂ e sid A R) : Few reaches 1 (third (T := T) C' ld i m V₂ e sid A R) := by
  unfold third
  refine few_then ?_ fun _ => few_then ?_ fun _ => few_then ?_ fun _ => few_first ?_ fun _ => ?_
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · refine few_zipOnce (led_nodup i) C' (fun C x e => ?_) fun x => ?_
    · dsimp only; split_ifs with h0
      · exact absurd h0 e
      · exact few_text (few_tries ..)
    · dsimp only; split_ifs with h0
      · exact few_first (few_mk (calls_one _)) fun r => few_some few_quit fun _ => few_pure _
      · exact few_text (few_tries ..)
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
theorem few_third₀ (h : C' ∉ dealtBy i) (V₂ e sid A R) : Few reaches 0 (third (T := T) C' ld i m V₂ e sid A R) := by
  unfold third
  refine few_then ?_ fun _ => few_then ?_ fun _ => few_then ?_ fun _ => few_then ?_ fun _ => ?_
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
  · refine few_mapM_mem fun x hx => ?_
    obtain ⟨C, y⟩ := x
    have e : C ≠ C' := fun e => h (e ▸ (List.of_mem_zip hx).1)
    dsimp only; split_ifs with h0
    · exact absurd h0 e
    · exact few_text (few_tries ..)
  · repeat' first
      | with_reducible first
          | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_tries .. | exact few_hostSign ..
          | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
          | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
          | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
          | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
      | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
      | split | dsimp only
theorem few_thirds (V₂ : Dig) (e : Party G → SecondEntry G) (sid A) (R : Run G) :
    Few reaches 1 ((parties G).foldlM (fun R a => if Honest a then third (T := T) C' ld a (R.ms a) V₂ e sid A R else pure R) R) :=
  few_foldlM (List.nodup_finRange _) (P := fun a => C' ∈ dealtBy a)
    (fun a b ha hb => Option.some.inj ((lead_of_led ha).symm.trans (lead_of_led hb)))
    (fun R a h => few_ite (fun _ => few_third₀ C' ld a _ h ..) fun _ => few_pure _)
    (fun R a => few_ite (fun _ => few_third C' ld a _ ..) fun _ => few_pure _) R
theorem few_meets (s : Up T) (P : Public G) (x : Offer G) : Few reaches 0 (meets i s P x) := by
  unfold meets
  repeat' first
    | exact few_pure _ | exact few_text (few_then (few_seedId ..) fun _ => few_pure _)
    | refine few_ite (fun _ => ?_) fun _ => ?_ | split | dsimp only
theorem few_upAdopt (s : Up T) (r l) : Few reaches 1 (adopt p i s r l) := by
  unfold adopt
  refine few_then (few_text (few_check ..)) fun _ => ?_
  unfold claim; split
  · rw [LawfulMonad.bind_assoc]
    refine few_then (few_keep _) fun _ => ?_
    split_ifs <;> simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    all_goals first
      | exact few_then (few_mapM fun _ => few_meets ..) fun _ => few_pure _
      | exact few_first (few_mk (calls_one _)) fun _ => few_then (few_mapM fun _ => few_meets ..) fun _ => few_pure _
  · rw [LawfulMonad.pure_bind]
    exact few_then (few_keep _) fun _ => few_map (few_lift (Law.calls_mono (calls_via (k := 1) (calls_install ..) (route_calls i 0)) (by omega)))
end Rime.Estimates.Repair.Still.Keygen.Shape
