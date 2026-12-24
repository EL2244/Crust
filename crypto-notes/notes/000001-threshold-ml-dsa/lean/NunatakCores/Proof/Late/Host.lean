import NunatakCores.Proof.Late.Early
import NunatakCores.Proof.Late.Lazy
/-! # The late answers are the late signer in the game of `Common/KeyOnly` -/
noncomputable section
namespace NunatakCores.Late
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α : Type} (Q : ℕ) (g : Bytes → Out) (key : Key)

theorem ofFn_seed (y : Out) : (List.ofFn fun i : Fin 48 => y (i.castLE (by norm_num))) = take 48 y := by
  rw [take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]; rfl

section
variable {β γ δ σ S : Type} (C : Caps) (pk : PK) (k : γ → δ × σ) (ball : Seed → Prog (KeyOnly.Ask S) Ask.Ans Out) (log : List Bytes)
/-- A step that calls nothing leaves the log as it is. -/
theorem quiet (l : PMF β) (f : β → γ) : fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (k <$> (f <$> sample l : Prog Seed (fun _ => Out) γ).via ball).serve (answerAll C pk) log) =
    l.map fun b => ((k (f b)).1, (k (f b)).2, log) := rfl
theorem still (y : γ) : fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (k <$> (pure y : Prog Seed (fun _ => Out) γ).via ball).serve (answerAll C pk) log) = .pure ((k y).1, (k y).2, log) := rfl
end

/-- One allowed call of the late signer, under `g`. -/
theorem host_allowed {x : Ask p} {s : Seen p} (O : Name → Outcome) (h : s.Allows Q x)
    (room : ∀ a msg ρ, s.Allows Q (.settle a msg ρ) → s.signed.length < Q) :
    fixed (V := fun _ => Out) g (hostAll (late p Q) (lateCaps Q) key (.inr x) ((s, O), s.signed)) =
      (lateAns g key x s O).map fun r => (some r.1, (s.note x r.1, r.2), (s.note x r.1).signed) := by
  simp only [hostAll, lateStep, if_pos h]
  cases x with
  | key => dsimp only; rw [program, lateAns, still, PMF.pure_map]; rfl
  | block b v => dsimp only; rw [program, lateAns, still, PMF.pure_map]; rfl
  | release a => dsimp only; rw [program, lateAns, still, PMF.pure_map]; rfl
  | nonce n v rest => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | enter a π R => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; simp only [comp_def]; rfl
  | showNonce n => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | showBlock b => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | spoil a => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | low a b c => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | resp a c => dsimp only; rw [program, lateAns, quiet, PMF.map_comp]; rfl
  | settle a msg ρ =>
    have r : s.signed.length < Q := room a msg ρ h
    simp only [serve_seq, serve_call, answerAll, if_pos r, digest, fixed_fmap, fixed_seq, fixed_ask, fixed_ret, fixed_draw,
      PMF.pure_bind, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_bind, PMF.map_bind, comp_def, lateCaps, List.take_succ_cons,
      List.take_zero, List.mapM_cons, List.mapM_nil, PMF.pure_map, List.head?_cons, Option.map_some, Option.getD_some, ofFn_seed,
      serve_pure, lateAns, PMF.map_comp, chalOf, muOf]
    rfl

/-- The late answers are at most the game of the late signer under one key. -/
theorem host_le (A : Adversary p (Bytes × Sig)) :
    value Q (lateAns g key) (fun _ => (0, none)) (shut g A) (fun r => wins g key.pub.pk r * ind True) ≤
      fixed (V := fun _ => Out) g (do
        let ((msg, s), st, l) ← Prog.serve (hostAll (late p Q) (lateCaps Q) key) A ((late p Q).start, [])
        pure ((← accepts call 55 key.pub.pk msg s) ∧ (late p Q).valid st ∧ msg ∉ l) : P Prop) True := by
  rw [fixed_seq, fixed_serve, value, lawWith_shut, ← mean_ind_true, mean_bind]
  refine mean_le_until (Doom := fun _ => False)
    (Rel := fun (u : Seen p × (Name → Outcome)) t => u.1.Wf Q ∧ u.1.Logged ∧ t = (u, u.1.signed)) (fun _ _ d => d.elim) ?_
    (fun r => mul_le_one' (wins_le_one ..) (ind_le_one _)) (fun _ _ d => d.elim) ?_ A ⟨.start Q, .start, rfl⟩
  · rintro (x | x) ⟨s, O⟩ _ ⟨w, l, rfl⟩ -
    · exact .pure (.inr ⟨rfl, w, l, rfl⟩)
    · by_cases h : s.Allows Q x
      · rw [host_allowed Q g key O h fun _ _ _ => l.room w]
        simp only [ruled, if_pos h]
        exact coupled_both _ _ _ fun r _ => .inr ⟨rfl, w.note h _, l.note w h _, rfl⟩
      · simp only [ruled, hostAll, lateStep, if_neg h]
        exact .pure (.inr ⟨rfl, w, l, rfl⟩)
  · rintro ⟨msg, σ⟩ ⟨s, O⟩ _ ⟨-, -, rfl⟩
    simp only [fixed_seq, fixed_ret, mean_bind, mean_pure, wins, accepted, ← mean_ind_true, ind_and, mean_mul_const, ind_pos trivial,
      mul_one, one_mul, le_refl]
end NunatakCores.Late

namespace NunatakCores
open Common Common.KeyOnly Late
theorem stepLate (hr : Rounding) (hb : Behind) : StepLate := fun p Q A ok => pr_le _ _ fun g => by
  rw [detached, gameAll, fixed_seq, fixed_seq, fixed_draw, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun key _ => ?_
  rw [mean_ind_true, mean_ind_true, play_eq]
  have one (r) : wins (p := p) g key.pub.pk r * ind True ≤ 1 := mul_le_one' (wins_le_one ..) (ind_le_one _)
  exact (early_le hr hb ok Q g key _ one).trans <| (value_late Q _ (fun _ => True) _ _ _ _).le.trans <|
    (lazy_le Q g key _ one).trans (host_le Q g key A)
end NunatakCores
