import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.Agreement.KeyLateSeedTop
import Rime.BoundSessions.Proof.KeyGeneration.LateSiHop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Fit Hop calls work)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law Op Op.isOra answer answer_calls ask pub)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.Keygen.Shown (Face Known Side Table calls_any isBase le_early near tabled_le tame_calls tame_mono tame_support walk_support)
end Rime.BoundSessions.Agreement.Keygen.Shown
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.BoundSessions.Keygen.Shown (calm_discard calm_got calm_must calm_pure calm_seq calm_starOf calm_true calm_up cellSi early_si fair_si frozen_cell frozen_mid imageCell imagy late_si locSi midSi side_plain tame_ask tame_refused)
end Rime.BoundSessions.Agreement.Keygen.Shown
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Agreement.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
variable (g : Table (Below T) Seed Unit (Face (G := G))) (s : Box' T)
variable {s} {t : List (Unit × Seed)}
theorem hop_cell (tl : Tools) (c : Event) {w : ℕ} (fit : Fit T C' ld w) (B : Keygen.Caller T) (v : Gains) (M : ℕ) (hv : v.Bounds Op.isOra B)
    (hB : Sends Op.isOra B M) : Hop v (calls G w M) ((boxed C' ld 8 T c).chance B)
      ((Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (cellSi C' ld) (lastOf C' ld c)).chance B) 1 1 384 := by
  have := fit.count
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := Side (locSi (T := T) ld)) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := Side (locSi (T := T) ld)) C' ld s (fun y => side_plain ld rfl) c a
  have a := le_early (ha := answer C' ld 8) (hm := midSi C' ld) tl (fair_si ld) (fun _ => True) (hf _ fun _ _ => trivial) hl
    (fun g x s _ => ⟨early_si C' ld g s x, fun _ _ => trivial⟩) B
  have b := tabled_le (hb := cellSi C' ld) (hm := midSi C' ld) tl (fair_si ld) (fun _ s t s' => s = s' ∧ Known s t)
    (fun s => s.lost ∧ ¬ s.won) (fun s => s.won) (fun _ => hf _ fun _ h => ⟨rfl, by unfold Known; rw [h.2.1]; rfl⟩) hl (fun _ _ _ _ h => h.1)
    (fun g x s t h r hr => by rw [walk_support (frozen_mid C' ld s x (.inl h.1)) _ t r hr]; exact h) (fun a s h => last_lost C' ld s c a h)
    (fun g x s h r hr => by rw [tame_support (frozen_cell C' ld s x (.inr h)) g r hr]; exact h) (fun a s h => last_won C' ld s c a h)
    (fun g x s t F F' r u d e => late_si C' ld g x r.2 F F' (fun y s' t' h => u y s' t' ⟨rfl, h⟩) d e) B
  have k := near (loc := locSi ld) (ν := laws Ora.law Cell.law) (νY := fun _ => unif _) (hm := midSi C' ld) tl Op.isOra (work G w) M _ le_rfl
    (hf _ fun _ _ => trivial) hl (fun x s hx => by
      obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      refine ⟨_, rfl, ?_⟩
      have t := tame_ask (ok := fun z => (decide (Side (locSi ld) z) || isBase (locSi ld) z) = true) C' ld s
        (fun z h => by simp [side_plain ld h]) z (by
          by_cases h : imagy (.inl z : Ora T ⊕ Cell G) = false
          · simp [side_plain ld h]
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; unfold Side isBase
            rcases z with x | _ | _ | _
            · cases x <;> first | exact absurd rfl h | (simp only [locSi]; split_ifs <;> simp)
            all_goals exact absurd rfl h)
      generalize ask C' ld 8 s z = p at t
      cases p with
      | ret a => trivial
      | draw p k => exact t.2.elim
      | ask y k =>
        refine ⟨t.1.1, one_pos, fun r => ?_⟩
        have := t.2.2.2 r
        cases e : k r <;> rw [e] at this <;> first | trivial | exact this.elim | exact absurd this.2.1 (by simp))
    (fun x s hx => by
      have c : Law.Calls (isBase (locSi ld)) _ _ := calls_any (answer_calls fit 8 x s)
      cases x with
      | image V ims =>
        refine tame_calls (P := fun _ => True) (tame_refused s (p := fun s => imageCell C' ld s V ims) (P := fun _ => True) ?_ trivial trivial) _
        have : isBase (locSi (T := T) ld) (.inr (.image V ld)) = false := by simp [isBase, locSi]
        exact calm_seq (calm_true (calm_must _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ =>
          calm_seq (calm_true (calm_got _)) fun _ => calm_seq (calm_discard (calm_true (calm_starOf ..))) fun _ =>
          calm_seq (calm_up ⟨this, fun _ => trivial⟩) fun _ => calm_pure trivial
      | _ => exact c) B v hv hB
  rw [boxed_on]
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_unique, show ((256 ^ 48 : ℕ) : ℝ) = 2 ^ 384 by
    rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by unfold calls; gcongr))
end Rime.BoundSessions.Agreement.Keygen.Shown
