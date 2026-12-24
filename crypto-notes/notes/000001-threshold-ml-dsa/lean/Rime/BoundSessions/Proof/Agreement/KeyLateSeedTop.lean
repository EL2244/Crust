import Rime.BoundSessions.Proof.Agreement.KeyLateLevel
import Rime.BoundSessions.Proof.KeyGeneration.LateSeedTop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Hop)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law Op Op.isOra W act answer)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.Keygen.Shown (Listed Made Rest Rest.Ans Rest.law Side Table le_early near tabled_le tame_calls tame_mono)
end Rime.BoundSessions.Agreement.Keygen.Shown
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.BoundSessions.Keygen.Shown (calm_all early_seed fair_seed late_seed locSeed midSeed plain_ask side_calm tame_refused)
end Rime.BoundSessions.Agreement.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
variable (g : Table (Below T) Key (Fin G.W.qRun) (Rest.Ans (G := G))) (s : Box' T)
variable {s} {t : List (Fin G.W.qRun × Key)}
theorem hop_seed (tl : Tools) (c : Event) [∀ x, Countable (T.A x)] (B : Keygen.Caller T) (v : Gains) (M n : ℕ) (hv : v.Bounds Op.isOra B)
    (hB : Sends Op.isOra B M) : Hop v n ((boxed C' ld 7 T c).chance B) ((boxed C' ld 8 T c).chance B) G.W.qRun G.W.qRun 256 := by
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := Side (locSeed (T := T) C' ld)) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := Side (locSeed (T := T) C' ld)) C' ld s (fun y => side_calm C' ld rfl) c a
  have a := le_early (ha := answer C' ld 7) (hm := midSeed C' ld) tl (fair_seed C' ld) Made (hf _ fun _ h => h.2.2.2) hl
    (fun g x s => early_seed C' ld g s x) B
  have b := tabled_le (hb := answer C' ld 8) (hm := midSeed C' ld) tl (fair_seed C' ld) (fun _ s t s' => s = s' ∧ Listed s t)
    (fun _ => False) (fun _ => False) (fun _ => hf _ fun _ h => ⟨rfl, h.2.2.2, h.1⟩) hl (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun g x s t F F' r u _ _ => late_seed C' ld g x r.2 F F' fun y s' t' h => u y s' t' ⟨rfl, h⟩) B
  have k := near (loc := locSeed C' ld) (ν := laws Ora.law Cell.law) (νY := Rest.law) (hm := midSeed C' ld) tl Op.isOra 0 M n (by simp)
    (hf _ fun _ _ => trivial) hl (fun x s hx => by
      cases x <;> first | exact ⟨_, rfl, plain_ask C' ld s _⟩ | cases hx)
    (fun x s hx => by
      have t := tame_refused s (p := fun s => act C' ld 8 s x) (P := fun r => Made s → Made r) (calm_all C' ld s x hx) id id
      unfold midSeed; rw [if_neg hx]
      cases x <;> first | exact tame_calls t 0 | exact absurd rfl hx) B v hv hB
  rw [boxed_on, boxed_on]
  simp only [Fintype.card_fin, Fintype.card_fun, show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by gcongr))
end Rime.BoundSessions.Agreement.Keygen.Shown
