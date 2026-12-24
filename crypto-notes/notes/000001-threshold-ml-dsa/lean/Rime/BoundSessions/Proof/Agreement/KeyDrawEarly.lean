import Rime.BoundSessions.Proof.Agreement.KeyDrawSigma
import Rime.BoundSessions.Proof.KeyGeneration.DrawEarly
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Op Op.isOra base)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq core cp_weak cq_weak fresh madeBox tabled yes)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Atoms EarlyRel Moves ask_low atoms_of_draw cp_sub cq_and deal_of_draw earlyBox early_base early_even early_side lawOf look_none moves_close moves_deal moves_dec moves_draw moves_ek moves_image moves_make moves_own moves_send moves_star moves_still si_of_draw stays_of still through)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
attribute [local irreducible] Cp Cq
theorem early_le (c : Event) (B : Caller T) :
    worth₂ C' ld c 1 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B ≤
    worth₂ C' ld c 2 (earlyBox T) (earlyBox T) (fun _ => none, (), fun _ => none) B := by
  have b (s : Box' T) (z) : Cq (tabled (lawOf T)) (earlyBox T) (EarlyRel (core s)) (fun _ => EarlyRel (core s)) (base z) (base z) :=
    cq_and fun _ => early_base z
  have At (s : Box' T) : Atoms C' ld 1 2 _ _ (EarlyRel (core s)) s := atoms_of_draw (by omega) (by omega) (b s) (early_even s)
  refine (worth_le c (fun _ => True) (fun _ _ => trivial) (fun s => EarlyRel (core s)) (fun _ => 0) (d := 0) (t₀ := fun _ => none) (t₀' := (fun _ => none, (), fun _ => none))
    (fun x => ⟨⟨by simp [core, fresh], look_none⟩, le_rfl⟩) (fun s z => ?_) (fun s y => b s _) (fun s x o _ _ => ?_) B).trans (add_zero _).le
  · rw [ask_low C' ld (by omega), ask_low C' ld (by omega)]; exact b s z
  refine stays_of (cp_weak (?_ : Moves C' ld 1 2 _ _ EarlyRel s x) (fun _ _ r => r) fun _ _ _ r => ⟨r, le_rfl⟩)
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, not_true, Op.isOra] at p o
  case own i x =>
    exact moves_own fun _ => cq_weak (cq_and fun _ => early_side (z := .inr (.seed i x)) trivial trivial) (fun _ _ r => r) fun _ _ _ r => by cases x <;> exact r
  case make m i pid mine =>
    refine moves_make (by omega) (by omega) fun g r => cp_sub (fun _ _ a => ⟨fun n => ?_, a.2⟩) (early_even _ _ _ _ _ _ yes)
    by_cases e : n = m
    · exact fun _ => e ▸ g.2.1
    · simpa [core, madeBox, e] using a.1 n
  case draw => exact moves_draw (early_even s _ _ _ _ _ yes) fun _ _ _ => early_even s _ _ _ _ _ yes
  case deal m x =>
    refine moves_deal At fun _ _ => ?_
    have d := deal_of_draw (by omega) (by omega) (b s) (early_even s) m x True _ yes
    split <;> exact ⟨fun _ _ r => r, d⟩
  case ek => exact moves_ek At fun _ _ _ _ r => r
  case dec => exact moves_dec At fun _ _ r => r
  case star => exact moves_star fun _ _ _ _ _ r => r
  case send => exact moves_send At fun ms ek _ _ _ _ _ => cp_weak (B' := fun _ => EarlyRel (core s)) (early_even s _ _ (.m _ ek) _ _ yes) (fun _ _ r => r) fun _ _ _ r _ => r
  case image V _ => exact moves_image At fun _ => si_of_draw (by omega) (by omega) (b s) (early_even s) V _ _ yes
  case close => exact moves_close le_rfl (by omega) fun _ _ _ r => r
end Rime.BoundSessions.Agreement.Keygen.Couple
