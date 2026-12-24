import Rime.Estimates.Repair.Proof.MoveMacTwin
import Rime.Estimates.Repair.Proof.MoveWrapLevel
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

abbrev LostB (b : α × Over G) : Prop := b.2.lost = true
variable {g : (z : Spot G) → Spot.Ans z}
theorem twinG_eq (p : Mid T (α × Over G)) : TwinG g LostB Eq p p :=
  (TwinG.refl g p).mono (fun _ f => f.elim) fun _ _ e => e
theorem twinG_lost {p p' : Mid T (α × Over G)} {c : Prop} [Decidable c] {w : α × Over G} (hw : w.2.lost = true)
    (h : TwinG g LostB Eq p p') : TwinG g LostB Eq p (if c then pure w else p') := by
  split_ifs
  · exact .won hw
  · exact h
theorem twin_checked (s : Over G) (r : RecoveryData G) (no : β) {f₀ f₁ : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ gid s', TwinG g LostB Eq (f₀ gid s') (f₁ gid s')) :
    TwinG g LostB Eq (checked 0 s r no f₀) (checked 1 s r no f₁) := by
  unfold checked
  refine TwinG.then fun o => ?_
  cases o with
  | none => exact .ret rfl
  | some gr =>
    dsimp only
    rw [if_neg (by omega)]
    exact twinG_lost (c := 1 ≤ 1 ∧ _) rfl (hf _ _)
theorem offers01 : (offers (T := T) 0 : Over G → ℕ → Dig → Party G → G.W.kem.DK → Party G × Parcel G → Mid T (List (Still.Offer G))) =
    offers 1 := by
  funext s k gid q dk b
  simp only [offers, streamOf, Nat.reduceLeDiff, false_and, ↓reduceIte]
theorem give01 (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    (give 0 s n h gid i q ek m k : Mid T _) = give 1 s n h gid i q ek m k := by
  simp only [give, streamOf, Nat.reduceLeDiff, false_and, ↓reduceIte]
variable [M : Caps]
theorem twin_act (x : Call T) (o : Over G) : TwinG g LostB Eq (act 0 x o) (act 1 x o) := by
  cases x
  case recover i r =>
    unfold act
    exact twinG_ite (fun _ => twin_checked o r _ fun _ _ => twinG_eq _) fun _ => .ret rfl
  case publish k r q =>
    unfold act
    exact twinG_ite (fun _ => twin_checked o r _ fun _ _ => twinG_eq _) fun _ => .ret rfl
  case take k r q l =>
    unfold act
    refine twinG_ite (fun _ => twin_checked o r _ fun gid s' => ?_) fun _ => .ret rfl
    simp only [offers01, cover_congr (T := T) (lv := 0) (lv' := 1) (by decide) (by decide)]
    exact twinG_eq _
  case reload k r q b =>
    unfold act
    refine twinG_ite (fun _ => twin_checked o r _ fun gid s' => ?_) fun _ => .ret rfl
    simp only [Nat.reduceLeDiff, ↓reduceIte, unshut_congr (lv := 0) (lv' := 1) (by decide)]
    exact twinG_eq _
  case give n q ek =>
    unfold act
    simp only [give01]
    exact twinG_eq _
  case other h w y =>
    unfold act
    refine twinG_ite (fun _ => TwinG.then fun gid => ?_) fun _ => .ret rfl
    rw [if_neg (by omega)]
    simp only [labour_congr (T := T) (lv := 0) (lv' := 1) (by decide) (by decide)]
    exact twinG_lost (c := 1 ≤ 1 ∧ _) rfl (twinG_eq _)
  all_goals exact twinG_eq _
end Rime.Estimates.Repair.Moves.Clash
