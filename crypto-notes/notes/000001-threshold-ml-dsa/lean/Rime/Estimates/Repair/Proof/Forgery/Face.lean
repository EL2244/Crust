import Rime.Estimates.Repair.Statement.Forgery
import Rime.Proof.Game.Face
import Rime.Proof.Game.Relay
open Common.Hop Rime.Model.Small
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Small
open Common.Hop (via_bind via_map raise_lower chance_eq chance_on)
open Rime.Model (Drawless)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
theorem renamed : Renamed := by
  intro M ρ W c
  refine ⟨fun B => ?_, fun C => ⟨fun whole B => ?_, fun B => ?_⟩⟩
  · unfold below toTyped
    refine chance_rename (Plain.game (signer ρ W) c) _ _ ?_ ?_ ?_ B
    · exact Model.Small.via_call _
    · rintro (z | y) s
      · rfl
      · exact (Model.Small.via_call _).trans ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => Model.Small.via_call _
  · unfold below toBytes
    refine chance_rename (Plain.bytes C whole c) _ _ ?_ ?_ ?_ B
    · exact (raise_lower _).symm
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => (raise_lower _).symm
  · have twice {β : Type} (p : X (signer ρ W) β) :
        p.via (both C).text = raise (lower ((raise (lower (p.via C.text))).via (Wide.bytes C))) := by
      rw [raise_lower, raise_lower, Model.Small.via_via]; rfl
    unfold below toBoth
    refine chance_rename (Plain.both C c) _ _ ?_ ?_ ?_ B
    · exact twice _
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact (twice _).trans (map_same _).symm
    · exact fun _ _ => twice _
theorem hosts : Host := by
  refine fun ρ W => ⟨fun k least c o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole k least c o => ?_, fun k least c o => ?_⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
theorem text_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (C.text z) := by cases z <;> exact fun _ => trivial
theorem bytes_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (Wide.bytes C z) := by
  cases z
  · exact fun _ => trivial
  · exact drawless_each fun _ => drawless_each fun _ _ => trivial
theorem hash_countable (L : ℕ) (z : Whole.Hash) : Countable (z.Ans L) := by cases z <;> infer_instance
theorem ora_countable (z : Ora (signer ρ W)) : Countable z.Ans := by
  rcases z with x | _ | x | _
  · cases x
    case draw x => cases x <;> infer_instance
    case dealDraw x => cases x <;> infer_instance
    case mend x => cases x <;> infer_instance
    all_goals infer_instance
  · infer_instance
  · show Countable (Masked.Point.Ans x)
    cases x <;> infer_instance
  · infer_instance
theorem steadies : Steadies := by
  refine fun ρ W => ⟨⟨ora_countable, fun _ _ => trivial, fun _ _ => trivial⟩, fun w _ => ⟨fun whole =>
    ⟨hash_countable _, ?_, text_drawless _⟩, ?_, ?_, fun z => drawless_via (text_drawless _ z) (bytes_drawless _)⟩⟩
  · rintro (_ | _) <;> exact fun _ => trivial
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial

theorem relay_calls (c : O ⊕ Send ρ W → Bool) (w : ℕ) (h : ∀ y, 2 * (c (.inr y)).toNat ≤ w) (h' : ∀ y y', c (.inr y) = c (.inr y'))
    (y : Move ρ W) (s : Links ρ.n) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  have one (y : Send ρ W) : (c (.inr y)).toNat ≤ w := by have := h y; omega
  have two (y y' : Send ρ W) : (c (.inr y')).toNat ≤ w - (c (.inr y)).toNat := by have := h y; rw [h' y' y]; omega
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩ | _ | _ | _ | _ <;> unfold relay
  · dsimp only; split_ifs
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact fun _ _ => ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · exact ⟨one _, fun | some _ => ⟨two _ _, fun _ => trivial⟩ | none => trivial⟩
    · trivial
  iterate 3
    dsimp only; split
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · trivial
    · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
theorem down_profile : (down ρ W Rep).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem down_quiet (y : Move ρ W) (s : Links ρ.n) : Law.Calls (onBelow Sum.isLeft) (relay (Rep := Rep) y s) 0 :=
  relay_calls _ 0 (fun _ => le_rfl) (fun _ _ => rfl) y s
theorem relayed : Relayed := by
  intro ρ W O Rep A v N
  refine ⟨fun h => ?_, fun h => ?_, fun q h i => ?_⟩
  · refine bounds_run (down ρ W Rep) (.first _) _ _ down_profile (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s hx
    · exact absurd rfl hx
    · exact down_quiet y s
  · refine calls_run (down ρ W Rep) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s
  · rw [← one_mul q]
    refine calls_run (down ρ W Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact down_quiet y s
end Rime.Estimates.Repair.Model
