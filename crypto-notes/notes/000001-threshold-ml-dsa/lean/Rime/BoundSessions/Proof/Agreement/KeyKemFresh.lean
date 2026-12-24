import Rime.BoundSessions.Proof.Agreement.KeyKemCell
import Rime.BoundSessions.Proof.Agreement.OldKeyKemFresh
import Rime.BoundSessions.Proof.KeyGeneration.KemFresh
open Common Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Cell W base keep kemAct kemAnswer kemRefuse sendRest)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Avoids Cpl Cpl.map Off avoids_call avoids_of_blank blank_off off off_last on_tab via_call)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (Coins Enc Gives Gives.any Gives.ite Gives.pure Route Swaps Unread avoids_like kemBy kem_avoids kem_steps near_coins rest_like side_by some' stepped_sent)
end Rime.BoundSessions.Agreement.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
theorem last_via {ρ ρ' : Route T V} (h : ∀ z, ρ (.inl z) = ρ' (.inl z)) (c : Event) (o s) :
    (boxLast c o s).via ρ = (boxLast c o s).via ρ' := by
  unfold boxLast; split_ifs
  · rfl
  · rfl
  split
  · simp only [verdict_via, base, Common.via_call, h]
  · rfl
theorem avoids_verdict {S : Ora T ⊕ Cell G → Prop} (h : ∀ z, ¬ S (.inl z)) (c : Event) (o s) : Avoids S (boxLast (T := T) c o s) :=
  avoids_of_blank (d := some') (last_via (fun z => blank_off (h z)) c o s)
theorem mid_le {e e' : Enc T} (w : Swaps e e') (c : Event) (B : Caller T) : (mid C' ld e c).chance B ≤ (mid C' ld e' c).chance B := by
  refine on_tab (fun s U t U' => s = t ∧ Off Coins U U' ∧ (s.lost ∨ Unread s U ∧ Unread s U')) ?_ ?_
    (fun a s U t U' r => r.1 ▸ off_last (avoids_verdict (fun _ => id) ..) r.2.1) B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩⟩
  rintro x s U _ U' ⟨rfl, o, i⟩
  by_cases n : ∀ a j W y, x ≠ .send a j W y
  · have q : (kemAnswer C' ld x s).via (kemBy e') = (kemAnswer C' ld x s).via (kemBy e) := by
      cases x
      case send => exact (n _ _ _ _ rfl).elim
      case ek => simp only [kemAnswer, kemRefuse, kemAct]; split_ifs <;> rfl
      case dec => simp only [kemAnswer, kemRefuse, kemAct]; split_ifs <;> rfl
      case take =>
        simp only [kemAnswer, kemRefuse, kemAct]
        repeat' split
        all_goals first | rfl | simp only [OptionT.run_map, OptionT.run_mk, Hop.via_map, side_by]
      all_goals exact (side_by ..).trans (side_by ..).symm
    rw [q]
    refine ((off (kem_avoids C' ld e s x n) o).left (leaves_of_path (kem_steps C' ld e s x))).mono fun r r' ⟨⟨a, b, d⟩, f⟩ =>
      ⟨a ▸ rfl, a ▸ rfl, b, ?_⟩
    rcases i with i | i
    · rcases f with f | f
      · exact .inl (f ▸ i)
      · exact (f.1 i).elim
    · have := stepped_sent ld s f n
      exact .inr ⟨fun a j u => (i.1.keep fun z c => (d z c).1) a j (this ▸ u), fun a j u => (i.2.keep fun z c => (d z c).2) a j (this ▸ u)⟩
  simp only [ne_eq, not_forall, not_not] at n
  obtain ⟨a, j, W, y, rfl⟩ := n
  simp only [kemAnswer, kemRefuse, kemAct]
  split_ifs with l
  · exact .pure ⟨rfl, rfl, o, i⟩
  have i := i.resolve_left fun u => l (.inl u)
  split
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  split_ifs with v
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  rename_i m n _ _
  simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, Hop.via_bind, Hop.via_map, Common.via_call, kemBy, lazyT_map, lazyT_bind,
    LawfulMonad.bind_assoc, bind_map_left, Option.elim, side_by]
  refine Cpl.map ((off (S := Coins) (avoids_call id) o).bind fun r r' ⟨a₁, o₁, d₁⟩ => ?_)
  rw [← a₁]
  have i₁ := i.1.keep fun z c => (d₁ z c).1; have i₂ := i.2.keep fun z c => (d₁ z c).2
  refine (w _ a j r.2 r'.2 (i₁ a j v.2.2.1).1 (i₁ a j v.2.2.1).2 (i₂ a j v.2.2.1).1 (i₂ a j v.2.2.1).2 o₁).bind fun q q' ⟨a₂, o₂, d₂⟩ => ?_
  rw [← a₂]
  have g : Gives (fun r => r.2.sent = update s.sent a (update (s.sent a) j (some (q.1.1, q.1.2, W)))) (sendRest C' ld s m a j W y q.1) := by
    simp only [sendRest]
    repeat' first | exact Gives.pure rfl | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  refine ((off (avoids_like (rest_like C' ld (near_coins s) ..)) o₂).left (leaves_of_path g)).mono fun u u' ⟨⟨a₃, o₃, d₃⟩, f⟩ =>
    ⟨a₃ ▸ rfl, a₃ ▸ rfl, o₃, ?_⟩
  cases k : u.1 with
  | none => exact .inl rfl
  | some k' =>
    have f := f k' k
    have key (a' j') (z : (k'.2).sent a' j' = none) : s.sent a' j' = none ∧ ¬ (a' = a ∧ j' = j) := by
      rw [f] at z
      by_cases c : a' = a
      · subst c
        by_cases c' : j' = j
        · subst c'; simp at z
        · exact ⟨by simpa [update_of_ne c'] using z, fun h => c' h.2⟩
      · exact ⟨by simpa [update_of_ne c] using z, fun h => c h.1⟩
    have e₁ (a' j') (z : ¬ (a' = a ∧ j' = j)) := d₂ (.inr (.enc a' j')) (by simpa using z) nofun
    have e₂ (a' j') (z : ¬ (a' = a ∧ j' = j)) := d₂ (.inr (.key a' j')) nofun (by simpa using z)
    refine .inr ⟨fun a' j' z => ?_, fun a' j' z => ?_⟩ <;> obtain ⟨z, z'⟩ := key a' j' z
    · rw [(d₃ (.inr (.enc a' j')) trivial).1, (d₃ (.inr (.key a' j')) trivial).1, (e₁ _ _ z').1, (e₂ _ _ z').1]; exact i₁ _ _ z
    · rw [(d₃ (.inr (.enc a' j')) trivial).2, (d₃ (.inr (.key a' j')) trivial).2, (e₁ _ _ z').2, (e₂ _ _ z').2]; exact i₂ _ _ z
end Rime.BoundSessions.Agreement.Keygen.Kem
