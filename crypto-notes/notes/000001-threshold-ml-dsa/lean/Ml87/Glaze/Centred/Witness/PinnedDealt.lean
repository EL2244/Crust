import Ml87.Glaze.Centred.Statement.PinnedDealt
import Ml87.Glaze.Pins.Proof
import Ml87.Glaze.Centred.Proof.Engined.Lifted
-- A copy of `Glaze.Centred.Witness.PinnedDealt` at the constants of ML-DSA-87.
/-! # The centred row under a dealt key: the games are pinned -/
noncomputable section
namespace Glaze.Game.Dealt.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Named Pins Classical
open Finset hiding image
variable {Γ : Setting} {O σ : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {M : Model 𝒮} {hash : Bytes → Prog O RO Out}

/-- What the claims read of scheme and model. -/
structure Plain (M : Model 𝒮) : Prop where
  card : ∀ pub i, 𝒮.card pub i = i
  given : ∀ pub, 𝒮.given pub (holding pub.1)
  still : ¬ M.mobile
  bears : ∀ B : Finset (Party Γ.ρ), #B < Γ.ρ.T → ∀ k, M.tolerates (holding k).com B
theorem wins (p : Plain M) (ver : ∀ pub k m g, 𝒮.verify pub k m g = accepts hash 75 k m g) : Wins M hash := fun g C m s bad few still => by
  refine (win_eq (p.given _) (fun _ => mem_univ _) ?_ still).trans (congrArg _ (ver ..))
  have : ({c ∈ (holding (Γ := Γ) g.log.pub.1).com.parties | ¬ M.Honest g.log (holding g.log.pub.1) c} : Finset _) = C := by
    ext c; simp [Model.Honest, Log.Party, p.card, p.still, bad, holding]
  exact (congrArg (M.tolerates _) this).mpr (p.bears C few _)
theorem sure_probe {h : (x : O) → σ → PMF (RO x × σ)} {tab : σ → Bytes → Option Out} (w : Wins M hash) (hh : Tabled h hash tab) {C : Finset (Party Γ.ρ)} {i x m' m b s}
    (few : #C < Γ.ρ.T) (hi : i ∉ C) (signs : ∀ w r, M.allows w i 0 (.inl (.sign r))) (first : ∀ pub, M.allows ⟨pub, C.toList.map .corrupt⟩ i 1 (.inr x) ↔ b)
    (weak : Sure h 𝒮.setup s fun y _ => y.1.1.2 = 0) : Sure h (M.game C (M.unapproved 0) (probe hash i x m' m)) s fun a _ => a ↔ b ∧ m' ≠ m :=
  sure_unapproved (S := 𝒮) (r := fun pub => ⟨holding pub.1, univ, m', ()⟩) (sign := fun pub m => zeroSigned hash pub.1.pk m) (Weak := fun pub => pub.1.2 = 0) hi signs first weak
    (fun g m _ z bad still => (sure_signed hh).bind fun s _ e => w g C m s bad few still ▸
      sure_map.2 ((sure_accepts hh ((congrArg high z).trans high_zero) e).mono fun _ _ ok => and_iff_right ok)) fun _ => rfl

theorem some_start (𝒮 : Scheme (types Γ) O RO) : Nonempty ((types Γ).Pub × (Party Γ.ρ → Option 𝒮.State)) := ⟨((Classical.arbitrary _, 0), 0), fun _ => none⟩

theorem lifts {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} {r A} (only : ∀ x, Within (· matches .oracle _ | .step ..) (A x)) :
    OnWire.forgery r (lifted (M := M) (Φ := Φ) A) = M.adv (.random P.ν) C (M.unapproved 0) A :=
  (OnWire.Lifted.embedsW (rest C R M) (rules r) Φ A refusal).trans (congrArg _ (play_eq M C _ A only fun y _ e => by cases y <;> first | rfl | cases e))
theorem onMessages : OnMessages := fun Γ P M C R Φ => ⟨fun _ _ => lifts, fun f l q m some => by
  have : Nonempty ((rest C R M).I × Moulin.Engine.Crs (setup Γ C R)) := ⟨(some_start P.scheme).some, 0, 0, 0, 0, 0, 0, 0⟩
  exact counts some fun x => by rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩⟩
theorem serves₇ {D : Draws Γ.Δ Γ.R} {n : Numbers} {Qr} (w : Log (scheme₇ D)) (i run x) (room : Room n Qr (asked · w) x) : (model₇ D n.Qa n.Qs Qr).allows w i run (.inr x) := by
  rcases x with _ | ⟨id, S, b, sn⟩ | ⟨x, os⟩
  · trivial
  · refine ⟨le_trans ?_ room.1, lt_of_le_of_lt ?_ room.2⟩
    · refine sum_insert_le (g := fun p : B32 × ℕ × Option ℕ × Option Sn => p.2.1 * p.2.2.1.elim 0 fun r => (Γ.row r).K) ?_ _
      rintro (⟨_, _, _ | _ | _ | _, _, _⟩ | _) a e <;> cases e
      exact le_rfl
    · refine length_filter_le ?_
      rintro (⟨_, _, _ | _ | _ | _, _, _⟩ | _) a e <;> cases e
      exact le_rfl
  cases x
  case answer =>
    refine le_trans ?_ ((Nat.add_comm 1 _).trans_le (Nat.succ_le_of_lt room))
    refine card_insert_le ?_ _
    rintro (⟨_, _, _ | _ | _ | ⟨x, _⟩, _, _⟩ | _) a e <;> try cases x
    all_goals first | exact le_rfl | cases e
  all_goals trivial
theorem games : Games := fun Γ D oneKey n Qr => by
  intro M hash
  have hh d : Tabled (ro (protocol D oneKey d).ν) (hash d) fun T b => T (.inl (.inl (.inl b))) := fun b T =>
    (tabled_ro _ (Sum.inl (.inl (.inl b))) T).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩
  have won d : Wins (M d) (hash d) := wins ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl
  refine ⟨fun d => ⟨fun _ _ => rfl, won d,
    fun w i run => ⟨fun _ => trivial, fun x room => ?_⟩, fun f l q m => ?_⟩,
    fun C R Φ r i x m' m few hi => ((onMessages Γ _ (M 0) C R Φ).1 r _ fun _ => probing_within (fun _ => rfl) fun _ _ _ => rfl).trans
      (pr_sure _ fun t => sure_probe (won 0) (hh 0) few hi (fun _ _ => trivial) (fun pub => ?_) ?_)⟩
  · refine serves₇ (sameLog w) i run x (cast (congrArg (Room _ _ · _) (funext fun f => ?_)) room)
    simp only [asked, sameLog, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => by rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl)
  · have := some_start (protocol D oneKey d).scheme
    exact counts (fun x _ => Pins.replies (protocol D oneKey d).ν x) fun x => by cases x <;> exact ⟨rfl, rfl⟩
  · have q : Quiet (sameLog (S := scheme₇ D) (setup := dealer D oneKey 0) ⟨pub, C.toList.map .corrupt⟩) := quiet_start.map fun j => ⟨j, rfl⟩
    change (model₇ D n.Qa n.Qs Qr).allows (sameLog (S := scheme₇ D) (setup := dealer D oneKey 0) ⟨pub, C.toList.map .corrupt⟩) i 1 (.inr x) ↔ _
    rcases x with _ | _ | ⟨x, os⟩
    · exact .rfl
    · simp only [model₇, requests]; rw [q.none _ fun _ => rfl]; simp [Room, attempts]
    cases x
    case answer => simp only [model₇, Named.answers]; rw [q.none _ fun _ => rfl]; simp [Room, Nat.succ_le_iff]
    all_goals exact .rfl
  · refine sure_via.2 (sure_map.2 (sure_bind.2 (sure_pure.2 (sure_true.bind fun A _ _ => sure_pure.2 ?_))))
    exact (congrArg (image A) (by simp [Deal.secret])).trans (image_zero _)

end Glaze.Game.Dealt.Pinned
