import Ml87.Glaze.Centred.Statement.PinnedKeys
import Ml87.Glaze.Centred.Witness.PinnedDealt
-- A copy of `Glaze.Centred.Witness.PinnedKeys` at the constants of ML-DSA-87.
/-! # The centred row under a generated key: the games are pinned -/
noncomputable section
namespace Glaze.Game.Generated.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Named Pins Classical
open Finset hiding image
open Gyre.Links (Primitives)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop}

theorem room_mono {n Qr} {s s' : (In₇ Γ → ℕ) → ℕ} {x} (le : ∀ f, s' f ≤ s f) (h : Dealt.Pinned.Room n Qr s x) : Dealt.Pinned.Room n Qr s' x := by
  rcases x with _ | _ | ⟨x, _⟩
  · trivial
  · exact ⟨(add_le_add_right (le _) _).trans h.1, (le _).trans_lt h.2⟩
  cases x
  case answer => exact (le _).trans_lt h
  all_goals trivial
theorem lets₅ {R₀ n Qr} : Lets (𝒮 := scheme₅ π D test) id (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr) R₀ n Qr := by
  refine fun w i run => ⟨fun t h => ?_, fun x h => ?_⟩
  · cases t
    case keygen =>
      refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) (h rfl)
      rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
    all_goals trivial
  cases x
  case session x y =>
    refine Dealt.Pinned.serves₇ (Generated.under x w) i run y (room_mono (fun f => sum_filter_le ?_) (h _ _ rfl))
    rintro (⟨_, _, _ | x, o, _⟩ | _) a e <;> try cases x <;> cases o
    all_goals first | cases e | skip
    dsimp only at e
    split_ifs at e with c
    cases e
    simp [c]
  all_goals trivial
theorem wins₅ {R} : Wins (𝒮 := scheme₅ π D test) id (·.keys) call R (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) := fun g x sigs m s V few lists => by
  simp only [forgedOn, each_pure, pure_bind]
  refine bind_congr fun kid => bind_congr fun A => bind_congr fun ok => congrArg pure (propext (and_congr_right fun _ => and_congr_right fun _ => ?_))
  refine .trans (and_iff_right ((card_le_card fun a m => ?_).trans few)) (forall₄_congr fun _ _ ⟨⟨_, _, _, _⟩, _, _, _⟩ _ => by simp [plainRequest, holding])
  obtain ⟨p, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 m).1)
  obtain ⟨e, me, c⟩ := List.mem_filterMap.1 m'
  split at c <;> cases c
  exact lists _ _ _ _ _ _ _ me rfl
theorem overCoins : OverCoins := fun Γ π D test n Qr R R₀ => by
  refine ⟨fun _ _ => rfl, wins₅, lets₅, fun f l => ?_⟩
  · exact counts (fun x _ => Pins.replies laws₅ x) fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩
theorem messages : Messages := fun Γ π D test n Qr R R₀ => by
  refine ⟨fun g x sigs m s V few lists => ?_, fun w i run => ⟨fun t h => ?_, fun x h => ?_⟩,
    fun C cap Φ => ⟨fun r A only => ?_, fun f l some => ?_⟩⟩
  · refine (congrArg onOracles (wins₅ _ x sigs m s V few ?_)).trans ?_
    · intro i run y o notes cms p m
      obtain ⟨_ | _, m, c⟩ := List.mem_map.1 m <;> cases c
      exact lists _ _ _ _ _ _ _ m
    have same (h) : Unasked (log₅ g.log) h m = Unasked g.log h m := by
      refine propext (forall₃_congr fun i run r => imp_congr_left (exists₂_congr fun o n => ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩))
      obtain ⟨_ | _, m, c⟩ := List.mem_map.1 m <;> cases c
      exact m
    simp only [same]
    rfl
  · refine (lets₅ (log₅ w) i run).1 t fun c => lt_of_eq_of_lt ?_ (h c)
    rw [log₅, List.countP_map]
    exact congrArg (List.countP · _) (funext fun e => by rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl)
  · refine (lets₅ (log₅ w) i run).2 x fun kid y e => room_mono (fun f => le_of_eq ?_) (h kid y e)
    simp only [asked, log₅, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => by rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl)
  · refine (OnWire.Lifted.embedsW (Engined.rest π D test C n Qr R R₀ cap) (rules r) Φ A refusal).trans ?_
    refine congrArg (Env.random laws₀).Pr (play_eq (model₀ π D test R₀ n.Qa n.Qs Qr) C (forged₀ R) A only fun y _ e => ?_)
    rcases y with _ | _ | _ | ⟨_, _ | _ | _⟩
    case corrupt => exact congrArg pure (if_neg fun c => c.1).symm
    all_goals first | rfl | cases e
  · have : Nonempty ((Engined.rest π D test C n Qr R R₀ cap).I × Moulin.Engine.Crs (setup Γ C cap)) := ⟨((), fun _ => none), 0, 0, 0, 0, 0, 0, 0⟩
    exact counts some fun x => by rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
theorem stores : Stores := fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun w e g i new head =>
  ⟨_, { set := e.t.old, order := OnEngine.order e.t, last := i, named := 0, shares := some fun k j => OnEngine.coinAt (e.shares j) k }, rfl, by simp [Engined.store, new, head]⟩⟩

end Glaze.Game.Generated.Pinned
