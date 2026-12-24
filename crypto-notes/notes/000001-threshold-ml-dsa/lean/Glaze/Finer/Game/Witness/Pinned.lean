import Glaze.Finer.Game.Statement.Pinned
import Glaze.Pins.Proof
import Glaze.Finer.Game.Proof.Generated.EngineWitness
import Glaze.Finer.Game.Witness.Fits
-- A copy of `Glaze.Game.Witness.Pinned` for cells of 11 bits and more signers.
/-! # Glaze under a dealt key: the games are pinned -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Pins Classical
open Finset hiding image
variable {Γ : Setting} {O σ : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {M : Model 𝒮} {hash : Bytes → Prog O RO Out}

/-- What the claims read of scheme and model. -/
structure Plain (M : Model 𝒮) : Prop where
  card : ∀ pub i, 𝒮.card pub i = i
  given : ∀ pub, 𝒮.given pub (holding pub.1)
  still : ¬ M.mobile
  bears : ∀ B : Finset (Party Γ.ρ), #B < Γ.ρ.T → ∀ k, M.tolerates (holding k).com B
theorem wins (p : Plain M) (ver : ∀ pub k m g, 𝒮.verify pub k m g = accepts hash 55 k m g) : Wins M hash := fun g C m s bad few still => by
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

theorem plain₃ {Qa Qs Qr} : Plain (model₃ Γ Qa Qs Qr) := ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩
theorem serves₃ {Qa Qs Qr} : Serves (model₃ Γ Qa Qs Qr) (·.1) Qa Qs Qr := by
  refine fun w i run => ⟨fun _ => trivial, fun ⟨x, os⟩ room => ?_⟩
  cases x
  case pool1 id S B =>
    refine ⟨le_trans ?_ room.1, lt_of_le_of_lt ?_ room.2⟩
    · simp only [plainLog, List.filterMap_map, ← sum_mul]
      refine Nat.mul_le_mul_right _ (sum_insert_le (g := Prod.snd) ?_ _)
      rintro (⟨_, _, _ | ⟨x, _⟩, _, _⟩ | _) a e <;> try cases x
      all_goals cases e
      exact le_rfl
    · simp only [plainLog, List.filterMap_map]
      refine length_filter_le ?_
      rintro (⟨_, _, _ | ⟨x, _⟩, _, _⟩ | _) a e <;> try cases x
      all_goals cases e
      exact le_rfl
  case answer id b re =>
    refine le_trans ?_ ((Nat.add_comm 1 _).trans_le (Nat.succ_le_of_lt room))
    simp only [plainLog, List.filterMap_map]
    refine card_insert_le ?_ _
    rintro (⟨_, _, _ | ⟨x, _⟩, _, _⟩ | _) a e <;> try cases x
    all_goals first | exact le_rfl | cases e
  all_goals trivial
theorem first₃ {Qa Qs Qr i run x} {w : Log (scheme₃ Γ)} (q : Quiet w) : (model₃ Γ Qa Qs Qr).allows w i run (.inr x) ↔ Room Qa Qs Qr (fun _ => 0) x.1 := by
  obtain ⟨x, os⟩ := x
  have q : Quiet (plainLog w) := q.map fun j => ⟨j, rfl⟩
  cases x
  case pool1 => simp only [model₃, model₂, Sum.map_inr]; rw [q.none _ fun _ => rfl]; simp [Room]
  case answer => simp only [model₃, model₂, Sum.map_inr]; rw [q.none _ fun _ => rfl]; simp [Room, Nat.succ_le_iff]
  all_goals exact .rfl
theorem zero_passes {ρ : Row} {Δ : Dealer ρ} (z : ∀ d, Δ.pass d ↔ d.secret = 0) : (deal ρ).toOuterMeasure {d | Δ.pass d} ≠ 0 := by
  have wide (a : ℝ) : wide ρ a 0 ≠ 0 := by
    rw [Game.wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => Witness.gauss_zero _) (prod_ne_zero_iff.2 fun _ _ => Witness.gauss_zero _)
  refine event_ne_zero_iff.2 ⟨⟨0, 0⟩, (z _).2 (by simp [Deal.secret]), (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_bind_iff ..).2
    ⟨0, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  · rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun _ _ => wide _
  · rw [PMF.mem_support_iff, indep_apply]
    refine prod_ne_zero_iff.2 fun G _ => ?_
    cases ρ.noise G
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact (PMF.mem_support_map_iff ..).2 ⟨0, wide _, by simp⟩
theorem some_start (𝒮 : Scheme (types Γ) O RO) : Nonempty ((types Γ).Pub × (Party Γ.ρ → Option 𝒮.State)) := ⟨((Classical.arbitrary _, 0), 0), fun _ => none⟩

theorem overCoins : OverCoins := fun Γ n Qr => by
  intro M E hash
  have hh : Tabled E.answer hash fun T b => T (.inl b) := fun b T => (tabled_ro _ (Sum.inl b) T).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩
  refine ⟨fun _ _ => rfl, wins plain₃ fun _ _ _ _ => rfl, serves₃,
    fun C i x m' m z few hi => pr_sure _ fun t => sure_probe (wins plain₃ fun _ _ _ _ => rfl) hh few hi (fun _ _ => trivial) (fun _ => first₃ quiet_start) ?_, fun f l => ?_⟩
  · refine sure_true.bind fun a _ _ => sure_bind.2 (sure_sample fun d hd => sure_true.bind fun _ _ _ => sure_pure.2 ?_)
    exact (congrArg (image a.2) ((z d).1 (given_passes (zero_passes z) hd))).trans (image_zero _)
  · have := some_start (scheme₃ Γ)
    exact counts (fun x _ => Pins.replies (glaze Γ).ν x) fun x => by cases x <;> exact ⟨rfl, rfl⟩
theorem zeroDealer : ZeroDealer := fun ρ =>
  ⟨{ cut := fun _ _ _ => 0, shape := 0, pass := (·.secret = 0), listed := fun _ => False }, _, ⟨fun _ _ _ _ l => l.elim,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨zero_passes (ρ := ρ) fun _ => .rfl, event_ne_top _ _⟩)⟩, fun _ => .rfl⟩
theorem lifts {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} {r A} (only : ∀ x, Within (· matches .oracle _ | .step ..) (A x)) :
    OnWire.forgery r (lifted (M := M) (Φ := Φ) A) = M.adv (.random P.ν) C (M.unapproved 0) A :=
  (OnWire.Lifted.embedsW (rest C R M) (rules r) Φ A refusal).trans (congrArg _ (play_eq M C _ A only fun y _ e => by cases y <;> first | rfl | cases e))
theorem onMessages : OnMessages := fun Γ P M C R Φ => ⟨fun _ _ => lifts, fun f l q m some => by
  have : Nonempty ((rest C R M).I × Moulin.Engine.Crs (setup Γ C R)) := ⟨(some_start P.scheme).some, 0, 0, 0, 0, 0, 0, 0⟩
  exact counts some fun x => by rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩⟩
theorem allParts : AllParts := fun Γ D oneKey n Qr => by
  intro M hash
  have hh d : Tabled (ro (All.protocol D oneKey d).ν) (hash d) fun T b => T (.inl (.inl b)) := fun b T =>
    (tabled_ro _ (Sum.inl (.inl b)) T).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩
  have won d : Wins (M d) (hash d) := wins ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl
  refine ⟨fun d => ⟨won d, fun w i run => ⟨fun _ => trivial, fun x room => ?_⟩⟩,
    fun C R Φ r i x m' m few hi => ((onMessages Γ _ (M 0) C R Φ).1 r _ fun _ => probing_within (fun _ => rfl) fun _ _ _ => rfl).trans
      (pr_sure _ fun t => sure_probe (won 0) (hh 0) few hi (fun _ _ => trivial) (fun pub => first₃ (i := i) (run := 1) ((quiet_start.map fun j => ⟨j, rfl⟩).map fun j => ⟨j, rfl⟩)) ?_)⟩
  · refine (serves₃ (D.log (sameLog w)) i run).2 x (cast (congrArg (Room _ _ _ · _) (funext fun f => ?_)) room)
    simp only [asked, Draws.log, sameLog, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => by rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl)
  · refine sure_via.2 (sure_map.2 (sure_bind.2 (sure_pure.2 (sure_true.bind fun A _ _ => sure_pure.2 ?_))))
    exact (congrArg (image A) (by simp [Deal.secret])).trans (image_zero _)

end Glaze.Game.Pinned
