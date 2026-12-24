import Ml87.Glaze.Groups.Statement.Pinned
import Ml87.Glaze.Pins.Proof
-- A copy of `Ml87.Glaze.Joined.Witness.Pinned` for keys on small groups.
/-! # The joined form on small groups: the games are pinned -/
noncomputable section
namespace Glaze.Game.Joined.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical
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

theorem secret_zero {ρ : Row} : Deal.secret (ρ := ρ) ⟨0, 0, 0⟩ = 0 := by
  have : (16 * ρ.m : ℤ) / (32 * ρ.m) = 0 := by
    rcases Nat.eq_zero_or_pos ρ.m with h | h
    · simp [h]
    · exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)
  refine sum_eq_zero fun i _ => Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simpa [Deal.part, divided] using this
theorem pins {P : Below Γ} {B : Begins (scheme₇ P)} {read : P.In → In₂ Γ} {n : Numbers} (ans : ∀ x, (P.answer x).isSome = (read x matches .answer ..)) :
    Fixes P B read n fun _ => seededAdvantage (model₇ P n.Qa n.Qs) (.random (laws₇ P)) := by
  unfold Fixes
  intro M chance hash
  let h := Common.under (ro (laws₇ P)) (Common.keeps (Ora₄.law (ρ := Γ.ρ)))
  have hh : Tabled h hash fun T b => T.2 (.inl (.inl b)) := fun b T =>
    sure_under.2 (sure_map.2 ((tabled_ro _ (Sum.inl (.inl b)) T.2).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩))
  have won d : Wins (M d) (hash) := wins ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl
  refine ⟨fun d => ⟨fun _ _ => rfl, won d,
    fun w i run => ⟨fun _ => trivial, fun x room => ?_⟩, fun f l => ?_⟩, fun C i x m' m few hi => pr_sure _ fun t => sure_map.2 (sure_serve.2
      (sure_probe (won 0) hh few hi (fun _ _ => trivial) (fun pub => ?_) ?_))⟩
  · cases x
    case install => trivial
    case request id S b sn =>
      refine le_trans ?_ room
      simp only [requests, sameLog, List.filterMap_map]
      refine sum_insert_le (g := fun p : Sid × ℕ × Sn => p.2.1 * (Γ.line p.2.2.1).K) ?_ _
      rintro (⟨_, _, _ | _ | _ | _, _, _⟩ | _) a e <;> cases e
      exact le_rfl
    case other x =>
      intro y m
      refine le_trans ?_ ((Nat.add_comm 1 _).trans_le (Nat.succ_le_of_lt (room ((ans x).symm.trans (Option.isSome_of_mem m)))))
      simp only [responses, sameLog, List.filterMap_map]
      refine card_insert_le ?_ _
      rintro (⟨_, _, _ | _ | _ | x, _ | _, _⟩ | _) a e <;> try cases e
      simp only [Function.comp] at e
      split_ifs at e
      exact (if_pos ((ans x).symm.trans (Option.isSome_of_mem e))).ge
  · have := some_start (B.seeded d)
    exact counts (fun x _ => Pins.replies (fun | .inl z => laws₇ P z | .inr z => z.law) x) fun x => by cases x <;> exact ⟨rfl, rfl⟩
  · have q : Quiet (sameLog (S := scheme₇ P) (setup := B.dealer 0) ⟨pub, C.toList.map .corrupt⟩) := quiet_start.map fun j => ⟨j, rfl⟩
    cases x
    case install => exact .rfl
    case request => simp only [M, sameModel, model₇, requests]; rw [q.none _ fun _ => rfl]; simp [Room, attempts]
    case other x =>
      simp only [M, sameModel, model₇, responses, Room]
      rw [q.none _ fun _ => rfl]
      refine .trans ?_ (imp_congr_left (.of_eq (congrArg (· = true) (ans x))))
      cases P.answer x <;> simp [Nat.succ_le_iff]
  · refine sure_via.2 (sure_bind.2 (sure_pure.2 (sure_true.bind fun A _ _ => sure_true.bind fun _ _ _ => sure_pure.2 ?_)))
    exact (congrArg (image A) secret_zero).trans (image_zero _)
theorem games : Games := fun _ _ _ => ⟨pins fun ⟨x, _⟩ => by cases x <;> rfl, fun _ => pins fun ⟨x, _⟩ => by cases x <;> rfl⟩
theorem reaches : Reaches := fun _ _ _ _ _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end Glaze.Game.Joined.Pinned
