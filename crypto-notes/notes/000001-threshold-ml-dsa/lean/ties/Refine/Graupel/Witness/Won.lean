import Refine.Graupel.Witness.Statement
import Refine.Graupel.Proof.Game
import Graupel.Witness.RunWon
/-! # The forger with unbounded time wins the game on the crate's calls -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Common Common.Threshold _root_.Graupel _root_.Graupel.Control Finset Function

theorem fixed_one {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V Prop} (h : Sure g p id) :
    (Env.fixed g).Pr p = 1 := by
  have all : ∀ {p : Prog Z V Prop}, Sure g p id → ∀ a ∈ (Common.fixed g p).support, a := by
    intro p
    induction p with
    | ret a => exact fun h b hb => (PMF.mem_support_pure_iff _ _).1 hb ▸ h
    | draw q k ih =>
      intro h b hb
      rw [Common.Threshold.Witness.fixed_draw, PMF.mem_support_bind_iff] at hb
      obtain ⟨c, hc, hb⟩ := hb
      exact ih c (h c hc) b hb
    | ask z k ih => exact fun h b hb => ih _ h b hb
  rw [Env.Pr, Env.law_fixed, (PMF.apply_eq_one_iff _ _).2 ((Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1
    fun a m => eq_true (all h a m)), ENNReal.toReal_one]

/-- The model's forger, on the moves of the crate's game: it finds a short vector by search, and signs with the nonce 0. -/
def breakerOn (D : Deployment) : D.Attacker := fun v =>
  let pk := v.1.pk
  .ask (.oracle (.H pk.encode)) fun tr => .ask (.oracle (.H (take 64 tr ++ []))) fun mu =>
  .ask (.oracle (.H (take 64 mu ++ w1Encode 0))) fun ct => .ask (.oracle (.H (take 48 ct))) fun c =>
  .ret ⟨⟨pk, committee D.T D.N⟩, [], ⟨take 48 ct, scale (sampleInBall c) (epsilon (Opens pk)), fun _ => false⟩⟩

theorem winnable : Winnable := fun D moment => by
  refine ⟨breakerOn D, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, fun O => fixed_one O ?_⟩
  refine sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono ?_)))
  rintro _ ⟨K, rfl, opens⟩
  set M := D.modelWith (D.step (D.X O))
  set w : Log (D.schemeWith (D.step (D.X O))) := ⟨K.table, (∅ : Finset Party).toList.map .corrupt⟩
  show Sure O (D.goal _ moment (forged D.T D.N O K.table.pk []) ⟨w, _, ()⟩) id
  have he : w.events = [] := by simp [w]
  have honest (h : Holding types) (c : Party) : M.Honest w h c :=
    ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, hc, _⟩ => by simp [Log.Corrupt, he] at hc⟩
  have few (h : Holding types) (h0 : h.com.T = D.T) (P : Party → Prop) (hP : ∀ c, ¬ P c) : ¬ M.Enough w h P := fun e => by
    have := D.sizes.1
    simp only [Model.Enough, hP, honest, not_true, or_self, filter_false, card_empty, h0] at e
    omega
  have idle (i run c) : ¬ w.Started i run c := by simp [Log.Started, he]
  have still {h new : _} (h0 : h.com.T = D.T) : ¬ M.Agreed w (strictAt 4) h new := fun ⟨aux, a⟩ =>
    few h h0 _ (fun c ⟨i, _, run, s⟩ => idle i run _ s) a
  refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl rfl, fun h reach => ?_⟩, ?_⟩))
  · have : h.com.T = D.T := by
      induction reach with
      | first => rfl
      | next _ a ih => exact (still ih a).elim
    show #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T
    have := D.sizes.1
    simp only [honest, not_true, filter_false, card_empty]; omega
  · have new (P : Party → Request types → Prop) (hP : ∀ c r, ¬ P c r) :
        M.New w P true 4 (forged D.T D.N O K.table.pk []) := fun h line => by
      have : h.com.T = D.T := by
        induction line with
        | first => rfl
        | next _ a _ _ ih => exact (still ih a).elim
      exact fun ⟨r, _, enough, _⟩ => few h this _ (fun c => hP c r) enough
    cases moment
    · exact fun y => new _ fun c r ⟨i, _, run, s, _⟩ => idle i run _ s
    · exact fun y => new _ fun c r ⟨_, run, _, _, s, _⟩ => idle c run _ s
end Refine.Graupel.Witness
