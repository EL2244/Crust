import Glaze.Game.Proof.Keys.First
import Glaze.Game.Proof.Keys.Honest
import Glaze.Game.Proof.Keys.Unhash
import Glaze.Game.Proof.Keys.Middle
import Glaze.Game.Proof.Keys.Names
import Glaze.Game.Proof.Keys.Points
import Glaze.Game.Proof.Keys.Shape
import Glaze.Game.Proof.Keys.Unique
import Glaze.Game.Engine.Main
/-! # From the game on keys to the ideal coins -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.Channels Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Top crs nth)
open OnWire (limits desk)
open MoulinUnaided.EngineWire (Suite Wider naming unparted)
open MoulinUnaided.Joined (ideal_eq)

theorem leaves_map {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {f : α → β} (h : ∀ a, P a → P' (f a)) {p : Prog Q R α}
    (hp : Leaves P p) : Leaves P' (f <$> p) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem mid_le (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T) (hF : OnEngine.Fits) {A : OnWire.Attacker M Φ} {m q} (hA : MoulinUnaided.EngineWire.Bounded A m q) :
    (Env.random P.ν).Pr (MoulinUnaided.EngineWire.From.midGame (rules r) ((rest C R M).after layout) (OnWire.wired A)) ≤
      (MoulinUnaided.Engine.Shared.game (naming limits _) (rules r) ((rest C R M).after layout)).chance (OnWire.compile A) := by
  have hG := setup_ok (R := R) hρ hC
  have h₂ := MoulinUnaided.EngineWire.From.middle (rules r) limits (rest C R M) A hG (hF Γ C R) (fun _ _ _ _ => rfl) hA
    (fun s => (desk s).seeded) fun s h a u e => by
      simp only [desk] at e
      split_ifs at e with c
      cases c; cases e
      refine ⟨rfl, rfl, fun j _ => ?_⟩
      have : j.val < 128 := (hG.1 j).2
      simp [nth, this]
  exact h₂.trans (MoulinUnaided.EngineWire.From.ideals (rules r) limits ((rest C R M).after layout) (OnWire.wired A) hG (hF Γ C R))
attribute [local irreducible] Prog.Same layout crs OnWire.compile OnParts.compile in
theorem network_le (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T) (hF : OnEngine.Fits) (hG : OnEngine.Gives) (hT : Translates) (B : OnParts.Attacker M Φ) :
    let D := (draw (M := M)).after layout; let ν := naming limits (setup Γ C R)
    (MoulinUnaided.Engine.Shared.game ν (rules r) ((rest C R M).after layout)).chance (OnWire.compile (unparted B)) ≤
      MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) D (OnParts.compile B) + Moulin.Engine.soundnessError r +
        Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) D (OnParts.compile B) + OnEngine.advantage M C (OnParts.reduce r B)) := by
  intro D ν
  have ok := setup_ok (R := R) hρ hC
  have := MoulinUnaided.Engine.claimSharedDrawn _ _ _ (draw (M := M)) (rules r) ν (OnWire.compile (unparted B)) ok
    (MoulinUnaided.matrix_names _ _ ok) (hF Γ C R) (draw_right hG)
  have t := MoulinUnaided.EngineWire.terms_same (rules r) D ν (OnParts.compile_same B)
  rw [t.1, t.2, OnEngine.advantage,
    OnParts.adv_same M _ _ _ (OnParts.reduce_same B)]
  refine this.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_pos _).le) _)
  exact (ideal_eq ((rest C R M).after layout) _ (drawn_same hG) _).trans_le (hT Γ P M C R _ hρ)
attribute [local irreducible] real openGame tracked guesser Law.Calls OnParts.openGame OnParts.compile OnWire.compile OnParts.reduce
  MoulinUnaided.EngineWire.From.midGame OnWire.wired in
theorem toCoins_of (names : Names) (hF : OnEngine.Fits) (hG : OnEngine.Gives) (hT : Translates) : ToCoins := by
  intro Γ P M C R Φ Ψ Ξ pair r T A m q h k l ε₁ ε₂ hρ hC c even spread hides
  refine ⟨?_, moves_reduce Ξ pair r c⟩
  have ok := setup_ok (R := R) hρ hC
  let K := (rest C R M).after layout
  have h₁ := first_le Ξ A (rules r) K (·.1.1.pk) (T ·.1.1.1) (fun k i => pair (k.1.state i)) (known pair ·.2) honestPairs ok
    (fun i j e => Fin.ext (Nat.succ_injective e)) c.calls (fun i => c.early _)
    (by
      refine leaves_map (P := fun y : (rest C R M).I × Config P.scheme => ∀ j, ∀ c ∈ C, pair (y.2.state j) c = known pair y.1.2 j c) (fun _ => id)
        (leaves_map (fun x e j a m => ?_) even)
      simp only [known]; rw [if_pos m]; exact e j a)
  have h₂ := unhashes _ _ _ Φ Ψ Ξ A (rules r) K (·.1.1.pk) (T ·.1.1.1) (known pair ·.2)
  have h₃ := random_le_mid (rules r) (flagged K) (asks_tracked Ξ c (·.1.1.pk) (T ·.1.1.1) (known pair ·.2))
  have h₄ := mid_split (rules r) K (tracked Ξ A (·.1.1.pk) (T ·.1.1.1) (known pair ·.2))
  have h₅ := names _ _ _ Φ Ψ Ξ A (rules r) K (·.1.1.pk) (T ·.1.1.1) (known pair ·.2) m q h ok (hF Γ C R) (by
      show Fintype.card (Fin 32 → Fin 256) = _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num)
    (fun x => (c.messages x).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id))
    (fun x => (c.hashes x).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id)) c.calls fun i => c.early _
  have h₆ := (mid_le (r := r) hρ hC hF (asks_inner Ξ pair c).bounded).trans (network_le hρ hC hF hG hT _)
  have h₇ := spread (fun a => {x | T a (.group x) ≠ none}) fun a =>
    (Set.encard_le_encard_of_injOn (f := Ora₆.group) (fun _ m => m) fun _ _ _ _ => Ora₆.group.inj).trans (c.early a)
  have h₈ := hides (guesser Ξ A (rules r) (·.1.1.pk) (T ·.1.1.1) (known pair ·.2)) (calls_guesser Ξ A _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    fun x => law_of_le (by rintro (((((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id) (c.oracles x))
  have e : (fun y : (rest C R M).face.I × K.σ => T y.1.1.1.1 (.group y.1.1.1.pk) ≠ none) <$> K.init =
      (fun x => x.1.1.pk ∈ {y | T x.1.1.1 (.group y) ≠ none}) <$> P.setup := by
    simp only [K, MoulinUnaided.Engine.Rest.after, Functor.map_map]; exact LawfulMonad.bind_assoc (m := Prog P.O P.RO) _ _ _
  rw [e] at h₁
  have h₉ := add_le_add (add_le_add (le_refl ((Env.random K.ν).Pr (Prod.fst <$> (openGame Ξ A (rules r) K (·.1.1.pk) (T ·.1.1.1)
    (known pair ·.2)).serve (underKeys Ξ.F) fun _ => none))) (add_le_add_left h₇ (2 * h / 2 ^ 512))) h₈
  have sum {x y z a b c d e f : ℝ} (u : x ≤ y + e + f) (v : z ≤ a + d + c + b) : x ≤ a + (y - z) + b + c + d + e + f := by linarith
  exact sum (h₁.trans h₉) (h₂.trans (add_le_add_left (h₃.trans (add_le_add_left (h₄.trans (add_le_add h₆ h₅)) _)) _))
theorem toCoins : ToCoins :=
  toCoins_of (names_of points shaped unique) OnEngine.Main.layoutFits OnEngine.Main.redrawGives OnEngine.Main.translation

end Glaze.Game.OnKeys
