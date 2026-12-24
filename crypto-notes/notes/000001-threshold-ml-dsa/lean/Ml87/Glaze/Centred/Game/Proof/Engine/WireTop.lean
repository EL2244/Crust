import Ml87.Glaze.Centred.Game.Proof.Engine.Wire
import Ml87.Glaze.Centred.Game.Proof.Engine.Top
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.JoinTop
-- A copy of `Glaze.Centred.Game.Proof.Engine.WireTop` at the constants of ML-DSA-87.
/-! # From real messages to the ideal coins, and the join -/
noncomputable section
namespace Glaze.Game.OnWire
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Top Mid crs nth)
open MoulinUnaided.EngineWire (Suite naming Bounded Blind)
open MoulinUnaided.EngineWire.Join (netMark serve_weight calls_compiling calls_wire)
open MoulinUnaided.Joined (ideal_eq serve_calls via_calls Cnt cnt_crs)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme} {Φ : Suite (setup Γ C R)} {r : ℕ}

theorem compiles (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T) (hF : OnEngine.Fits) {A : Attacker M Φ} {m q} (hA : Bounded A m q) :
    forgery r A ≤ (MoulinUnaided.Engine.Shared.game (naming limits _) (rules r) ((rest C R M).after layout)).chance (compile A) +
      cost (rules r) ((rest C R M).after layout) A m q := by
  have hG := setup_ok (R := R) hρ hC
  have h₁ := MoulinUnaided.EngineWire.From.reals (rules r) ((rest C R M).after layout) (wired A)
    fun w x => MoulinUnaided.EngineWire.From.calls_from limits w hA x _
  have h₂ := MoulinUnaided.EngineWire.From.middle (rules r) limits (rest C R M) A hG (hF Γ C R) (fun _ _ _ _ => rfl) hA
    (fun s => (desk s).seeded) fun s h a u e => by
      simp only [desk] at e
      split_ifs at e with c
      cases c; cases e
      refine ⟨rfl, rfl, fun j _ => ?_⟩
      have : j.val < 128 := (hG.1 j).2
      simp [nth, this]
  have h₃ := MoulinUnaided.EngineWire.From.ideals (rules r) limits ((rest C R M).after layout) (wired A) hG (hF Γ C R)
  exact h₁.trans (add_le_add_left (h₂.trans h₃) _)
theorem calls_compile {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Ψ : Suite G} {α : Type} {b : F.Q → Bool} {t : Bool}
    {A : MoulinUnaided.EngineWire.Attacker F Ψ α} {o : MoulinUnaided.EngineWire.Move F Ψ → Bool} {k j : ℕ} (ho : ∀ x, MoulinUnaided.EngineWire.Join.weight b t x ≤ k * (o x).toNat)
    (hA : ∀ i, Law.Calls o (A i) j) (x) : Law.Calls (netMark b t) (compile A x) (k * j) := by
  rw [← one_mul (k * j)]
  exact Law.calls_map.2 (serve_weight (fun y z => (calls_compiling limits x.2 y z).law) (Law.calls_map.2
    (serve_weight (fun y w => ((calls_wire limits _ y w).mono (ho y)).law) (hA _) _)) _)
attribute [local irreducible] crs MoulinUnaided.Engine.Shared.trapdoors MoulinUnaided.Engine.Shared.answer layout named compile in
theorem reduce_calls {c : Move P.scheme → Bool} {t : Bool} (h2 : ∀ z, c (.ideal none z) = t)
    {A : Attacker M Φ} {k} (hA : ∀ i, Law.Calls (netMark (F := (rest C R M).face) (Sum.elim c fun _ => t) t) (compile A i) k) (i) :
    Law.Calls c (reduce r A i) k := by
  let d : (rest C R M).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest C R M).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest C R M).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Moulin.Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce OnEngine.translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · cases x
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨(h2 ..).symm ▸ le_rfl, fun _ => trivial⟩, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact cnt_shared (F := (rest C R M).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
attribute [local irreducible] reduce Law.Calls compile in
theorem counted {k l} {A : Attacker M Φ} (h : Counted A k l) : Moves k l (reduce r A) := fun i =>
  ⟨reduce_calls (t := false) (fun _ => rfl) (fun i => one_mul k ▸ calls_compile (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun x => (h x).1) i) i,
    Law.calls_mono (reduce_calls (c := (!Move.isOracle ·)) (t := true) (fun _ => rfl) (fun i => calls_compile (k := 2) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun x => (h x).2) i) i) (Nat.mul_div_le _ _)⟩
theorem total_mono {A : Attacker M Φ} {m q} {x y : ℝ} (h : x ≤ y) : total r A m q x ≤ total r A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
attribute [local irreducible] Prog.Same layout crs compile in
theorem toCoins (hF : OnEngine.Fits) (hG : Gives) (hT : Translates) : ToCoins := fun Γ P M C R Φ r A m q hρ sized hC hA => by
  have ok := setup_ok (R := R) hρ hC
  have := MoulinUnaided.Engine.claimSharedDrawn _ _ _ (draw (M := M)) (rules r) (naming limits _) (compile A) ok
    (MoulinUnaided.matrix_names _ _ ok) (hF Γ C R) (draw_right hG)
  refine ⟨(compiles hρ hC hF hA).trans ((add_le_add_left this _).trans (total_mono ?_)), fun _ _ => counted⟩
  exact (ideal_eq ((rest C R M).after layout) _ (drawn_same hG) _).trans_le (hT Γ P M C R _ hρ sized)
attribute [local irreducible] reduce total forgery Law.Calls in
theorem joined (h : ToCoins) : Joined := fun hU Γ C R n Qr Φ r U j A m q hS hC hB hA => by
  have T : 2 ≤ Γ.ρ.T := by
    have := hS.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have t := h Γ _ _ C R Φ r A m q hS.row hS.sized ((card_le_card hC).trans_lt (by rw [U.2]; omega)) hB
  have u := hU Γ C n Qr U j (reduce r A) hS hC (t.2 _ _ hA)
  exact ⟨t.1.trans (total_mono ((advantage_glaze ..).trans_le u.1)), u.2⟩
set_option exponentiation.threshold 600 in
theorem small : Small := fun G Φ r m q hr hm hq ht => by
  have a := (OnEngine.small r hr 0 (by norm_num)).2
  have b := MoulinUnaided.engine_wire_figure G Φ m q ht hm hq
  have c : (#(naming limits G).cover : ℝ) ≤ 128 := by
    exact_mod_cast card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; simp [limits])
  have d : (128 * #(naming limits G).cover / 2 ^ 294 : ℝ) ≤ 1 / 2 ^ 149 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (128 : ℝ) * 128 * 2 ^ 149 ≤ 1 * 2 ^ 294 := by norm_num
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by norm_num)) (by positivity)).trans this
  have e : (1 : ℝ) / 2 ^ 149 + 1 / 2 ^ 149 = 1 / 2 ^ 148 := by norm_num
  simp only [Nat.cast_zero, zero_div, zero_add] at a
  linarith

end Glaze.Game.OnWire
