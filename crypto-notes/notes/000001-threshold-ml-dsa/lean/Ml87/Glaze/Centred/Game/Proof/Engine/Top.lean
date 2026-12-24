import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Counts
-- A copy of `Glaze.Centred.Game.Proof.Engine.Top` at the constants of ML-DSA-87.
/-! # From the engine to the ideal coins, and the join -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (prior Top Mid crs trapdoor)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.Joined (lazyT_eq ideal_eq real_eq serve_calls via_calls Cnt cnt_crs cnt_trapdoor cnt_answer)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme}
attribute [local irreducible] Prog.Same layout crs trapdoor Moulin.Engine.answer

theorem setup_ok (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T) : (setup Γ C R).Ok := by
  have h : 2 ≤ Γ.ρ.T ∧ Γ.ρ.T ≤ Γ.ρ.N ∧ Γ.ρ.N ≤ 128 := by
    revert hρ; generalize Γ.ρ = ρ; revert ρ; decide
  refine ⟨fun j => ⟨Nat.le_add_left .., ?_⟩, fun ρ => ⟨fun a _ b _ l => Nat.succ_lt_succ l, h.1, h.2.1.trans h.2.2,
    (card_le_card inter_subset_right).trans_lt hC, ?_⟩⟩
  · exact (Nat.succ_le_of_lt j.2).trans h.2.2
  · by_cases e : 0 = ρ
    · exact .inr (by simpa [Moulin.Engine.Setup.on, e] using h.2.1)
    · exact .inl (by simp [Moulin.Engine.Setup.on, e])
theorem draw_same (hG : Gives) {v a u out coins} (hc : Consistent layout coins a u out) (w) :
    (draw (C := C) (R := R) (M := M) v a u out w).Same
      (sample (given prior (a.Agrees u)) >>= fun u' => (rest C R M).enter v (honestPart (a.entry u' out)) w) := by
  let f (x : ℕ → Party Γ.ρ → Coin) : Prog (rest C R M).Z (rest C R M).V (Unit × Config P.scheme) := pure ((), store v a.t x w)
  exact (Prog.Same.sample_map _ _ f).symm.trans (hG Γ C R coins a u out hc ▸ Prog.Same.sample_map _ _ f)
theorem draw_right (hG : Gives) : (draw (C := C) (R := R) (M := M)).Right layout :=
  fun v a u out coins w T _ hc => by
  have := draw_same (M := M) (v := v) hG hc w
  unfold Prog.Same at this
  simp only [lazyT_eq]
  exact this _ _ T
theorem drawn_same (hG : Gives) (x w) :
    (((draw (M := M)).after layout).answer x w).Same (((rest C R M).after layout).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw (M := M)).functionality layout (.inr (some v, .final a u out)) w)
    ((rest C R M).functionality layout (.inr (some v, .final a u out)) w)
  simp only [MoulinUnaided.Engine.Draw.functionality, MoulinUnaided.Engine.Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_mono {r} {A : Attacker C R M} {x y : ℝ} (h : x ≤ y) : total r A x ≤ total r A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _

/-- One mark, read on the moves over ideal coins, on the calls of the ideal game and on the engine's moves. -/
theorem reduce_calls {c : Move P.scheme → Bool} {d : (rest C R M).Call → Bool} {o : Moulin.Engine.Move (rest C R M).face → Bool}
    (h1 : ∀ x, d (.inl x) = c x) (h2 : ∀ y z, (c (.ideal none z)).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker C R M} {k} (hA : ∀ i, Law.Calls o (A i) k) (r i) : Law.Calls c (reduce r A i) k := by
  let e : Top (rest C R M).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest C R M).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Moulin.Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · rw [h1]
      cases x
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Moulin.Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answer (F := (rest C R M).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
attribute [local irreducible] reduce Law.Calls
theorem counted {r q m} {A : Attacker C R M} (h : Counted A q m) : Moves q m (reduce r A) := fun i =>
  ⟨reduce_calls (d := Sum.elim Move.isOracle fun _ => false) (fun _ => rfl) (fun _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) (fun x => (h x).1) r i,
    reduce_calls (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun x _ h => by
        rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) (fun x => (h x).2) r i⟩

theorem toCoins (hF : Fits) (hG : Gives) (hT : Translates) : ToCoins := fun Γ P M C R r A hρ sized hC => by
  have e := drawn_same (C := C) (R := R) (M := M) hG
  have := MoulinUnaided.engine_realizes_drawn _ _ _ (draw (M := M)) (rules r) A (setup_ok hρ hC) (hF Γ C R) (draw_right hG)
  refine ⟨((real_eq ((rest C R M).after layout) _ e ..).symm.trans_le this).trans (total_mono ?_), fun _ _ => counted⟩
  unfold reduce
  exact (ideal_eq ((rest C R M).after layout) _ e _).trans_le (hT Γ P M C R _ hρ sized)
theorem advantage_glaze (n : Numbers) (Qr B) : advantage (P := glaze Γ) (model₃ Γ n.Qa n.Qs Qr) C B = advantage₃ C n Qr B := by
  have ν : (world₃ Γ).env = Env.random (glaze Γ).ν := congrArg Env.random (funext fun
    | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  unfold advantage advantage₃
  rw [ν]
theorem joined (h : ToCoins) : Joined := fun hU Γ C R n Qr r U j A hS hC hA => by
  have T : 2 ≤ Γ.ρ.T := by
    have := hS.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have t := h Γ _ _ C R r A hS.row hS.sized ((card_le_card hC).trans_lt (by rw [U.2]; omega))
  have u := hU Γ C n Qr U j (reduce r A) hS hC (t.2 _ _ hA)
  exact ⟨t.1.trans (total_mono ((advantage_glaze ..).trans_le u.1)), u.2⟩
theorem small : Small := fun r hr N hN => by
  obtain ⟨-, f, t⟩ := MoulinUnaided.Engine.numbers r hr
  have r' : (r : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have N' : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have p : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have d : Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) ≤ 1.0003 * (1 / 2 ^ 71) :=
    mul_le_mul f t (by positivity) (by norm_num)
  have s : Moulin.Engine.soundnessError r ≤ 1 / 2 ^ 200 + 2 ^ 64 * (0.62 / 2 ^ 130) := add_le_add c (by gcongr)
  have e : (N : ℝ) / 2 ^ 294 ≤ 128 / 2 ^ 200 :=
    div_le_div₀ (by positivity) N' (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  exact ⟨f, (add_le_add (add_le_add e s) d).trans (by norm_num)⟩

end Glaze.Game.OnEngine
