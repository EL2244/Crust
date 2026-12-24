import Glaze.Game.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Pool.Gains
import Glaze.Game.Quantum.Proof.Argument.Fronts
import Glaze.Game.Proof.Argument.Counted
/-! # The solvers around the adversary with both databases -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum
open Sess (Costs moveWeight Weights row_sizes)
open Sessions.Paid Pool.Clerked

section
variable {I Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- A routine of weight 2, where a call below weighs 2, makes at most one call below. -/
theorem below_once {o : Q' → Bool} {f : Prog (Q' ⊕ Z) (Two R' V) β} {m n : ℕ} (h : Weigh o 2 f m) (l : m ≤ 2 * n + 1) :
    Law.Calls Sum.isLeft f n := by
  induction f generalizing m n with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask y k ih =>
    rcases y with x | z
    · exact ⟨show 1 ≤ n by have := h.2.1; omega, fun r => ih r (h.2.2 r) (show m - 2 ≤ 2 * (n - 1) + 1 by omega)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r) (show m - 1 ≤ 2 * n + 1 by omega)⟩
theorem calls_routine {o : Q → Bool} {c : Q' → Bool} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (one : ∀ x s, o x → Law.Calls c (H x s) 1)
    {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) (s : σ) : Law.Calls c (f.serve H s) j := by
  induction f generalizing j s with
  | ret a => trivial
  | draw p k ih => exact u.elim
  | ask x k ih => exact Law.calls_mono (calls_bind_add (one x s u.1) fun r => ih r.1 (u.2.2 r.1) r.2) (by have := u.2.1; omega)
/-- The circuit of a layer that answers an oracle call by two calls at most, of which one at most goes below. -/
theorem circuit {J : Type} (A : Attacker I Q R α) (L : Layer I R α J R' β) {o c w K} {q d h a m n : ℕ} (pr : L.Profile o (fun _ => true) c)
    (one : c 1 ≤ 2) (two : c 2 ≤ 3) (u : A.Caps o 1 q d h) (f : Fund L (fun _ => 1) 1 w K a)
    (few : ∀ i, Costs (fun x => if o x then 0 else w x) (A.shadow i) m) (l : a + m + 2 * h ≤ n) : let all (_ : Q' ⊕ L.Z) := true
    (A.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d n ∧
      ∀ i, Same (L.run A.shadow i) (aside L.ν ((A.through L).shadow i)) := by
  intro all
  have pw : Law.Pointwise o (Sum.elim (fun _ => true) fun _ => true) 2 L.host := fun x s hx =>
    let ⟨f, e, w⟩ := pr x s hx; ⟨f, (Pass.weigh_plain (w 1)).mono one, e⟩
  have once (x s) (hx : o x) : Law.Calls Sum.isLeft (L.host x s) 1 := by
    obtain ⟨f, e, w⟩ := pr x s hx
    rw [e, Law.calls_map]; exact below_once (w 2) two
  rw [show all = Sum.elim (fun _ => true) fun _ => true from funext fun y => by cases y <;> rfl]
  obtain ⟨within, same⟩ := Lifting.through_within L A pw u (fun _ u => u)
    (ok' := fun f => Law.Plain (Sum.elim (fun _ => true) fun _ => true) f 2 ∧ Law.Calls Sum.isLeft f 1)
    (fun f s u => ⟨plain_served pw u s, Law.calls_map.2 (calls_routine once u s)⟩) (f.own (fun y => by cases y <;> rfl) few)
  exact ⟨⟨within.1, fun i => (within.2 i).mono l⟩, same⟩
variable (ν : (z : Z) → PMF (V z))
theorem run_holding (A : I → Prog (Q ⊕ Z) (Two R V) α) : (holding' ν).run A = fun i => aside ν (A i) := funext fun i => by
  refine congrArg (aside ν) ?_
  show ((A i).serve (fun x s => (·, s) <$> call x) ()).bind (fun r => .ret r.1) = _
  rw [Lifting.serve_pass, Law.map_bind, bind_ret]
theorem profile_holding (o : Q → Bool) : (holding' (I := I) (α := α) (R := R) ν).Profile (Sum.elim o fun _ => true) o (max · 1) :=
  fun x _ hx => ⟨call x, rfl, fun k => by
    cases x
    exacts [⟨hx, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]⟩
theorem flat_holding (c : Q → ℕ) (p : ℕ) : Sessions.Paid.Flat (holding' (I := I) (α := α) (R := R) ν) c p (Sessions.Paid.price c p) 0 :=
  ⟨fun _ => Costs.pure, fun _ _ => Costs.map (Costs.call le_rfl), fun _ _ => Costs.pure⟩
end
variable {Γ : Setting} (n : Numbers) (Qr : ℕ) (C : Finset (Party Γ.ρ))
theorem run_realizer (A) : (plain (realizer n Qr C)).run A = realize C n.Qa n.Qs Qr A := Pool.Clerked.run_realizer C n.Qa n.Qs Qr A
theorem profile_realizer : (plain (realizer n Qr C)).Profile passed Move.isOracle id := JointTest.Quantum.Proof.profile_plain fun x s hx => by
  rcases x with (y | z | z) | _ | _ | _
  · exact .inr ⟨.oracle (.inl y), id, rfl, rfl⟩
  · exact .inr ⟨.oracle (.inr z), id, rfl, rfl⟩
  all_goals cases hx
theorem flat_realizer (row : Γ.ρ ∈ rows) (b p : ℕ) :
    Sessions.Paid.Flat (plain (realizer n Qr C)) (moveWeight 1 2 b) p (rate 2 2 0 (2 ^ 16 * 2 + 2 * b)) 0 :=
  ⟨fun _ => Costs.pure, fun x s => costs_via (Costs.of_le (fun y => by rcases y with (_ | _) | _ | _ | _ <;> simp [moveWeight, Hybrid.Count.moveCost])
    (costs_standing C n.Qa n.Qs Qr row 2 b s.1 x s.2).map), fun _ _ => Costs.pure⟩

variable (U : PieceSet Γ.ρ) (j : Party Γ.ρ) {J β Z : Type} {V : Z → Type} (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β)
theorem run_solver (A) : (solver n C U j pre last).run A = JointTest.Quantum.solver n.counts pre last (player n C U j A) := by
  rw [solver, composes, composes, composes, run_filler, run_simulator, run_ending]; rfl
theorem profile_solver : (solver n C U j pre last).Profile Move.isOracle (fun _ => true) (max · 2) :=
  Pass.profile_comp (profile_filler n C) (Pass.profile_comp (profile_translator U.1 _) (Pass.profile_comp
    (profile_simulator n U j) (profile_ending (T := Γ.test U n.Z) n.counts pre last)))
theorem fund_solver (row : Γ.ρ ∈ rows) {e : ℕ} (he : ∀ r k, Law.Calls (fun _ => true) (last r k) e) :
    ∃ I, Fund (solver n C U j pre last) (fun _ => 1) 1 (moveWeight 1 2 (2 ^ 18)) I ((64 * (n.L + 1) + 2) * n.Qa + e) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have m := Nat.mul_le_mul hK hN
  have f := (flat_filler n C (b := 2 ^ 18) (by simp only [Weights.Under, Sess.honest]; ring_nf at *; omega)).comp
    ((flat_translator U.1 _ (f := 2 ^ 16) (by simp only [Weights.Under]; ring_nf at *; omega) (by ring_nf at *; omega)).comp
      ((fund_simulator row j 1).comp (fund_ending n U pre he 1)))
  simp only [Nat.zero_add] at f
  exact ⟨_, f⟩
/-- What the messages of the adversary behind the clerk weigh. -/
theorem costs_messages {𝒜 : Quantal (scheme₂ Γ) V} {q d h M : ℕ} (hN : Γ.ρ.N ≤ 20) (c : 𝒜.Counts q d h M) (b x) :
    Costs (fun y => if slotted y then 0 else Sessions.Paid.price (rate 2 2 0 b) 1 y) ((clerked C 𝒜).shadow x) ((b + 40) * M) := by
  refine Costs.of_le (fun y => ?_) ((costs_shadow (j := 0) (slots_clerked c x) (fun f hf => costs_plain (a := 0) (fun y hy => ?_) hf)
    (skel_clerked hN c 0 2 0 b x) _).mono (by simp))
  · rcases y with ((_ | z | _) | _ | _ | _) | _
    any_goals exact le_rfl
    cases z <;> exact le_rfl
  · rcases y with ((_ | z | _) | _ | _ | _) | _
    any_goals exact le_rfl
    any_goals cases hy
    cases z <;> first | exact le_rfl | cases hy

theorem wholeSolvers : WholeSolvers := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit _ _ cnt J β pre last e he ℬ L all
  obtain ⟨hK, hN⟩ := row_sizes fit.row
  have c := Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (Game.Argument.eight_le fit.row) cnt
  obtain ⟨I, f⟩ := fund_solver (lowered n M) C U j pre last fit.row he
  refine ⟨?_, circuit ℬ L (Pass.profile_comp (profile_holding _ passed) (Pass.profile_comp (profile_realizer n Qr C)
    (profile_solver (lowered n M) C U j pre last))) le_rfl (by norm_num) (caps_clerked hN c)
    ((flat_holding _ _ 1).comp ((flat_realizer n Qr C fit.row (2 ^ 18) 1).comp f)) (costs_messages C hN c _) ?_⟩
  · simp only [L]
    rw [composes, composes, run_holding, run_realizer, run_solver]; rfl
  · simp only [poolReads, lowered]; omega

end Glaze.Game.Quantum.Whole
