import Glaze.Game.Quantum.Proof.Wire.Real
/-! # Gains and counts pass to the tosses -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Reals
open Common hiding Vec
open Common.Threshold Common.Hop Classical Function OnEngine
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire
open OnWire (limits desk)

section
variable {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} (c : Q → Bool)
theorem calls_onRight (p : Prog Z V β) : (onRight (RQ := RQ) p).Calls (onBelow c) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two RQ V) β} {n : ℕ} (h : p.Calls (onBelow c) n) : (aside ν p).Calls c n := by
  refine Prog.Calls.map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun x T => ?_) h _)
  rcases x with x | z
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
end
theorem own_zero {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool}
    (first : ∀ i, Law.Calls c (L.first i) 0) (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) 0) (last : ∀ a s, Law.Calls c (L.last a s) 0)
    (A : I → Prog Q R α) : L.Own o c A 0 := by
  have all (p : Prog Q R α) : ∀ s, L.Mine o c p s 0 := by
    induction p with
    | ret a => exact last a
    | draw l k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Layer.Mine
      split_ifs with hx
      exacts [fun r => ih r s, Law.spends_of_calls (host x s hx) le_rfl fun y _ _ => Pass.mine_mono (ih _ _) (Nat.zero_le _)]
  exact fun i => Law.spends_of_calls (first i) le_rfl fun y _ _ => Pass.mine_mono (all _ _) (Nat.zero_le _)

section
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)
theorem calls_midway {c : Tosses.Call Φ.plan → Bool} {o : Prim Φ → Bool} (h : ∀ x, o (.toss x) = c x) (s x z) :
    (midway Φ ρ K s x z).Calls (onBelow c) (1 * (onPrim o x).toNat) := by
  rcases x with x | x
  · exact (calls_onRight c _).mono (Nat.zero_le _)
  cases x
  case toss y => exact ⟨by simp [onPrim, h], fun _ => trivial⟩
  all_goals exact (calls_onRight c _).mono (Nat.zero_le _)
theorem calls_draws {Q β : Type} {R : Q → Type} (c : Q → Bool) (p : Moulin.Engine.M β) : (Moulin.Engine.draws p : Prog Q R β).Calls c 0 := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    exacts [ih _, ih, ih]
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws matrix Common.each in
theorem calls_constants {Q : Type} {R : Q → Type} (c : Q → Bool) : (constants (G := G) : Prog Q R _).Calls c 0 := by
  unfold constants
  exact Prog.Calls.bind_le (calls_draws c _) (b := 0) (fun _ => Prog.Calls.bind_le (Prog.Calls.sample _ 0) (b := 0) (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
attribute [local irreducible] constants wire in
theorem sends_layer {A : MoulinUnaided.EngineWire.Attacker F Φ α} {m : ℕ} (hA : ∀ x, (A x).Calls isMessage m) : Sends isG ((tossLayer Φ ρ K).run A) (4 * m) := fun _ => by
  rw [layer_run]
  refine (calls_aside _ _ ((calls_constants _).bind_le (b := 4 * m) (fun s => (calls_onRight _ _).bind_le (b := 4 * m) (fun y => ?_) (by omega)) (by omega))).law
  refine Prog.Calls.bind_le (a := 1 * (4 * m)) (Prog.Calls.serve (calls_midway Φ ρ K (o := isStep) (fun x => by cases x <;> rfl) s) (Prog.Calls.map
    (Prog.Calls.serve (k := 4) (o := isMessage) (fun x w => ?_) (hA _) _)) _) (b := 0) (fun _ => calls_onRight _ _) (by omega)
  simpa using calls_wire (o := isStep) (a := 0) (b := 0) (c := 1) (fun x => by simp) limits s.W x w
attribute [local irreducible] constants wire in
theorem own_layer {o : MoulinUnaided.EngineWire.Move F Φ → Bool} (ho : ∀ x, o (.G x)) (A) : (tossLayer Φ ρ K).Own o (onBelow isG) A 0 := by
  refine own_zero (fun _ => Prog.Calls.law ?_) (fun x u hx => Prog.Calls.law ?_) (fun a u => Prog.Calls.law ?_) A
  rotate_right
  · exact calls_onRight _ (K.last a u.2.2.1.2)
  · exact Prog.Calls.bind_le (calls_constants _) (b := 0) (fun s => Prog.Calls.bind_le (calls_onRight _ K.init) (b := 0) (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (calls_midway Φ ρ K (o := isHash) (fun x => by cases x <;> rfl) u.1) ?_ u.2.2)
  have := calls_wire (o := isHash) (a := 0) (b := 1) (c := 0) (fun x => by simp) limits u.1.W x u.2.1
  have g : MoulinUnaided.EngineWire.isG x = false := by cases x <;> first | rfl | exact absurd (ho _) hx
  simpa [g] using this
theorem layer_base (x : F.Q) (hx : F.outer x) (u : (tossLayer Φ ρ K).σ) : (tossLayer Φ ρ K).host (.base x) u =
    (fun y => (some y.1, u.1, u.2.1, (u.2.2.1.1, y.2), u.2.2.2)) <$> onRight (K.answer x u.2.2.1.2) := by
  have e : (ofCoins (parties ρ u.1 (.base x) u.2.2.1.1)).serve K.around u.2.2.1.2 =
      (fun y => ((some y.1, u.2.2.1.1), y.2)) <$> K.answer x u.2.2.1.2 := by
    simp only [parties, Moulin.Engine.answer, if_pos hx]; rfl
  show _ <$> (onRight (mid ρ u.1 K (.inl (.base x)) u.2.2) >>= _) = _
  simp only [mid]
  erw [e]
  generalize K.answer x u.2.2.1.2 = p
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask y f ih => exact congrArg (Prog.ask (Sum.inr y)) (funext ih)
theorem nonempty_layer : Nonempty (tossLayer Φ ρ K).σ :=
  let ⟨y, _⟩ := (lazy K.ν K.init fun _ => none).support_nonempty
  ⟨MoulinUnaided.Engine.Shared.noStr, desk MoulinUnaided.Engine.Shared.noStr, (⟨[], [], 0⟩, y.2), .init Φ⟩
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem profile_layer : (tossLayer Φ (rules r) ((rest C R M).after layout)).Profile isHashed isG (max · 1) := by
  rintro (((z | _ | _ | _) | _) | _ | _ | _ | _ | x | _) s hx <;> try cases hx
  · exact ⟨.ask (.inr z) fun v => .ret (some v), (layer_base Φ (rules r) ((rest C R M).after layout) (.inl (.oracle z)) rfl s).trans rfl,
      fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inl (.G x)) .ret, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
end Glaze.Game.Quantum.Tossing.Reals
namespace Glaze.Game.Quantum.Tossing
open Reals in
attribute [local irreducible] Common.Layer.run Common.Gains.Bounds Common.Sends Common.Layer.Own Common.Layer.Profile OnEngine.layout in
theorem passesDown : PassesDown := by
  intro Γ P M C R Φ r A v m b h D
  exact ⟨(Common.Hop.passes _ _ _ _ _ _ _ _ (tossLayer Φ _ _) _ _ _ profile_layer).1 (nonempty_layer Φ _ _) A v 0 (own_layer Φ _ _ (fun _ => rfl) A) b,
    sends_layer Φ _ _ fun x => (h.1 x).of_le fun y => by cases y <;> exact id⟩
end Glaze.Game.Quantum.Tossing
