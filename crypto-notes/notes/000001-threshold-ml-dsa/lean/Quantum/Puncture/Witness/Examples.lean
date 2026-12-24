import Quantum.Puncture.Main
import Quantum.Textbook.Witness.Examples
/-! # A witness with exact chances, controls on the terms, and a set that moves -/
noncomputable section
namespace Quantum.Puncture.Witness
open Classical Common Matrix Reset
open Textbook (M pr Close Alg pr_nonneg)
open Textbook.Witness (spot)
open scoped ENNReal

/-- One quantum query on eight points, in uniform superposition, and a test whether the state has changed. -/
def probe : Alg Unit (Fin 8) Bool Bool := Hiding.Wit.probe (M := 8) Hiding.Wit.single (· = 1)
/-- One point among eight is marked in world true. The premises hold, the punctured oracle finds with chance 1/8, and the
two worlds give 7/16 and 0. So the constant 2 of SemiClassical cannot be lowered to 9/5. -/
def Marked : Prop := let L := game spot false Bool; let F := finds L .closed () probe (fun w x => x ∈ spot.S w) none'
  Fits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 ∧ F true = 1 / 8 ∧ F false = 0 ∧
  pr (Env.closed.law (L.run probe.shadow ())) (·.2 = true) = 0 ∧
  pr (Env.closed.law ((game spot true Bool).run probe.shadow ())) (·.2 = true) = 7 / 16 ∧
  ¬ Close 0 (7 / 16) (9 / 5 * √(1 * (1 / 8))) 0
/-- none asks for the secret point, and some x calls the oracle at x. -/
abbrev Reply : Option (Fin 8) → Type | none => Fin 8 | some _ => Bool
/-- The state is a secret point and a flag that says whether it was exposed. World true marks the point at all times, and
world false only after the exposure. -/
def exposing (b : Bool) : Layer Unit Reply Bool Unit (fun _ : Empty => Unit) Bool :=
  ⟨Fin 8 × Bool, Empty, fun _ => Unit, fun _ => .pure (), fun _ => (fun w => ((), w, false)) <$> sample (unif (Fin 8)), fun
    | none, s => .ret (s.1, s.1, true)
    | some x, s => .ret ((b || s.2) && decide (x = s.1), s), fun a _ => .ret a⟩
def unexposed (s : Fin 8 × Bool) (x : Option (Fin 8)) : Prop := s.2 = false ∧ x = some s.1
/-- It asks for the secret and calls the oracle there, or it calls the oracle at 0 alone. -/
def late : Attacker Unit _ Reply Bool := ⟨Wit.one 1, Wit.first 1, fun _ => .ask none fun w => .ask (some w) .ret⟩
def early : Attacker Unit _ Reply Bool := ⟨Wit.one 1, Wit.first 1, fun _ => .ask (some 0) .ret⟩
/-- The hosts agree off the moving set. A call after the exposure is no find, where a set that stays would find it for
certain. A call before the exposure is found with chance 1/8, so the term for classical calls is needed. -/
def Exposed : Prop := let L := exposing false
  (∀ s x, ¬ unexposed s x → (exposing true).host x s = L.host x s) ∧
  Fits L .closed late Option.isSome Option.isSome (fun _ => true) 0 0 0 1 ∧ finds L .closed () late unexposed none' false = 0 ∧
  finds L .closed () late (fun s x => x = some s.1) none' false = 1 ∧
  Fits L .closed early Option.isSome Option.isSome (fun _ => true) 0 0 0 1 ∧ finds L .closed () early unexposed none' false = 1 / 8
def Claim : Prop := Marked ∧ Exposed

variable {I Q α α' : Type} {R : Q → Type} {L : Layer I R α Unit (fun _ : Empty => Unit) α'} {A : Attacker I Q R α} {o c a k q d n}
/-- The chance of a find, from its form after each first step. -/
theorem finds_eq (F : Sits L .closed A o c a k q d n) {W : Type} (p : PMF W) (y : W → I × L.σ) (hp : L.first () = y <$> sample p)
    (mine b) (φ : W → ℝ≥0∞) (h : ∀ g w e, fm (tab .closed g) (sure .closed g)
      (watch L.host L.last mine none' (A.tree (y w).1) (y w).2) (isFound b) A.start e = φ w) :
    finds L .closed () A mine none' b = (avg p φ).toReal := by
  have at' (g e) : (seen A () L.host mine none' (isFound b)).at .closed g e = avg p φ := by
    rw [at_seen F F.pointwise, first, hp]
    exact (tsum_bind_mul' _ _ _).trans (tsum_congr fun w => congrArg _ ((tsum_pure_mul' _ _).trans (h g w e)))
  have le := lift Env.closed L.ν (∅ : Finset Unit) (seen A () L.host mine none' (isFound b)) (fun _ => ⟨.ret (), 0⟩) 0 0 (avg p φ)
    fun g e => by simp [at']
  have ge := lift Env.closed L.ν ({()} : Finset Unit) ⟨.ret (), 0⟩ (fun _ => seen A () L.host mine none' (isFound b)) 1 (avg p φ) 0
    fun g e => by rw [Finset.sum_singleton, at']; simp [Term.at]
  simp only [Finset.sum_empty, Finset.sum_singleton, add_zero, zero_add, Pi.one_apply, one_mul] at le ge
  rw [← le_antisymm le (le_add_self.trans ge), seen, isFound, val_pr, ENNReal.toReal_ofReal (pr_nonneg _ _)]; rfl
theorem avg_const {W : Type} (p : PMF W) (x : ℝ≥0∞) : avg p (fun _ => x) = x := psum_const p x
theorem marked : Marked := by
  unfold Marked
  intro L F
  have fit : Sits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 :=
    ⟨Hiding.Wit.probe_meets fun x => ⟨rfl, one_pos, fun _ => trivial⟩, fun x w _ => ⟨.ret (spot.F false w x), trivial, rfl⟩, fun x => x.elim⟩
  have form (b) (g) (w : Fin 8) (e) : fm (tab .closed g) (sure .closed g) (watch L.host L.last (fun w x => x ∈ spot.S w) none'
      (probe.tree ()) w) (isFound b) probe.start e = (if true = b then 1 else 0) * .ofReal (1 / 8) := by
    have c : cut (S := Hiding.Wit.regs 8) (Meets (· ∈ spot.S w) {0} Hiding.Wit.single) (Hiding.Wit.vec (Hiding.Wit.flat 8)) =
        Hiding.Wit.vec (Hiding.Wit.mix w 0 1) := funext fun z => by
      have : Meets (S := Hiding.Wit.regs 8) (· ∈ spot.S w) {0} Hiding.Wit.single z ↔ z.1 0 = w :=
        ⟨fun ⟨u, _, x, k, e, hx⟩ => by cases e; rw [Subsingleton.elim 0 u]; exact hx, fun h => ⟨0, by simp, _, _, rfl, h⟩⟩
      simp only [cut, this, Hiding.Wit.vec, Hiding.Wit.mix, Hiding.Wit.flat]; split_ifs <;> simp
    have m : mass (Hiding.Wit.vec (Hiding.Wit.mix w 0 1)) = 1 / 8 := by
      rw [Hiding.Wit.mass_vec, Finset.sum_eq_single w (fun x _ hx => by simp [Hiding.Wit.mix, hx]) (by simp)]
      simp [Hiding.Wit.mix]
    refine (fm_watch_layer _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [isFound_found, isFound_stopped, zero_mul, add_zero]
    refine (congrArg₂ (· + ·) ?_ (congrArg (_ * ENNReal.ofReal ·) ((congrArg mass c).trans m))).trans (zero_add _)
    unfold fm
    simp [Hiding.Wit.last, watch, L, game, Tree.form]
  have value (b : Bool) {x : ℝ} (h : ∀ s, (fixed (spot.F b s) (probe.shadow ()) true).toReal = x) :
      pr (Env.closed.law ((game spot b Bool).run probe.shadow ())) (·.2 = true) = x := by
    have e (s) : avg ((fixed (spot.F b s) (probe.shadow (spot.z s))).map (s, ·)) (Textbook.ind fun r => r.2 = true) = .ofReal x := by
      rw [Textbook.avg_map, ← h s, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; exact Textbook.avg_true _
    rw [law_game, Textbook.pr_eq, avg_bind]
    simp only [e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_ofReal (h (0 : Fin 8) ▸ ENNReal.toReal_nonneg)
  refine ⟨fit.fits, ?_, ?_, value _ fun s => ?_, value _ fun s => ?_, fun h => ?_⟩
  · exact (finds_eq fit spot.ω (fun w => ((), w)) rfl _ _ _ (form true)).trans (by rw [avg_const]; simp)
  · exact (finds_eq fit spot.ω (fun w => ((), w)) rfl _ _ _ (form false)).trans (by rw [avg_const]; simp)
  · exact (Hiding.Wit.probe_value (Hiding.Wit.spot 8 false s) false s _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · exact (Hiding.Wit.probe_value (Hiding.Wit.spot 8 true s) true s _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · exact Hiding.Wit.gains.2.2.2.2 (by simpa [Near] using h.2.2)
theorem exposed : Exposed := by
  unfold Exposed
  intro L
  have pw : Law.Pointwise Option.isSome (Sum.elim (fun _ : Empty => true) fun _ => true) 0 L.host := fun
    | none, _, h => by simp at h
    | some x, s, _ => ⟨.ret _, trivial, rfl⟩
  have one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
  have f1 : Sits L .closed late Option.isSome Option.isSome (fun _ => true) 0 0 0 1 :=
    ⟨⟨one, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩, pw, fun x => x.elim⟩
  have f2 : Sits L .closed early Option.isSome Option.isSome (fun _ => true) 0 0 0 1 :=
    ⟨⟨one, fun _ => ⟨by simp, fun _ => trivial⟩⟩, pw, fun x => x.elim⟩
  refine ⟨fun s x hx => ?_, f1.fits, ?_, ?_, f2.fits, ?_⟩
  · rcases x with _ | x
    · rfl
    · obtain ⟨w, _ | _⟩ := s
      · have : x ≠ w := fun e => hx ⟨rfl, congrArg some e⟩
        simp [L, exposing, this]
      · rfl
  · refine (finds_eq f1 (unif (Fin 8)) (fun w => ((), w, false)) rfl _ _ (fun _ => 0) fun g w e => ?_).trans (by rw [avg_const]; simp)
    simp [late, watch, unexposed, L, exposing, fm_ret]
  · refine (finds_eq f1 (unif (Fin 8)) (fun w => ((), w, false)) rfl _ _ (fun _ => 1) fun g w e => ?_).trans (by rw [avg_const]; simp)
    simp [late, watch, L, exposing, fm_ret, M, one]
  · refine (finds_eq f2 (unif (Fin 8)) (fun w => ((), w, false)) rfl _ _ (Textbook.ind (· = 0)) fun g w e => ?_).trans
      ((Textbook.pr_eq _ _).symm.trans ((Textbook.Witness.pr_point (0 : Fin 8)).trans (by simp)))
    by_cases h : w = 0
    · simp [early, watch, unexposed, h, fm_ret, M, one, Textbook.ind]
    · simp [early, watch, unexposed, h, Ne.symm h, L, exposing, fm_ret, Textbook.ind]
theorem witnesses : Claim := ⟨marked, exposed⟩
end Quantum.Puncture.Witness
