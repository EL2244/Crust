import Graupel.Keygen.Quantum.Joins.Refused.Statement
import Graupel.Keygen.Quantum.Joins.Main
import Graupel.Reshare.Refused.Proof.Joins
import Graupel.Tamper.Refused.Follows
import Graupel.Keygen.Joins.Proof.Renamed
/-! # The two bounds behind the swap and the sieve -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Refused.Proof
open Classical Common Common.Threshold _root_.Quantum _root_.Graupel.Keygen.Joins
section
open Common.Threshold.Refused (void void_start step_void)
open Turns.Keys (outer machinery core)
open Keygen.Joins.Ideal (answer)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {c : Count} {D : Type}
def clear (s : ((voiding F T N C).later T N C c D).S) : ((plain F T N C).later T N C c D).S := ((s.1.1, void s.1.2.1, s.1.2.2), s.2)
abbrev blank (s : Keygen.Joins.Ideal.Stage D × ((voiding F T N C).later T N C c D).S) :
    Keygen.Joins.Ideal.Stage D × ((plain F T N C).later T N C c D).S := (s.1, clear s.2)
theorem clear_init : clear ((voiding F T N C).later T N C c D).init = ((plain F T N C).later T N C c D).init :=
  congrArg (fun g : Config (scheme F T N) => ((((∅, fun _ => none, False), g, []), fun _ => none) : ((plain F T N C).later T N C c D).S)) (void_start ..)
theorem one (K) (x) (s) : (swap F T N C c D x).serve (answer T N C _ call K) (blank s) =
    (fun r => (r.1, blank r.2)) <$> answer T N C _ call K x s := by
  obtain ⟨k, ⟨u, g, l⟩, tab⟩ := s
  rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i <;> refine (serve_call ..).trans ?_
  · simp only [answer, blank, clear, Form.later, Later.over, Form.signing, voiding, plain]
    split_ifs
    · erw [step_void (Tamper.Refused.Deaf.deaf F T N) i run x g]
      simp only [via_map, Functor.map_map]
      erw [Common.serve_map, Common.serve_map, Functor.map_map, Functor.map_map]
      rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    · rfl
  · exact z.elim
  · simp only [answer, Functor.map_map]
  · cases k <;> first | rfl | simp only [answer, Functor.map_map]
  · cases k <;> rfl
  · cases k
    iterate 2 rfl
    simp only [answer, map_pure]
    split_ifs <;> rfl
attribute [local irreducible] Release.goal in
theorem carries : Carries := fun E F T N C c D B => by
  refine ⟨Keygen.Joins.Ideal.chance_renamed (φ := clear) one clear_init (fun _ _ => rfl) B,
    fun q d h M u => ⟨?_, fun t => Keygen.Joins.Ideal.calls_renamed (fun x => ?_) (u.2 t)⟩⟩
  · have ne := Moving.nonempty_call ((voiding F T N C).later T N C c D)
    have a := u.1.code (c := fun _ => false) (M := 0) (o' := Keygen.Joins.Ideal.isOracle _)
      ⟨Unit, fun y => pure (y, ()), fun x _ => (·, ()) <$> swap F T N C c D x, fun a _ => pure a⟩
      (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) (fun x s hx => ?_) (fun _ => calls_none _) (fun _ => trivial)
      (fun x s hx _ => Law.calls_iff.1 (Law.calls_map.2 ?_)) fun _ _ _ => trivial
    · refine a.same fun y => Prog.Same.of_eq ?_
      show (B y).via _ = Prog.serve _ (B y) () >>= fun r => pure r.1
      generalize B y = p
      induction p with
      | ret a => rfl
      | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
      | ask x k ih =>
        show swap F T N C c D x >>= _ = (((·, ()) <$> swap F T N C c D x) >>= _) >>= _
        rw [bind_map_left, LawfulMonad.bind_assoc]
        exact congrArg _ (funext ih)
    · rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i <;> first | cases hx; done | skip
      · exact z.elim
      · exact ⟨.ask (.oracle z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i
      case later.inr => exact z.elim
      case oracle => exact (hx rfl).elim
      all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem unforgeable : Unforgeable := fun c E F T N C blind fit x hx y hy ε e r R J loads Q L n K₀ κ σ _ _ _ party G Φ A q d h M z =>
  Main.carries T N C R J loads _ _ _ _ _ _ (suits (P := voiding F T N C) rfl _).1 (fun B₀ q d h M w₀ => by
    obtain ⟨eq, keep⟩ := carries E F T N C c _ B₀
    have step := (Signing.staged c E F T N C blind fit).1
    have w := keep _ _ _ _ w₀
    refine eq.trans_le ?_
    generalize behind B₀ = B at w ⊢
    refine (step _ B).1.trans ?_
    obtain ⟨⟨𝒜, caps, same⟩, s⟩ := acts_staged (P := plain F T N C) rfl step w
    have ne : ∀ x, Nonempty (IdealKeygen.Reply F T N x) := inferInstance
    obtain ⟨a, b, k⟩ := Ideal.same_terms T N C F (A := (plain F T N C).staged B) (B := 𝒜.shadow) same
    have D : (0 : ℝ) ≤ d * q + calls (q + h) M := add_nonneg (by positivity) (Top.calls_nonneg ..)
    refine le_trans ?_ (IdealKeygen.rises F T N C ((plain F T N C).staged B) hx (Top.key_term hy) D e).2
    rw [a, b, k, same_chance (P := plain F T N C) same]
    refine (Turns.Keys.counts E F T N .ideal C c.ideal ε _ e r).trans (le_of_eq_of_le (by rw [c.error_eq, sub_self, add_zero]) ?_)
    exact (Turns.Keys.agrees_ideal ..).trans_le
      (quantum_unforgeable_after_ideal_keygen E F T N C ε 𝒜 q d h M z.2.1 z.2.2.1 z.2.2.2 e r caps fun y => same_calls (same y) (s y))) Q L n K₀ κ σ party G Φ A q d h M z
end
open Reshare Reshare.Joins Moving
open Reshare.Refused
open Reshare.Refused.Joins (blank_heeded)
open Reshare.Strong (Win pointGoal Generated.course Generated.onReal)
open Reshare.Strong.Control.Generated (same_real)
open Links.Trim (leaves_seq leaves_all)
attribute [local irreducible] Reshare.collision Layer.run advantage Game.chance rungs prfs Moving.lowered in
theorem resharing : Resharing := fun c E L kem F C blind fit x hx y hy z hz ε pos correct fits => by
  have ne := nonempty_reply (F := rehashed F)
  have ne' : ∀ x, Nonempty (Reshare.Strong.Generated.Reply (rehashed F) x) := ne
  obtain ⟨same, one, many⟩ := hashes E L kem F C
  have sum {a a' b : ℝ} (h : a ≤ a') (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) :
      a + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs (rehashed F)) (q level) ≤
        a' + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (q level) := by rw [same]; linarith
  have D (q d k M : ℕ) : (0 : ℝ) ≤ d * q + calls k M := add_nonneg (by positivity) (Top.calls_nonneg ..)
  refine ⟨Moving.secure_of Main.carries (Moving.step blind fit (blank_heeded blank_plain)) fun _ B q d h M ⟨𝒜₀, caps₀, e₀⟩ w₀ => ?_,
    fun n => Moving.secure_of Main.carries (Moving.step blind fit (blank_heeded blank_points)) fun _ B q d h M ⟨𝒜₀, caps₀, e₀⟩ w₀ => ?_⟩
  all_goals
    refine (Generated.success_eq _ _).le.trans ?_
    have caps := Generated.caps' (C := C) caps₀
    have e (y) : Same ((Generated.sieve (rehashed F) C).run (Moving.lowered B) y) ((𝒜₀.inside (Generated.sieve (rehashed F) C)).shadow y) :=
      Prog.Same.trans (Prog.Same.map (Prog.Same.serve (e₀ y) _ _) _) (.of_alike (Generated.alike' caps₀ y))
    have w (y) := Generated.run_law' (C := C) (w₀ y)
    generalize 𝒜₀.inside (Generated.sieve (rehashed F) C) = 𝒜 at caps e
  rotate_left
  have twice (y) : Keygen.Joins.first n <$> (Generated.sieve (rehashed F) C).run (Moving.lowered B) y = (Generated.sieve (rehashed F) C).run (Moving.lowered B) y := by
    have once : Keygen.Joins.first n <$> Moving.lowered B y = Moving.lowered B y := by
      rw [Moving.lowered_eq, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1.1, r.1.2.1, l)) (List.take_take.trans (by rw [min_self])))
    rw [Generated.run_eq']
    conv_rhs => rw [← once, Common.serve_map]
    simp only [Functor.map_map]
  rotate_left
  all_goals generalize (Generated.sieve (rehashed F) C).run (Moving.lowered B) = A at *
  · have top := Reshare.quantum_unforgeable_after_ideal_keygen E L kem _ C ε 𝒜 q d h M fits pos correct caps fun y => same_calls (e y) (w y)
    obtain ⟨a, b, k⟩ := Moving.same_terms (C := C) e
    dsimp only at top
    rw [← a, ← b, ← k, ← same_real, ← same_success _ _ e, same_real] at top
    refine (same_real _ _).le.trans (le_trans ?_ (top.trans ((AfterKeygen.Solver.rises _ C _ hx (Top.key_term hy) (D ..) pos).2.trans ?_)))
    · cases c
      exacts [Reshare.answered_after_ideal_keygen .., le_rfl]
    have cca := Reshare.ideal_keygen_from_cca E L kem (rehashed F) C A
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact quantumBound_outer (sum (one _) _)
    · exact quantumBound_outer ((cca.2 ρ _ cca.1).1.trans (sum (one _) _))
  · let ℬ : Reshare.Strong.QuantumLister (rehashed F) (AfterKeygen.Reply _) := ⟨𝒜.S, 𝒜.start, fun y => (𝒜.tree y).mapOut (Keygen.Joins.first n)⟩
    have sh (y) : ℬ.shadow y = Keygen.Joins.first n <$> 𝒜.shadow y := Hiding.shadow_mapOut ..
    have alike (y) : Same (A y) (ℬ.shadow y) := sh y ▸ (Prog.Same.of_eq (twice y).symm).trans (Prog.Same.map (e y) _)
    have top := Reshare.quantum_by_points_after_ideal_keygen E L kem _ C ε ℬ q d h M n fits pos correct ⟨⟨caps.1, fun y => Hiding.caps_mapOut _ (caps.2 y)⟩,
      fun y => ⟨same_calls (alike y) (w y), sh y ▸ leaves_seq (leaves_all _) fun _ _ => List.length_take_le ..⟩⟩
    dsimp only at top
    rw [← same_listed _ alike, Reshare.Strong.Generated.forge, ← same_success _ _ alike] at top
    refine le_trans ?_ (top.trans (((Generated.onReal _ C n).rises _ hx (Top.key_term hy)
      (Reshare.Strong.Generated.generator_asks _ C _ n _) (D ..) pos _).2.trans (add_le_add_right ?_ _)))
    · cases c
      exacts [Reshare.by_points_readings_after_ideal_keygen.2 .., le_rfl]
    have cca := Reshare.Strong.Generated.fromCca E L kem (rehashed F) C n A
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact quantumBound_outer (sum (many ..) _)
    · exact (cca.2.1 ρ _ cca.1 ..).2.trans (quantumBound_outer (sum (many ..) _))
end Graupel.Keygen.Quantum.Joins.Refused.Proof
