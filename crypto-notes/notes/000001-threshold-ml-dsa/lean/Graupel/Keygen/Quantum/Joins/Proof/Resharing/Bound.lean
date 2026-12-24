import Graupel.Keygen.Quantum.Joins.Proof.Resharing.Steps
import Graupel.Keygen.Quantum.Joins.Statement.MovingSolvers
import Graupel.Keygen.Quantum.Proof.Ideal.Join
import Quantum.Proof.HideRulesBase
/-! # The bounds across resharing, for programs that act -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Moving
open Classical Common Common.Threshold _root_.Quantum _root_.Graupel.Keygen.Joins
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal Generated.course Generated.onReal)
open Reshare.Strong.Control.Generated (same_real)
open Links.Trim (leaves_seq leaves_all)
open _root_.Graupel.Keygen.Quantum.Ideal (same_advantage same_nma)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {Λ : Links.Tools} {c : Count} {α : Type}
  {win : Win E L kem α} {out : α → α}

/-! ## The reduction acts -/
theorem nonempty_end {Q β : Type} {R : Q → Type} (ne : ∀ x, Nonempty (R x)) (p : Prog Q R β) : Nonempty β := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw l k ih => exact ih l.support_nonempty.some
  | ask x k ih => exact ih (ne x).some
theorem nonempty_call {D β : Type} (G : After D β) (x : Keygen.Joins.Ideal.Call G) : Nonempty x.Ans := by
  have ne (z : Oracle) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
  cases x with
  | later x => exact ⟨(nonempty_end ne (G.answer x G.init)).some.1⟩
  | oracle z => exact ne z
  | choose _ => exact ⟨none⟩
  | _ => exact ⟨()⟩
theorem nonempty_reply (x : AfterKeygen.Call F) : Nonempty (AfterKeygen.Reply F x) := by
  rcases x with ((z | _ | _ | _) | _) | _
  exacts [⟨(Reshare.Oracles.dist z).support_nonempty.some⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩, inferInstance, ⟨none⟩]
theorem relaying_marked (y) : Law.Pointwise (Keygen.Joins.Ideal.isOracle _) (AfterKeygen.isOracle _) 1 (relaying F C Λ c win out y) := by
  rintro ((_ | z | _) | z | _ | _ | _) v hx <;> first | cases hx; done | skip
  · exact ⟨tell F (.inl (.inl (.oracle (.inr z)))), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨(turn _ _ z).via fun z => tell F (.inl (.inl (.oracle (.inl z)))), by cases z <;> exact ⟨rfl, one_pos, fun _ => trivial⟩,
      serve_call ..⟩
theorem relaying_calls (y) (x) (v) (hx : ¬ Keygen.Joins.Ideal.isOracle _ x) : Law.Calls (AfterKeygen.isOracle _) (relaying F C Λ c win out y x v) 0 ∧
    Law.Calls (!AfterKeygen.isOracle _ ·) (relaying F C Λ c win out y x v) (Keygen.Joins.Ideal.isMessage _ x).toNat := by
  obtain ⟨k, l⟩ := v
  rcases x with (⟨m, run, x⟩ | z | _) | z | ch | d | i
  · have e : relaying F C Λ c win out y (.later (.inl (m, run, x))) (k, l) =
        (·, k, l) <$> if Reshare.Joins.Runs l m then tell F (.inl (.inl (.step m run x))) else pure none := serve_call ..
    rw [e]
    by_cases go : Reshare.Joins.Runs l m
    · exact ⟨Law.calls_map.2 ((if_pos go).symm ▸ ⟨le_rfl, fun _ => trivial⟩), Law.calls_map.2 ((if_pos go).symm ▸ ⟨le_rfl, fun _ => trivial⟩)⟩
    · exact ⟨Law.calls_map.2 ((if_neg go).symm ▸ trivial), Law.calls_map.2 ((if_neg go).symm ▸ trivial)⟩
  · exact absurd rfl hx
  · exact ⟨trivial, trivial⟩
  · exact absurd rfl hx
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · cases k <;> first | exact ⟨trivial, trivial⟩ | exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · cases k <;> exact ⟨trivial, trivial⟩
variable {B : Keygen.Joins.Ideal.Adversary ((game F C Λ c win out).over weights)} {q d h M : ℕ}
theorem lowered_eq (y) : lowered B y = (fun r => out r.1) <$>
    (B (IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1)).serve (relaying F C Λ c win out y) (.choosing, ∅) :=
  congrArg (_ <$> ·) (serve_via ..)
theorem acting (u : Acting B q d h M) : Acts (AfterKeygen.isOracle _) q d h (lowered B) ∧ Sends (AfterKeygen.isOracle _) (lowered B) M := by
  have ne := nonempty_call ((game F C Λ c win out).over weights)
  have ne' := nonempty_reply (F := rehashed F)
  have : Nonempty α := nonempty_end ne (B Whole.View.start.table)
  refine ⟨?_, fun y => ?_⟩
  · have a := (u.1.input fun y : Reshare.Given (rehashed F) => IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1).code
      (c := fun _ => false) (M := 0) (o' := AfterKeygen.isOracle _)
      ⟨Reshare.Given (rehashed F) × Turns.Keys.Stage × Finset Party, fun y => pure (y, y, .choosing, ∅),
        fun x s => (fun r => (r.1, s.1, r.2)) <$> relaying F C Λ c win out s.1 x s.2, fun a _ => pure (out a)⟩
      (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) (fun x s hx => ?_) (fun _ => calls_none _) (fun _ => trivial)
      (fun x s hx _ => Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (relaying_calls s.1 x s.2 hx).1 (Nat.zero_le _)))) fun _ _ _ => trivial
    · refine a.same fun y => Prog.Same.of_eq ?_
      rw [lowered_eq]
      have := serve_abs (fun v => (y, v)) (h := relaying F C Λ c win out y)
        (h' := fun x s => (fun r => (r.1, s.1, r.2)) <$> relaying F C Λ c win out s.1 x s.2) (fun _ _ => rfl)
        (B (IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1)) (.choosing, ∅)
      show _ = Prog.serve _ _ (y, Turns.Keys.Stage.choosing, ∅) >>= fun r => pure (out r.1)
      rw [← this, bind_map_left]; rfl
    · obtain ⟨f, v, e⟩ := relaying_marked s.1 x s.2 hx
      exact ⟨f, v, by simp only [e, Functor.map_map]⟩
  · rw [lowered_eq]
    refine Law.calls_map.2 (one_mul M ▸ OnRequest.calls_serve (k := 1) (fun x v => ?_) (u.2 _) _)
    by_cases hx : Keygen.Joins.Ideal.isOracle _ x
    · obtain ⟨f, v, e⟩ := relaying_marked y x v hx
      rw [e]
      refine Law.calls_map.2 ?_
      rcases f with _ | _ | ⟨z, f⟩
      exacts [trivial, v.elim, ⟨by simp [v.1], fun r => by have := v.2.2 r; rcases e' : f r with _ | _ | _ <;> rw [e'] at this; exacts [trivial, this.elim, absurd this.2.1 (by simp)]⟩]
    · exact Law.calls_mono (relaying_calls y x v hx).2 (one_mul _).ge

/-! ## The terms read the distribution of the program alone -/
section
variable {I Q β : Type} {R : Q → Type}
theorem same_chance (Γ : Game I R β) {D D' : I → Prog Q R β} (e : ∀ i, Same (D i) (D' i)) : Γ.chance D = Γ.chance D' :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((Ideal.same_run _ e ()).fixed_eq _)
theorem same_collision {p p' : Common.Closed (Option (Hashed E L × Hashed E L))} (e : p.Same p') : Reshare.collision F p = Reshare.collision F p' :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((e.map _).fixed_eq _)
attribute [local irreducible] Prog.Same in
theorem same_msis {B B'} (e : ∀ a, Prog.Same (B a) (B' a)) : World.rom.msis65 B = World.rom.msis65 B' := by
  unfold World.msis65 World.msis
  refine Prog.Same.pr (Prog.Same.right _ fun a => ?_) _
  exact (e a).left _
attribute [local irreducible] Prog.Same in
theorem same_success (G : Reshare.Strong.Course F R) (w : Win E L kem β) {A A' : Reshare.Given F → Prog Q R β} (e : ∀ y, (A y).Same (A' y)) :
    G.success w A = G.success w A' := by
  rw [Reshare.Strong.Course.success, Reshare.Strong.Course.success]
  refine Prog.Same.pr (Prog.Same.right _ fun k => Prog.Same.right _ fun y => ?_) _
  exact (Prog.Same.serve (e _) _ _).left _
set_option exponentiation.threshold 600 in
theorem same_terms {A A' : AfterKeygen.Adversary F} (e : ∀ y, Same (A y) (A' y)) : AfterKeygen.outer F C A = AfterKeygen.outer F C A' ∧
    AfterKeygen.machinery F C A = AfterKeygen.machinery F C A' ∧ AfterKeygen.core F C A = AfterKeygen.core F C A' := by
  obtain ⟨o, m, k⟩ := Reshare.solvers_named_after_ideal_keygen E L kem F C A
  obtain ⟨o', m', k'⟩ := Reshare.solvers_named_after_ideal_keygen E L kem F C A'
  rw [o, o', m, m', k, k']
  exact ⟨congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_collision (Ideal.same_run _ e ())) (congrArg (max 0) (congrArg₂ (· - ·)
      (same_chance _ (Ideal.same_run _ e)) (same_chance _ (Ideal.same_run _ e))))) (Finset.sum_congr rfl fun _ _ => same_advantage _ (Ideal.same_run _ e ())),
    congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_advantage _ (Ideal.same_run _ e ())) (same_advantage _ (Ideal.same_run _ e ())))
      (same_advantage _ (Ideal.same_run _ e ()))) (Finset.sum_congr rfl fun _ _ => same_advantage _ (Ideal.same_run _ e ())),
    congrArg _ (same_nma _ _ (Ideal.same_run (AfterKeygen.Solver.forger F C) e))⟩
set_option exponentiation.threshold 600 in
theorem same_listed (S : Reshare.Strong.Solvers F R) {A A' : Reshare.Strong.Lister F R} (e : ∀ y, Same (A y) (A' y)) (f) :
    S.terms A (advantage Graupel.generator) (World.rom.nma65 true) (S.outer C A) f =
      S.terms A' (advantage Graupel.generator) (World.rom.nma65 true) (S.outer C A') f :=
  congrArg₂ (· + ·) (same_msis (Ideal.same_run _ e)) (congr (congrArg₂ f
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_collision (Ideal.same_run _ e ())) (congrArg (max 0) (congrArg₂ (· - ·)
      (same_chance _ (Ideal.same_run _ e)) (same_chance _ (Ideal.same_run _ e))))) (Finset.sum_congr rfl fun _ _ => same_advantage _ (Ideal.same_run _ e ())))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_advantage _ (Ideal.same_run _ e ())) (same_advantage _ (Ideal.same_run _ e ())))
      (same_advantage _ (Ideal.same_run _ e ()))) (Finset.sum_congr rfl fun _ _ => same_advantage _ (Ideal.same_run _ e ()))))
    (congrArg _ (same_nma _ _ (Ideal.same_run S.forger e))))
end

/-! ## The bounds -/
theorem secure_of (carries : Carries) (step : Step F C c win out) {b}
    (le : ∀ Λ (B : Keygen.Joins.Ideal.Adversary ((game F C Λ c win out).over weights)) q d h M, Acts (AfterKeygen.isOracle _) q d h (lowered B) →
      Sends (AfterKeygen.isOracle _) (lowered B) M → (Generated.course (rehashed F) C c.ideal.test).success win (lowered B) ≤ b (lowered B) q d h M) :
    Secure F C c win out b := fun R J loads => carries _ _ _ R J loads _ α _ _ _ _ (step _).1 fun B q d h M w =>
  ((step _).2 B).trans (add_le_add_right (le _ B q d h M (acting w).1 (acting w).2) _)
attribute [local irreducible] Reshare.collision Layer.run advantage Game.chance rungs prfs lowered in
theorem unforgeable (carries : Carries) : Unforgeable := fun c E L kem F C blind fit x hx y hy z hz ε pos correct fits => by
  have step := steps c E L kem F C blind fit
  have ne := nonempty_reply (F := rehashed F)
  have ne' : ∀ x, Nonempty (Reshare.Strong.Generated.Reply (rehashed F) x) := ne
  obtain ⟨same, one, many⟩ := hashes E L kem F C
  have sum {a a' b : ℝ} (h : a ≤ a') (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) :
      a + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs (rehashed F)) (q level) ≤
        a' + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (q level) := by rw [same]; linarith
  have D (q d k M : ℕ) : (0 : ℝ) ≤ d * q + calls k M := add_nonneg (by positivity) (Top.calls_nonneg ..)
  refine ⟨secure_of carries step.1 fun _ B q d h M ⟨𝒜, caps, e⟩ w => ?_, fun n => secure_of carries (step.2 n) fun _ B q d h M ⟨𝒜, caps, e⟩ w => ?_⟩
  · have top := Reshare.quantum_unforgeable_after_ideal_keygen E L kem _ C ε 𝒜 q d h M fits pos correct caps fun y => same_calls (e y) (w y)
    obtain ⟨a, b, k⟩ := same_terms (C := C) e
    dsimp only at top
    rw [← a, ← b, ← k, ← same_real, ← same_success _ _ e, same_real] at top
    refine (same_real _ _).le.trans (le_trans ?_ (top.trans ((AfterKeygen.Solver.rises _ C _ hx (Top.key_term hy) (D ..) pos).2.trans ?_)))
    · cases c
      exacts [Reshare.answered_after_ideal_keygen .., le_rfl]
    have cca := Reshare.ideal_keygen_from_cca E L kem (rehashed F) C (lowered B)
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact quantumBound_outer (sum (one _) _)
    · exact quantumBound_outer ((cca.2 ρ _ cca.1).1.trans (sum (one _) _))
  · let ℬ : Reshare.Strong.QuantumLister (rehashed F) (AfterKeygen.Reply _) := ⟨𝒜.S, 𝒜.start, fun y => (𝒜.tree y).mapOut (Keygen.Joins.first n)⟩
    have sh (y) : ℬ.shadow y = Keygen.Joins.first n <$> 𝒜.shadow y := Hiding.shadow_mapOut ..
    have alike (y) : Same (lowered B y) (ℬ.shadow y) := by
      have twice : Keygen.Joins.first n <$> lowered B y = lowered B y := by
        rw [lowered_eq, Functor.map_map]
        exact congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1.1, r.1.2.1, l)) (List.take_take.trans (by rw [min_self])))
      exact sh y ▸ (Prog.Same.of_eq twice.symm).trans (Prog.Same.map (e y) _)
    have top := Reshare.quantum_by_points_after_ideal_keygen E L kem _ C ε ℬ q d h M n fits pos correct ⟨⟨caps.1, fun y => Hiding.caps_mapOut _ (caps.2 y)⟩,
      fun y => ⟨same_calls (alike y) (w y), sh y ▸ leaves_seq (leaves_all _) fun _ _ => List.length_take_le ..⟩⟩
    dsimp only at top
    rw [← same_listed _ alike, Reshare.Strong.Generated.forge, ← same_success _ _ alike] at top
    refine le_trans ?_ (top.trans (((Generated.onReal _ C n).rises _ hx (Top.key_term hy)
      (Reshare.Strong.Generated.generator_asks _ C _ n _) (D ..) pos _).2.trans (add_le_add_right ?_ _)))
    · cases c
      exacts [Reshare.by_points_readings_after_ideal_keygen.2 .., le_rfl]
    have cca := Reshare.Strong.Generated.fromCca E L kem (rehashed F) C n (lowered B)
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact quantumBound_outer (sum (many ..) _)
    · exact (cca.2.1 ρ _ cca.1 ..).2.trans (quantumBound_outer (sum (many ..) _))
end Graupel.Keygen.Quantum.Joins.Moving
