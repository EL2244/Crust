import Graupel.Keygen.Quantum.Proof.Ideal.Solvers
import Graupel.Keygen.Program.Quantum.Main
import Graupel.Keygen.Program.Proof.Dealerless
import Graupel.Keygen.Links.Proof.ManyCosts
import Graupel.Keygen.Whole.Proof.Join
import Graupel.Keygen.Whole.Proof.Figures
/-! # The bound on ideal channels, and the game as a quantum program -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Common Common.Threshold Common.Hop Whole _root_.Quantum
open Program.Quantum (Suits Plays byBorn idealMark)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-! ## The game -/
theorem suits : Suits (host T N C loads F) (marked T N F) 8960 := by
  refine ⟨?_, fun _ _ _ _ _ _ => trivial, ?_, fun _ _ => trivial, fun f s => Law.calls_map.2 ?_⟩
  · rintro ((z | _ | _ | _) | z | _) ⟨s, g, l⟩ hx <;> try cases hx
    · exact ⟨call (Sum.inl z), ⟨rfl, one_pos, fun _ => trivial⟩, if_pos trivial⟩
    · exact ⟨call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · rintro (x | z | ⟨i, r⟩) ⟨s, g, l⟩ hx
    · refine calls_ite (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (c := fun _ => true)
        ((Links.Many.move_costs (a := 1) x g).calls fun _ => le_rfl) fun _ => calls_one _) ?_)) trivial
      split_ifs <;> omega
    · exact absurd rfl hx
    · exact calls_ite trivial (Law.calls_map.2 (Law.calls_mono (Counting.step_calls ..) (by omega)))
  · refine Law.calls_mono (calls_via (k := 1) (c := fun _ => true) (n := 4) ?_ fun _ => calls_one _) (by omega)
    exact calls_add (m := 0) (calls_add (m := 0) (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law fun _ => trivial) fun _ => trivial
theorem born {α : Type} (H : Host α) {o o'} (a : Program.Quantum.Answers H o) (e : ∀ x, o' x → ∃ y, x = .inl y ∧ o y)
    (𝒜 : Program.Quantum.Ideal H) {q d h} (u : 𝒜.Caps o' 1 q d h) : Program.Quantum.ByBorn H.ν
      (after H.init fun y => (𝒜.tree y.1).serve (H.ideal N C) (fun a s => H.last a s.2) (false, y.2)) 𝒜.start (H.chance N C 𝒜.shadow) := by
  refine byBorn (q := q) (d := d) _ u.1 (.after (calls_none _) fun y => Plays.loose (p := 𝒜.shadow y.1) ⟨.refl _, u.2 y.1⟩ (fun x s hx => ?_)
    (fun a (s : Bool × H.S) => H.last a s.2) _)
  obtain ⟨x, rfl, hy⟩ := e x hx
  obtain ⟨f, v, e⟩ := a x s.2 hy
  exact ⟨f, v, by simp only [Host.ideal, e, Functor.map_map]⟩
theorem played : Played := fun T N C loads _ F => ⟨suits T N C loads F, fun 𝒜 _ _ _ u => born N C _ (suits T N C loads F).marked
  (by rintro (x | _) hx; exacts [⟨x, rfl, hx⟩, by cases hx]) 𝒜 u⟩

/-! ## The terms read the distribution of the program alone -/
theorem same_run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {A B : I → Prog Q R α}
    (e : ∀ i, Same (A i) (B i)) (j) : (L.run A j).Same (L.run B j) :=
  ((Prog.Same.right (L.first j) fun y => (Prog.Same.serve (e y.1) L.host y.2).left fun r => L.last r.1 r.2).serve _ _).map _
theorem same_advantage {Q : Type} {R : Q → Type} (Γ : Bool → Game Unit R Bool) {D D' : Prog Q R Bool} (e : D.Same D') :
    advantage Γ D = advantage Γ D' := by
  have one (b : Bool) : (Γ b).chance (fun _ => D) = (Γ b).chance fun _ => D' :=
    congrArg (fun p : PMF Bool => (p true).toReal) ((same_run _ (fun _ => e) ()).fixed_eq _)
  rw [advantage, advantage, one, one]
attribute [local irreducible] Prog.Same in
theorem same_nma {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (V : Env Q R) {B B' : Γ.PK → Prog Q R (Bytes × Γ.Sig)}
    (e : ∀ k, (B k).Same (B' k)) : Γ.nma V B = Γ.nma V B' := by
  rw [SigScheme.nma, SigScheme.nma]
  refine Prog.Same.pr (Prog.Same.right _ fun k => ?_) _
  exact (e k.1).left _
attribute [local irreducible] Prog.Same in
theorem same_forge {A B : IdealKeygen.Adversary F T N} (e : ∀ y, (A y).Same (B y)) (test) :
    IdealKeygen.forge F T N C test A = IdealKeygen.forge F T N C test B := by
  rw [IdealKeygen.forge, IdealKeygen.forge]
  refine Prog.Same.pr (Prog.Same.right _ fun y => ?_) _
  exact (Prog.Same.serve (e y.1) _ _).left _
set_option exponentiation.threshold 600 in
theorem same_terms {A B : IdealKeygen.Adversary F T N} (e : ∀ y, Same (A y) (B y)) :
    IdealKeygen.outer F T N C A = IdealKeygen.outer F T N C B ∧
    IdealKeygen.machinery F T N C A = IdealKeygen.machinery F T N C B ∧ IdealKeygen.core F T N C A = IdealKeygen.core F T N C B := by
  obtain ⟨m, c⟩ := IdealKeygen.Solver.named E F T N C A
  obtain ⟨m', c'⟩ := IdealKeygen.Solver.named E F T N C B
  refine ⟨congrArg₂ (· + ·) (same_advantage _ (same_run _ e ()))
    (congrArg (fun p : PMF Bool => (p true).toReal) (((same_run _ e ()).map _).fixed_eq _)), ?_, ?_⟩
  · rw [m, m']
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_advantage _ (same_run _ e ())) (same_advantage _ (same_run _ e ())))
      (same_advantage _ (same_run _ e ()))) (Finset.sum_congr rfl fun m _ => same_advantage _ (same_run _ e ()))
  · rw [c, c']
    exact congrArg _ (same_nma _ _ (same_run (IdealKeygen.Solver.forger F T N C) e))

/-! ## The bound -/
theorem acts_untied {A : Whole.Adversary T N C loads F} {q d h M : ℕ} (u : Acts (isOracle T N F) q d h A) (s : Sends (isOracle T N F) A M) :
    Acts (IdealKeygen.isOracle F T N) q d (h + 3 * M) (untied T N C loads F A) := by
  have a := Acts.run (R := Tamper.Named (Whole.Call.Ans T N F) Names) u (toIdeal T N C loads F) (B := fun _ => True) (w₁ := 0) (w := 3) (w₃ := 0) (passes_toIdeal T N C loads F).marked s
    (fun y => Law.calls_iff.1 (Counting.first_calls T N C loads F (fun _ => le_rfl) y))
    (fun x t hx _ => Law.calls_iff.1 (Law.calls_mono (message_calls T N C loads F x t hx).1 (by simp [hx]))) fun _ _ _ => trivial
  have b := a.run (reseed T N F) (c := fun _ => false) (M := 0) (B := fun _ => True) (w₁ := 0) (w := 0) (w₃ := 0) (passes_reseed T N F).marked
    (fun _ => calls_none _) (fun _ _ _ => trivial) (fun x t hx _ => Law.calls_iff.1 (Law.calls_mono (reseed_calls T N F
      (fun s t x b => (IdealKeygen.Tied.exchange_calls F T N s t x b).1) x t) (by simp [hx]))) fun _ _ _ => trivial
  rwa [run_reseed] at b
theorem holds (down : ToIdeal) : Holds plain := fun T N C loads E F ε A q d h M h1 h2 h3 h4 blind right u s => by
  obtain ⟨𝒜, caps, e⟩ := acts_untied T N C loads F u s
  obtain ⟨b, c, f⟩ := same_terms T N C F e
  refine (down T N C loads E F A h1 h2 h3).trans (add_le_add_right (Join.price_mono (Env.pr_nonneg ..)
    ((IdealKeygen.Tied.tied_le F T N C blind _ (.inr rfl)).trans ((same_forge T N C F e _).trans_le ?_))) _)
  rw [b, c, f]
  exact quantum_unforgeable_after_ideal_keygen E F T N C ε 𝒜 q d _ _ h1 h2 h3 h4 right caps fun y =>
    same_calls (e y) (sends_untied T N C loads F s y)
theorem holds_replaced (down : ToIdeal) {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) : Holds (replaced x y) :=
  fun T N C loads E F ε A q d h M h1 h2 h3 h4 blind right a s => by
  have D : 0 ≤ depth q d h M := add_nonneg (by positivity) (Top.calls_nonneg ..)
  obtain ⟨o, -⟩ := IdealKeygen.signs F T N C (untied T N C loads F A)
  exact (holds down T N C loads E F ε A q d h M h1 h2 h3 h4 blind right a s).trans (add_le_add_right (Join.price_mono
    (add_nonneg o (sq_nonneg _)) (IdealKeygen.rises F T N C _ u (Top.key_term v) D h4).2) _)
attribute [local irreducible] Program.Quantum.lifted in
theorem joins {b : Bound} (u : Holds b) : Joins b := fun T N C loads E F ε R n 𝒜 q d h M s h0 blind right c => by
  have e : idealMark (Program.single (host T N C loads F)) (marked T N F) = isOracle T N F := funext fun | .inl _ | .inr _ => rfl
  have l := (Program.Quantum.Main.lifted _ _ _ T N C R n 𝒜 q d h M c).2.1
  rw [e] at l
  exact (Program.Quantum.Main.on_network _ _ _ T N C R n 𝒜 q d h M s (Program.Quantum.Main.first_session _ _ _ _ (suits T N C loads F)).marked
    c).trans (Program.Dealerless.step ((Program.Main.first_session ..).trans_le
      (u T N C loads E F ε _ q d h M s.2.1 s.2.2.1 s.2.2.2 h0 blind right (.of_caps l.1) l.2)))
theorem unforgeable (down : ToIdeal) : Unforgeable := ⟨holds down, joins (holds down)⟩
theorem fromStandard (down : ToIdeal) : FromStandard := fun _ u _ v => ⟨holds_replaced down u v, joins (holds_replaced down u v)⟩
theorem covers : Covers := fun _ _ _ _ _ _ A _ _ c =>
  let ⟨_, e, u⟩ := Program.Quantum.covered A fun _ => c.1; ⟨e ▸ Acts.of_caps u, fun _ => c.2⟩
theorem checks_small : Figure := by
  have a := Whole.Figure.up 137 (x := 0.74) (by norm_num) (by norm_num)
  have b := Whole.Figure.up 134 (x := 0.12) (by norm_num) (by norm_num)
  have c := Whole.Figure.up 139 (x := 0.1) (by norm_num) (by norm_num)
  have d := Whole.Figure.low 131 (x := 0.5) (by norm_num)
  unfold Figure checks
  norm_num [Checks.P'] at a b c d ⊢
  linarith
end Graupel.Keygen.Quantum.Ideal
