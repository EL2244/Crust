import Graupel.Keygen.Quantum.Proof.Late.Named
import Graupel.Keygen.Quantum.Proof.Late.Plan
import Graupel.Keygen.Links.Proof.ManyGuess
/-! # The two steps give the claim for one session, and the guess gives it for many -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links Links.Counts
open Graupel.Proof.Whole (costs_map costs_serve costs_drawn costs_of_calls sided)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {Q g q d h M : ℕ}

theorem onRandom (hops : Hops) (sims : Simulates) : OnRandom := fun Λ T N C loads E F A q d h M l l' u s =>
  (hops Λ T N C loads E F A q d h M l l' u s).trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left
    (ENNReal.toReal_le_of_le_ofReal (Env.pr_nonneg ..) (sims Λ T N C loads E F A l l')) _)) _)

instance : (x : Links.Call Λ T N F ⊕ Names) → Nonempty (Tamper.Named (Links.Call.Ans Λ T N F) Names x)
  | .inl (.inl x) => ⟨Tamper.refusal F T N x⟩
  | .inl (.inr (.inl (.projection _))) | .inl (.inr (.inl (.claims _))) | .inl (.inr (.inl (.forms _))) => ⟨0⟩
  | .inl (.inr (.inr (.inl _))) => ⟨0⟩
  | .inl (.inr (.inr (.inr _))) => ⟨none⟩
  | .inr _ => ⟨()⟩
instance : (x : Among Λ T N F ⊕ Names) → Nonempty (Tamper.Named (Among.Ans Λ T N F) Names x)
  | .inl (.pub z) => ⟨z.dist.support_nonempty.some⟩
  | .inl (.name _) | .inr _ => ⟨()⟩
  | .inl (.within ..) => ⟨none⟩
instance : (x : Links.Call Λ T N F ⊕ Names) → Nonempty (Tamper.Named (wire Λ T N C loads F).R Names x) :=
  inferInstanceAs ((x : Links.Call Λ T N F ⊕ Names) → Nonempty (Tamper.Named (Links.Call.Ans Λ T N F) Names x))
instance : Nonempty (Forgery types) := ⟨⟨⟨Whole.View.start.table.pk, committee 0 0⟩, [], ⟨[], 0, 0⟩⟩⟩
/-- A layer whose answers to marked calls lean makes no other call for them. -/
theorem sends_run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o c : Q → Bool} {o' : Q' → Bool} {k}
    {A : I → Prog Q R α} (marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f)
    (first : ∀ j, Law.Calls (onBelow (!o' ·)) (L.first j) 0) (host : ∀ x s, ¬ o x → Law.Calls (onBelow (!o' ·)) (L.host x s) (c x).toNat)
    (last : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0) (few : ∀ i, Law.Calls c (A i) M) : Sends o' (L.run A) M := fun j => by
  have quiet {β : Type} (f : Prog (Q' ⊕ L.Z) (Two R' L.V) β) : ∀ k, Leans o' f k → Law.Calls (onBelow (!o' ·)) f 0 := by
    induction f with
    | ret => exact fun _ _ => trivial
    | draw => exact fun _ u => u.elim
    | ask x f ih =>
      rcases x with x | z
      · exact fun _ u => ⟨by simp [u.1], fun r => by obtain ⟨b, e⟩ := u.2 r; rw [e]; trivial⟩
      · exact fun _ u => ⟨le_rfl, fun r => ih r _ (u.2 r)⟩
  refine Law.calls_map.2 (MoulinUnaided.Joined.serve_calls (c := onBelow (!o' ·)) ?_ (Hop.calls_le (m := M + 0) (first j) (fun y =>
    Hop.calls_add (MoulinUnaided.Joined.serve_calls (fun x s => ?_) (few y.1) _) fun r => last r.1 r.2) (by omega)) _)
  · rintro (x | z) t
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
  · by_cases hx : o x
    · obtain ⟨f, u, e⟩ := marked x s hx
      rw [e]; exact Law.calls_map.2 (Law.calls_mono (quiet f k u) (Nat.zero_le _))
    · exact host x s hx
theorem acts_simulate {A : Links.Adversary Λ T N C loads F} (u : Acts mark q d h A) (s : Sends mark A M) :
    Acts (Whole.isOracle T N F) q d (h + 3 * M) (simulate T N C F A) ∧ Sends (Whole.isOracle T N F) (simulate T N C F A) M := by
  refine ⟨u.run (simulator Λ T N C F) (w := 3) (w₁ := 0) (w₃ := 0) (B := fun _ => True) leans_simulator s (fun _ _ _ => trivial)
    (fun x t hx _ => Law.calls_iff.1 ?_) fun _ _ _ => trivial,
    sends_run leans_simulator (fun _ _ _ => trivial) (fun x t hx => ?_) (fun _ _ => trivial) s⟩
  · refine Law.calls_mono ((weighs_simulator (a := 1) (b := 0) (e := 0) x t hx).calls ?_) (by simp [hx])
    rintro (y | _)
    · simp only [Sum.elim_inl, Counts.ideal]; cases Whole.isOracle T N F y <;> simp
    · exact le_rfl
  · refine Law.calls_mono ((weighs_simulator (a := 0) (b := 1) (e := 0) x t hx).calls ?_) (by simp [hx])
    rintro (y | _)
    · simp only [Sum.elim_inl, Counts.ideal]; cases Whole.isOracle T N F y <;> simp
    · exact le_rfl
theorem acts_atRun {A : (many Λ T N C loads F Q).Adversary} (u : Acts shared q d h A) (s : Law.Calls moves (A ()) M) :
    Acts mark q d (h + 8960 * M) (atRun g A) ∧ Sends mark (atRun g A) M := by
  refine ⟨u.run (guesser Λ T N C loads F Q g) (w := 8960) (w₁ := 0) (w₃ := 0) (B := fun _ => True) leans_guesser (fun _ => s) (fun _ => trivial)
    (fun x t hx _ => Law.calls_iff.1 ?_) fun _ _ _ => trivial,
    sends_run (L := guesser Λ T N C loads F Q g) leans_guesser (fun _ => trivial) (fun x t hx => ?_) (fun _ _ => trivial) fun _ => s⟩
  · refine Law.calls_mono ((weighs_guesser (a := 1) (b := 0) (e := 0) x t hx).calls ?_) (by simp)
    rintro (y | _)
    · simp only [Sum.elim_inl, rate]; cases mark y <;> simp
    · exact le_rfl
  · refine Law.calls_mono ((weighs_guesser (a := 0) (b := 1) (e := 0) x t hx).calls ?_) (by simp)
    rintro (y | _)
    · simp only [Sum.elim_inl, rate]; cases mark y <;> simp
    · exact le_rfl
theorem many (one : OnRandom) : Many := fun b holds Λ T N C loads E F Q ε A q d h M l l' few pos blind right u s => by
  refine (guess Λ T N C loads E F Q A).trans (sum_le_sum fun g _ => ?_)
  obtain ⟨u₁, s₁⟩ := acts_atRun (g := g) u s
  obtain ⟨u₂, s₂⟩ := acts_simulate u₁ s₁
  have near := one Λ T N C loads E F _ q d _ M l l' u₁ s₁
  have bound := holds T N C loads E F ε _ q d _ M l l' few pos blind right u₂ s₂
  refine (Real.sq_sqrt (Env.pr_nonneg ..)).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (near.trans ?_) 2)
  exact add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left bound _)) _
end Graupel.Keygen.Quantum.Late
