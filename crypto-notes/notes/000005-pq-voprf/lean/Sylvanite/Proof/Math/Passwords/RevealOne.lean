import Sylvanite.Proof.Math.Passwords.RevealView
import Sylvanite.Proof.Math.Passwords.Rom
import Sylvanite.Proof.Math.Passwords.Qrom
/-! Hashing keyed with one secret, for events of small probability. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Uc Sylvanite.Comp Privacy
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {α : Type}

theorem Concave.lint {f g} (hf : Concave f g) {Q : Type} {R : Q → Type} [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {T τ} {a b : (∀ q, R q) → ℝ≥0∞}
    (hb : @Measurable _ _ (@MeasurableSpace.pi _ R fun _ => ⊤) _ b) (h : ∀ ω, a ω ≤ f T τ (b ω)) :
    ∫⁻ ω, a ω ∂fnLaw R ≤ f T τ (∫⁻ ω, b ω ∂fnLaw R) := by
  simpa using (lintegral_mono h).trans (hf.avg T (fnLaw R) (τ := fun _ => τ) measurable_const hb)

section
variable {R' A K P : Type} {RP : P → Type} [DecidableEq R'] [Fintype A] [Nonempty A] [DecidableEq P]
  [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] {ins : R' → A → Bytes} {π : A → K} {lam : ℝ≥0∞}
  (hi : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
  (hl : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam) {f g} (hp : ef.Peeks f) (hf : Concave f g)
include hi hl hp hf

theorem one_flat {c : GProg ef (Unit × R') (fun _ => Block) α} {T : ℕ} (hc : c.Cost (wG ef) T) (E) :
    Pr (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) E ≤
      f T (T * lam) (Pr (out (unif _) (gflat ef c) []) E) := by
  classical
  let μ := PMF.uniformOfFintype (Unit × Unit → A)
  rw [show out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) [] =
      out (unif _) (.sample μ fun κ => (gflat ef c).subst (patch ins κ)) [] by
    rw [out_eager, out_sample]
    exact congrArg _ (funext fun κ => out_patch hi (fun _ _ _ => Subsingleton.elim _ _) _), pr_out, pr_out]
  refine hf.lint (meas_pr_eval _ _) fun ω => ?_
  let ω' : (Unit × Unit → A) → ∀ q : (Unit × R') ⊕ Bytes, SumR (fun _ => Block) H q := fun κ => fun
    | .inl q => ω (.inl q)
    | .inr s => if h : ∃ q : Unit × R', ins q.2 (κ (q.1, ())) = s then ω (.inl h.choose) else ω (.inr s)
  have e : ∀ κ, ((gflat ef c).subst (patch ins κ)).eval ω = (gflat ef c).eval (ω' κ) := fun κ =>
    eval_subst_of _ _ _ (by
      rintro (q | s)
      · simp [patch, ω']
      · simp only [patch, ω']; split_ifs <;> exact eval_ask _ _) _
  have := (hides hp hf μ (fun κ => both fun s => ω' κ (.inr s)) (both fun s => ω (.inr s))
    (fun κ _ x => ∃ q : Unit × R', x = .inl (ins q.2 (κ (q.1, ())))) (p := lam)
    (w := wI ef) ?_ ?_ (fun _ => .inr le_rfl) (cost_toI hc fun g => ω (.inl g)) fun _ => E).1
  · simp only [ex_const] at this
    rw [← run_toI, Pr_map, Comp.eval, pr_bind_ex]
    simp only [e, ← run_toI, Pr_map]
    exact this
  · rintro κ φ (s | p) h
    · exact dif_neg fun ⟨q, e⟩ => h ⟨q, by rw [e]⟩
    · rfl
  · intro _ x
    by_cases h : ∃ r a, x = .inl (ins r a)
    · obtain ⟨r, a, rfl⟩ := h
      exact (Pr_mono _ fun κ _ ⟨q, h⟩ => (hi _ _ _ _ (Sum.inl.inj h)).2.symm).trans
        (pr_cell hl ((), ()) (fun _ => π a) fun _ _ => rfl)
    · rw [pr_eq_zero fun κ _ ⟨q, e⟩ => h ⟨_, _, e⟩]; exact zero_le

theorem one_G {c : GProg ef ((Unit × R') ⊕ P) (SumR (fun _ => Block) RP) α} {T : ℕ} (hT : c.Cost (wG ef) T) (E) :
    Pr (out (unif _) (gflat ef (c.subst (gkeyed ins))) []) E ≤
      f T (T * lam) (Pr (out (unif _) (gflat ef c) []) E) := by
  rw [(renames_kP (fun u : Unit => (u, ())) fun _ _ _ => rfl).pr, (renames_kP id Function.injective_id).pr]
  refine hf.lint (meas_cond _ _) fun Γ => ?_
  rw [gflat_kP, gflat_kP]
  convert one_flat hi hl hp hf (c := c.subst (trP id Γ)) (T := T) ?_ E using 3
  · rw [← gflat_sim, ← gflat_map]
    congr 1
    clear hT
    induction c with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih =>
      rcases q with (⟨u, r⟩ | p) | q
      · exact congrArg (Comp.query _) (funext fun a => congrArg (Comp.query _) (funext ih))
      · exact ih _
      · exact congrArg (Comp.query _) (funext ih)
  · exact Cost.subst (by
      rintro ((g | p) | q)
      exacts [Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _, Cost.ask (R := SumR _ (HAns ef)) _]) hT
end

theorem keyOne_of {f g} (hp : ef.Peeks f) (hf : Concave f g) :
    KeyOne ef blank fun T lam => f T (T * lam) := by
  intro U Rest R' A K P α RP _ _ _ _ _ _ _ _ ins idx ins' π lam hi hl c T E a hT ha
  refine le_trans ?_ (hf.mono T le_rfl ha)
  rw [krun_eq, krun_eq, renames_kV.pr, renames_kV.pr]
  refine hf.lint (meas_cond _ _) fun Φ => ?_
  rw [flat_kV, flat_kV]
  convert one_G hi hl hp hf (cost_vG ins idx Φ hT fun _ => False) E using 4
  clear hT ha
  generalize (fun _ : U => False) = V
  induction c generalizing V with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b V)
  | query q k ih =>
    rcases q with (e | s | p) | (r | W | u) | ⟨u, r⟩ | p <;> first
      | exact ih _ _
      | exact congrArg (Comp.query _) (funext fun a => ih a V)
      | exact congrArg (Comp.query _) (funext fun a => congrArg (Comp.query _) (funext fun b => ih b V))

variable (blank)
theorem keyOne_rom : KeyOne (Effect.rom O) blank Loss.rom.one := keyOne_of peeks_rom concave_rom

/-- The law for one keyed secret under quantum access, with loss `Loss.qrom.one`. -/
theorem keyOne_qrom (M : Quantum.Reg X) :
    KeyOne (Effect.quantum O M) blank Loss.qrom.one :=
  fun ins idx ins' π lam hi hl c T E a hT ha =>
    (keyOne_of peeks_quantum concave_quantum ins idx ins' π lam hi hl c T E a hT ha).trans (by
      have h : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
        rcases eq_or_ne x ⊤ with rfl | hx
        · simp
        rcases eq_or_ne y ⊤ with rfl | hy
        · simp
        lift x to NNReal using hx
        lift y to NNReal using hy
        exact_mod_cast (show ((x : ℝ) + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 by nlinarith [sq_nonneg ((x : ℝ) - y)])
      refine (h _ _).trans_eq ?_
      rw [mul_pow, Quantum.rt_sq, Quantum.rt_sq, Loss.qrom]; ring)

end Sylvanite.Pw
