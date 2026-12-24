import Sylvanite.Proof.Math.Passwords.LawsInst
/-! Hashes keyed with one secret: no factor for the number of calls, and no loss if there is no call. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp

variable {O : Type} [Fintype O] [Nonempty O]

/-- `Laws.keys` for one secret. -/
def OneSecret (M : Model X (RX O)) (loss : ℕ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ {Rest A K P α : Type} {RP : P → Type} [DecidableEq Rest] [DecidableEq P]
    [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) (π : A → K) (lam : ℝ≥0∞)
    (_ : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
    (_ : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
    (c : M.Adv ((Unit × Rest) ⊕ P) (SumR (fun _ => Block) RP) α) (T N : ℕ),
    Hashes c T → Calls c (Sum.elim (fun _ => 1) fun _ => 0) N →
    Close (loss T lam) (runP M (c.subst (keyed M ins))) (runP M c)

theorem oneSecret_of {ef : Effect O} {blank : O} {f g} (hp : ef.Peeks f) (hf : Concave f g) :
    OneSecret (ef.model blank) fun T lam => g T (T * lam) + lam :=
  fun _ _ _ hi hl _ _ _ hT hN => keys_model (fun _ h _ => by simpa using keys_fin hi hl hp hf h) hT hN

theorem oneSecret_rom (blank : O) : OneSecret ((Effect.rom O).model blank) fun T lam => T * lam + lam :=
  oneSecret_of peeks_rom concave_rom

theorem oneSecret_qrom (blank : O) (M : Quantum.Reg X) :
    OneSecret ((Effect.quantum O M).model blank) fun T lam => 4 * Quantum.rt (T * (T * lam)) + lam :=
  oneSecret_of peeks_quantum concave_quantum

/-- Substitutions that agree on the queries of weight zero. -/
theorem subst_congr_zero {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {c : Comp Q R α}
    (h : c.Cost w 0) {g g' : ∀ q, Comp Q' R' (R q)} (e : ∀ q, w q = 0 → g q = g' q) : c.subst g = c.subst g' := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    simp only [subst_query, e q (by omega)]
    exact congrArg _ (funext fun r => ih r ((hk r).mono (by omega)))

/-- A program that makes no keyed call does not see the secret. -/
theorem keyed_unused {ef : Effect O} {blank : O} {U Rest A P α : Type} {RP : P → Type} [DecidableEq U]
    [DecidableEq Rest] [DecidableEq P] [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → A → Bytes) {c : (ef.model blank).Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α}
    (h : Calls c (Sum.elim (fun _ => 1) fun _ => 0) 0) :
    runP _ (c.subst (keyed _ ins)) = runP _ c := by
  let c₀ : (ef.model blank).Adv P RP α := via (RG := SumR (fun _ => Block) RP)
    (fun | .inl _ => .pure (Classical.arbitrary _) | .inr p => Model.call p) c
  have a := reindex (ef := ef) (blank := blank) (RP' := SumR (fun _ : U => A) RP) (ι := Sum.inr) Sum.inr_injective
    (fun _ => id) (fun _ => (PMF.map_id _).trans (unif_eq ..)) c₀
  have b := reindex (ef := ef) (blank := blank) (RP' := SumR (fun _ : U × Rest => Block) RP) (ι := Sum.inr)
    Sum.inr_injective (fun _ => id) (fun _ => (PMF.map_id _).trans (unif_eq ..)) c₀
  refine Eq.trans ?_ (a.trans (b.symm.trans ?_)) <;> congr 1 <;> simp only [c₀, via, subst_subst]
  · refine subst_congr_zero h ?_
    rintro (q | q | p) e
    · rfl
    · exact absurd e one_ne_zero
    · rfl
  · refine (subst_congr_zero h ?_).trans (subst_ask_id c)
    rintro (q | q | p) e
    · rfl
    · exact absurd e one_ne_zero
    · rfl

end Sylvanite.Pw
