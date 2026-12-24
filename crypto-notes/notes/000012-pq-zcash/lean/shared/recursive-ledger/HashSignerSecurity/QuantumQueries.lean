import HashSignerSecurity.ConcreteBound
import HashSignerSecurity.VerifierTree
/-! Quantum queries; the last verification is run by the reduction. -/
open Classical Finset BigOperators
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds HashSigs.QuantumForgery
open WordSigSet (L Sig)
variable {c : Cf} {S : WordSigSet.Set} [F : Fact (Fit S)] {U : Type} [Fintype U]
variable (c) in
def W0.Wins {α : Type} (w : W0 S U) (Q : U → ℕ) (x : U × Dg × Sig K) (θ : List (Q0 U × α)) : Prop :=
  verify c S w.O (w.ak c x.1) x.2.1 x.2.2 ∧ ¬ asked θ (.corrupt x.1) ∧ ¬ asked θ (.sign x.1 x.2.1) ∧ Set.ncard {m | asked θ (.sign x.1 m)} ≤ Q x.1
variable (S U) in
noncomputable def bound (q e : ℕ) (Q : U → ℕ) : ℝ := let a := eps1 (ty S U); let b := 𝔼 l : (u : U) → Fin (Q u) → Dig S, eps2 (abs S U) (1 / 2 ^ (2 * (S.v - 1))) l
  2 * q * (√a + √b) + √(e * (a + b) + crd U ^ 2 / 2 * (5 / 2 ^ 256))
omit F in
theorem sqrt_ex {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {b} (h : ∀ ω, √(f ω) ≤ b) : √(𝔼 ω, f ω) ≤ b :=
  Real.sqrt_le_iff.2 ⟨(Real.sqrt_nonneg _).trans (h (Classical.arbitrary _)), expect_le univ_nonempty fun ω _ => (Real.sqrt_le_iff.1 (h ω)).2⟩
omit F in
theorem asked_of {Q A R B : Type} {g : Q → R} {θ : List (R × B)} {η : List (Q × A)} (h : θ.map Prod.fst = η.map fun e => g e.1) (r) : asked θ r ↔ ∃ q, asked η q ∧ g q = r := by
  have := congrArg (r ∈ ·) h; simpa [asked] using this
variable {G : QuantumForgery.Reg (Q0 U) (A0 S)} (hG : ∀ x, (G.pt x).isEval = true) {ψ : G.St} (hψ : ‖ψ‖ = 1) {q e : ℕ} (Q : U → ℕ)
include hG hψ
set_option synthInstance.maxSize 2000 in
theorem eufC {O} {p : QuantumForgery.Prog G O} (hq : nq p q) (hc : nc (·.isEval = true) p e) : √(𝔼 w : W0 S U, prob (fun _ => w.ans c) (fun _ θ => w.ForgeQ c Q θ) p [] ψ) ≤ bound S U q e Q := by
  have ev : ∀ x : Q0 U, (psi (S := S) c x).isEval = x.isEval := fun x => by cases x <;> first | rfl | (rw [psi]; split <;> rfl)
  rw [← (lens (S := S) (U := U) c).expect_get, ex_prod]
  refine sqrt_ex fun J => le_trans (Real.sqrt_le_sqrt (ex_le' fun w => ?_)) ((forgery_bound_quantum (abs S U) (mkF c S) (p.map (psi c) (fa J) []) ψ Q q e _ (mk_inj c) pr_lo (fun V T _ => pr_hit _ _)
    (fun x => (ev _).trans (hG x)) hψ (nq_map _ _ _ _ _ hq) (nc_map _ _ _ _ _ _ (by simpa only [ev] using hc))).trans (le_of_eq ?_))
  · rw [← funext (fa_real (J, w)), prob_map (psi c) (fa J) _ _ p [] [] ψ rfl]
    refine prob_mono ?_ _ _ _
    rintro ⟨x, η⟩ θ ⟨a, h⟩
    have h : ∀ y, asked η y ↔ asked θ (psi c y) := fun y => ⟨fun z => (asked_of h _).2 ⟨_, z, rfl⟩, fun z => have ⟨_, z, k⟩ := (asked_of h _).1 z; ((back_psi _).symm.trans ((congrArg back k).trans (back_psi _))) ▸ z⟩
    exact winQ (J, w) h a
  · simp only [bound, crd, card_D]; push_cast; ring_nf
theorem eufQ {O} (r : O → U × Dg × Sig K) {p : QuantumForgery.Prog G O} (hq : nq p q) (hc : nc (·.isEval = true) p e) : √(𝔼 w : W0 S U, prob (fun _ => w.ans c) (w.Wins c Q <| r ·) p [] ψ) ≤ bound S U q (e + nVf S) Q := by
  let rd : A0 S → Out := fun | .out y => y | _ => (Z, Z)
  let k := fun x => QuantumForgery.tp (R := G) (fun l => .ev ((r x).2.2.p, pt l)) rd x (cmp_verify (c := c) (S := S) (r x).2.1 (r x).2.2).choose (nVf S)
  refine le_trans (Real.sqrt_le_sqrt (expect_le_expect fun w _ => prob_bind (k := k) ?_ _ _ _)) (eufC (c := c) hG hψ Q (nq_bind (fun _ _ => nq_tp ..) p q hq) (nc_bind (k := k) (fun _ _ => nc_tp _ _ _ (by intro _; rfl) ..) p e hc))
  rintro x θ ψ ⟨a, b, d, f⟩
  have s := ((cmp_verify (c := c) (S := S) (r x).2.1 (r x).2.2).choose_spec (w.O (r x).2.2.p)).1
  refine prob_tp _ _ _ _ _ _ _ _ _ ((congrArg List.length s).trans_le (calls_sz F.out (by simp only [verify, ver, Bool.and_eq_true] at a; exact a.1.1.1)).2) fun η h => ?_
  have n : ∀ y : Q0 U, y.isEval = false → (asked η y ↔ asked θ y) := fun y z => (h y).trans (or_iff_left fun ⟨_, _, e⟩ => by subst e; cases z)
  exact ⟨_, _, _, (congrArg Set.ncard (Set.ext fun m => n (.sign _ m) rfl)).trans_le f, a, mt (n _ rfl).1 b, mt (n _ rfl).1 d, fun l z => (h _).2 (.inr ⟨l, (congrArg (l ∈ ·) s).mpr z, rfl⟩)⟩
end QuantumVerifier
#print axioms QuantumVerifier.eufQ
