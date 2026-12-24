import Sylvanite.Proof.Math.Quantum.Resample
import Sylvanite.Proof.Math.Quantum.O2h
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Reads at inputs that hold a fresh secret are replaced by coins. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Privacy (Pr_map Pr_mono)
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β X : Type} {RX : X → Type}

theorem two_sided {a b c d e : ℝ≥0∞} (h : a ≤ b + d ∧ b ≤ a + d) (h' : b ≤ c + e ∧ c ≤ b + e) :
    a ≤ c + (d + e) ∧ c ≤ a + (d + e) :=
  ⟨h.1.trans (by rw [add_comm d, ← add_assoc]; gcongr; exact h'.1),
    h'.2.trans (by rw [← add_assoc]; gcongr; exact h.2)⟩

theorem seed_of_dev {p : Comp Q R α} {rel : Q → Prop} {d ph : ℝ≥0∞} {L} {ψ : Vec (Bas R M)}
    (hd : Dev (readK p L) (progK (fresh p) L) ψ (d * rt (nsq ψ)) ∧
      Dev (progK (fresh p) L) (readK p L) ψ (d * rt (nsq ψ)))
    (hr : ∀ o ∈ (fresh p).support, ∀ q, o.2.get q ≠ none → rel q)
    (hh : Hidden (fresh p) ph) {γ : Type} {K : α → Game R M γ} {TK : ℕ}
    (hK : ∀ a, (K a).Cost (wq rel) TK) {g : γ → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    let real := cval (inGame (reads p) >>= K) g L ψ
    let ideal := cval (inGame (Comp.coin ((fresh p).map Prod.fst)) >>= K) g L ψ
    let d := (d + 2 * TK * rt ph) * rt (nsq ψ)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  have hf : ∀ o : α × Log Q R, Eff fun φ => cval (K o.1) g o.2 φ := fun o =>
    Eff.wp (Sub.sim co_sub _ _) (Eff.out fun _ => hg _)
  have e₁ : cval (inGame (reads p) >>= K) g L ψ =
      wp (readK p L) (fun o φ => cval (K o.1) g o.2 φ) ψ := by
    rw [cval, Comp.sim_bind, wp_bind, sim_reads]; rfl
  have e₂ : cval (inGame (Comp.coin ((fresh p).map Prod.fst)) >>= K) g L ψ =
      Ex (fresh p) fun o => cval (K o.1) g L ψ := ex_map _ _ fun a => cval (K a) g L ψ
  have H := hide_local_co hh hr hK (g := fun _ => g) (fun _ => hg) (fun _ => L) ψ
  have h₁ := hd.1 _ hf
  have h₂ := hd.2 _ hf
  rw [wp_progK] at h₁ h₂
  simp only [e₁, e₂, add_mul]
  exact two_sided ⟨h₁, h₂⟩ H

theorem Dev.le {B : Type} [Fintype B] {m m' : KProg B α} {ψ} {d d' : ℝ≥0∞} (h : Dev m m' ψ d)
    (hd : d ≤ d') : Dev m m' ψ d' := fun f hf => (h f hf).trans (by gcongr)

theorem hidden_seed {Sd : Type} [Fintype Sd] [Nonempty Sd] (seedOf : Q → Option Sd)
    {F : Sd → Comp Q R α} (hF : ∀ s, Within (F s) {q | seedOf q = some s}) {μ : PMF α}
    (hμ : ∀ s, (fresh (F s)).map Prod.fst = μ) :
    Hidden (fresh (.sample (PMF.uniformOfFintype Sd) F)) (1 / Fintype.card Sd) := fun x a => by
  classical
  have e : ∀ s, Pr (fresh (F s)) (fun o => o.1 = a) = Pr μ (· = a) := fun s => by
    rw [← hμ s, Pr_map]
  simp only [fresh, pr_bind_ex, e, ex_const]
  calc _ ≤ Ex (PMF.uniformOfFintype Sd) fun s =>
        (if seedOf x = some s then 1 else 0) * Pr μ (· = a) := ex_mono _ fun s _ => by
        split_ifs with h
        · rw [one_mul, ← e s]; exact Pr_mono _ fun o _ ho => ho.1
        · exact (pr_eq_zero fun o ho h' => h ((hF s).mem_of_fresh o ho x h'.2)).trans_le zero_le
    _ ≤ _ := by
        rw [ex_mul_const, one_div]
        gcongr
        refine le_trans (le_of_eq ?_) (Hidden.pr_unif_unique (E := fun s => seedOf x = some s)
          fun a b ha hb => Option.some.inj (ha.symm.trans hb))
        rw [pr_eq_ex]; congr!

/-- The case of a uniform seed, named by each input that `F` reads. -/
theorem seed_amp {Sd : Type} [Fintype Sd] [Nonempty Sd] (seedOf : Q → Option Sd)
    {F : Sd → Comp Q R α} (hF : ∀ s, Within (F s) {q | seedOf q = some s}) {μ : PMF α}
    (hμ : ∀ s, (fresh (F s)).map Prod.fst = μ) {γ : Type} {K : α → Game R M γ} {TK TL : ℕ}
    (hK : ∀ a, (K a).Cost (wq fun q => seedOf q ≠ none) TK) {g : γ → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    {L ψ} (hL : Supp (fun q => seedOf q ≠ none) TL L ψ) :
    let real := cval (inGame (reads (Comp.coin (PMF.uniformOfFintype Sd) >>= F)) >>= K) g L ψ
    let ideal := cval (inGame (Comp.coin μ) >>= K) g L ψ
    let d := (2 * rt (TL / Fintype.card Sd) + 2 * TK * rt (1 / Fintype.card Sd)) * rt (nsq ψ)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  have e : (fresh (.sample (PMF.uniformOfFintype Sd) F)).map Prod.fst = μ := by
    simp only [fresh, PMF.map_bind, hμ, PMF.bind_const]
  have hd := dev_set (PMF.uniformOfFintype Sd) (rel := fun q => seedOf q ≠ none)
    (pr := (Fintype.card Sd : ℝ≥0∞)⁻¹) (fun s _ => hF s) (fun s _ q hq => by simp [show seedOf q = some s from hq])
    (fun q => Hidden.pr_unif_unique fun a b ha hb => Option.some.inj (ha.symm.trans hb)) L ψ
  have e' : 2 * rt ((Fintype.card Sd : ℝ≥0∞)⁻¹ * pot (fun q => seedOf q ≠ none) L ψ) ≤
      2 * rt (TL / Fintype.card Sd) * rt (nsq ψ) := by
    rw [mul_assoc, ← rt_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_right (rt_mono (mul_le_mul_right (pot_le_of_supp hL) _)) _
  rw [← e]
  refine seed_of_dev (hd.imp (·.le e') (·.le e')) (fun o ho q hq => ?_) (hidden_seed seedOf hF hμ) hK hg
  obtain ⟨s, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  simp [show seedOf q = some s from (hF s).mem_of_fresh o ho q hq]

end Sylvanite.Quantum
