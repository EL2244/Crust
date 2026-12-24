import QuantumRewinding.ProofFormat
/-! The filters, reads and Tests, and the run for an item. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem testK_le {R : F →ₗ[ℂ] F} (hR : Uni R) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) (y : F) :
    ‖testK R μ n y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have N0 : 0 ≤ ∑ j ∈ range n, μ ^ j := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖(∑ j ∈ range n, ((μ ^ j : ℝ) : ℂ) • R ^ j) y‖ ≤ (∑ j ∈ range n, μ ^ j) * ‖y‖ := by
    rw [LinearMap.sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((hR.pow j).norm y)]
  rw [testK, LinearMap.smul_apply, nsmul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_) 2
  rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) inv_mul_le_one
theorem Frames.ft_le {T : Type} [Fintype T] (f : Frames T E) {Pi Pb : E →ₗ[ℂ] E} (hPi : Proj Pi) (hPb : Proj Pb)
    {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) (x : E) : ev (f.ft Pi Pb μ n) x ≤ ‖Pi x‖ ^ 2 := by
  have i := piso_of (f.iw_gram hPi) (f.iw_Pi hPi)
  rw [Frames.ft, ev_test]
  refine (testK_le (rot_uni i (f.Yw_proj hPb)) hμ n _).trans (le_of_eq ?_)
  rw [i.norm, f.iw_gram hPi]
theorem sandwich_of_ev {X P : E →ₗ[ℂ] E} (hX : Pos X) (hP : Proj P) (h : ∀ x, ev X (P x) = ev X x) :
    P * X * P = X := eq_of_ev (hX.sandwich hP.sym).sym hX.sym fun x => by rw [ev_sandwich hP.sym, h]
/-- An operator that lives on [p] commutes with [n] if, on [p], n agrees with a q that commutes with it. -/
theorem block_comm {B : Type} [Fintype B] {p n q : B → Prop} {C : Prop} {X : Reg B ℂ →ₗ[ℂ] Reg B ℂ}
    (h : ∀ b, p b → (n b ↔ C ∧ q b)) (c : (∃ b, p b) → pj q * X = X * pj q) :
    pj n * (pj p * X * pj p) = (pj p * X * pj p) * pj n := by
  by_cases e : ∃ b, p b
  · by_cases hC : C
    · have k : pj n * pj p = pj q * pj p := by
        rw [pj_mul, pj_mul]; exact pj_congr fun b => and_congr_left fun hp => by simp [h b hp, hC]
      have cq : Commute (pj q) (pj p * X * pj p) :=
        Commute.mul_right (Commute.mul_right (pj_comm q p) (c e)) (pj_comm q p)
      rw [← mul_assoc, ← mul_assoc, k, mul_assoc _ (pj p) (pj n), pj_comm p n, k, pj_comm q p, ← mul_assoc _ (pj p),
        ← cq.eq, ← pj_comm q p, mul_assoc, mul_assoc, mul_assoc]
    · have k : pj n * pj p = 0 := by
        rw [pj_mul]; exact pj_false fun b hb => hC ((h b hb.2).1 hb.1).1
      rw [← mul_assoc, ← mul_assoc, k, mul_assoc _ (pj p) (pj n), pj_comm p n, k]; simp
  · rw [pj_false (not_exists.1 e)]; simp

/-- Frames, the character, and the parameters of filters, Test and Search. -/
structure Par (M : Data) where
  T : Type
  [fT : Fintype T]
  f : M.Pt → Frames T M.Hs
  ψ : AddChar M.K ℂ
  (τ0 εh : ℝ)
  (sT sR μT μR : M.Pt → ℝ)
  (nT nR n : M.Pt → ℕ)
  C : ℕ
attribute [instance] Par.fT

namespace Par
open Classical
variable {M : Data} (P : Par M)
/-- τ_β = 2^b τ₀ / s_β at test and at read sites. -/
def τT (z : M.Pt) : ℝ := P.τ0 / (dens M.ok z * P.sT z)
def τR (z : M.Pt) : ℝ := P.τ0 / (dens M.ok z * P.sR z)
def α : ℝ := 1 + P.εh / P.τ0
structure Hyp : Prop where
  diag : ∀ z, (P.f z).Diag
  char : P.ψ ≠ 1
  τ0 : 0 < P.τ0
  sT : ∀ z, 0 < P.sT z
  sR : ∀ z, 0 < P.sR z
  εh0 : 0 ≤ P.εh
  εh : ∀ z, P.sT z * dens M.ok z * M.eps z ≤ P.εh
  testT : ∀ z, TestPar (P.τT z) (P.μT z) (P.nT z)
  testR : ∀ z, TestPar (P.τR z) (P.μR z) (P.nR z)
  srch : ∀ z, 2 ≤ (P.n z : ℝ) ^ 2 * P.C * P.τR z

/-- F̃_β at test and at read sites. -/
def FT (β : M.TS) : M.Hs →ₗ[ℂ] M.Hs :=
  (P.f β.1).ft (pj fun b => M.acc b ∧ M.showT β b.1) (cell β.1 (avg (M.ok β.1))) (P.μT β.1) (P.nT β.1)
def FR (β : M.RS) : M.Hs →ₗ[ℂ] M.Hs :=
  (P.f β.1).ft (pj fun b => M.acc b ∧ M.showR β b.1) (cell β.1 (avg (M.ok β.1))) (P.μR β.1) (P.nR β.1)
abbrev F0 := Reg (Nz M.K × P.T) M.Hs
/-- The symbol y_c, in o, of the proof with item u. -/
def ysym (u : M.Item) (b : M.Bs) : M.K := M.sym (M.pt (M.ru u b.1) (M.io u.1 + 1)) u.2.1
/-- ι_λ, with Search for a read label. -/
def rdP : M.Lab → Prog M.Hs P.F0 Bool
  | .inl l => readP (P.f l.1.1) P.ψ (ysym (M.owner l)) (M.hasL (.inl l)) l.1.1 (M.valid l.1.1 l.1.2.1 l.2.1) (P.n l.1.1) P.C
  | .inr t => Prog.one true (iota (P.f (M.pt t.1 0)) P.ψ (fun _ => 0) (M.hasL (.inr t)))
/-- E_λ. -/
def El (l : M.RL) : M.Hs →ₗ[ℂ] M.Hs :=
  (P.rdP (.inl l)).pull (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, Qop (P.f l.1.1) P.ψ l.1.1 Ω)
/-- ω = (λ, Ω) or (λ, body). -/
abbrev Sup (M : Data) := (M.RL × (Fin M.k → M.K)) ⊕ ((M.Rec × M.Slot × M.Cont) × M.Body)
def labS : Sup M → M.Lab := Sum.map Prod.fst Prod.fst
def bodyS : Sup M → M.Body := Sum.elim (fun x => M.slice x.1.1.1 x.1.1.2.2.1 x.2) Prod.snd
def Q : Sup M → P.F0 →ₗ[ℂ] P.F0
  | .inl x => if x.2 ∈ M.valid x.1.1.1 x.1.1.2.1 x.1.2.1 then Qop (P.f x.1.1.1) P.ψ x.1.1.1 x.2 else 0
  | .inr x => blk fun _ => pj fun b => M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2
abbrev F1 := Reg (Σ l : M.Lab, (P.rdP l).H) P.F0
/-- ι = Σ |λ⟩ ⊗ ι_λ Π_λ over the labels with child u. -/
def J (u : M.Item) : M.Hs →ₗ[ℂ] P.F1 := col fun x => if M.child x.1 = u then (P.rdP x.1).K x.2 else 0
/-- V_ω = |λ⟩⟨λ| ⊗ V_(λ,Ω). -/
def V (ω : Sup M) : P.F1 →ₗ[ℂ] P.F1 := blk fun x => if x.1 = labS ω then P.Q ω else 0
/-- F_(u,i), E°_u + F°_u. -/
def Fu (u : M.Item) (i : ℕ) : M.Hs →ₗ[ℂ] M.Hs :=
  ∑ z ∈ univ.filter fun z => M.lvl z = i ∧ M.low z 0 = u.1, pj (M.hasI u) * P.FT (z, u.2.1) * pj (M.hasI u)
def Own (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs := ∑ l ∈ univ.filter fun l => M.owner l = u,
  (P.El l + pj (M.hasL (.inl l)) * P.FR l.1 * pj (M.hasL (.inl l)))

abbrev Tb (M : Data) := Bx (Option M.Pos) M.Vv
/-- Outcome of the two measurements of a round: the next point or the record, and the cell. -/
abbrev Ms (M : Data) := (M.Pt ⊕ M.Rec) × M.Val
def opens (i : ℕ) (ω : Sup M) : Finset (Option M.Pos) :=
  if i = 0 then insert none ((M.pos (M.recL (labS ω))).image some) else {none}
def places (M : Data) (i : ℕ) : Finset (Option M.Pos) := if i = 0 then univ else {none}
def nxt (u : M.Item) (i : ℕ) (ρ : M.Rec) : M.Pt ⊕ M.Rec := if i + 1 < M.rd u.1 then .inl (M.pt ρ (i + 1)) else .inr ρ
def nP (u : M.Item) (i : ℕ) (m : Ms M) (b : M.Bs) : Prop :=
  M.hasI u b ∧ nxt u i (M.ru u b.1) = m.1 ∧ b.2 (M.pt (M.ru u b.1) i) = m.2
/-- The measured point of round i. -/
def cur (u : M.Item) (ms : ℕ → Ms M) : ℕ → M.Pt
  | 0 => u.1
  | i + 1 => Sum.elim (fun z => z) (fun _ => u.1) (ms i).1
def msgs (tb : ℕ → Tb M) (i : ℕ) : M.Msg := M.vmsg ((tb i none).getD M.dflt)
def cols (tb : ℕ → Tb M) (p : M.Pos) : M.Col := M.vcol ((tb 0 (some p)).getD M.dflt)
def chs (ms : ℕ → Ms M) (i : ℕ) : M.Val := (ms i).2
/-- The event D_i on given data. -/
def badAt (u : M.Item) (i : ℕ) (z z' : M.Pt) (v : M.Val) (S : Finset M.Val) (Ω : Fin M.k → M.K) : Prop :=
  v ∈ S ∨ (M.node u.1 ∧ i = M.io u.1 ∧ Ω ∈ M.valid z u.2.1 u.2.2 ∧ M.sym z' u.2.1 = v.1 ⬝ᵥ Ω)
/-- The output is a preimage of the first digest and a witness. -/
def wit (u : M.Item) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Prop :=
  ¬ M.node u.1 ∧ M.hdg (msgs tb 0) = M.dig u.1 ∧
    M.Rel u.2.2 (msgs tb 0) (M.Ext (cur u ms (M.rd u.1 - 1)) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
/-- The extraction run for the item u. -/
def run (u : M.Item) : Run M.Hs (Sup M) (Tb M) (Ms M) where
  r := M.rd u.1
  Pu := pj (M.hasI u)
  V ω := (P.J u)† ∘ₗ P.V ω ∘ₗ P.J u
  full i t ω := ∀ p ∈ opens i ω, t p ≠ none
  agree i t ω := ∀ p ∈ opens i ω, t p = some (M.val i (bodyS ω) p)
  cut i ms ω := M.child (labS ω) = u ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧ M.pt (M.recL (labS ω)) i = cur u ms i
  N i m := pj (nP u i m)
  G i := (P.α : ℂ) • P.Fu u i + if M.node u.1 ∧ i = M.io u.1 then P.Own u else 0
  bad i tb ms := M.lvl (cur u ms i) = i ∧ badAt u i (cur u ms i) (cur u ms (i + 1)) (chs ms i)
    (M.B (cur u ms i) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) (M.Om (cur u ms i) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
  wit := wit u
  η i := if M.node u.1 ∧ i = M.io u.1 then eta M.K P.C else 0
end Par

end QuantumRewinding
