import QuantumRewinding.WiderModel
/-! Operators, the run and the invariance claims in the wider model. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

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
/-- The read for a label with or without child, and E_λ. -/
def rdO (l : M.RL) : Prog M.Hs P.F0 Bool :=
  readP (P.f l.1.1) P.ψ (ysym (M.owner l)) (M.hasO l) l.1.1 (M.valid l.1.1 l.1.2.1 l.2.1) (P.n l.1.1) P.C
def El (l : M.RL) : M.Hs →ₗ[ℂ] M.Hs :=
  (P.rdO l).pull (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, Qop (P.f l.1.1) P.ψ l.1.1 Ω)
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
def Eo (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs := ∑ l ∈ univ.filter fun l => M.owner l = u, P.El l
def Fo (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs :=
  ∑ l ∈ univ.filter fun l => M.owner l = u, pj (M.hasO l) * P.FR l.1 * pj (M.hasO l)
def Own (u : M.Item) : M.Hs →ₗ[ℂ] M.Hs := P.Eo u + P.Fo u

abbrev Tb (M : Data) := Bx (Option M.Pos) M.Vv
/-- Outcome of the two measurements of a round: the next point or the record, and the cell. -/
abbrev Ms (M : Data) := (M.Pt ⊕ M.Rec) × M.Val
def opens (i : ℕ) (ω : Sup M) : Finset (Option M.Pos) :=
  insert none ((M.pos (M.recL (labS ω)) (bodyS ω) i).image some)
def places (M : Data) (i : ℕ) : Finset (Option M.Pos) := insert none ((M.pl i).image some)
def nxt (u : M.Item) (i : ℕ) (ρ : M.Rec) : M.Pt ⊕ M.Rec := if i + 1 < M.rd u.1 then .inl (M.pt ρ (i + 1)) else .inr ρ
def nP (u : M.Item) (i : ℕ) (m : Ms M) (b : M.Bs) : Prop :=
  M.hasI u b ∧ nxt u i (M.ru u b.1) = m.1 ∧ b.2 (M.pt (M.ru u b.1) i) = m.2
/-- The measured point of round i. -/
def cur (u : M.Item) (ms : ℕ → Ms M) : ℕ → M.Pt
  | 0 => u.1
  | i + 1 => Sum.elim (fun z => z) (fun _ => u.1) (ms i).1
def msgs (tb : ℕ → Tb M) (i : ℕ) : M.Msg := M.vmsg ((tb i none).getD M.dflt)
def cols (tb : ℕ → Tb M) (i : ℕ) (p : M.Pos) : M.Col := M.vcol ((tb i (some p)).getD M.dflt)
def chs (ms : ℕ → Ms M) (i : ℕ) : M.Val := (ms i).2
/-- The event D_i on given data. -/
def badAt (o : Prop) (u : M.Item) (i : ℕ) (z z' : M.Pt) (v : M.Val) (S : Finset M.Val) (Ω : Fin M.k → M.K) : Prop :=
  v ∈ S ∨ ((o ∧ M.node u.1) ∧ i = M.io u.1 ∧ Ω ∈ M.valid z u.2.1 u.2.2 ∧ M.sym z' u.2.1 = v.1 ⬝ᵥ Ω)
/-- The output is a preimage of the first digest and a witness. -/
def wit (u : M.Item) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Prop :=
  ¬ M.node u.1 ∧ M.hdg (msgs tb 0) = M.dig u.1 ∧
    M.Rel u.2.2 (msgs tb 0) (M.Ext (cur u ms (M.rd u.1 - 1)) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
/-- The tables and outcomes form a good pair, and m₁ is a preimage of the first digest. -/
def Good (u : M.Item) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Prop :=
  M.hdg (msgs tb 0) = M.dig u.1 ∧ ∃ ρ, M.pt ρ 0 = u.1 ∧ (∀ k < M.rd u.1, cur u ms k = M.pt ρ k) ∧
    M.good ρ u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)
/-- The run for the item u: with the node's own read (o true, the node extractor) or without (o false, the chain extractor). -/
def run (o : Prop) (u : M.Item) : Run M.Hs (Sup M) (Tb M) (Ms M) where
  r := M.rd u.1
  Pu := pj (M.hasI u)
  V ω := (P.J u)† ∘ₗ P.V ω ∘ₗ P.J u
  full i t ω := ∀ p ∈ opens i ω, t p ≠ none
  agree i t ω := ∀ p ∈ opens i ω, t p = some (M.val i (bodyS ω) p)
  cut i ms ω := M.child (labS ω) = u ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧ M.pt (M.recL (labS ω)) i = cur u ms i
  N i m := pj (nP u i m)
  G i := (P.α : ℂ) • P.Fu u i + if (o ∧ M.node u.1) ∧ i = M.io u.1 then P.Own u else 0
  bad i tb ms := M.lvl (cur u ms i) = i ∧ badAt o u i (cur u ms i) (cur u ms (i + 1)) (chs ms i)
    (M.B (cur u ms i) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) (M.Om (cur u ms i) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
  wit tb ms := ¬ (o ∧ M.node u.1) ∧ Good u tb ms
  η i := if (o ∧ M.node u.1) ∧ i = M.io u.1 then eta M.K P.C else 0
end Par

namespace Par
open Classical
variable {M : Data} {P : Par M} {o : Prop}
theorem Hyp.npos (hP : P.Hyp) (z : M.Pt) : 0 < P.n z := by
  rcases Nat.eq_zero_or_pos (P.n z) with e | e
  · have := hP.srch z; rw [e] at this; norm_num at this
  · exact e
theorem Hyp.τT_pos (hP : P.Hyp) (h : M.Hyp) (z : M.Pt) : 0 < P.τT z :=
  div_pos hP.τ0 (mul_pos (dens_pos (h.ok_ne z)) (hP.sT z))
theorem Hyp.τR_pos (hP : P.Hyp) (h : M.Hyp) (z : M.Pt) : 0 < P.τR z :=
  div_pos hP.τ0 (mul_pos (dens_pos (h.ok_ne z)) (hP.sR z))
theorem Hyp.α_pos (hP : P.Hyp) : 0 ≤ P.α := add_nonneg one_pos.le (div_nonneg hP.εh0 hP.τ0.le)
theorem rdP_pj (l : M.Lab) (a : (P.rdP l).H) : (P.rdP l).K a ∘ₗ pj (M.hasL l) = (P.rdP l).K a := by
  cases l with
  | inl l => exact readP_pj _ _ _ _ a
  | inr t => exact iota_pj _ _
theorem Hyp.rdP_wt (hP : P.Hyp) (l : M.Lab) (χ : M.Hs) : (P.rdP l).wt χ = ‖pj (M.hasL l) χ‖ ^ 2 := by
  cases l with
  | inl l => exact readP_wt _ _ _ _ (hP.diag _) hP.char (hP.npos _) χ
  | inr t => rw [rdP, Prog.wt, Prog.ex_one, iota_norm]
theorem Hyp.rdP_inter (hP : P.Hyp) (l : M.Lab) {z : M.Pt} (hz : ∀ l', l = .inl l' → z ≠ l'.1.1) (v : M.Val)
    (a : (P.rdP l).H) : blk (fun _ => cv z v) ∘ₗ (P.rdP l).K a = (P.rdP l).K a ∘ₗ cv z v := by
  cases l with
  | inl l => exact readP_inter _ _ _ _ (hP.diag _) (hz l rfl) v a
  | inr t => exact iota_inter _ _ _
theorem Hyp.Q_proj (hP : P.Hyp) (ω : Sup M) : Proj (P.Q ω) := by
  cases ω with
  | inl x => exact ((Qop_orth (hP.diag _) hP.char _).proj _).ite _
  | inr x => exact blk_proj fun _ => pj_proj _
theorem Hyp.Q_orth (hP : P.Hyp) {ω ω' : Sup M} (e : labS ω = labS ω') (ne : ω ≠ ω') : P.Q ω * P.Q ω' = 0 := by
  rcases ω with ⟨l, x⟩ | ⟨l, x⟩ <;> rcases ω' with ⟨l', x'⟩ | ⟨l', x'⟩ <;> simp only [labS, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e
    simp only [Q]
    split_ifs
    · exact (Qop_orth (hP.diag _) hP.char _).orth _ _ fun e => ne (by rw [e])
    all_goals simp
  · subst e
    simp only [Q]
    rw [blk_mul, pj_mul, pj_false fun b hb => ne (by rw [← hb.1.2, ← hb.2.2]), blk_zero]
theorem Hyp.Q_comm (hP : P.Hyp) (ω : Sup M) {z : M.Pt} (hz : ∀ l', labS ω = .inl l' → z ≠ l'.1.1) (v : M.Val) :
    blk (fun _ => cv z v) * P.Q ω = P.Q ω * blk (fun _ => cv z v) := by
  cases ω with
  | inl x =>
    simp only [Q]
    split_ifs
    · exact Qop_comm (hP.diag _) (hz x.1 rfl) v _
    · simp
  | inr x => exact blk_comm fun _ => pj_comm _ _
theorem Hyp.V_orth (hP : P.Hyp) : Orth P.V := by
  refine ⟨fun ω => blk_proj fun x => (hP.Q_proj ω).ite _, fun ω ω' ne => ?_⟩
  rw [V, V, blk_mul]
  refine (congrArg blk (funext fun x => ?_)).trans blk_zero
  split_ifs with a b
  · exact hP.Q_orth (a.symm.trans b) ne
  all_goals simp
theorem Hyp.J_con (hP : P.Hyp) (h : M.Hyp) (u : M.Item) (x : M.Hs) : ‖P.J u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) ((pj_orth (p := fun l b => M.child l = u ∧ M.hasL l b)
    fun l l' b a a' => h.hasL_uniq a.2 a'.2 (a.1.trans a'.1.symm)).sum_le univ x)
  rw [J, col_norm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases c : M.child l = u
  · simp only [c, if_true, true_and]; exact hP.rdP_wt l x
  · simp only [c, if_false, false_and, pj_false fun _ => not_false]; simp
theorem Hyp.Vc_eq (hP : P.Hyp) (u : M.Item) (ω : Sup M) : (P.run o u).V ω
    = if M.child (labS ω) = u then (P.rdP (labS ω)).pull (P.Q ω) else 0 := by
  refine eq_of_ev (X_pos (hP.V_orth.proj ω)).sym (by
    split_ifs; exacts [(Prog.pull_pos _ (hP.Q_proj ω)).sym, IsSymmetric.zero]) fun x => ?_
  show ev ((P.J u)† ∘ₗ P.V ω ∘ₗ P.J u) x = _
  rw [ev_conj, V, ev_blk, Fintype.sum_sigma, Finset.sum_eq_single (labS ω)
    (fun l _ ne => by simp only [ne, if_false, ev_zero, Finset.sum_const_zero]) (by simp)]
  simp only [if_true, J, col_ap]
  split_ifs
  · rw [Prog.ev_pull]; rfl
  · simp
theorem pull_sand (l : M.Lab) {Y : P.F0 →ₗ[ℂ] P.F0} (hY : Proj Y) :
    pj (M.hasL l) * (P.rdP l).pull Y * pj (M.hasL l) = (P.rdP l).pull Y :=
  sandwich_of_ev (Prog.pull_pos _ hY) (pj_proj _) fun x => by
    simp only [Prog.ev_pull, Prog.ex, ← comp_apply _ (pj (M.hasL l)), rdP_pj]
theorem Hyp.pull_cv (hP : P.Hyp) (l : M.Lab) {z : M.Pt} (hz : ∀ l', l = .inl l' → z ≠ l'.1.1) (v : M.Val)
    {Y : P.F0 →ₗ[ℂ] P.F0} (c : blk (fun _ => cv z v) * Y = Y * blk (fun _ => cv z v)) :
    cv z v * (P.rdP l).pull Y = (P.rdP l).pull Y * cv z v :=
  Prog.pull_comm _ (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym) (hP.rdP_inter l hz v) c
theorem Hyp.Y_proj (hP : P.Hyp) (l : M.RL) : Proj (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, Qop (P.f l.1.1) P.ψ l.1.1 Ω) :=
  (Qop_orth (hP.diag _) hP.char _).sum _
theorem Hyp.El_pos (hP : P.Hyp) (l : M.RL) : Pos (P.El l) := Prog.pull_pos _ (hP.Y_proj l)
theorem Hyp.El_cv (hP : P.Hyp) (l : M.RL) {z : M.Pt} (hz : z ≠ l.1.1) (v : M.Val) :
    cv z v * P.El l = P.El l * cv z v :=
  Prog.pull_comm _ (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym) (readP_inter _ _ _ _ (hP.diag _) hz v) (by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun Ω _ => Qop_comm (hP.diag _) hz v Ω)
theorem Hyp.FT_cv (hP : P.Hyp) (β : M.TS) {z : M.Pt} (hz : z ≠ β.1) (v : M.Val) : cv z v * P.FT β = P.FT β * cv z v :=
  (P.f _).ft_comm (pj_proj _).sym (pj_comm _ _) ((hP.diag _).cv z v) (cv_cell hz v _) _ _
theorem Hyp.FR_cv (hP : P.Hyp) (β : M.RS) {z : M.Pt} (hz : z ≠ β.1) (v : M.Val) : cv z v * P.FR β = P.FR β * cv z v :=
  (P.f _).ft_comm (pj_proj _).sym (pj_comm _ _) ((hP.diag _).cv z v) (cv_cell hz v _) _ _
theorem FT_sand (u : M.Item) (β : M.TS) : pj (M.hasI u) * P.FT β * pj (M.hasI u)
    = pj (fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1) * P.FT β * pj fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1 := by
  have s : pj (fun b : M.Bs => M.acc b ∧ M.showT β b.1) * P.FT β * pj (fun b => M.acc b ∧ M.showT β b.1) = P.FT β :=
    sandwich_of_ev ((P.f _).ft_pos _ _) (pj_proj _) ((P.f _).ft_Pi (pj_proj _) _ _)
  rw [← pj_mul]
  nth_rw 2 [pj_comm]
  nth_rw 1 [← s]
  simp only [mul_assoc]
theorem Fu_pos (u : M.Item) (i : ℕ) : Pos (P.Fu u i) :=
  Pos.sum _ fun _ _ => ((P.f _).ft_pos _ _).sandwich (pj_proj _).sym
theorem Hyp.El_sand (hP : P.Hyp) (l : M.RL) : pj (M.hasO l) * P.El l * pj (M.hasO l) = P.El l :=
  sandwich_of_ev (hP.El_pos l) (pj_proj _) fun x => by
    simp only [El, rdO, Prog.ev_pull, Prog.ex, ← comp_apply _ (pj (M.hasO l)), readP_pj]
theorem Fo_pos (u : M.Item) : Pos (P.Fo u) := Pos.sum _ fun l _ => ((P.f _).ft_pos _ _).sandwich (pj_proj _).sym
theorem Hyp.Own_pos (hP : P.Hyp) (u : M.Item) : Pos (P.Own u) := (Pos.sum _ fun l _ => hP.El_pos l).add (Fo_pos u)
theorem Hyp.G_pos (hP : P.Hyp) (u : M.Item) (i : ℕ) : Pos ((P.run o u).G i) :=
  ((Fu_pos u i).smul hP.α_pos).add (by split_ifs; exacts [hP.Own_pos u, Pos.zero])

/-- A test site of round j above the item u is the j-th point of v. -/
theorem site_pt (h : M.Hyp) {u : M.Item} {z : M.Pt} {b : M.Bs} (hu : M.hasI u b) (s : M.showT (z, u.2.1) b.1)
    (l : M.low z 0 = u.1) : M.pt (M.ru u b.1) (M.lvl z) = z := by
  obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru hu
  obtain ⟨j', hj', i, hi, e'⟩ := s
  obtain rfl : M.pt (M.rc b.1 j') i = z := congrArg Prod.fst e'
  rw [h.low_pt _ _ 0 (Nat.zero_le _) hi, ← p, r] at l
  rw [r, ← h.ADistinct b hu.1 _ hj' _ hj l, h.lvl_pt _ _ hi]
/-- An operator that is block diagonal in z_j and diagonal in the other cells commutes with earlier measurements. -/
theorem N_block (h : M.Hyp) {u : M.Item} {i j : ℕ} (ij : i < j) (jr : j < M.rd u.1) (m : Ms M) {p : M.Bs → Prop}
    {z : M.Pt} (hp : ∀ b, p b → M.hasI u b ∧ M.pt (M.ru u b.1) j = z) {X : M.Hs →ₗ[ℂ] M.Hs}
    (c : ∀ z', z' ≠ z → ∀ v, cv z' v * X = X * cv z' v) :
    pj (nP u i m) * (pj p * X * pj p) = (pj p * X * pj p) * pj (nP u i m) := by
  have k : ∀ b, p b → (∀ l ≤ j, M.low z l = M.pt (M.ru u b.1) l) ∧ ∀ l ≤ j, M.lvl (M.pt (M.ru u b.1) l) = l :=
    fun b hb => by
      obtain ⟨_, _, _, _, e⟩ := h.hasI_ru (hp b hb).1
      exact ⟨fun l hl => by rw [← (hp b hb).2, h.low_pt _ _ _ hl (by rwa [e])],
        fun l hl => h.lvl_pt _ _ (by rw [e]; omega)⟩
  refine block_comm (C := .inl (M.low z (i + 1)) = m.1) (q := fun b : M.Bs => b.2 (M.low z i) = m.2) (fun b hb => ?_)
    fun ⟨b, hb⟩ => c (M.low z i) (fun e => ?_) m.2
  · rw [nP, nxt, if_pos (by omega), (k b hb).1 _ ij, (k b hb).1 _ ij.le]
    exact and_iff_right (hp b hb).1
  · have a := (k b hb).2 i ij.le
    rw [← (k b hb).1 _ ij.le, e, ← (hp b hb).2, (k b hb).2 j le_rfl] at a
    omega
theorem P_block {u : M.Item} {p : M.Bs → Prop} (hp : ∀ b, p b → M.hasI u b) (X : M.Hs →ₗ[ℂ] M.Hs) :
    pj (M.hasI u) * (pj p * X * pj p) = (pj p * X * pj p) * pj (M.hasI u) :=
  block_comm (C := True) (q := fun _ => True) (fun b hb => by simp [hp b hb])
    fun _ => by rw [pj_true fun _ => trivial]; simp
/-- D commutes with every block at a point z_j above the item u. -/
def Blk (u : M.Item) (j : ℕ) (D : M.Hs →ₗ[ℂ] M.Hs) : Prop :=
  ∀ (p : M.Bs → Prop) z X, M.low z 0 = u.1 → (∀ b, p b → M.hasI u b ∧ M.pt (M.ru u b.1) j = z) →
    (∀ z', z' ≠ z → ∀ v, cv z' v * X = X * cv z' v) → D * (pj p * X * pj p) = (pj p * X * pj p) * D
theorem Hyp.Fu_comm (hP : P.Hyp) (h : M.Hyp) {u : M.Item} {j : ℕ} {D : M.Hs →ₗ[ℂ] M.Hs} (c : Blk u j D) :
    Commute D (P.Fu u j) := Commute.sum_right _ _ _ fun z hz => by
  have hz := (mem_filter.1 hz).2
  rw [FT_sand]
  exact c _ z _ hz.2 (fun b hb => ⟨hb.1, hz.1 ▸ site_pt h hb.1 hb.2.2 hz.2⟩) fun z' ne v => hP.FT_cv _ ne v
theorem Hyp.Fo_comm (hP : P.Hyp) (h : M.Hyp) {u : M.Item} {D : M.Hs →ₗ[ℂ] M.Hs} (c : Blk u (M.io u.1) D) :
    Commute D (P.Fo u) := Commute.sum_right _ _ _ fun l hl => by
  obtain rfl := (mem_filter.1 hl).2
  exact c _ l.1.1 _ rfl (fun b hb => ⟨(h.hasO_owner hb).1, (h.hasO_owner hb).2.1⟩) fun z' ne v => hP.FR_cv _ ne v
theorem Hyp.G_comm (hP : P.Hyp) (h : M.Hyp) (u : M.Item) (j : ℕ) {D : M.Hs →ₗ[ℂ] M.Hs} (c : Blk u j D) :
    D * (P.run o u).G j = (P.run o u).G j * D := by
  refine Commute.add_right (Commute.smul_right (hP.Fu_comm h c) _) ?_
  split_ifs with k
  · rw [k.2] at c
    refine Commute.add_right (Commute.sum_right _ _ _ fun l hl => ?_) (hP.Fo_comm h c)
    obtain rfl := (mem_filter.1 hl).2
    have := c _ l.1.1 _ rfl (fun b hb => ⟨(h.hasO_owner hb).1, (h.hasO_owner hb).2.1⟩) fun z' ne v => hP.El_cv l ne v
    rwa [hP.El_sand] at this
  · exact Commute.zero_right D
end Par

end QuantumRewinding.WideBottomModel
