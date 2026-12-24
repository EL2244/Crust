import QuantumRewinding.ProofPlaces
/-! The extraction argument, for filters and reads given as data. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Filters and reads as data: F̃ at test and read sites, the isometry of each label, the projectors of words,
and [q] ⊗ 1 on the target space. -/
structure APar (M : Data) where
  F0 : Type
  [n0 : NormedAddCommGroup F0] [i0 : InnerProductSpace ℂ F0] [f0 : FiniteDimensional ℂ F0]
  (α η : ℝ)
  FT : M.TS → M.Hs →ₗ[ℂ] M.Hs
  FR : M.RS → M.Hs →ₗ[ℂ] M.Hs
  rd : M.Lab → M.Hs →ₗ[ℂ] F0
  Qw : M.Pt → (Fin M.k → M.K) → F0 →ₗ[ℂ] F0
  lift : (M.Bs → Prop) → F0 →ₗ[ℂ] F0
  FT_pos : ∀ β, Pos (FT β)
  FR_pos : ∀ β, Pos (FR β)
  FT_Pi : ∀ β x, ev (FT β) (pj (fun b => M.acc b ∧ M.showT β b.1) x) = ev (FT β) x
  FR_Pi : ∀ β x, ev (FR β) (pj (fun b => M.acc b ∧ M.showR β b.1) x) = ev (FR β) x
  rd_pj : ∀ l, rd l ∘ₗ pj (M.hasL l) = rd l
attribute [instance] APar.n0 APar.i0 APar.f0

namespace APar
open Classical
variable {M : Data} (P : APar M)
def lc (z : M.Pt) (v : M.Val) : P.F0 →ₗ[ℂ] P.F0 := P.lift fun b => b.2 z = v
/-- The symbol y_c, in o, of the proof with item u. -/
def ysym (u : M.Item) (b : M.Bs) : M.K := M.sym (M.pt (M.ru u b.1) (M.io u.1 + 1)) u.2.1
def rdP (l : M.Lab) : Prog M.Hs P.F0 Bool := Prog.one true (P.rd l)
/-- E_λ. -/
def El (l : M.RL) : M.Hs →ₗ[ℂ] M.Hs :=
  (P.rdP (.inl l)).pull (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, P.Qw l.1.1 Ω)
/-- What the extraction argument uses of filters and reads: the test-site and read-site bounds and the diagonal forms. -/
structure Hyp : Prop where
  α_pos : 0 ≤ P.α
  η0 : 0 ≤ P.η
  FT1 : ∀ β x, ev (P.FT β) x ≤ ‖x‖ ^ 2
  FR1 : ∀ β x, ev (P.FR β) x ≤ ‖x‖ ^ 2
  FT_cv : ∀ (β : M.TS) {z : M.Pt}, z ≠ β.1 → ∀ v, cv z v * P.FT β = P.FT β * cv z v
  FR_cv : ∀ (β : M.RS) {z : M.Pt}, z ≠ β.1 → ∀ v, cv z v * P.FR β = P.FR β * cv z v
  lift_proj : ∀ q, Proj (P.lift q)
  lift_mul : ∀ q q', P.lift q * P.lift q' = P.lift fun b => q b ∧ q' b
  lift_false : ∀ {q}, (∀ b, ¬ q b) → P.lift q = 0
  rd_norm : ∀ l x, ‖P.rd l x‖ ^ 2 = ‖pj (M.hasL l) x‖ ^ 2
  rd_cv : ∀ (l : M.RL) {z : M.Pt}, z ≠ l.1.1 → ∀ v, P.lc z v ∘ₗ P.rd (.inl l) = P.rd (.inl l) ∘ₗ cv z v
  top : ∀ t q, P.lift q ∘ₗ P.rd (.inr t) = P.rd (.inr t) ∘ₗ pj q
  orth : ∀ z, Orth (P.Qw z)
  Q_cv : ∀ {z z' : M.Pt}, z' ≠ z → ∀ v Ω, P.lc z' v * P.Qw z Ω = P.Qw z Ω * P.lc z' v
  bad : ∀ (β : M.TS) (S : Finset M.Val), ((M.ok β.1 ∩ S).card : ℝ) ≤ M.eps β.1 * (M.ok β.1).card →
    pj (fun b => b.2 β.1 ∈ S) * pj (fun b => M.acc b ∧ M.showT β b.1) ≼ (P.α : ℂ) • P.FT β
  read : ∀ (l : M.RL), ∀ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1,
    pj (fun b => ysym (M.owner l) b = (b.2 l.1.1).1 ⬝ᵥ Ω) * pj (M.hasL (.inl l)) ≼
      P.El l + pj (M.hasL (.inl l)) * P.FR l.1 * pj (M.hasL (.inl l)) + (P.η : ℂ) • pj (M.hasL (.inl l))
/-- ω = (λ, Ω) or (λ, body). -/
abbrev Sup (M : Data) := (M.RL × (Fin M.k → M.K)) ⊕ ((M.Rec × M.Slot × M.Cont) × M.Body)
def labS : Sup M → M.Lab := Sum.map Prod.fst Prod.fst
def bodyS : Sup M → M.Body := Sum.elim (fun x => M.slice x.1.1.1 x.1.1.2.2.1 x.2) Prod.snd
def Q : Sup M → P.F0 →ₗ[ℂ] P.F0
  | .inl x => if x.2 ∈ M.valid x.1.1.1 x.1.1.2.1 x.1.2.1 then P.Qw x.1.1.1 x.2 else 0
  | .inr x => P.lift fun b => M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2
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
  η i := if M.node u.1 ∧ i = M.io u.1 then P.η else 0
end APar

namespace APar
open Classical
variable {M : Data} {P : APar M}
theorem rdP_pj (l : M.Lab) (a : (P.rdP l).H) : (P.rdP l).K a ∘ₗ pj (M.hasL l) = (P.rdP l).K a := P.rd_pj l
theorem Hyp.rdP_wt (hP : P.Hyp) (l : M.Lab) (χ : M.Hs) : (P.rdP l).wt χ = ‖pj (M.hasL l) χ‖ ^ 2 := by
  rw [rdP, Prog.wt, Prog.ex_one, hP.rd_norm]
theorem Hyp.rdP_inter (hP : P.Hyp) (l : M.Lab) {z : M.Pt} (hz : ∀ l', l = .inl l' → z ≠ l'.1.1) (v : M.Val)
    (a : (P.rdP l).H) : P.lc z v ∘ₗ (P.rdP l).K a = (P.rdP l).K a ∘ₗ cv z v := by
  cases l with
  | inl l => exact hP.rd_cv l (hz l rfl) v
  | inr t => exact hP.top t _
theorem Hyp.Q_proj (hP : P.Hyp) (ω : Sup M) : Proj (P.Q ω) := by
  cases ω with
  | inl x => exact ((hP.orth _).proj _).ite _
  | inr x => exact hP.lift_proj _
theorem Hyp.Q_orth (hP : P.Hyp) {ω ω' : Sup M} (e : labS ω = labS ω') (ne : ω ≠ ω') : P.Q ω * P.Q ω' = 0 := by
  rcases ω with ⟨l, x⟩ | ⟨l, x⟩ <;> rcases ω' with ⟨l', x'⟩ | ⟨l', x'⟩ <;> simp only [labS, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e
    simp only [Q]
    split_ifs
    · exact (hP.orth _).orth _ _ fun e => ne (by rw [e])
    all_goals simp
  · subst e
    simp only [Q]
    rw [hP.lift_mul, hP.lift_false fun b hb => ne (by rw [← hb.1.2, ← hb.2.2])]
theorem Hyp.Q_comm (hP : P.Hyp) (ω : Sup M) {z : M.Pt} (hz : ∀ l', labS ω = .inl l' → z ≠ l'.1.1) (v : M.Val) :
    P.lc z v * P.Q ω = P.Q ω * P.lc z v := by
  cases ω with
  | inl x =>
    simp only [Q]
    split_ifs
    · exact hP.Q_cv (hz x.1 rfl) v _
    · simp
  | inr x => simp only [Q, lc, hP.lift_mul, and_comm]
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
theorem Hyp.Vc_eq (hP : P.Hyp) (u : M.Item) (ω : Sup M) : (P.run u).V ω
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
    {Y : P.F0 →ₗ[ℂ] P.F0} (c : P.lc z v * Y = Y * P.lc z v) :
    cv z v * (P.rdP l).pull Y = (P.rdP l).pull Y * cv z v :=
  Prog.pull_comm _ (pj_proj _).sym (hP.lift_proj _).sym (hP.rdP_inter l hz v) c
theorem Hyp.Y_proj (hP : P.Hyp) (l : M.RL) : Proj (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, P.Qw l.1.1 Ω) :=
  (hP.orth _).sum _
theorem Hyp.El_pos (hP : P.Hyp) (l : M.RL) : Pos (P.El l) := Prog.pull_pos _ (hP.Y_proj l)
theorem Hyp.El_cv (hP : P.Hyp) (l : M.RL) {z : M.Pt} (hz : z ≠ l.1.1) (v : M.Val) :
    cv z v * P.El l = P.El l * cv z v :=
  hP.pull_cv _ (fun l' e => Sum.inl.inj e ▸ hz) v (by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun Ω _ => hP.Q_cv hz v Ω)
theorem FT_sand (u : M.Item) (β : M.TS) : pj (M.hasI u) * P.FT β * pj (M.hasI u)
    = pj (fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1) * P.FT β * pj fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1 := by
  have s : pj (fun b : M.Bs => M.acc b ∧ M.showT β b.1) * P.FT β * pj (fun b => M.acc b ∧ M.showT β b.1) = P.FT β :=
    sandwich_of_ev (P.FT_pos _) (pj_proj _) (P.FT_Pi _)
  rw [← pj_mul]
  nth_rw 2 [pj_comm]
  nth_rw 1 [← s]
  simp only [mul_assoc]
theorem Fu_pos (u : M.Item) (i : ℕ) : Pos (P.Fu u i) :=
  Pos.sum _ fun _ _ => (P.FT_pos _).sandwich (pj_proj _).sym
theorem Hyp.Own_pos (hP : P.Hyp) (u : M.Item) : Pos (P.Own u) :=
  Pos.sum _ fun l _ => (hP.El_pos l).add ((P.FR_pos _).sandwich (pj_proj _).sym)
theorem Hyp.G_pos (hP : P.Hyp) (u : M.Item) (i : ℕ) : Pos ((P.run u).G i) :=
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
theorem Hyp.G_comm (hP : P.Hyp) (h : M.Hyp) (u : M.Item) (j : ℕ) {D : M.Hs →ₗ[ℂ] M.Hs}
    (c : ∀ (p : M.Bs → Prop) z X, (∀ b, p b → M.hasI u b ∧ M.pt (M.ru u b.1) j = z) →
      (∀ z', z' ≠ z → ∀ v, cv z' v * X = X * cv z' v) → D * (pj p * X * pj p) = (pj p * X * pj p) * D) :
    D * (P.run u).G j = (P.run u).G j * D := by
  refine Commute.add_right (Commute.smul_right (Commute.sum_right _ _ _ fun z hz => ?_) _) ?_
  · have hz := (mem_filter.1 hz).2
    rw [FT_sand]
    exact c _ z _ (fun b hb => ⟨hb.1, hz.1 ▸ site_pt h hb.1 hb.2.2 hz.2⟩) fun z' ne v => hP.FT_cv _ ne v
  · split_ifs with k
    · refine Commute.sum_right _ _ _ fun l hl => ?_
      obtain rfl := (mem_filter.1 hl).2
      have hp : ∀ b, M.hasL (.inl l) b → M.hasI (M.owner l) b ∧ M.pt (M.ru (M.owner l) b.1) j = l.1.1 :=
        fun b hb => ⟨(h.hasL_owner hb).1, k.2 ▸ (h.hasL_owner hb).2.1⟩
      refine Commute.add_right ?_ (c _ _ _ hp fun z' ne v => hP.FR_cv _ ne v)
      have := c _ _ _ hp fun z' ne v => hP.El_cv l ne v
      rwa [El, pull_sand _ (hP.Y_proj l)] at this
    · exact Commute.zero_right D
end APar

namespace APar
open Classical
variable {M : Data} {P : APar M} {u : M.Item}
theorem K_facts {i : ℕ} {ms : ℕ → Ms M} {x : M.Hs} (hx : x ∈ (P.run u).𝒦 i ms) {b : M.Bs} (hb : x b ≠ 0) :
    M.hasI u b ∧ ∀ k < i, nP u k (ms k) b := ⟨pj_fix_iff.1 hx.1 b hb, fun k hk => pj_fix_iff.1 (hx.2 k hk) b hb⟩
theorem cur_eq (h : M.Hyp) {i : ℕ} {ms : ℕ → Ms M} {b : M.Bs} (f : M.hasI u b ∧ ∀ k < i, nP u k (ms k) b) :
    ∀ k ≤ i, k < M.rd u.1 → cur u ms k = M.pt (M.ru u b.1) k
  | 0, _, _ => (h.hasI_ru f.1).choose_spec.2.2.2.symm
  | k + 1, a, c => by rw [cur, ← (f.2 k a).2.1, nxt, if_pos c]; rfl
theorem cur_update (ms : ℕ → Ms M) (i : ℕ) (m : Ms M) : ∀ k ≤ i, cur u (Function.update ms i m) k = cur u ms k
  | 0, _ => rfl
  | k + 1, a => by rw [cur, cur, Function.update_of_ne (by omega)]
theorem Hyp.V_support (hP : P.Hyp) (h : M.Hyp) {ω : Sup M} {x : M.Hs} (ne : (P.run u).V ω x ≠ 0) :
    M.child (labS ω) = u ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧ ∃ b, x b ≠ 0 ∧ M.hasL (labS ω) b := by
  rw [hP.Vc_eq] at ne
  split_ifs at ne with c
  swap; · exact absurd rfl ne
  have q : P.Q ω ≠ 0 := fun e => ne (by rw [e, Prog.pull, blk_zero]; simp)
  obtain ⟨b, hb⟩ := pj_support (p := M.hasL (labS ω)) (x := x) fun e => ne (by
    rw [← pull_sand _ (hP.Q_proj ω), Module.End.mul_apply, e, map_zero])
  refine ⟨c, ?_, b, hb⟩
  rcases ω with ⟨l, Ω⟩ | ⟨t, β⟩
  · refine h.valid_check _ l.1.2.1 _ _ _ ?_ (h.hasL_owner hb.2).2.2.2.1
    by_contra v; exact q (if_neg v)
  · by_contra v
    refine q (hP.lift_false fun b' k => v ?_)
    obtain ⟨⟨ac, j, hj, e⟩, rfl⟩ := k
    unfold Data.lab at e; split_ifs at e with l
    obtain rfl : j = M.dep b'.1 := by omega
    obtain rfl := Sum.inr.inj e
    exact h.ACheck b' ac
/-- The test-site bound at the one site that remains. -/
theorem Hyp.step_test (hP : P.Hyp) (h : M.Hyp) {i : ℕ} {z : M.Pt} (h1 : M.lvl z = i) (h2 : M.low z 0 = u.1)
    {S : Finset M.Val} (hS : ((M.ok z ∩ S).card : ℝ) ≤ M.eps z * (M.ok z).card) {x : M.Hs} (hx : pj (M.hasI u) x = x) :
    ‖pj (fun b : M.Bs => b.2 z ∈ S ∧ M.acc b ∧ M.showT (z, u.2.1) b.1) x‖ ^ 2 ≤ P.α * ev (P.Fu u i) x := by
  have a := hP.bad (z, u.2.1) S hS x
  rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at a
  have g : ev (P.FT (z, u.2.1)) x ≤ ev (P.Fu u i) x := by
    rw [Fu, ev_sum]
    simp only [ev_sandwich (pj_proj (M.hasI u)).sym, hx]
    exact Finset.single_le_sum (f := fun z => ev (P.FT (z, u.2.1)) x) (fun z _ => (P.FT_pos _).nonneg x)
      (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  exact a.trans (mul_le_mul_of_nonneg_left g hP.α_pos)
/-- The read-site bound summed over the labels at z owned by u. -/
theorem Hyp.step_read (hP : P.Hyp) (h : M.Hyp) {z : M.Pt} {Ω : Fin M.k → M.K} (hΩ : Ω ∈ M.valid z u.2.1 u.2.2) (x : M.Hs) :
    ‖pj (fun b : M.Bs => ∃ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x‖ ^ 2 ≤ ev (P.Own u) x + P.η * ‖x‖ ^ 2 := by
  have uq : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ∀ l' ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z, ∀ b, M.hasL (.inl l) b → M.hasL (.inl l') b → l = l' :=
    fun l a l' a' b k k' => h.owner_uniq k k' ((mem_filter.1 a).2.1.trans (mem_filter.1 a').2.1.symm)
  rw [← (pj_proj _).ev_eq, ← pj_sum _ fun l a l' a' b k k' => uq l a l' a' b k.2 k'.2, ev_sum]
  have one : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ev (pj fun b : M.Bs => ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x ≤
      ev (P.El l + pj (M.hasL (.inl l)) * P.FR l.1 * pj (M.hasL (.inl l))) x
        + P.η * ev (pj (M.hasL (.inl l))) x := fun l hl => by
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hl).2
    have r := hP.read l Ω hΩ x
    rwa [pj_mul, ev_add, ev_smul] at r
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ev_sum _ fun l => pj (M.hasL (.inl l)), pj_sum _ uq,
    (pj_proj _).ev_eq, Own, ev_sum]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1⟩)
    fun l _ _ => ((hP.El_pos l).add ((P.FR_pos _).sandwich (pj_proj _).sym)).nonneg x)
    (mul_le_mul_of_nonneg_left ((pj_proj _).le x) hP.η0)

theorem nP_uniq {i : ℕ} {m m' : Ms M} {b : M.Bs} (a : nP u i m b) (a' : nP u i m' b) : m = m' :=
  Prod.ext (a.2.1.symm.trans a'.2.1) (a.2.2.symm.trans a'.2.2)

/-- D_i ≼ αF_(u,i) + 1_(i=i°)(E° + F° + η) on K_i. -/
theorem Hyp.step (hP : P.Hyp) (h : M.Hyp) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) {x : M.Hs}
    (hx : x ∈ (P.run u).𝒦 i ms) :
    ∑ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), ‖(P.run u).N i m x‖ ^ 2
      ≤ ev ((P.run u).G i) x + (P.run u).η i * ‖x‖ ^ 2 := by
  by_cases x0 : x = 0
  · simp [x0]
  obtain ⟨b0, hb0, -⟩ := pj_support (p := M.hasI u) (x := x) (by rw [show pj (M.hasI u) x = x from hx.1]; exact x0)
  have ez : ∀ b, x b ≠ 0 → M.pt (M.ru u b.1) i = cur u ms i := fun b hb => (cur_eq h (K_facts hx hb) i le_rfl hi).symm
  set z := cur u ms i with hz
  obtain ⟨_, _, _, _, p0⟩ := h.hasI_ru (K_facts hx hb0).1
  have h1 : M.lvl z = i := by rw [← ez b0 hb0, h.lvl_pt _ _ (by rwa [p0])]
  have h2 : M.low z 0 = u.1 := by rw [← ez b0 hb0, h.low_pt _ _ _ (Nat.zero_le _) (by rwa [p0]), p0]
  set Ω := M.Om z u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms) with hΩ
  have t1 := hP.step_test h h1 h2 (h.B_dens z u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) hx.1
  have s : ∑ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), ‖(P.run u).N i m x‖ ^ 2
      = ‖pj (fun b => ∃ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), nP u i m b) x‖ ^ 2 := by
    rw [← pj_sum _ (p := nP u i) fun m _ m' _ b => nP_uniq, (pj_orth (p := nP u i) fun m m' b => nP_uniq).norm_sum]; rfl
  rw [s]
  refine (pj_le_or' (r := fun b => ((M.node u.1 ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2) ∧
    ∃ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x fun b hb ⟨m, hm, n⟩ => ?_).trans
    ((add_le_add t1 ?_).trans (le_of_eq (b := ev ((P.α : ℂ) • P.Fu u i + if M.node u.1 ∧ i = M.io u.1 then P.Own u else 0) x
      + (if M.node u.1 ∧ i = M.io u.1 then P.η else 0) * ‖x‖ ^ 2) (by rw [ev_add, ev_smul, add_assoc])))
  swap
  · have bd : badAt u i _ _ _ _ _ := (mem_filter.1 hm).2.2
    have c : ∀ j < M.lvl z, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    have c2 : chs (Function.update ms i m) i = b.2 z := by rw [chs, Function.update_self, ← n.2.2, ez b hb]
    rw [cur_update ms i m i le_rfl, ← hz, h.B_loc z _ _ _ _ _ _ _ (fun _ _ => rfl) c,
      h.Om_loc z _ _ _ _ _ _ _ (fun _ _ => rfl) c, c2, ← hΩ] at bd
    obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru n.1
    rcases bd with bd | ⟨nd, rfl, v, sy⟩
    · exact Or.inl ⟨bd, n.1.1, j, hj, i, by rwa [← r, p], by rw [← r, ez b hb, ← e]; rfl⟩
    · rw [cur, Function.update_self, ← n.2.1, nxt, if_pos (h.io_lt _ nd)] at sy
      cases j with
      | zero => exact absurd (by rwa [← r, p]) (h.ALeaf b n.1.1)
      | succ j =>
        exact Or.inr ⟨⟨⟨nd, rfl⟩, v⟩, M.rl b.1 j, mem_filter.2 ⟨mem_univ _, (h.owner_rl n.1.1 hj).trans e, by
          rw [← ez b hb, ← p, r]; rfl⟩, sy, Data.hasL_inl.2 ⟨n.1.1, j, hj, rfl⟩⟩
  · by_cases c : (M.node u.1 ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2
    · rw [if_pos c.1, if_pos c.1, pj_congr fun b => and_iff_right c]; exact hP.step_read h c.2 x
    · rw [pj_false fun b hb => c hb.1, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
      split_ifs
      · exact add_nonneg ((hP.Own_pos u).nonneg x) (mul_nonneg hP.η0 (sq_nonneg _))
      · simp
end APar

namespace APar
open Classical
variable {M : Data} {P : APar M} {u : M.Item}
theorem opens_none (i : ℕ) (ω : Sup M) : none ∈ opens i ω := by unfold opens; split_ifs <;> simp
/-- End: a body that agrees with the table makes the pair good. -/
theorem Hyp.fin (hP : P.Hyp) (h : M.Hyp) (tb : ℕ → Tb M) (ms : ℕ → Ms M)
    (nb : ∀ k < M.rd u.1, ¬ (P.run u).bad k tb ms) {x : M.Hs} (hx : x ∈ (P.run u).𝒦 (M.rd u.1) ms) (ω : Sup M)
    (ag : ∀ k < M.rd u.1, (P.run u).agree k (tb k) ω) (ne : (P.run u).V ω x ≠ 0) : wit u tb ms := by
  obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
  have f := K_facts hx hb
  have eρ : M.ru u b.1 = M.recL (labS ω) := c ▸ (h.hasL_child hl).2
  obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru f.1
  have r0 := h.rd_pos u.1
  have cu := fun k hk => cur_eq h f k (le_of_lt hk) hk
  have em : ∀ k < M.rd u.1, M.msg (bodyS ω) k = msgs tb k := fun k hk => by
    rw [msgs, ag k hk none (opens_none k ω)]; rfl
  rw [← eρ] at ck
  have nb' : ∀ k < M.rd u.1, ¬ badAt u k (M.pt (M.ru u b.1) k) (cur u ms (k + 1)) (chs ms k)
      (M.B (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
      (M.Om (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) := fun k hk a =>
    nb k hk ⟨by rw [cu k hk, h.lvl_pt _ _ (by rwa [p])], by rwa [cu k hk]⟩
  have g : M.good (M.ru u b.1) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms) := by
    refine ⟨fun i hi a => nb' i (by rwa [← p]) (Or.inl a), h.Dn_loc _ _ _ _ _ (by rwa [p]) (fun q hq => ?_)
      (h.check_dn _ _ ck), h.fits_loc _ _ _ _ _ (fun i hi => (f.2 i (by rwa [← p])).2.2) ?_⟩
    · rw [cols, ag 0 r0 (some q) (by simpa [opens, ← eρ] using hq)]; rfl
    · have := h.AFits b f.1.1 j hj
      rw [r, ← e]; exact this
  by_cases nd : M.node u.1
  · have N := h.N _ _ _ _ _ _ (by rwa [p]) g
    have io := h.io_lt _ nd
    rw [p] at N
    exact absurd (Or.inr ⟨nd, rfl, N.1, by rw [cu _ io]; exact N.2⟩) (nb' (M.io u.1) (by omega))
  · have L := h.L _ _ _ _ _ _ (by rwa [p]) g
    rw [p] at L
    exact ⟨nd, by rw [← em 0 r0, h.check_dg _ _ ck, p], by rwa [cu _ (by omega)]⟩

theorem Hyp.V_comm (hP : P.Hyp) (ω : Sup M) {D : M.Hs →ₗ[ℂ] M.Hs} (c : M.child (labS ω) = u →
    D * (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω)))
      = (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω))) * D) :
    D * (P.run u).V ω = (P.run u).V ω * D := by
  rw [hP.Vc_eq]; split_ifs with k
  · have := c k; rwa [pull_sand _ (hP.Q_proj ω)] at this
  · simp

theorem Hyp.run_ok (hP : P.Hyp) (h : M.Hyp) (u : M.Item) : (P.run u).Ok where
  Vpos ω := X_pos (hP.V_orth.proj ω)
  Vle x := by
    rw [ev_sum, ev_one]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) ((hP.V_orth.sum_le univ _).trans (hP.J_con h u x))
    exact (ev_conj _ _ _).trans ((hP.V_orth.proj ω).ev_eq _)
  Gpos := hP.G_pos u
  η0 i := by
    show 0 ≤ ite _ _ _
    split_ifs; exacts [hP.η0, le_rfl]
  North i := pj_orth fun m m' b => nP_uniq
  Nsum i := (pj_sum univ (p := nP u i) fun m _ m' _ b => nP_uniq).trans
    (pj_congr fun b => ⟨fun ⟨_, _, k⟩ => k.1, fun k => ⟨(_, _), mem_univ _, k, rfl, rfl⟩⟩)
  NN i j m m' := pj_comm _ _
  NV i hi m ω := hP.V_comm ω fun c => by
    refine block_comm (C := nxt u i (M.recL (labS ω)) = m.1) (q := fun b : M.Bs => b.2 (M.pt (M.recL (labS ω)) i) = m.2)
      (fun b hb => ?_) fun ⟨b, hb⟩ => ?_
    · have k := h.hasL_child hb
      rw [c] at k
      rw [nP, k.2]; exact and_iff_right k.1
    · have k := h.hasL_child hb
      rw [c] at k
      obtain ⟨_, _, _, _, p⟩ := h.hasI_ru k.1
      have hz : ∀ l', labS ω = .inl l' → M.pt (M.recL (labS ω)) i ≠ l'.1.1 := fun l' e e' => by
        refine (h.hasL_owner (e ▸ hb)).2.2.2.2 ?_
        rw [← e, c, ← p, ← h.low_pt _ i 0 (Nat.zero_le _) (by rw [p]; exact hi), k.2, e']; rfl
      exact hP.pull_cv _ hz _ (hP.Q_comm ω hz _)
  NG i j m ij jr := hP.G_comm h u j fun p z X hp c => N_block h ij jr m hp c
  PV ω := hP.V_comm ω fun c => P_block (fun b hb => c ▸ (h.hasL_child hb).1) _
  PG j := hP.G_comm h u j fun p z X hp _ => P_block (fun b hb => (hp b hb).1) X
  cut0 i hi ms x hx ω n := by
    by_contra ne
    obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
    exact n ⟨c, ck, by rw [cur_eq h (K_facts hx hb) i le_rfl hi, ← (h.hasL_child hl).2, c]⟩
  loc k i tb ms t m ki := by
    have e1 : cols (Function.update tb i t) = cols tb := funext fun p => by
      rw [cols, cols, Function.update_of_ne (by omega)]
    have e2 : ∀ j ≤ k, msgs (Function.update tb i t) j = msgs tb j := fun j hj => by
      rw [msgs, msgs, Function.update_of_ne (by omega)]
    have e3 : ∀ j ≤ k, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    simp only [run, cur_update ms i m k ki.le, cur_update ms i m (k + 1) ki, e1, e3 k le_rfl]
    refine and_congr_right fun l => ?_
    rw [h.B_loc _ _ _ _ _ _ _ _ (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le)),
      h.Om_loc _ _ _ _ _ _ _ _ (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le))]
  step i hi tb ms x hx := hP.step h hi tb ms hx
  fin tb ms nb x hx ω := hP.fin h tb ms nb hx ω

theorem Hyp.El_le (hP : P.Hyp) (l : M.RL) (x : M.Hs) : ev (P.El l) x ≤ ‖pj (M.hasL (.inl l)) x‖ ^ 2 := by
  rw [El, Prog.ev_pull, ← hP.rdP_wt]
  exact Prog.ex_mono _ _ fun a => by rw [(hP.Y_proj l).ev_eq]; exact (hP.Y_proj l).le _
theorem sum_pj_le {ι B : Type} [Fintype B] (s : Finset ι) {p : ι → B → Prop}
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ b, p i b → p j b → i = j) (x : Reg B ℂ) : ∑ i ∈ s, ‖pj (p i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [← (pj_proj _).ev_eq]
  rw [← ev_sum, pj_sum s h, (pj_proj _).ev_eq]; exact (pj_proj _).le x
theorem Hyp.Fu_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (x : M.Hs) : ev (P.Fu u i) x ≤ ‖x‖ ^ 2 := by
  rw [Fu, ev_sum]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (sum_pj_le _
    (p := fun z b => M.hasI u b ∧ M.acc b ∧ M.showT (z, u.2.1) b.1) (fun z a z' a' b k k' => ?_) x)
  · rw [FT_sand, ev_sandwich (pj_proj _).sym]
    exact hP.FT1 _ _
  · have a := (mem_filter.1 a).2
    have a' := (mem_filter.1 a').2
    rw [← site_pt h k.1 k.2.2 a.2, a.1, ← a'.1, site_pt h k'.1 k'.2.2 a'.2]
theorem Hyp.Own_le (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) : ev (P.Own u) x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Own, ev_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_pj_le (univ.filter fun l => M.owner l = u)
    (p := fun l => M.hasL (.inl l)) (fun l a l' a' b k k' => h.owner_uniq k k'
      ((mem_filter.1 a).2.trans (mem_filter.1 a').2.symm)) x) two_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [ev_add, ev_sandwich (pj_proj _).sym, two_mul]
  exact add_le_add (hP.El_le l x)
    (hP.FR1 _ _)
theorem sum_ite_le (s : Finset ℕ) (A : Prop) [Decidable A] (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j ∈ s, (if A ∧ j = k then c else 0) ≤ if A then c else 0 := by
  by_cases a : A
  · simp only [a, true_and, if_true, Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, hc]
  · simp [a]
theorem Hyp.G_sum (hP : P.Hyp) (s : Finset ℕ) (x : M.Hs) :
    ∑ j ∈ s, ev ((P.run u).G j) x ≤ P.α * ∑ j ∈ s, ev (P.Fu u j) x + ev (P.Own u) x := by
  have o := (hP.Own_pos u).nonneg x
  have : ∀ j, ev ((P.run u).G j) x = P.α * ev (P.Fu u j) x
      + if M.node u.1 ∧ j = M.io u.1 then ev (P.Own u) x else 0 := fun j => by
    simp only [run, ev_add, ev_smul]; split_ifs <;> simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl ((sum_ite_le s _ _ o).trans (by split_ifs; exacts [le_rfl, o]))
theorem no_read (h : M.Hyp) (d : M.d = 0) (l : M.RL) : pj (M.hasL (.inl l)) = 0 := pj_false fun b hb => by
  obtain ⟨_, j, hj, _⟩ := Data.hasL_inl.1 hb
  have := h.dep_le b.1; omega
theorem Hyp.Own_le' (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) :
    ev (P.Own u) x ≤ (if M.d = 0 then 0 else 2) * ‖x‖ ^ 2 := by
  split_ifs with d
  · rw [Own, ev_sum, zero_mul]
    refine Finset.sum_nonpos fun l _ => ?_
    have := hP.El_le l x
    rw [no_read h d] at this ⊢
    simpa using this
  · exact hP.Own_le h x
/-- ν = 3 + rα, and 1 + rα when d = 0. -/
def ν (P : APar M) : ℝ := 1 + (if M.d = 0 then 0 else 2) + M.r * P.α
theorem Hyp.H_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (tb : ℕ → Tb M) (x : M.Hs) :
    ev ((P.run u).H i tb) x ≤ P.ν * ‖x‖ ^ 2 := by
  have a := (Pos.sum ((P.run u).cov i tb) fun ω _ => (hP.run_ok h u).Vpos ω).nonneg x
  have b := hP.G_sum (u := u) (Ico i (P.run u).r) x
  have c := hP.Own_le' (u := u) h x
  have d : ∑ j ∈ Ico i (P.run u).r, ev (P.Fu u j) x ≤ M.r * ‖x‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hP.Fu_le h j x).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)) (sq_nonneg _)
  have e := mul_le_mul_of_nonneg_left d hP.α_pos
  rw [Run.H, ev_add, ev_sub, ev_one, ev_sum (Ico i _), ν]
  linarith
end APar

end QuantumRewinding
