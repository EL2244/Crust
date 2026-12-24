import QuantumEngine.LinearAmpTheorem
/-! A many-session game at entry. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
/-- Inputs of k leaves, read from the state; the leaves, read from the label; Val and Brk for the longer label. -/
structure Sess (M : Data σ) (k : ℕ) where
  inp : σ.Pt → σ.Bs → ℕ → M.Msg
  leaf : M.Lab → ℕ → M.Dg
  valid : σ.Pt × M.Msg × (M.Lab × (Fin k → M.Msg)) → Finset (Fin σ.k → σ.K)
  Brk : σ.Pt × M.Msg × (M.Lab × (Fin k → M.Msg)) → σ.Bs → M.Wit → M.Msg × M.Msg
namespace Sess
variable {M : Data σ} {k : ℕ} (L : Sess M k)
/-- On Sel the inputs are preimages of the leaves under h_*. -/
def Pre : Prop := ∀ z Z b, M.Sel z Z b → ∀ j < k, M.hw (L.inp z b j) = L.leaf Z j
/-- The label also holds the inputs. -/
abbrev data : Data σ :=
  { M with
    Lab := M.Lab × (Fin k → M.Msg), fLab := inferInstance, rd := fun Z => M.rd Z.1, ok := fun Z => M.ok Z.1
    eps := fun Z => M.eps Z.1, Sel := fun z Z b => M.Sel z Z.1 b ∧ pf (L.inp (M.fst z)) k b = Z.2
    lab := fun z b => (M.lab z b, pf (L.inp (M.fst z)) k b), ch := fun m Z => M.ch m Z.1, Dn := fun Z => M.Dn Z.1
    B := fun Z => M.B Z.1, dec := fun Z => M.dec Z.1, Rel := fun Z => M.Rel Z.1, sym := fun Z => M.sym Z.1
    Om := fun Z => M.Om Z.1, Oms := fun Z => M.Oms Z.1, y0 := fun Z => M.y0 Z.1, valid := L.valid, Brk := L.Brk }
abbrev std (S : Std M) : Std L.data := ⟨S.T, S.f, S.ψ, fun Z => S.τ Z.1, S.o⟩
/-- The Tests of the short label, the reads of the long one. -/
def ops (S : Std M) : Ops L.data := { (L.std S).ops with FT := fun z Z => S.ops.FT z Z.1 }
variable (P : Ops M) (cm : ℕ → ℝ) (r n : ℕ)
/-- Round i: pick a form, measure the point and the short label; the k registers hold the inputs. -/
def round (i : ℕ) : Game σ.Hs σ.Hs (Fin k → M.Msg) (Fin k → M.Dg) :=
  diagG (ι := σ.Pt × M.Lab) n (fun x => M.at' i x.1 x.2) (fun x j => L.leaf x.2 j)
    (fun x m b => pf (L.inp (M.fst x.1)) k b = m) fun x => ((P.c x.2 i / cm i : ℝ) : ℂ) • P.FT x.1 x.2
def many : Game σ.Hs σ.Hs (Fin k → M.Msg) (Fin k → M.Dg) := draw (range r) cm (L.round P cm n)
/-- Session j alone, with those below it measured. -/
def round1 (i j : ℕ) : Game σ.Hs σ.Hs M.Msg M.Dg :=
  diagG (ι := (σ.Pt × M.Lab) × (Fin j → M.Msg)) n (fun x b => M.at' i x.1.1 x.1.2 b ∧ pf (L.inp (M.fst x.1.1)) j b = x.2)
    (fun x => L.leaf x.1.2 j) (fun x m b => L.inp (M.fst x.1.1) b j = m)
    fun x => ((P.c x.1.2 i / cm i : ℝ) : ℂ) • P.FT x.1.1 x.1.2
def one : Game σ.Hs σ.Hs M.Msg M.Dg := draw (range r ×ˢ range k) (fun x => cm x.1) fun x => L.round1 P cm n x.1 x.2
variable {P cm r n} {t lb : ℕ}
theorem aa0 (P : Ops M) (φ : σ.Hs) (i : ℕ) : P.aa φ i 0 = ∑ z, ∑ Z, P.c Z i * ev (P.FT z Z) (pj (M.at' i z Z) φ) :=
  sum_congr rfl fun z _ => sum_congr rfl fun Z _ => by
    rw [Fintype.sum_unique, pj_true (p := fun b => pf _ 0 b = default) fun b => Subsingleton.elim _ _]; rfl
theorem round_diff (n0 : 0 < n) {i : ℕ} (c0 : 0 < cm i) (φ : σ.Hs) : n * (cm i * (L.round P cm n i).diff φ) = P.aa φ i 0
    - ∑ z, ∑ Z, ∑ m, P.c Z i * ev (P.FT z Z) (pj (fun b => pf (L.inp (M.fst z)) k b = m ∧ M.at' i z Z b) φ) := by
  have c : ∀ a b : ℝ, cm i * (a / cm i * b) = a * b := fun a b => by field_simp
  rw [mul_left_comm, round, diagG_diff (by exact_mod_cast n0), mul_sub, aa0]
  simp only [Fintype.sum_prod_type, ev_smul, Finset.mul_sum, c, ← pj_mul, Module.End.mul_apply]
theorem round_sum (n0 : 0 < n) (i : ℕ) (φ : σ.Hs) :
    (L.round P cm n i).diff φ = ∑ j ∈ range k, (L.round1 P cm n i j).diff φ := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  set a : ℕ → ℝ := fun j => ∑ x : σ.Pt × M.Lab, ∑ w : Fin j → M.Msg, ev (((P.c x.2 i / cm i : ℝ) : ℂ) • P.FT x.1 x.2)
    (pj (fun b => pf (L.inp (M.fst x.1)) j b = w) (pj (M.at' i x.1 x.2) φ)) with ha
  have s : ∀ j, n * (L.round1 P cm n i j).diff φ = a j - a (j + 1) := fun j => by
    rw [round1, diagG_diff n1, Fintype.sum_prod_type, Fintype.sum_prod_type (α₂ := Fin j → M.Msg)]
    congr 1
    · simp only [ha, ← Module.End.mul_apply, pj_mul, and_comm]
    · refine sum_congr rfl fun x _ => ?_
      rw [pinch_congr _ _ (fun b => (pf (L.inp (M.fst x.1)) j b, L.inp (M.fst x.1) b j)) fun b b' => by
        simp only [Prod.ext_iff, funext_iff, pf, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last],
        Fintype.sum_prod_type]
      simp only [← Module.End.mul_apply, pj_mul, Prod.ext_iff]
      exact sum_congr rfl fun w _ => sum_congr rfl fun m _ => by congr 2; exact pj_congr fun b => by tauto
  refine mul_left_cancel₀ n1.ne' ?_
  rw [mul_sum, sum_congr rfl fun j _ => s j, sum_range_sub', round, diagG_diff n1]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [Fintype.sum_unique, pj_true (p := fun b => pf _ 0 b = default) fun b => Subsingleton.elim _ _]; rfl
theorem many_one (n0 : 0 < n) (r0 : 0 < r) (c0 : ∀ i, 0 < cm i) (φ : σ.Hs) :
    (L.many P cm r n).diff φ = k * (L.one P cm r n).diff φ := by
  have a := draw_diff (s := range r ×ˢ range k) (g := fun x => L.round1 P cm n x.1 x.2) (fun x => c0 x.1) φ
  simp only [sum_product, ← mul_sum, ← round_sum L n0, sum_const, card_range, nsmul_eq_mul] at a
  refine mul_left_cancel₀ (sum_pos (fun i _ => c0 i) (nonempty_range_iff.2 r0.ne')).ne' ?_
  rw [many, ← draw_diff c0, a, one]; ring
variable (h : M.Hyp r n t lb)
include h
theorem valid' (o : P.Ok cm) (p : L.Pre) : (L.many P cm r n).Valid (fun m j => M.hw (m j)) ∧ (L.one P cm r n).Valid M.hw := by
  have c : ∀ i b, ((univ.filter fun x : σ.Pt × M.Lab => M.at' i x.1 x.2 b).card : ℝ) ≤ n := fun i b => by
    refine Nat.cast_le.2 (le_trans (card_le_card_of_injOn (fun x => M.fst x.1) (fun x hx => ?_)
      fun x hx x' hx' e => ?_) (h.count b))
    · have a : M.at' i x.1 x.2 b := by simpa using hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [← h.lab_fst, a.2.2]; exact a.2.1.1⟩)
    · have a : M.at' i x.1 x.2 b := by simpa using hx
      have a' : M.at' i x'.1 x'.2 b := by simpa using hx'
      have e : M.fst x.1 = M.fst x'.1 := e
      have e1 : x.1 = x'.1 := by
        rw [← (h.only _ _ _ a.2.1.1 a.2.1.2).2, ← (h.only _ _ _ a'.2.1.1 a'.2.1.2).2, a.1, a'.1, e]
      exact Prod.ext e1 (by rw [← a.2.2, ← a'.2.2, e1])
  have q := fun i (x : σ.Pt × M.Lab) => (o.pos x.1 x.2).smul (div_nonneg (o.c0 x.2 i) (o.cm0 i).le)
  have l : ∀ i (x : σ.Pt × M.Lab), ((P.c x.2 i / cm i : ℝ) : ℂ) • P.FT x.1 x.2 ≼ 1 := fun i x y => by
    rw [ev_smul]
    exact (mul_le_of_le_one_left ((o.pos _ _).nonneg y) ((div_le_one (o.cm0 i)).2 (o.cm _ _))).trans (o.le _ _ y)
  refine ⟨draw_valid (fun i => (o.cm0 i).le) fun i _ => diagG_valid (Nat.cast_nonneg _) (fun b => by convert c i b)
    (fun _ _ _ _ a a' => a.symm.trans a') (fun x b a => ⟨_, funext fun j => p _ _ _ a.2.1.1 j j.2, rfl⟩) (q i) (l i),
    draw_valid (fun x => (o.cm0 _).le) fun y hy => diagG_valid (Nat.cast_nonneg _) (fun b => le_trans (Nat.cast_le.2
      (card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx x' hx' e => Prod.ext e ?_)) (c y.1 b))
    (fun _ _ _ _ a a' => a.symm.trans a') (fun x b a => ⟨_, p _ _ _ a.1.2.1.1 _ (mem_range.1 (mem_product.1 hy).2), rfl⟩)
    (fun x => q _ _) fun x => l _ _⟩
  all_goals simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at *
  exacts [hx.1, by rw [← hx.2, ← hx'.2, e]]
theorem hyp (ff : ∀ z, M.fst (M.fst z) = M.fst z) : L.data.Hyp r n t lb :=
  ⟨fun _ => h.rd_pos _, fun _ => h.rd_le _, h.lvl_fst, h.lvl_below, fun _ => h.ok_ne _,
    fun z b => Prod.ext (h.lab_fst z b) (by simp only [ff]), fun b => by simpa using h.count b,
    fun z Z b s => h.pt0 z _ b s.1, fun z Z b s => h.shown z _ b s.1, fun z Z b s => h.only z _ b s.1,
    fun z Z b s => h.zero z _ b s.1, fun z Z b s => h.links z _ b s.1, fun z Z b s => h.dg z _ b s.1,
    fun z Z b s => h.chain z _ b s.1, fun z Z b s => h.opens_le z _ b s.1, fun m Z => h.len m _,
    fun z Z b s => h.tree z _ b s.1, fun z Z b b' s s' => h.inj z _ b b' s.1 s'.1, fun z Z b f s => h.check z _ b f s.1,
    fun _ => h.B_loc _, fun _ => h.B_dens _, fun _ => h.CK _⟩
variable {S : Std M} {e : ℝ} (s : S.Hyp e cm) (ff : ∀ z, M.fst (M.fst z) = M.fst z) (nv : ¬ S.o → ∀ u, L.valid u = ∅)
include s ff nv
theorem ok : (L.ops S).Ok cm :=
  have o := s.ok h
  have s' : (L.std S).Hyp e cm := ⟨s.diag, fun _ => s.τ0 _, fun _ => s.ε0 _, s.e0, fun _ => s.e _, s.cm0, fun _ => s.cm _,
    fun c => ⟨(s.read c).1, (s.read c).2.1, fun _ => (s.read c).2.2.1 _, fun _ => (s.read c).2.2.2 _⟩, nv⟩
  { s'.ok (L.hyp h ff) with
    pos := fun _ _ => o.pos _ _
    le := fun _ _ => o.le _ _
    F2 := fun z Z D own d y => le_trans ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b k => ⟨k.1, k.2.1.1, k.2.2⟩) y)
      (o.F2 z Z.1 D own d y)
    read := fun u Ω v y0 y hy => by
      have v : Ω ∈ L.valid u := v
      have c : S.o := by
        by_contra c; exact Finset.notMem_empty _ (nv c u ▸ v)
      by_cases y0' : y = 0
      · simp [y0']
      obtain ⟨b, -, hb⟩ := pj_support (p := L.data.has u) (x := y) (by rwa [hy])
      have l : M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1.1]; exact (h.shown _ _ _ hb.1.1 0 (h.rd_pos _)).2.2
      have k := read_test (s.diag u.1) (s.read c).1 (fun b => M.sym u.2.2.1 (M.msg u.1 b 1)) u.1 (s.read c).2.1
        (p := L.data.has u) (q := M.site u.1 u.2.2.1) (fun b k => h.pt0 _ _ _ k.1.1 ▸ h.site_pt k.1.1 (h.rd_pos _))
        (fun g => y0 (g u.1).2) (fun g a => by simp) (h.ok_ne u.2.2.1 (M.lvl u.1)) (by rw [l]; exact (s.read c).2.2.1 _) v
        (s.τ0 u.2.2.1 (M.lvl u.1)) (tpar_spec (s.τ0 _ _)) y
      rw [((pj_proj _).mul (pj_proj _) (pj_comm _ _)).ev_eq, Module.End.mul_apply, ev_add, ev_add, ev_smul,
        ev_sandwich (pj_proj (L.data.has u)).sym, (pj_proj _).ev_eq, hy] at k
      have := (s.bounds h u.1 u.2.2.1 y).1
      simp only [ops, std, Std.ops, if_pos c, one_mul] at this ⊢
      linarith }
theorem gam (n0 : 0 < n) (φ : σ.Hs) : (L.ops S).Gam φ ≤ S.ops.F1 φ - n * ((∑ i ∈ range r, cm i) * (L.many S.ops cm r n).diff φ)
    - n * ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), ((L.ops S).entry cm n i j).diff φ := by
  have o := L.ok h s ff nv
  have a := o.Gam_le (L.hyp h ff) φ
  have b : _ ≤ S.ops.F1 φ := (s.ok h).aa_zero (r := r) φ
  have c : ∑ i ∈ range r, (L.ops S).aa φ i 0 - ∑ i ∈ range r, (L.ops S).aa φ i (i + 1)
      = n * ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), ((L.ops S).entry cm n i j).diff φ := by
    simp only [Finset.mul_sum, ← o.entry_diff n0, Finset.sum_range_sub', Finset.sum_sub_distrib (s := range r)]
  have d : ∀ i, n * (cm i * (L.round S.ops cm n i).diff φ) = S.ops.aa φ i 0 - (L.ops S).aa φ i 0 := fun i => by
    rw [L.round_diff n0 (s.cm0 i), aa0 (L.ops S)]
    refine congrArg _ (sum_congr rfl fun z _ => Eq.trans (sum_congr rfl fun Z _ => sum_congr rfl fun m _ =>
      congrArg (fun X : σ.Hs →ₗ[ℂ] σ.Hs => S.ops.c Z i * ev (S.ops.FT z Z) (X φ)) ?_) (Fintype.sum_prod_type
      fun x : M.Lab × (Fin k → M.Msg) => S.ops.c x.1 i * ev (S.ops.FT z x.1) (pj (L.data.at' i z x) φ)).symm)
    exact pj_congr fun b => ⟨fun k => ⟨k.2.1, ⟨⟨k.2.2.1.1, by rw [← k.1, ff]⟩, k.2.2.1.2⟩, Prod.ext k.2.2.2 k.1⟩,
      fun k => ⟨congrArg Prod.snd k.2.2, k.1, ⟨k.2.1.1.1, k.2.1.2⟩, congrArg Prod.fst k.2.2⟩⟩
  rw [many, ← draw_diff s.cm0, mul_sum, sum_congr rfl fun i _ => d i, sum_sub_distrib, ← c]
  refine a.trans ?_
  generalize (L.ops S).aa φ = x
  linarith
end Sess

variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {M : Key → Data σ} {ks : ℕ}
  (L : ∀ k, Sess (M k) ks) (S : ∀ k, Std (M k)) (φ : Key → σ.Hs)
def sessInst (k : Key) : Inst σ := ⟨(L k).data, (L k).ops (S k), φ k⟩
include π0 π1
/-- The entry bound gains n Σ c_i times the gap of the many-session program. -/
theorem sess_gam {cm : ℕ → ℝ} {r n t lb : ℕ} {e B Cd Ch Cs : ℝ} (h : ∀ k, (M k).Hyp r n t lb) (s : ∀ k, (S k).Hyp e cm)
    (ff : ∀ k z, (M k).fst ((M k).fst z) = (M k).fst z) (nv : ∀ k, ¬ (S k).o → ∀ u, (L k).valid u = ∅) (n0 : 0 < n)
    (f1 : ∀ k, (S k).ops.F1 (φ k) ≤ B) (a : AdvIn π (sessInst L S φ) cm r n Cd Ch)
    (g : |∑ k, π k * ((L k).many (S k).ops cm r n).diff (φ k)| ≤ Cs) :
    ∑ k, π k * (sessInst L S φ k).P.Gam (φ k)
      ≤ B + n * ((∑ i ∈ range r, cm i) * Cs) + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) := by
  obtain ⟨k0⟩ : Nonempty Key := by
    by_contra c; rw [not_nonempty_iff] at c; simp at π1
  have c0 := (s k0).cm0
  set I := sessInst L S φ with hI
  have k : ∀ k, (I k).P.Gam (φ k) ≤ B - n * ((∑ i ∈ range r, cm i) * ((L k).many (S k).ops cm r n).diff (φ k))
      - n * ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), ((I k).P.entry cm n i j).diff (I k).φ := fun k =>
    ((L k).gam (h k) (s k) (ff k) (nv k) n0 _).trans (sub_le_sub_right (sub_le_sub_right (f1 k) _) _)
  clear_value I
  refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (k κ) (π0 κ)).trans ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, π1, one_mul, mul_left_comm (π _) (n : ℝ), ← mul_sum _ _ (n : ℝ)]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  · simp only [mul_left_comm (π _), ← mul_sum, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans g) (sum_nonneg fun i _ => (c0 i).le)
  have e : ∀ k, ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), ((I k).P.entry cm n i j).diff (I k).φ
      = (∑ i ∈ range r, cm i) * ((I k).P.entryD cm r n).diff (I k).φ
        + (∑ i ∈ range r, cm i * i) * ((I k).P.entryH cm r n).diff (I k).φ := fun k => by
    have := draw_diff (s := (range r).sigma range) (g := fun x => (I k).P.entry cm n x.1 (x.2 + 1)) (fun x => c0 x.1) (I k).φ
    simp only [sum_sigma, sum_const, card_range, nsmul_eq_mul, mul_comm _ (cm _), ← mul_sum] at this
    rw [Ops.entryD, Ops.entryH, ← draw_diff c0, ← this, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sum_range_succ']; ring
  have a1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a.d) (sum_nonneg fun i (_ : i ∈ range r) => (c0 i).le)
  have a2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a.h)
    (sum_nonneg fun i (_ : i ∈ range r) => mul_nonneg (c0 i).le (Nat.cast_nonneg i))
  simp only [e, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum, ← mul_assoc (cm _), ← sum_mul]
  linarith
/-- The main theorem, linear form, for the longer labels. -/
theorem sess_Q {ν : Num} {y B Cs : ℝ} (h : ∀ k, (M k).Hyp ν.r ν.n ν.t ν.lb) (s : ∀ k, (S k).Hyp ν.e ν.cm)
    (ff : ∀ k z, (M k).fst ((M k).fst z) = (M k).fst z) (nv : ∀ k, ¬ (S k).o → ∀ u, (L k).valid u = ∅)
    (u : ∀ k, ‖φ k‖ ^ 2 = 1) (fit : ∀ k, (S k).ops.Fit ν.Φ ν.cm ν.r ν.t) (hη : ∀ k, (S k).ops.η ≤ ν.η)
    (f1 : ∀ k, (S k).ops.F1 (φ k) ≤ B) {Θ bad : ∀ k, (sessInst L S φ k).M.U → Prop} (R : RestL π ν y (sessInst L S φ) Θ bad)
    (g : |∑ k, π k * ((L k).many (S k).ops ν.cm ν.r ν.n).diff (φ k)| ≤ Cs) :
    (∀ k, (sessInst L S φ k).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) ∧ ∑ k, π k * (sessInst L S φ k).p (Θ k)
      ≤ ν.main (B + ν.n * ((∑ i ∈ range ν.r, ν.cm i) * Cs)) + ν.ph y / (1 - ν.P.δ) ^ 2 := by
  have o : ∀ k, (sessInst L S φ k).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η := fun k =>
    ⟨(L k).hyp (h k) (ff k), (L k).ok (h k) (s k) (ff k) (nv k), ⟨(fit k).1, (fit k).2, (fit k).3, (fit k).4⟩, u k, hη k,
      fun x v _ => ((s k).read (by_contra fun c => v (nv k c x))).2.2.2 _⟩
  refine ⟨o, (R.toSecondL.en π0 π1 o Θ).trans (add_le_add (div_le_div_of_nonneg_right ((sum_le_sum fun κ _ =>
    mul_le_mul_of_nonneg_left ((o κ).ops.en_le _ _) (π0 κ)).trans ?_) R.par.e0.le) le_rfl)⟩
  simp only [mul_add (π _), sum_add_distrib]
  exact add_le_add (sess_gam π0 π1 L S φ h s ff nv R.n0 f1 R.entry g) R.he

end QueryEngine
