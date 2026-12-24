import TableFilling.Narrow
/-! The energy through the rounds, and Theorem 2 for one setup value. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

theorem cut_eq {n : ℕ} {α : Type} {j : ℕ} {f g : Fin n → α} : cut j f = cut j g ↔ ∀ i : Fin n, i.1 < j → f i = g i := by
  simp only [funext_iff, cut]
  exact forall_congr' fun i => by split_ifs with h <;> simp [h]
variable {F : Fmt} {A : Type} [Fintype A]
theorem view_mono {i j : ℕ} (h : i ≤ j) {ω ω' : F.IT} (e : view j ω = view j ω') : view i ω = view i ω' := by
  simp only [view, Prod.mk.injEq, cut_eq] at e ⊢
  exact ⟨e.1, fun l hl => e.2.1 l (by omega), fun l hl => e.2.2 l (by omega)⟩
theorem fib {B ι : Type} [Fintype B] [Fintype ι] (f : B → ι) (p : ι → B → Prop) (y : Reg B ℂ) :
    ∑ v, ‖pj (p v) (pj (f · = v) y)‖ ^ 2 = ‖pj (fun b => p (f b) b) y‖ ^ 2 := by
  simp only [pj_norm, pj_ap]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (f b) (fun v _ ne => by simp [ne.symm]) (by simp)]
  simp
theorem ite_pj {B : Type} [Fintype B] (c : Prop) (y : Reg B ℂ) : (if c then ‖y‖ ^ 2 else 0) = ‖pj (fun _ => c) y‖ ^ 2 := by
  split_ifs with h
  · rw [pj_true fun _ => h]; rfl
  · rw [pj_false fun _ => h]; simp
theorem fib_ev {B ι : Type} [Fintype B] [Fintype ι] (f : B → ι) {X : Reg B ℂ →ₗ[ℂ] Reg B ℂ}
    (c : ∀ v, Commute (pj (f · = v)) X) (y : Reg B ℂ) : ∑ v, ev X (pj (f · = v) y) = ev X y := by
  simp only [fun v => ev_comm (pj_proj _) (c v) y]
  rw [← ev_sum, ← sum_mul, pj_sum _ fun i _ j _ b x y => x.symm.trans y, pj_true fun b => ⟨_, mem_univ _, rfl⟩, one_mul]
theorem pj_mono {B : Type} [Fintype B] {p q : B → Prop} (x : Reg B ℂ) (h : ∀ b, x b ≠ 0 → p b → q b) :
    ‖pj p x‖ ^ 2 ≤ ‖pj q x‖ ^ 2 := by
  have := pj_le_or' (r := fun _ => False) x fun b a c => Or.inl (h b a c)
  rwa [pj_false (p := fun _ => False) fun _ => id, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero] at this
theorem lk_ext {v v' : F.Path} (h : ∀ l, lk v l = lk v' l) : v = v' := funext fun i => by simpa [lk] using h i

namespace Run
variable (hF : F.Hyp) (u : Run F A) {V : Iop F} (out : A → F.Prf) {P : Par} {e : Fin F.r → ℝ} (hV : V.Hyp e)
  (hP : P.Ok F) (q0 : 0 ≤ P.q)
theorem path_ext {j : ℕ} {μ μ' : F.Mu} {p : F.Pos} {v v' : F.Path} (a : u.path j μ p v) (b : u.path j μ' p v')
    (h : ∀ l < F.len j p, lk v l = lk v' l) : v = v' :=
  lk_ext fun l => (lt_or_ge l (F.len j p)).elim (h l) fun c => (a.2 l c).trans (b.2 l c).symm
theorem H_succ (j : Fin F.r) : u.H V out P j = ((1 + P.χ : ℝ) : ℂ) • u.energy V out P j + u.H V out P (j + 1) := by
  rw [H, H, ← smul_add, ← sum_insert (by simp)]
  congr 2; ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
theorem H_top : u.H V out P F.r = 0 := by
  rw [H, filter_false_of_mem fun i _ => not_le.2 i.2, sum_empty, smul_zero]
theorem H_comm {X : Sp F A →ₗ[ℂ] Sp F A} {j : ℕ} (h : ∀ i : Fin F.r, j ≤ i.1 → Commute X (u.energy V out P i)) :
    Commute X (u.H V out P j) := (Commute.sum_right _ _ _ fun i m => h i (mem_filter.1 m).2).smul_right _
theorem begin_le (φ : Sp F A) : ‖u.begin out P V φ‖ ^ 2 ≤ ‖φ‖ ^ 2 :=
  ((pj_proj _).le _).trans_eq ((u.upto_uni _).norm φ)
/-- The vectors on accepted transcripts that extend v. -/
def inside (V : Iop F) (j : ℕ) (v : F.View) : Submodule ℂ (Sp F A) :=
  LinearMap.eqLocus (on out fun τ => u.acc V τ ∧ view j (it τ) = v) 1
theorem inside_iff {j v x} : x ∈ u.inside out V j v ↔ ∀ b, x b ≠ 0 → u.acc V (tr out b) ∧ view j (it (tr out b)) = v :=
  pj_fix_iff
theorem ev_Vc (j : ℕ) (s : F.St) (t : Finset F.Tr) (y : Sp F A) :
    ev (∑ τ ∈ t, (u.narrow out hV j s).Vc τ) y = ‖on out (· ∈ t) y‖ ^ 2 := by
  have : ∀ τ, (u.narrow out hV j s).Vc τ = on out (· = τ) := fun τ => by
    rw [Supply.Vc]; simp only [narrow]; rw [adj_one]; rfl
  simp only [this, on]
  rw [pj_sum _ fun i _ j _ b x y => x.symm.trans y, (pj_proj _).ev_eq, pj_congr (q := fun b => tr out b ∈ t) fun b => by simp]
include hP in
theorem H_pos (j : ℕ) : Pos (u.H V out P j) :=
  (Pos.sum _ fun i _ => u.energy_pos V out i).smul (by linarith [hP.χ])
include hF hP q0
theorem H_le (n : ℕ) : ∀ j, j + n = F.r → ∀ x, ev (u.H V out P j) x ≤ P.ν F j * ‖x‖ ^ 2 := by
  induction n with
  | zero => rintro j rfl x; simp [H_top, Par.ν]
  | succ n ih =>
    intro j e x
    have a := ih (j + 1) (by omega) x
    have b := mul_le_mul_of_nonneg_left (u.energy_le hF V out hP q0 ⟨j, by omega⟩ x) (show 0 ≤ 1 + P.χ by linarith [hP.χ])
    rw [u.H_succ out ⟨j, by omega⟩, ev_add, ev_smul]
    simp only [Par.ν] at a ⊢; push_cast at a; linarith
theorem fin_ok {j : ℕ} (hj : j < F.r) (g : GPar (P.ν F j) (P.ζ j) #(F.pl j) (F.t j) (P.J j) (P.n j) (P.C j)) (s : F.St) :
    (u.fin0 out P hV j s).GOk (fun _ => u.h) F.k where
  pos := u.H_pos out hP j
  le := u.H_le hF out hP q0 (F.r - j) j (by omega)
  par := g
  places := le_rfl
  opens τ _ := Nat.cast_le.2 (hV.card _ _ _)
  chains := ⟨fun p _ => hF.len j p, fun τ a p o l hl => by
      have a := (mem_filter.1 a).2
      have := (a.1.2.2.1 j p (mem_filter.1 o).2).1 l hl
      rwa [show mu j τ = s.2.2.1 from congrArg (·.2.1) a.2.1] at this,
    fun τ a τ' a' p o o' => u.path_ext ((mem_filter.1 a).2.1.2.2.1 j p (mem_filter.1 o).2)
      ((mem_filter.1 a').2.1.2.2.1 j p (mem_filter.1 o').2)⟩
theorem fill_facts {j : ℕ} (hj : j < F.r) (s : F.St) (x : Sp F A) :
    (u.fin out P hV j s).gfill.wt x ≤ ‖x‖ ^ 2 ∧
    (x ∈ u.inside out V j s.2 → ∀ i, (u.fin out P hV j s).gfill.K i x ∈ u.inside out V j s.2) ∧
    (∀ i, (u.fin out P hV j s).gfill.K i x ≠ 0 → ∀ p v, (u.fin out P hV j s).gfill.out i p = some v → u.path j s.2.2.1 p v) ∧
    (u.fin out P hV j s).gfill.ex (fun tb y => ev (u.H V out P j) y
        - ‖on out (fun τ => τ ∈ (u.narrow out hV j s).s ∧ ∀ p ∈ opens V j τ, tb p ≠ none) y‖ ^ 2) x
      ≤ ev (u.H V out P j) x - ‖on out (· ∈ (u.narrow out hV j s).s) x‖ ^ 2 + (P.ζ j * ‖x‖ ^ 2
        + 0.461 * ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, Game.diff ((u.fin out P hV j s).ggame i l) x) := by
  rcases hP.fill j hj with ⟨a, b, c⟩ | g
  · have : (u.fin out P hV j s).gfill = Prog.one (fun _ => none) 1 := by
      rw [FillIn.gfill, show (u.fin out P hV j s).J = 0 from b]; rfl
    rw [this, b, c]
    refine ⟨by simp [Prog.wt], fun h _ => h, fun _ _ p v h => by simp [Prog.one] at h, le_of_eq ?_⟩
    have : ∀ τ p, p ∉ opens V j τ := fun τ p h => by simpa [narrow, a] using (u.narrow out hV j s).sub τ h
    simp [this]
  have o := u.fin_ok hF out hV hP q0 hj g s
  simp only [fun i l => (u.ggame_eq out P hV o i l).2]
  rw [u.gfill_eq]
  refine ⟨o.wt x, fun h i => o.inv (fun v hv => ?_) (fun τ _ v hv => ?_) i x h, fun i ne p v h => ?_, ?_⟩
  · have c : Commute (on out fun τ => u.acc V τ ∧ view j (it τ) = s.2) (u.H V out P j) := u.H_comm out fun i hi => by
      rw [on, ← pj_mul]; exact (u.energy_acc V out i).mul_left (u.energy_view hF V out hi s.2)
    exact (LinearMap.congr_fun c.eq v).trans (congrArg (u.H V out P j) hv)
  · rw [Supply.Vc]; simp only [fin0, narrow]; rw [adj_one]
    exact (LinearMap.congr_fun (pj_comm _ _) v).trans (congrArg (on out (· = τ)) hv)
  · obtain ⟨τ, a, m, rfl⟩ := o.ent i x ne p v h
    have a := (mem_filter.1 a).2
    rw [← show mu j τ = s.2.2.1 from congrArg (·.2.1) a.2.1]
    exact a.1.2.2.1 j p (mem_filter.1 m).2
  · have t := (o.spec x).1
    have k : ∀ tb y, ev (∑ τ ∈ (u.fin0 out P hV j s).S.s.filter ((u.fin0 out P hV j s).S.full tb), (u.fin0 out P hV j s).S.Vc τ) y
        = ‖on out (fun τ => τ ∈ (u.narrow out hV j s).s ∧ ∀ p ∈ opens V j τ, tb p ≠ none) y‖ ^ 2 := fun tb y =>
      (u.ev_Vc out hV j s _ y).trans (by rw [on, pj_congr fun b => mem_filter]; rfl)
    have k0 : ev (∑ τ ∈ (u.fin0 out P hV j s).S.s, (u.fin0 out P hV j s).S.Vc τ) x
        = ‖on out (· ∈ (u.narrow out hV j s).s) x‖ ^ 2 := u.ev_Vc out hV j s _ x
    simp only [ev_add, ev_sub, ev_one, k, k0, Prog.ex_plus, Prog.ex_minus, Prog.wt] at t ⊢
    change _ + (Prog.ex _ (fun _ => ev (u.H V out P j)) x + _) ≤ ev (u.H V out P j) x + _ + (P.ζ j * _ + 0.461 * ∑ i ∈ range (P.J j), _) at t
    linarith
theorem pre_wt : ∀ j ≤ F.r, ∀ φ, (u.pre out P hV j).wt φ ≤ ‖u.begin out P V φ‖ ^ 2
  | 0, _, φ => (pj_orth fun _ _ _ x y => x.symm.trans y).sum_le _ _
  | j + 1, hj, φ => by
    refine le_trans ?_ (pre_wt j (by omega) φ)
    simp only [pre, Prog.wt, Prog.ex_bind, Prog.ex_meas]
    exact Prog.ex_mono _ _ fun a => (Prog.ex_mono _ _ fun b =>
      (pj_orth fun _ _ _ x y => x.symm.trans y).sum_le _ _).trans (u.fill_facts hF out hV hP q0 hj _ _).1
theorem pre_inv (φ : Sp F A) : ∀ j ≤ F.r, ∀ a, (u.pre out P hV j).K a φ ∈ u.inside out V j ((u.pre out P hV j).out a).2 ∧
    ((u.pre out P hV j).K a φ ≠ 0 → ∀ i < j, ∀ p v, ((u.pre out P hV j).out a).1 i p = some v →
      ∀ τ, view j (it τ) = ((u.pre out P hV j).out a).2 → u.path i (mu i τ) p v)
  | 0, _, v => ⟨(u.inside_iff out).2 fun b ne => by
      have : pj (fun b => view 0 (it (tr out b)) = v) (pj (fun b => u.acc V (tr out b)) (u.upto P.T0 φ)) b ≠ 0 := ne
      simp only [pj_ap] at this
      split_ifs at this with c d
      exacts [⟨d, c⟩, absurd rfl this, absurd rfl this], fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | j + 1, hj, ⟨a, b, w⟩ => by
    obtain ⟨i1, i2⟩ := pre_inv φ j (by omega) a
    let s := (u.pre out P hV j).out a
    let x := (u.pre out P hV j).K a φ
    obtain ⟨-, f1, f2, -⟩ := u.fill_facts hF out hV hP q0 hj s x
    have y1 := (u.inside_iff out).1 (f1 i1 b)
    let y := (u.fin out P hV j s).gfill.K b x
    change pj (fun b => view (j + 1) (it (tr out b)) = w) y ∈ u.inside out V (j + 1) w ∧
      (pj (fun b => view (j + 1) (it (tr out b)) = w) y ≠ 0 → ∀ i < j + 1, ∀ p v,
        Function.update s.1 j ((u.fin out P hV j s).gfill.out b) i p = some v → ∀ τ, view (j + 1) (it τ) = w → u.path i (mu i τ) p v)
    refine ⟨(u.inside_iff out).2 fun c ne => ?_, fun ne i hi p v h τ hτ => ?_⟩
    · rw [pj_ap] at ne; split_ifs at ne with d
      exacts [⟨(y1 c ne).1, d⟩, absurd rfl ne]
    obtain ⟨c, c1, c2⟩ := pj_support ne
    have t : view j (it τ) = s.2 := (view_mono (Nat.le_succ j) (hτ.trans c2.symm)).trans (y1 c c1).2
    have y0 : y ≠ 0 := fun z => c1 (by rw [z]; rfl)
    by_cases d : i = j
    · subst d
      rw [Function.update_self] at h
      rw [show mu i τ = s.2.2.1 from congrArg (·.2.1) t]
      exact f2 b y0 p v h
    · rw [Function.update_of_ne d] at h
      exact i2 (fun z => y0 ((congrArg ((u.fin out P hV j s).gfill.K b) z).trans (map_zero _))) i (by omega) p v h τ t
omit hF hP q0
/-- A challenge before round j is bad for the tables. -/
def bad (V : Iop F) (j : ℕ) (s : F.St) : Prop := ∃ τ : F.Tr, view j (it τ) = s.2 ∧
  ∃ i : Fin F.r, i.1 < j ∧ (τ.2 i).2 ∈ V.Bad i (view i (it τ)) (strs s.1)
def val (φ : Sp F A) (j : ℕ) : ℝ := (u.pre out P hV j).ex (fun s x => ev (u.H V out P j) x
  - ‖on out (· ∈ (u.narrow out hV j s).s) x‖ ^ 2 + if bad V j s then ‖x‖ ^ 2 else 0) φ
include hF hP q0
theorem measure_step (j : Fin F.r) (s : F.St) (tb : F.Tb) (y : Sp F A) (hy : y ∈ u.inside out V j s.2) :
    ∑ v, (ev (u.H V out P (j + 1)) (on out (fun τ => view (j + 1) (it τ) = v) y)
      - ‖on out (· ∈ (u.narrow out hV (j + 1) (Function.update s.1 j tb, v)).s) (on out (fun τ => view (j + 1) (it τ) = v) y)‖ ^ 2
      + if bad V (j + 1) (Function.update s.1 j tb, v) then ‖on out (fun τ => view (j + 1) (it τ) = v) y‖ ^ 2 else 0)
    ≤ (ev (u.H V out P j) y - ‖on out (fun τ => τ ∈ (u.narrow out hV j s).s ∧ ∀ p ∈ opens V j τ, tb p ≠ none) y‖ ^ 2)
      + ((if bad V j s then 1 else 0) + (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e j) * ‖y‖ ^ 2 := by
  have a := u.energy_bad hF V out hP q0 j s.2 _ (hV.dens j s.2 (strs (Function.update s.1 j tb))) y hy
  have y1 := (u.inside_iff out).1 hy
  simp only [sum_add_distrib, sum_sub_distrib, ite_pj, on] at a ⊢
  rw [fib_ev _ (fun v => u.H_comm out fun i hi => u.energy_view hF V out hi v), fib, fib, u.H_succ, ev_add, ev_smul]
  have b1 := pj_mono (p := fun b => tr out b ∈ (u.narrow out hV j s).s ∧ ∀ p ∈ opens V j (tr out b), tb p ≠ none)
    (q := fun b => tr out b ∈ (u.narrow out hV (j + 1) (Function.update s.1 j tb, view (j + 1) (it (tr out b)))).s) y
    fun b _ c => by
      have d := (mem_filter.1 c.1).2
      refine mem_filter.2 ⟨mem_univ _, d.1, rfl, fun i hi p hp => ?_⟩
      by_cases k : i = j
      · subst k; simpa using c.2 p hp
      · simpa [Function.update_of_ne k] using d.2.2 i (by omega) p hp
  have c := pj_le_or' (p := fun b => bad V (j + 1) (Function.update s.1 j tb, view (j + 1) (it (tr out b))))
    (q := fun _ => bad V j s) (r := fun b => ((tr out b).2 j).2 ∈ V.Bad j s.2 (strs (Function.update s.1 j tb))) y
    fun b ne bd => by
      obtain ⟨τ, t, i, hi, m⟩ := bd
      have t' : view j (it τ) = s.2 := (view_mono (Nat.le_succ j) t).trans (y1 b ne).2
      by_cases k : i = j
      · subst k
        rw [t', show (τ.2 i).2 = ((tr out b).2 i).2 from cut_eq.1 (congrArg (·.2.2) t) i (Nat.lt_succ_self _)] at m
        exact Or.inr m
      · have : i.1 < j := lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun z => k (Fin.ext z)
        refine Or.inl ⟨τ, t', i, this, ?_⟩
        rwa [hV.past i _ _ (strs s.1) fun l hl => funext fun p => by
          simp only [strs, Function.update_of_ne (show l ≠ j by omega)]] at m
  rw [← ite_pj] at c
  rw [add_mul (ite _ _ _), ite_mul, one_mul, zero_mul]
  linarith
theorem val_step (a0 : A) (e0 : 0 ≤ (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A)) (φ : Sp F A) (j : Fin F.r) :
    u.val out hV (P := P) φ (j + 1) ≤ u.val out hV (P := P) φ j
      + ((P.ζ j + (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e j) * ‖u.begin out P V φ‖ ^ 2
        + 0.461 * ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, Game.diff (u.treeGame out P hV j i l) φ) := by
  have ej : 0 ≤ e j := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hV.dens j ((out a0).1, fun _ => none, fun _ => none) fun _ _ => F.dflt))
    (by exact_mod_cast Fintype.card_pos)
  have z0 : 0 ≤ P.ζ j := (hP.fill j j.2).elim (fun a => a.2.2.ge) fun g => g.ζ0.le
  have c0 := mul_nonneg e0 ej
  have w := mul_le_mul_of_nonneg_left (u.pre_wt hF out hV hP q0 j j.2.le φ) (add_nonneg z0 c0)
  refine le_trans ?_ (add_le_add_right (add_le_add_left w _) _)
  simp only [val, pre, treeGame, Game.diff_after, Prog.wt, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_sum, ← Prog.ex_cmul,
    ← Prog.ex_plus]
  refine Prog.ex_mono _ _ fun a => ?_
  have i1 := (u.pre_inv hF out hV hP q0 φ j j.2.le a).1
  generalize (u.pre out P hV j).out a = s at *
  generalize (u.pre out P hV j).K a φ = x at *
  obtain ⟨f0, f1, -, f3⟩ := u.fill_facts hF out hV hP q0 j.2 s x
  refine (Prog.ex_mono (g := fun tb y => (ev (u.H V out P j) y
      - ‖on out (fun τ => τ ∈ (u.narrow out hV j s).s ∧ ∀ p ∈ opens V j τ, tb p ≠ none) y‖ ^ 2)
      + ((if bad V j s then 1 else 0) + (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e j) * ‖y‖ ^ 2) _ _
    fun b => u.measure_step hF out hV hP q0 j s _ _ (f1 i1 b)).trans ?_
  rw [Prog.ex_plus, Prog.ex_cmul]
  have := mul_le_mul_of_nonneg_left f0 (add_nonneg (show (0 : ℝ) ≤ if bad V j s then 1 else 0 by split_ifs <;> norm_num) c0)
  rw [Prog.wt] at this
  split_ifs at this ⊢ <;> linarith
theorem val_zero (φ : Sp F A) : u.val out hV (P := P) φ 0
    = (1 + P.χ) * ∑ j, ev (u.energy V out P j) (u.begin out P V φ) - ‖u.begin out P V φ‖ ^ 2 := by
  have n : ∀ s, ¬ bad V 0 s := fun s ⟨_, _, i, hi, _⟩ => Nat.not_lt_zero _ hi
  simp only [val, pre, Prog.ex_meas, if_neg (n _), add_zero, sum_sub_distrib, comp_apply, on]
  rw [fib_ev _ (fun v => u.H_comm out fun i hi => u.energy_view hF V out hi v), fib, H, ev_smul, ev_sum,
    filter_true_of_mem fun i _ => Nat.zero_le _]
  congr 3
  refine pj_fix_iff.2 fun b ne => mem_filter.2 ⟨mem_univ _, ?_, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  by_contra c; exact ne (by rw [begin, comp_apply, on, pj_ap, if_neg c])
theorem val_top (φ : Sp F A) : -u.val out hV (P := P) φ F.r
    ≤ (u.extractor out P hV).pr (u.witness V) φ + (u.extractor out P hV).pr (u.coll V) φ := by
  rw [val, neg_eq_neg_one_mul, ← Prog.ex_cmul]
  simp only [Prog.pr, extractor, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_plus, ite_pj, on, fib, H_top, ev_zero]
  refine Prog.ex_mono _ _ fun a => ?_
  have en := (u.pre_inv hF out hV hP q0 φ F.r le_rfl a).2
  generalize (u.pre out P hV F.r).out a = s at *
  generalize (u.pre out P hV F.r).K a φ = x at *
  have k := pj_le_or' (p := fun b => tr out b ∈ (u.narrow out hV F.r s).s) (q := fun _ => bad V F.r s)
    (r := fun b => u.witness V (s.1, tr out b) ∨ u.coll V (s.1, tr out b)) x fun b ne m => by
      generalize tr out b = τ at *
      obtain ⟨ac, vw, fu⟩ := (mem_filter.1 m).2
      by_contra c
      simp only [not_or] at c
      obtain ⟨nb, nw, cl⟩ := c
      have nb' := fun (j : Fin F.r) m => nb ⟨τ, vw, j, j.2, m⟩
      suffices r : (V.ver (it τ)).run (strs s.1) = true from nw ⟨ac, r, nb', hV.sound (it τ) _ r nb'⟩
      refine (DTree.run_congr _ fun j p rd => ?_).trans ac.2.2.2.1
      have jr := (hV.reads _ _ _ _ rd).1
      have o : p ∈ opens V j τ := mem_filter.2 ⟨mem_univ _, rd⟩
      obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1 (fu j jr p o)
      have c1 := en (fun z => ne (by rw [z]; rfl)) j jr p v h τ vw
      have c2 := ac.2.2.1 j p rd
      suffices q : v = op τ j p by rw [strs, h, syms, q]; rfl
      refine u.path_ext c1 c2 fun l hl => ?_
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        by_contra ne
        refine cl ⟨j, p, v, l, h, o, hl, ne, ?_⟩
        rw [c1.1 l hl, c2.1 l hl]
        congr 1; funext i; exact ih i i.2 (i.2.trans hl)
  have k2 := pj_le_or (p := fun b => u.witness V (s.1, tr out b) ∨ u.coll V (s.1, tr out b)) (fun _ h => h) x
  linarith
/-- Theorem 2 for one setup value, before the bound on the energy at the start. -/
theorem chain (a0 : A) (e0 : 0 ≤ (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A)) (φ : Sp F A) :
    (1 - ∑ j ∈ range F.r, P.ζ j - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j) * ‖u.begin out P V φ‖ ^ 2
      - (1 + P.χ) * ∑ j, ev (u.energy V out P j) (u.begin out P V φ)
      - 0.461 * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, Game.diff (u.treeGame out P hV j i l) φ
      - (u.extractor out P hV).pr (u.coll V) φ ≤ (u.extractor out P hV).pr (u.witness V) φ := by
  have a := sum_le_sum fun (j : Fin F.r) (_ : j ∈ univ) => sub_le_iff_le_add'.2 (u.val_step hF out hV hP q0 a0 e0 φ j)
  rw [Fin.sum_univ_eq_sum_range (fun j => u.val out hV (P := P) φ (j + 1) - u.val out hV (P := P) φ j), sum_range_sub,
    u.val_zero hF out hV hP q0, sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, ← mul_sum,
    Fin.sum_univ_eq_sum_range P.ζ, Fin.sum_univ_eq_sum_range
      fun j => ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, Game.diff (u.treeGame out P hV j i l) φ] at a
  have := u.val_top hF out hV hP q0 φ
  linarith
theorem tree_valid {j : ℕ} (hj : j < F.r) {i : ℕ} (hi : i < P.J j) (l : ℕ) : Game.Valid u.h (u.treeGame out P hV j i l) :=
  Game.Valid.after _ (fun φ => (u.pre_wt hF out hV hP q0 j hj.le φ).trans (u.begin_le out φ)) fun s =>
    (u.ggame_eq out P hV (u.fin_ok hF out hV hP q0 hj ((hP.fill j hj).resolve_left fun a => by omega) s) i l).1
end Run

end TableFilling
