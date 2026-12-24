import IncrementalProofs.FoldStage
/-! Base and small steps of Batch are tight. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]

theorem Ch.le {dx lam t : ℕ} : ∀ {n}, Ch K dx lam t n → n ≤ t
  | _, .nil => le_rfl
  | _, .snoc c h _ _ => h.trans c.le

theorem sum_eqn {lam : ℕ} : ∀ n (r : Pt K lam n), ip (eqn n r) (fun _ => (1:K)) = 1
  | 0, _ => by
      show ∑ _y : Unit, (1:K) • (1:K) = 1
      simp
  | n+1, r => by
      rw [ip_succ]
      have : ext (fun _ : Blk lam => (1:K)) r.1 = 1 := by simp [ext, sum_eqw]
      simp only [this]; exact sum_eqn n r.2

theorem ip_pair {Y V V' : Type} [Fintype Y] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (W : Y → K) (u : Y → V) (v : Y → V') :
    ip W (fun y => (u y, v y)) = (ip W u, ip W v) := by
  simp [ip, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

namespace Sys
variable {S : Sys K Cf Cq}

def BT {j n : ℕ} (b : S.BatchT j n) : Prop := ∀ t c Φ Γ x, t + j ≤ S.l →
  TightAt S.ε (b t c Φ Γ) (S.Good j n Φ Γ x) (S.Tr x)

/-! ### Base -/
theorem Hyp.sc_t (H : S.Hyp) (n : ℕ) (ρ) (U : S.R n → K × Cf × Cf) :
    TightAt S.ε (scR S.qt n ρ) (ip (eqn n ρ) (fun t => S.qt (U t)) = 0) (S.Tr U) :=
  scR_tight H.q2 (le_trans (by gcongr; norm_cast; omega) H.hε') n ρ U
theorem baseCh_tight (H : S.Hyp) {t : ℕ} (ht : t ≤ S.l) : ∀ {n} (c : Ch K S.dx S.lam t n)
    (u : S.R n → K × Cf × Cf), TightAt S.ε (S.baseCh c) (∀ y, S.qt (u y) = 0) (S.Tr u)
  | _, .nil, u => ⟨fun h ρ => (H.sc_t t ρ u).1 (by simp [ip, h]), fun h =>
      dm_coin_of_bad _ (H.sz t ht Cq (fun y => S.qt (u y)) 0 fun e => h (congrFun e))
        fun ρ hρ => (H.sc_t t ρ u).2 (by simpa [ip] using hρ)⟩
  | n', .snoc c hn ph φ, u => by
      have ih := baseCh_tight H ht c (Function.extend ph u 0)
      have e1 : (∀ y, S.qt (Function.extend ph u 0 y) = 0) ↔ ∀ y, S.qt (u y) = 0 := by
        constructor
        · intro h y; have := h (ph y); rwa [ph.injective.extend_apply] at this
        · intro h y
          by_cases hy : ∃ y', ph y' = y
          · obtain ⟨y', rfl⟩ := hy; rw [ph.injective.extend_apply]; exact h y'
          · rw [Function.extend_apply' _ _ _ hy]; exact H.q0
      rw [e1] at ih
      refine ih.bind fun o => ?_
      have := H.lin_t (H.adm_c (c.le.trans ht) φ (eqn _ o.1)) o.2 u
      convert this using 2
      unfold Tr; congr! 1
      refine (Fintype.sum_of_injective ph ph.injective _ _ (fun y hy => ?_) fun y => ?_).symm
      · rw [Function.extend_apply' _ _ _ hy]; simp
      · rw [ph.injective.extend_apply]

theorem baseGam_tight (H : S.Hyp) {n : ℕ} (hn : n ≤ S.l) (x : S.R n → Cf × Cf) (o) (Γ) :
    TightAt S.ε (S.baseGam n o Γ)
      (S.Tr (fun y => ((1:K), x y)) o ∧ ∀ g, Γ = some g → ip g.1 x = g.2)
      (S.Tr (fun y => ((1:K), x y))) := by
  cases Γ with
  | none => exact ⟨fun h => h.1, fun h e => h ⟨e, by simp⟩⟩
  | some g =>
    have e : ∀ μ : K, ip (eqn n o.1 + μ • g.1) (fun y => ((1:K), x y)) =
        ip (eqn n o.1) (fun y => ((1:K), x y)) + μ • (∑ t, g.1 t, ip g.1 x) := fun μ => by
      rw [ip_add, ip_smul, ip_pair g.1]; simp [ip]
    have lt := fun (μ : K) z => H.lin_t (H.adm_gam hn (eqn n o.1) g.1 μ) z (fun y => ((1:K), x y))
    refine ⟨fun h μ => (lt μ _).1 (by rw [e, h.1, h.2 g rfl]), fun h => ?_⟩
    have := mix1 (K := K) (a := ip (eqn n o.1) (fun y => ((1:K), x y))) (a' := o.2)
      (p := ![(∑ t, g.1 t, ip g.1 x)]) (q := ![(∑ t, g.1 t, g.2)])
      (fun hh => h ⟨hh.1, fun g' hg => by
        cases hg; simpa using congrFun hh.2 0⟩) (by omega) H.hε
    refine dm_coin_of_bad _ this fun μ hμ => (lt μ _).2 ?_
    rw [e]; simpa [ev] using hμ

theorem base_tight (H : S.Hyp) (n : ℕ) : BT (S.base n) := by
  intro t c Φ Γ x ht
  have h1 := baseCh_tight H (by omega) c (fun y => ((1:K), x y))
  have hv : (∀ y, S.qt ((1:K), x y) = 0) ↔ S.Valid 0 x := by
    simp only [Valid, pow_zero, Function.iterate_one]
    exact forall_congr' fun y => H.q1 (x y).1 (x y).2
  rw [hv] at h1
  have h3 : ∀ o' : S.P n × (K × Cf × Cf), TightAt S.ε (check (o'.2.1 = 1) (ret (o'.1, o'.2.2)))
      (S.Tr (fun y => ((1:K), x y)) o') (S.Tr x) := fun o' => by
    unfold Tr; rw [ip_pair, sum_eqn, Prod.ext_iff]
    exact ⟨fun h => ok_check.2 ⟨h.1.symm, h.2⟩, fun h => dm_check.2 fun a b => h ⟨a.symm, b⟩⟩
  have h2 := fun o => (baseGam_tight H (c.le.trans (by omega)) x o Γ).bind h3
  have hg : S.Valid 0 x → (S.GamOk 0 n Γ x ↔ ∀ g, Γ = some g → ip (K := K) g.1 x = g.2) := fun v => by
    have : (fun y => ((x y).1, S.F (x y).1)) = x := funext fun y => Prod.ext rfl (v y).symm
    simp only [GamOk, gsum, this]
  refine ⟨fun h => Ok.bind (fun o ho => (h2 o).1 ⟨ho, (hg h.1).1 h.2⟩)
    (fun o ho => (h2 o).2 fun e => ho e.1) (h1.1 h.1), fun h => ?_⟩
  by_cases v : S.Valid 0 x
  · exact dm_bind_irrel H.ε0 _ fun o => (h2 o).2 fun e => h ⟨v, (hg v).2 e.2⟩
  · exact Dm.bind (fun o ho => (h2 o).2 fun e => ho e.1) (h1.2 v)

theorem dd_M (H : S.Hyp) (j : ℕ) (x : Cf × Cf) : S.dd (S.Mrow j x) = x := by
  have : (0 : Fin (S.L+1)) ≠ Fin.last _ := fun e => by
    have := congrArg Fin.val e; have := H.hL; simp at *; omega
  simp [dd, Mrow, this]
theorem blk_M (j : ℕ) (x : Cf × Cf) (d) :
    (S.blk (S.Mrow j x) d).1 = S.F^[(S.num d : ℕ) * S.L ^ j] x.1 := by
  simp [blk, Mrow]
theorem star_row (j : ℕ) (N : S.Mv) :
    (∀ d, (S.blk N d).2 = S.F^[S.L ^ j] (S.blk N d).1) ↔
      ((S.dd N).2 = S.F^[S.L ^ (j+1)] (S.dd N).1 ∧ N = S.Mrow j (S.dd N)) := by
  have key : (∀ d, (S.blk N d).2 = S.F^[S.L ^ j] (S.blk N d).1) ↔
      ∀ i : Fin (S.L+1), N i = S.F^[(i:ℕ) * S.L ^ j] (N 0) := by
    constructor
    · intro h i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := h (S.num.symm i)
        simp only [blk, Equiv.apply_symm_apply] at this
        rw [this, ih, ← Function.iterate_add_apply]; congr 1; simp; ring
    · intro h d
      simp only [blk]
      rw [h (S.num d).succ, h (S.num d).castSucc, ← Function.iterate_add_apply]; congr 1; simp; ring
  rw [key]
  constructor
  · intro h
    refine ⟨by simp only [dd]; rw [h (Fin.last _), pow_succ']; rfl, funext fun i => ?_⟩
    unfold Mrow; split_ifs with e
    · rw [e]; rfl
    · exact h i
  · rintro ⟨h1, h2⟩ i
    rw [congrFun h2 i]; unfold Mrow; split_ifs with e
    · rw [h1, e, pow_succ']; rfl
    · rfl

theorem good_zero : ∀ (j n : ℕ) Γ x, S.Good j n 0 Γ x ↔ S.Valid j x ∧ S.GamOk j n Γ x
  | 0, _, _, _ => Iff.rfl
  | _+1, _, _, _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, holds_zero _⟩⟩

theorem star {j n : ℕ} {N : S.R n → S.Mv} {x} (hx : (fun y => S.dd (N y)) = x) (Γ) :
    S.Good j (n+1) 0 Γ (S.plusT N) ↔
      S.Valid (j+1) x ∧ S.GamOk (j+1) n Γ x ∧ N = fun y => S.Mrow j (x y) := by
  subst hx
  have h1 : S.Valid j (S.plusT N) ↔
      S.Valid (j+1) (fun y => S.dd (N y)) ∧ N = fun y => S.Mrow j (S.dd (N y)) :=
    ⟨fun h => ⟨fun y => ((star_row j (N y)).1 fun d => h (d, y)).1,
      funext fun y => ((star_row j (N y)).1 fun d => h (d, y)).2⟩,
     fun h p => (star_row j (N p.2)).2 ⟨h.1 p.2, congrFun h.2 p.2⟩ p.1⟩
  have h2 : (N = fun y => S.Mrow j (S.dd (N y))) → (S.GamOk j (n+1) Γ (S.plusT N) ↔
      S.GamOk (j+1) n Γ (fun y => S.dd (N y))) := fun e => by
    have : (fun p => (S.plusT N p).1) =
        fun p : S.R (n+1) => S.F^[(S.num p.1 : ℕ) * S.L ^ j] (S.dd (N p.2)).1 := funext fun p => by
      rw [← blk_M, ← congrFun e p.2]; rfl
    unfold GamOk; rw [this]; rfl
  rw [good_zero, h1]
  exact ⟨fun h => ⟨h.1.1, (h2 h.1.2).1 h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, (h2 h.2.2).2 h.2.1⟩⟩

/-! ### Small -/
theorem small_tight (H : S.Hyp) {j n : ℕ} {prev : S.BatchT j (n+1)} (hp : BT prev) :
    BT (S.small prev) := by
  intro t c Φ Γ x ht
  have hn : n ≤ S.l := c.le.trans (by omega)
  have dm : ∀ N, ¬ (S.Good (j+1) n Φ Γ x ∧ N = fun y => S.Mrow j (x y)) →
      Dm S.ε (fun o => ¬ S.Tr x o) (check (Holds Φ N) <|
      (prev (t+1) c.plus 0 Γ).bind fun o => check (S.Tr (S.plusT N) o) <|
      coin (S.P n) fun ρ => ret (ρ, ip (eqn n ρ) (fun y => S.dd (N y)))) := fun N h => by
    refine dm_check.2 fun hΦ => ?_
    by_cases hx : (fun y => S.dd (N y)) = x
    · refine Dm.bind (fun o ho => dm_check.2 fun a => absurd a ho)
        ((hp _ _ _ _ (S.plusT N) (by omega)).2 fun g => h ?_)
      obtain ⟨a, b, d⟩ := (star hx Γ).1 g
      exact ⟨⟨a, b, d ▸ hΦ⟩, d⟩
    · exact dm_bind_irrel H.ε0 _ fun o => dm_check.2 fun _ =>
        dm_coin_of_bad _ (H.sz n hn _ x _ (Ne.symm hx)) fun ρ hρ => hρ
  refine ⟨fun g => ⟨fun y => S.Mrow j (x y), ok_check.2 ⟨g.2.2, ?_⟩, fun N hN => dm N fun e => hN e.2⟩,
    fun g N => dm N fun e => g e.1⟩
  have hx : (fun y => S.dd (S.Mrow j (x y))) = x := funext fun y => dd_M H j _
  refine Ok.bind (fun o ho => ok_check.2 ⟨ho, fun ρ => ?_⟩)
    (fun o ho => dm_check.2 fun a => absurd a ho)
    ((hp _ _ _ _ _ (by omega)).1 ((star hx Γ).2 ⟨g.1, g.2.1, rfl⟩))
  rw [hx]; rfl

#print axioms base_tight
#print axioms star
#print axioms small_tight
end Sys
end IncrementalProofs
