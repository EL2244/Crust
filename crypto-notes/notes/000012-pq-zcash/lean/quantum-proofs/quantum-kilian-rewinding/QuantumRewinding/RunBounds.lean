import QuantumRewinding.CountedRuns
/-! What n runs cannot do: if the gates for u and v differ by at most ε, then n uses of them move an operator by at most
nε and a probability by at most 2nε. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- ‖A‖ ≤ c. -/
def Bd (A : F →ₗ[ℂ] G) (c : ℝ) : Prop := ∀ x, ‖A x‖ ≤ c * ‖x‖
theorem Bd.of_sq {A : F →ₗ[ℂ] G} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, ‖A x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2) : Bd A c := fun x =>
  abs_le_of_sq_le_sq' (by rw [mul_pow]; exact h x) (by positivity) |>.2
theorem Bd.sq {A : F →ₗ[ℂ] G} {c : ℝ} (h : Bd A c) (x) : ‖A x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2
theorem Bd.adj {A : F →ₗ[ℂ] G} {c : ℝ} (c0 : 0 ≤ c) (h : Bd A c) : Bd A† c := fun y => by
  have a : ‖A† y‖ ^ 2 ≤ ‖y‖ * (c * ‖A† y‖) := by
    rw [← nsq, adjoint_inner_left]
    exact (re_le _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  rcases (norm_nonneg (A† y)).eq_or_lt with z | z
  · rw [← z]; positivity
  · nlinarith
theorem Bd.reg {ι : Type} [Fintype ι] {A : Reg ι F →ₗ[ℂ] Reg ι G} {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ x i, ‖A x i‖ ≤ c * ‖x i‖) : Bd A c := Bd.of_sq c0 fun x => by
  rw [reg_norm, reg_norm x, mul_sum]
  exact sum_le_sum fun i _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h x i) 2
theorem sq_diff {a b : G} {r d : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (h : ‖a - b‖ ≤ d) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * d * r := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (add_le_add ha hb) ((abs_norm_sub_norm_le a b).trans h) (abs_nonneg _)
    (add_nonneg ((norm_nonneg a).trans ha) ((norm_nonneg a).trans ha))]
/-- An effect changes by at most 2·d·r between two vectors of length at most r at distance d. -/
theorem ev_diff {T : G →ₗ[ℂ] G} (h : Pos T ∧ T ≼ 1) {a b : G} {r d : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (k : ‖a - b‖ ≤ d) :
    |ev T a - ev T b| ≤ 2 * d * r := by
  obtain ⟨i, p, e⟩ := rlz_spec h.1 h.2
  have c : ∀ x, ‖(rlz T).2 ((rlz T).1 x)‖ ≤ ‖x‖ := fun x => (p.le' _).trans
    (abs_le_of_sq_le_sq' (iso_norm i x).le (norm_nonneg _)).2
  have v : ∀ x, ev T x = ‖(rlz T).2 ((rlz T).1 x)‖ ^ 2 := fun x => by rw [← p.ev_eq, ← ev_conj, e]
  rw [v, v]
  exact sq_diff ((c a).trans ha) ((c b).trans hb) (by rw [← map_sub, ← map_sub]; exact (c _).trans k)

variable {P : Type} {𝒲 : Gates P E} (hW : ∀ o w, Uni (𝒲.W o w)) {u v : P} {ε : ℝ} (ε0 : 0 ≤ ε)
  (hε : ∀ o, Bd (𝒲.W o u - 𝒲.W o v) ε)
include hW
theorem Runs.con {n} {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) (w : P) : Bd (A w) 1 := by
  induction h with
  | free A a => exact Bd.of_sq zero_le_one (by simpa using a)
  | call o => exact Bd.of_sq zero_le_one fun x => by simpa using ((hW o w).norm x).le
  | adj _ ih => exact ih.adj zero_le_one
  | comp _ _ a b => exact fun x => (b _).trans (by simpa using a x)
  | amp _ _ ih => exact Bd.reg zero_le_one fun x i => ih _
  | ctl c _ ih =>
    refine Bd.reg zero_le_one fun x i => ?_
    rw [blk_ap]; split_ifs
    exacts [ih _, by simp]
  | side _ _ ih =>
    refine Bd.of_sq zero_le_one fun x => ?_
    rw [side_ap, pr_norm, show ‖x‖ ^ 2 = _ from pr_norm x.fst x.snd]
    linarith [ih.sq x.snd]
  | more _ _ ih => exact ih
include ε0 hε
theorem Runs.near {n} {A : P → F →ₗ[ℂ] G} (h : Runs 𝒲 n A) : Bd (A u - A v) (n * ε) := by
  induction h with
  | free A a => intro x; simp
  | call o => simpa using hε o
  | adj _ ih => simpa only [map_sub] using ih.adj (by positivity)
  | @comp m n _ _ _ _ _ _ _ _ _ _ _ _ A B a b ia ib =>
    intro x
    rw [show (B u ∘ₗ A u - B v ∘ₗ A v) x = B u ((A u - A v) x) + (B u - B v) (A v x) by simp]
    have := b.con hW u ((A u - A v) x); have := ia x; have := ib (A v x)
    have := mul_le_mul_of_nonneg_left (a.con hW v x) (show 0 ≤ n * ε by positivity)
    refine (norm_add_le _ _).trans ?_
    push_cast; linarith
  | amp _ _ ih => exact Bd.reg (by positivity) fun x i => ih _
  | ctl c _ ih =>
    refine Bd.reg (by positivity) fun x i => ?_
    rw [LinearMap.sub_apply, PiLp.sub_apply, blk_ap, blk_ap]; split_ifs
    exacts [ih _, by rw [sub_self, norm_zero]; positivity]
  | side _ _ ih =>
    refine Bd.of_sq (by positivity) fun x => ?_
    rw [LinearMap.sub_apply, side_ap, side_ap, pr_sub, pr_norm, show ‖x‖ ^ 2 = _ from pr_norm x.fst x.snd, sub_self, norm_zero]
    have := ih.sq x.snd
    rw [LinearMap.sub_apply] at this
    rw [mul_add, zero_pow two_ne_zero, zero_add]
    exact this.trans (le_add_of_nonneg_left (by positivity))
  | more k _ ih => exact fun x => (ih x).trans (by gcongr)
omit ε0 hε in
theorem PRuns.con {n α} {p : P → Prog F G α} (h : PRuns 𝒲 n p) (w : P) (ψ) : (p w).wt ψ ≤ ‖ψ‖ ^ 2 := by
  induction h with
  | meas o k => exact (col_norm _ ψ).symm.trans_le (((k.con hW w).sq ψ).trans_eq (by simp))
  | bind _ _ a b => rw [Prog.wt, Prog.ex_bind]; exact (Prog.ex_mono _ _ fun i => b _ _).trans (a ψ)
  | same _ _ s ih => exact (s w _ (by simp) ψ).trans_le (ih ψ)
omit hW ε0 hε in
theorem Prog.ex_near {α} (p : Prog F G α) {f g : α → G → ℝ} {c : ℝ} (c0 : 0 ≤ c) {ψ} (w : p.wt ψ ≤ ‖ψ‖ ^ 2)
    (h : ∀ a x, |f a x - g a x| ≤ c * ‖x‖ ^ 2) : |p.ex f ψ - p.ex g ψ| ≤ c * ‖ψ‖ ^ 2 := by
  rw [← Prog.ex_minus]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h _ _).trans ?_)
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left w c0
theorem PRuns.near {n α} {p : P → Prog F G α} (h : PRuns 𝒲 n p) : ∀ T : α → G →ₗ[ℂ] G, (∀ a, Pos (T a) ∧ T a ≼ 1) → ∀ ψ,
    |(p u).ex (fun a => ev (T a)) ψ - (p v).ex (fun a => ev (T a)) ψ| ≤ 2 * n * ε * ‖ψ‖ ^ 2 := by
  induction h with
  | @meas n _ _ _ _ _ _ _ _ _ _ _ o K k =>
    intro T hT ψ
    have := ev_diff (T := blk fun i => T (o i)) ⟨⟨blk_sym fun i => (hT _).1.sym, fun x => by
        rw [ev_blk]; exact sum_nonneg fun i _ => (hT _).1.nonneg _⟩, fun x => by
        rw [ev_blk, ev_one, reg_norm]; exact sum_le_sum fun i _ => ((hT _).2 _).trans_eq (ev_one _)⟩
      (k.con hW u ψ) (k.con hW v ψ) (k.near hW ε0 hε ψ)
    rw [ev_blk, ev_blk] at this
    exact this.trans_eq (by ring)
  | @bind m n _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q hp hq a b =>
    intro T hT ψ
    let T' := fun x => ∑ i, ((q v x).K i)† ∘ₗ T ((q v x).out i) ∘ₗ (q v x).K i
    have e : ∀ x y, ev (T' x) y = (q v x).ex (fun a => ev (T a)) y := fun x y => by simp only [T', ev_sum, ev_conj]; rfl
    have a := a T' (fun x => ⟨Pos.sum _ fun i _ => (hT _).1.conj _, fun y => by
      rw [e, ev_one]
      exact (Prog.ex_mono _ _ fun i => ((hT _).2 _).trans_eq (ev_one _)).trans ((hq x).con hW v y)⟩) ψ
    have b := (p u).ex_near (by positivity) (hp.con hW u ψ) fun x y => b x T hT y
    simp only [funext₂ e] at a
    rw [Prog.ex_bind, Prog.ex_bind]
    refine (abs_sub_le _ _ _).trans ((add_le_add b a).trans_eq ?_)
    push_cast; ring
  | same k _ s ih =>
    intro T hT ψ
    rw [s u _ (fun _ => ev_zero' _), s v _ fun _ => ev_zero' _]
    exact (ih T hT ψ).trans (by gcongr)
/-- M is the challenger's step, chosen by the digest and the register: nothing, or the measurement B. -/
theorem GRuns.near {n} {Str Dg ι : Type} [Fintype ι] {g : P → Game F G Str Dg} (h : GRuns 𝒲 n g)
    (M : Dg → (Str → G →ₗ[ℂ] G) → ι → G →ₗ[ℂ] G) (hM : ∀ d B x, ∑ i, ‖M d B i x‖ ^ 2 ≤ ‖x‖ ^ 2) (ψ) :
    |(g u).ex (fun o x => ∑ i, ev o.T (M o.dig o.B i x)) ψ - (g v).ex (fun o x => ∑ i, ev o.T (M o.dig o.B i x)) ψ|
      ≤ 2 * n * ε * ‖ψ‖ ^ 2 := by
  obtain ⟨β, p, d, B, T, a, b, e, hp, hT, s⟩ := h
  have t : ∀ x y, |ev (T u x) y - ev (T v x) y| ≤ 2 * b * ε * ‖y‖ ^ 2 := fun x y => by
    obtain ⟨H, _, _, _, A, r, k⟩ := hT x
    rw [k, k, ev_gram', ev_gram']
    exact (sq_diff (r.con hW u y) (r.con hW v y) (r.near hW ε0 hε y)).trans_eq (by ring)
  have c : ∀ x, Pos (T v x) ∧ ∀ y, ev (T v x) y ≤ ‖y‖ ^ 2 := fun x => by
    obtain ⟨H, _, _, _, A, r, k⟩ := hT x
    rw [k]
    exact ⟨pos_gram' _, fun y => by simpa [ev_gram'] using (r.con hW v).sq y⟩
  have k := hp.near hW ε0 hε (fun x => ∑ i, (M (d x) (B x) i)† ∘ₗ T v x ∘ₗ M (d x) (B x) i) (fun x =>
    ⟨Pos.sum _ fun i _ => (c x).1.conj _, fun y => by
      simp only [ev_sum, ev_conj, ev_one]; exact (sum_le_sum fun i _ => (c x).2 _).trans (hM _ _ y)⟩) ψ
  have l := (p u).ex_near (f := fun x y => ∑ i, ev (T u x) (M (d x) (B x) i y))
    (g := fun x y => ∑ i, ev (T v x) (M (d x) (B x) i y)) (c := 2 * b * ε) (by positivity) (hp.con hW u ψ) fun x y => by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => t x _).trans ?_)
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hM _ _ y) (by positivity)
  rw [s u _ (by simp), s v _ (by simp)]
  simp only [Prog.ex_bind, Prog.ex_one, Module.End.one_apply]
  have q : (fun x => ev (∑ i, (M (d x) (B x) i)† ∘ₗ T v x ∘ₗ M (d x) (B x) i))
      = fun x y => ∑ i, ev (T v x) (M (d x) (B x) i y) := funext₂ fun x y => by simp only [ev_sum, ev_conj]
  rw [q] at k
  refine (abs_sub_le _ _ _).trans ((add_le_add l k).trans ?_)
  have : (a + b : ℝ) ≤ n := by exact_mod_cast e
  nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ ε * ‖ψ‖ ^ 2 by positivity)]

end QuantumRewinding
