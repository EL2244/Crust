import Moulin.Proof.Engine.BaseSampler
import Moulin.Proof.Engine.TailSub
import MoulinUnaided.Proof.EngineWitness.DeclBase
open _root_.Common Common.Subgaussian Moulin.Base Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Decl
open Classical Finset Real
open scoped ENNReal
open Moulin.Engine.Tail (Proxy Proxy1)
variable {G : Setup} {α β ι : Type} {p : PMF α} {p' : PMF β} {v w : ℝ}
attribute [local irreducible] co

def pair (p : PMF α) (p' : PMF β) : PMF (α × β) := p.bind fun a => p'.map (a, ·)
theorem mean_pair (g : α × β → ℝ≥0∞) : mean (pair p p') g = mean p fun a => mean p' fun b => g (a, b) := by
  simp only [pair, Moulin.Base.mean_bind, Moulin.Base.mean_map]
theorem mean_exp_add (f : α → ℝ) (g : β → ℝ) : mean (pair p p') (fun x => .ofReal (exp (f x.1 + g x.2))) =
    mean p (fun a => .ofReal (exp (f a))) * mean p' fun b => .ofReal (exp (g b)) := by
  simp only [mean_pair, exp_add, ENNReal.ofReal_mul (exp_pos _).le, Moulin.Base.mean_mul]
  simp only [mul_comm _ (mean p' _), Moulin.Base.mean_mul]
theorem proxy1_add {f : α → ℝ} {g : β → ℝ} (h : Tail.Proxy1 p f v) (h' : Tail.Proxy1 p' g w) :
    Tail.Proxy1 (pair p p') (fun x => f x.1 + g x.2) (v + w) := fun l => by
  simp only [mul_add]
  rw [mean_exp_add (fun a => l * f a) fun b => l * g b, add_mul, add_div, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul' (h l) (h' l)
theorem proxy_add [Fintype ι] {f : α → ι → ℝ} {g : β → ι → ℝ} (h : Tail.Proxy p f v) (h' : Tail.Proxy p' g w) :
    Tail.Proxy (pair p p') (fun x i => f x.1 i + g x.2 i) (v + w) := fun a => by
  simp only [mul_add, sum_add_distrib]
  rw [mean_exp_add (fun x => ∑ i, a i * f x i) fun y => ∑ i, a i * g y i, add_mul, add_div, exp_add,
    ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul' (h a) (h' a)
theorem proxy_mono [Fintype ι] {f : α → ι → ℝ} (h : Tail.Proxy p f v) (hw : v ≤ w) : Tail.Proxy p f w := fun a =>
  (h a).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    gcongr)))
theorem two_tails {f : α → ℝ} (h : Tail.Proxy1 p f v) {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    mean p (fun x => miss (|f x| ≤ B)) ≤ 2 • .ofReal (exp (v * t ^ 2 / 2 - t * B)) := by
  have key (f : α → ℝ) (hf : mean p (fun x => .ofReal (exp (t * f x))) ≤ .ofReal (exp (v * t ^ 2 / 2))) :
      mean p (fun x => miss (f x ≤ B)) ≤ .ofReal (exp (v * t ^ 2 / 2 - t * B)) := by
    refine ((Moulin.Base.mean_congr _ fun _ _ => ite_miss.symm).trans_le (Tail.markov p f ht B)).trans ((mul_le_mul_right hf _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; ring_nf
  rw [two_nsmul]
  refine le_trans (Moulin.Base.mean_mono _ fun x _ => ?_) ((Moulin.Base.mean_add _ _ _).trans_le (add_le_add (key f (h t))
    (key (fun x => -f x) (by simpa only [mul_neg, neg_mul, neg_sq] using h (-t)))))
  exact (miss_mono fun h => abs_le.2 ⟨neg_le.1 h.2, h.1⟩).trans (miss_and _ _)
theorem proxy_family [Fintype ι] {e : Bool} {q : PartyProg G β} {f : β → ℝ} (h : Tail.Proxy1 (lawD e q) f v) :
    Tail.Proxy (lawD e (family fun _ : ι => q)) (fun x i => f (x i)) v := by
  have : lawD e (family fun _ : ι => q) = Subgaussian.pi fun _ => lawD e q := by
    ext y; rw [lawD_eq, lawOf_family, pi_apply, lawD_eq]
  rw [this]; exact h.pi
theorem proxy_draw (l : Moulin.Engine.Dist) (h0 : l.aim.2 = 0) (hs : 0 < l.aim.1) :
    Tail.Proxy1 (lawD true (Moulin.Engine.draw (G := G) l)) (fun z => (z : ℝ)) (l.aim.1 ^ 2) := by
  rw [lawD_draw, Dist.pmf_true, h0]; exact Tail.proxy_gauss hs
theorem spread_sq (ws : List ℕ) : spread 13.2 ws ^ 2 = 13.2 ^ 2 * ((ws.map (· ^ 2)).sum : ℕ) := by
  have : (ws.map fun k : ℕ => (k : ℝ) ^ 2).sum = ((ws.map (· ^ 2)).sum : ℕ) := by
    induction ws with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_pow]
  rw [spread, mul_pow, this, sq_sqrt (by positivity)]
theorem proxy_wide {i last n : ℕ} (hn : ((weights i last).map (· ^ 2)).sum = n) (h0 : 0 < n) :
    Tail.Proxy1 (lawD true (Moulin.Engine.draw (G := G) (.wide i last))) (fun z => (z : ℝ)) (13.2 ^ 2 * n) := by
  have h := spread_sq (weights i last)
  rw [hn] at h
  have := proxy_draw (G := G) (.wide i last) rfl (lt_of_le_of_ne (mul_nonneg (by norm_num) (sqrt_nonneg _)) fun e => by
    have e' : spread 13.2 (weights i last) = 0 := e.symm
    rw [e'] at h
    have : (0 : ℝ) < n := by exact_mod_cast h0
    nlinarith)
  exact h ▸ this

theorem sum_shifts (u : O) {d n : ℕ} (hd : 0 < d) (hn : n < 16384) :
    ∑ i : Fin (16384 / d), co (Moulin.Engine.Z ^ (d * i) * u) n ^ 2 ≤ lenSq u := by
  have lt (i : Fin (16384 / d)) : d * i < 16384 := ((Nat.mul_lt_mul_left hd).2 i.isLt).trans_le (Nat.mul_div_le _ _)
  let e (i : Fin (16384 / d)) : ℕ := if d * i ≤ n then n - d * i else n + 16384 - d * i
  have inj : Set.InjOn e (univ : Finset (Fin (16384 / d))) := fun i _ k _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hd (by
    have := lt i; have := lt k
    simp only [e] at h
    split_ifs at h <;> omega))
  calc _ = ∑ i, co u (e i) ^ 2 := sum_congr rfl fun i _ => by
        rw [co_Z_pow_mul (lt i).le u hn]; simp only [e]; split_ifs <;> simp
    _ = ∑ m ∈ univ.image e, co u m ^ 2 := (sum_image (f := fun m => co u m ^ 2) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun m hm => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hm
        have := lt i
        simp only [e, mem_range]; split_ifs <;> omega) fun _ _ _ => sq_nonneg _
theorem proxy_elt {e : Bool} {q : PartyProg G ℤ} (h : Tail.Proxy1 (lawD e q) (fun z => (z : ℝ)) v) (hv : 0 ≤ v) (u : O) {d n : ℕ}
    (hd : 0 < d) (hn : n < 16384) : Tail.Proxy1 (lawD e (elt d q)) (fun y => (co (u * y) n : ℝ)) (v * lenSq u) := fun l => by
  rw [lawD_eq, lawOf_elt_family, Moulin.Base.mean_map, ← lawD_eq]
  refine le_trans (le_of_eq (Moulin.Base.mean_congr _ fun x _ => ?_))
    ((proxy_family h fun i : Fin (16384 / d) => l * co (Moulin.Engine.Z ^ (d * i) * u) n).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  · beta_reduce
    rw [poly, ← Fin.sum_univ_eq_sum_range (fun i => nth x i • Moulin.Engine.Z ^ (d * i)), mul_sum, co_sum, Int.cast_sum, mul_sum]
    refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
    rw [mul_smul_comm, co_smul, mul_comm u, nth, dif_pos i.isLt]; push_cast; ring
  · have : (∑ i : Fin (16384 / d), (co (Moulin.Engine.Z ^ (d * i) * u) n : ℝ) ^ 2) ≤ lenSq u := by exact_mod_cast sum_shifts u hd hn
    simp only [mul_pow, ← mul_sum]
    nlinarith [mul_nonneg (mul_nonneg hv (sq_nonneg l)) (sub_nonneg.2 this)]

theorem proxy_entry : Tail.Proxy1 (PMF.uniformOfFintype (Fin 4)) (fun a => ((![0, 0, 1, -1] a : ℤ) : ℝ)) (1 / 2) := fun l => by
  have h := cosh_le_exp_half_sq (l / 2)
  have h2 : exp (1 / 2 * l ^ 2 / 2) = exp ((l / 2) ^ 2 / 2) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have h3 : (2 + exp l + exp (-l)) / 4 = cosh (l / 2) ^ 2 := by
    rw [cosh_eq, div_pow, add_sq, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf; rw [exp_zero]; ring
  rw [mean, tsum_fintype, Fin.sum_univ_four]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_add]
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (exp_pos _).le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), h2]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h3.trans_le (pow_le_pow_left₀ (cosh_pos _).le h 2)))
  simp; ring
theorem flat_pi [Fintype ι] [Fintype β] [Nonempty β] {x : Fintype (ι → β)} :
    PMF.uniformOfFintype (ι → β) = Subgaussian.pi fun _ : ι => PMF.uniformOfFintype β := by
  ext y
  rw [pi_apply, PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp only [PMF.uniformOfFintype_apply, prod_const, card_univ, Nat.cast_pow, ENNReal.inv_pow]
end MoulinUnaided.Engine.Witness.Decl
