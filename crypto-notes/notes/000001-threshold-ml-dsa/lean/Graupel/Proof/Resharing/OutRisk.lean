import Common.Hops.Proof.Eval
import Graupel.Proof.Resharing.OutBase
import Graupel.Proof.Top.OutCoins
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Common.Hop
/-! # Graupel across resharing: rules for runs of a party's code, and for rare repeats -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Rare repeats -/
/-- What is left of the bound on repeats after n of K draws, if draw i repeats with chance i μ. -/
def left (K n : ℕ) (μ : ℝ≥0∞) : ℝ≥0∞ := (∑ i ∈ Finset.Ico n K, i : ℕ) * μ
theorem left_anti {K n n' : ℕ} {μ} (h : n ≤ n') : left K n' μ ≤ left K n μ :=
  mul_le_mul_left (Nat.cast_le.2 (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left h))) _
theorem left_step {K n : ℕ} {μ} (h : n < K) : n * μ + left K (n + 1) μ = left K n μ := by
  rw [left, left, Finset.sum_eq_sum_Ico_succ_bot h, Nat.cast_add, add_mul]
theorem left_zero {K m : ℕ} {μ} (h : K * K ≤ m * 2) : left K 0 μ ≤ m * μ := by
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  have := Finset.sum_range_id_mul_two K
  have : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  rw [Nat.Ico_zero_eq_range]; omega
/-- 1 unless P holds. -/
def fails (P : Prop) : ℝ≥0∞ := if P then 0 else 1
theorem fails_le (P : Prop) : fails P ≤ 1 := by unfold fails; split_ifs; exacts [zero_le, le_rfl]
theorem fails_none {p : PMF α} {P : α → Prop} (h : ∀ a ∈ p.support, P a) : avg p (fun a => fails (P a)) = 0 :=
  le_antisymm ((avg_le_avg fun a m => (if_pos (h a m)).le).trans_eq (avg_const ..)) zero_le
/-- Each move keeps Good, or raises the count and loses Good with a chance of at most the count times μ. -/
def Rare (p : PMF α) (Good : α → Prop) (n : α → ℕ) (k K : ℕ) (μ : ℝ≥0∞) : Prop :=
  (∀ a ∈ p.support, Good a ∧ k ≤ n a) ∨ (∀ a ∈ p.support, k < n a ∧ n a ≤ K) ∧ avg p (fun a => fails (Good a)) ≤ k * μ
theorem falls (h : (x : Q) → σ → PMF (R x × σ)) (Good : σ → Prop) (n : σ → ℕ) (K : ℕ) (μ : ℝ≥0∞)
    (step : ∀ x s, Good s → Rare (h x s) (Good ·.2) (n ·.2) (n s) K μ) (p : Prog Q R α) (s) (good : Good s) :
    val h (fun _ s => fails (Good s)) p s ≤ left K (n s) μ := by
  let Ψ (s : σ) : ℝ≥0∞ := if Good s then min 1 (left K (n s) μ) else 1
  have one (s) : Ψ s ≤ 1 := by simp only [Ψ]; split_ifs; exacts [min_le_left .., le_rfl]
  refine (val_le_falls Ψ (fun _ s => ?_) (fun x s => ?_) p s).trans ((if_pos good).trans_le (min_le_right ..))
  · simp only [Ψ, fails]; split_ifs; exacts [zero_le, le_rfl]
  by_cases good : Good s
  swap; exact (Hyb.avg_le_one _ fun _ => one _).trans_eq (if_neg good).symm
  refine le_of_le_of_eq (le_min (Hyb.avg_le_one _ fun _ => one _) ?_) (if_pos good).symm
  rcases step x s good with calm | ⟨more, risk⟩
  · exact (avg_le_avg fun r m => (if_pos (calm r m).1).trans_le ((min_le_right ..).trans (left_anti (calm r m).2))).trans_eq
      (avg_const ..)
  · obtain ⟨a, m⟩ := (h x s).support_nonempty
    refine (avg_le_avg (F' := fun r => fails (Good r.2) + left K (n s + 1) μ) fun r m => ?_).trans ?_
    · simp only [Ψ, fails]; split_ifs
      exacts [le_add_left ((min_le_right ..).trans (left_anti (more r m).1)), le_self_add]
    · rw [Hyb.avg_add, avg_const, ← left_step ((more a m).1.trans_le (more a m).2)]
      exact add_le_add_left risk _
/-- A uniform draw lies in W with the chance that the size of W gives. -/
theorem misses {X : Type} [Fintype X] [Nonempty X] (W : Finset X) {φ : X → ℝ≥0∞} (one : ∀ x, φ x ≤ 1) (zero : ∀ x ∉ W, φ x = 0) :
    avg (unif X) φ ≤ W.card * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  simp only [avg, PMF.uniformOfFintype_apply]
  rw [tsum_eq_sum (s := W) fun x h => by rw [zero x h, mul_zero], ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right' (one x)
theorem card_bytes (n : ℕ) : (Fintype.card (Fin n → Fin 256) : ℝ≥0∞) = 2 ^ (8 * n) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (ora : (z : Oracles) → Prog Z V z.Ans)
  (box : Box L kem.CT V τ) (first : Prog Z V (Issued L kem × τ))
/-- The state after a step. -/
def next (w : Players F × τ) (i : Seat L) (r : ℕ) (x : Command (types L kem.EK) ⊕ (scheme F).In)
    (y : Moved E L kem.CT × Trace E L × τ) : Players F × τ := (after F w.1 i r x y.1 y.2.1, y.2.2)
theorem stage_rare (G : (z : Z) → V z) (Good : Players F × τ → Prop) (n : Log (scheme F) → ℕ) (K : ℕ) (μ : ℝ≥0∞)
    (start : ∀ k ∈ (fixed G first).support, ∀ d, Good ((begun F C k.1 d).2, k.2))
    (step : ∀ w i r x, Good w → Allowed F w.1.log i r x → Rare (fixed G (stepping F ora box w i r x))
      (fun y => Good (next F w i r x y)) (fun y => n (next F w i r x y).1.log) (n w.1.log) K μ) (A : Adversary F) :
    avg (fixed G (stage F C ora box first A)) (fun r => fails (Good r.2)) ≤ left K 0 μ := by
  rw [stage, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have good : Good y.2 := by
    rw [opening, fixed_bind] at m
    obtain ⟨k, mk, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [fixed_map] at m'
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    exact start k mk d
  refine (avg_serve G _ (fun r => fails (Good r.2)) _ _).trans_le
    ((falls _ Good (n ·.1.log) K μ (fun x w good => ?_) _ _ good).trans (left_anti (Nat.zero_le _)))
  have same {β : Type} (p : Prog Z V β) : Rare (fixed G ((·, w) <$> p)) (Good ·.2) (n ·.2.1.log) (n w.1.log) K μ :=
    .inl (leaves_fixed G (leaves_map _ fun _ => ⟨good, le_rfl⟩))
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact same _
  · unfold hosting
    dsimp only
    split_ifs with ok
    swap; exact same (pure none)
    have all {P : _ → Prop} {f : _ → Option ((scheme F).Out × List (Note (types L kem.EK))) × Players F × τ} {p : PMF _}
        (h : ∀ y : Moved E L kem.CT × Trace E L × τ, y ∈ p.support → P (f y)) : ∀ a ∈ (p.map f).support, P a := fun a m => by
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h y my
    rw [fixed_map]
    exact (step w i r x good ok).imp all fun ⟨a, b⟩ => ⟨all a, (avg_map ..).trans_le b⟩
  · exact same (pure none)
  · exact x.elim

/-! ## Runs of code -/
variable (Next : KeyCall L kem.CT → τ → τ → Prop)
/-- Each run of the code from u ends in a value and a state that meet P, if the box moves as Next says. -/
def Runs : Steps E L kem.CT α → Trace E L × τ → (α → Trace E L × τ → Prop) → Prop
  | .ret a, u, P => P a u
  | .draw q k, u, P => ∀ b ∈ q.support, Runs (k b) u P
  | .ask (.oracle _) k, u, P => ∀ y, Runs (k y) u P
  | .ask (.hash x) k, u, P => Runs (k (F.hash x)) (hashed u.1 x, u.2) P
  | .ask (.key x) k, u, P => ∀ y t, Next x u.2 t → Runs (k y) (drawn u.1 x y, t) P
variable {F Next ora box} {p : Steps E L kem.CT α} {u : Trace E L × τ} {P P' : α → Trace E L × τ → Prop}
theorem Runs.bind {f : α → Steps E L kem.CT β} {P' : β → Trace E L × τ → Prop} (h : Runs F Next p u P)
    (h' : ∀ a u', P a u' → Runs F Next (f a) u' P') : Runs F Next (p >>= f) u P' := by
  induction p generalizing u with
  | ret a => exact h' a u h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x; exacts [fun y => ih y (h y), ih _ h, fun y t n => ih y (h y t n)]
theorem Runs.map {f : α → β} {P' : β → Trace E L × τ → Prop} (h : Runs F Next p u P) (h' : ∀ a u', P a u' → P' (f a) u') :
    Runs F Next (f <$> p) u P' := h.bind h'
theorem Runs.mono (h : Runs F Next p u P) (h' : ∀ a u', P a u' → P' a u') : Runs F Next p u P' :=
  id_map p ▸ h.map (f := id) h'
theorem Runs.leaves {S : α → Prop} (h : Runs F Next p u P) (l : Leaves S p) : Runs F Next p u fun a u => P a u ∧ S a := by
  induction p generalizing u with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b m => ih b (h b m) (l b)
  | ask x k ih => cases x; exacts [fun y => ih y (h y) (l y), ih _ h (l _), fun y t n => ih y (h y t n) (l y)]
theorem runs_each {n : ℕ} {f : Fin n → Steps E L kem.CT α} (I : ℕ → Trace E L × τ → Prop)
    (h : ∀ k u, I k.val u → Runs F Next (f k) u fun _ => I (k.val + 1)) (s : I 0 u) : Runs F Next (each n f) u fun _ => I n := by
  induction n generalizing I u with
  | zero => exact s
  | succ n ih => exact (h 0 u s).bind fun _ _ s => (ih (fun k => I (k + 1)) (fun k => h k.succ) s).bind fun _ _ s => s
/-- Code that makes no marked call keeps what all other calls keep. -/
theorem runs_quiet {m : Ask E L kem.CT → Bool} (q : Law.Calls m p 0) {I : Trace E L × τ → Prop}
    (hash : ∀ x u, m (.hash x) = false → I u → I (hashed u.1 x, u.2))
    (key : ∀ x u y t, m (.key x) = false → I u → Next x u.2 t → I (drawn u.1 x y, t)) (s : I u) :
    Runs F Next p u fun _ => I := by
  have off {x} (h : (m x).toNat ≤ 0) : m x = false := by cases e : m x; rfl; rw [e] at h; cases h
  induction p generalizing u with
  | ret a => exact s
  | draw q' k ih => exact fun b n => ih b (q b n) s
  | ask x k ih =>
    have q' (y) : Law.Calls m (k y) 0 := (Nat.zero_sub _) ▸ q.2 y
    cases x
    exacts [fun y => ih y (q' y) s, ih _ (q' _) (hash _ _ (off q.1) s), fun y t n => ih y (q' y) (key _ _ y t (off q.1) s n)]
theorem Runs.support (G : (z : Z) → V z) {s : Seat L} (hb : ∀ x t, ∀ y ∈ (fixed G (box (s, x) t)).support, Next x t y.2)
    (h : Runs F Next p u P) : ∀ y ∈ (fixed G (p.serve (served F ora box s) u)).support, P y.1 y.2 := by
  induction p generalizing u with
  | ret a => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw q k ih => intro y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b n) y m
  | ask x k ih =>
    intro y m
    obtain ⟨a, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind G (served F ora box s x u) _) ▸ m)
    cases x <;> simp only [served, fixed_map, fixed_pure] at n
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n; exact ih b (h b) y m
    · rw [(PMF.mem_support_pure_iff ..).1 n] at m; exact ih _ h y m
    · obtain ⟨b, nb, rfl⟩ := (PMF.mem_support_map_iff ..).1 n; exact ih _ (h _ _ (hb _ _ b nb)) y m
end Graupel.Reshare.Out
