import Common.Hops.Proof.LawVia
import Shared.Games.Base.Mean
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Whole.Kem.Plan
open Common Common.Hop Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset
open scoped ENNReal
open Common (NoDraw avg)
open Common.Hop (eval via_bind via_map)
variable {Q Q' Z β γ σ ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem call_via (h : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via h = h x := bind_pure (h x)
theorem via_via (h : (x : Q) → Prog Q' R' (R x)) (g : (x : Q') → Prog Z V (R' x)) (p : Prog Q R β) :
    (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind g (h x) _).trans (congrArg _ (funext ih))
theorem serve_via (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Z V (R' x × σ))
    (p : Prog Q R β) (s : σ) : (p.via g).serve h s = p.serve (fun x s => (g x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem serve_stay {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} {s : σ}
    (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q R β) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    exact (congrArg (Prog.bind · _) (e x)).trans
      ((Law.bind_assoc (g x) _ _).trans ((congrArg _ (funext ih)).trans (Law.bind_assoc (g x) _ _).symm))
def sided (r : (x : Q) → Prog Q' R' (R x)) : (y : Q ⊕ Z) → Prog (Q' ⊕ Z) (Two R' V) (Two R V y)
  | .inl x => (r x).via fun x => call (Sum.inl x) | .inr z => call (Sum.inr z)
theorem aside_via (ν : (z : Z) → PMF (V z)) (r : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Z) (Two R V) β) :
    (aside ν p).via r = aside ν (p.via (sided r)) := by
  unfold aside
  rw [Hop.via_map, Hop.via_serve, serve_via]
  congr 2; funext y F
  rcases y with x | z
  · have i (p : Prog Q' R' (R x)) : p.via call = p := by
      induction p with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
    rw [sided, serve_via, serve_stay (g := call) fun _ => rfl, i, keeps, Hop.via_map, call_via]
  · refine Eq.trans ?_ (bind_pure (keeps ν (Sum.inr z) F)).symm
    simp only [keeps]
    cases F z <;> rfl
theorem via_then {r : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} {a : β} (h : p.via r = pure a)
    (k : β → Prog Q R γ) : (p >>= k).via r = (k a).via r :=
  (Hop.via_bind ..).trans (congrArg (· >>= fun a => (k a).via r) h)
theorem via_draw {r : (x : Q) → Prog Q' R' (R x)} (π : PMF β) {k : β → Prog Q R γ} {k' : β → Prog Q' R' γ}
    (h : ∀ b, (k b).via r = k' b) : (sample π >>= k).via r = sample π >>= k' := congrArg (Prog.draw π) (funext h)

theorem via_eval (g : (z : Z) → V z) {p : Prog Z V β} (hp : NoDraw p) {h : (z : Z) → Prog Q R (V z)}
    (e : ∀ z, h z = pure (g z)) : p.via h = pure (eval g p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact hp.elim
  | ask z k ih => exact (congrArg (Prog.bind · fun r => (k r).via h) (e z)).trans (ih _ (hp _))
theorem noDraw_bind {p : Prog Z V β} {f : β → Prog Z V γ} (h : NoDraw p) (hf : ∀ b, NoDraw (f b)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_all [Fintype ι] {p : ι → Prog Z V β} (h : ∀ i, NoDraw (p i)) : NoDraw (all p) := by
  have e (n) (p : Fin n → Prog Z V β) (h : ∀ i, NoDraw (p i)) : NoDraw (each n p) := by
    induction n with
    | zero => trivial
    | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih _ fun i => h i.succ) fun _ => trivial
  exact noDraw_bind (e _ _ fun _ => h _) fun _ => trivial
theorem eval_all [Fintype ι] (g : (z : Z) → V z) (p : ι → Prog Z V β) : eval g (all p) = fun i => eval g (p i) := by
  rw [all, eval_map, eval_each]
  exact funext fun i => congrArg (fun j => eval g (p j)) (Equiv.symm_apply_apply _ i)

theorem strings_inj {m n : ℕ} (hn : m ≠ n) {a b : Shared.Gauss.B m ⊕ Shared.Gauss.B n}
    (h : a.elim List.ofFn List.ofFn = b.elim List.ofFn List.ofFn) : a = b := by
  have l := congrArg List.length h
  rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr, List.length_ofFn] at h l
  exacts [congrArg _ (List.ofFn_injective h), absurd l hn, absurd l.symm hn, congrArg _ (List.ofFn_injective h)]
variable (t : Table)
def Pins (h : (z : Hash) → Prog Q R (Ans z)) : Prop := ∀ z v, t.part z = some v → h z = pure v
variable {t}
theorem Pins.read {h : (z : Hash) → Prog Q R (Ans z)} (e : Pins t h) (s : Site) : KemCode.read h s = pure (t.at s) := by
  rcases s with x | p
  · have h : ∃ y : Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600, y.elim List.ofFn List.ofFn = x.elim List.ofFn List.ofFn := ⟨x, rfl⟩
    refine e (.inl (x.elim List.ofFn List.ofFn)) (t.1 x) ?_
    rw [Table.part, dif_pos h, strings_inj (by norm_num) h.choose_spec]
  · exact e (.inr p) _ rfl
theorem read_via (h : (z : Hash) → Prog Q R (Ans z)) (r : (x : Q) → Prog Q' R' (R x)) (s : Site) :
    (read h s).via r = read (fun z => (h z).via r) s := by rcases s with x | p <;> rfl
theorem run_at {h : (z : Hash) → Prog Q R (Ans z)} {r : (x : Q) → Prog Q' R' (R x)}
    (e : Pins t fun z => (h z).via r) {p : Code β} (hp : NoDraw p) : (run h p).via r = pure (eval t.at p) :=
  (via_via ..).trans (via_eval _ hp fun s => (read_via ..).trans (e.read s))
variable (t) in
def tabled : (y : Q ⊕ Site) → Prog Q R (Two R Val y) | .inl x => call x | .inr s => pure (t.at s)

def across (g : Table → ℝ) : ℝ := ∑ t, (unif Table t).toReal * g t
theorem across_of {x : ℝ≥0∞} {φ : Table → ℝ≥0∞} (h : x = avg (unif Table) φ) (hφ : ∀ t, φ t ≤ 1) :
    x.toReal = across fun t => (φ t).toReal := by
  rw [h, across]
  generalize unif Table = μ
  rw [avg, tsum_fintype, ENNReal.toReal_sum fun t _ => ENNReal.mul_ne_top (μ.apply_ne_top t) (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ t))]
  simp only [ENNReal.toReal_mul]
theorem across_le [Fintype ι] {a b c p q r s e : Table → ℝ} {x y : ι → Table → ℝ} {n k d : ℝ}
    (h : ∀ t, a t ≤ n * b t + k * c t + ∑ i, (x i t - y i t) + (p t - q t) + (r t - s t) + d + e t) :
    across a ≤ n * across b + k * across c + ∑ i, |across (x i) - across (y i)| + |across p - across q| +
      |across r - across s| + d + across e := by
  have one := across_of (x := 1) (φ := fun _ => 1) (Tool.Hyb.avg_const ..).symm fun _ => le_rfl
  unfold across at *
  generalize unif Table = μ at *
  have u := sum_le_sum fun t (_ : t ∈ univ) => mul_le_mul_of_nonneg_left (h t) (ENNReal.toReal_nonneg (a := μ t))
  simp only [ENNReal.toReal_one, mul_one] at one
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ n, mul_left_comm _ k, ← mul_sum _ _ n,
    ← mul_sum _ _ k, ← sum_mul, ← one, one_mul, mul_sum _ _ (μ _).toReal] at u
  have v := sum_le_sum fun i (_ : i ∈ univ) => le_abs_self (∑ t, (μ t).toReal * x i t - ∑ t, (μ t).toReal * y i t)
  rw [sum_sub_distrib, sum_comm, sum_comm (f := fun i t => (μ t).toReal * y i t)] at v
  linarith [le_abs_self (∑ t, (μ t).toReal * p t - ∑ t, (μ t).toReal * q t),
    le_abs_self (∑ t, (μ t).toReal * r t - ∑ t, (μ t).toReal * s t)]
end MoulinUnaided.Whole.Pairwise.KemCode
