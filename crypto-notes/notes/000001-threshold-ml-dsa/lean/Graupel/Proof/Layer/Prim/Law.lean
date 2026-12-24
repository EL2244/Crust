import Common.Hops.Statement.Layers
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Tool.Hyb
open Classical Function Common
open scoped ENNReal
variable {Q Q' Z α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem avg_map (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : avg (p.map f) φ = avg p fun b => φ (f b) := by
  rw [← PMF.bind_pure_comp, avg_bind']; simp only [comp, avg_pure]
theorem avg_const (p : PMF β) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_comm (p : PMF α) (p' : PMF β) (φ : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (φ a)) = avg p' fun b => avg p fun a => φ a b := by
  unfold avg; simp only [← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]
theorem avg_add (p : PMF α) (φ ψ : α → ℝ≥0∞) : avg p (fun a => φ a + ψ a) = avg p φ + avg p ψ := by
  unfold avg; simp only [mul_add, ENNReal.tsum_add]
theorem avg_sum {ι : Type} [Fintype ι] (p : PMF α) (φ : ι → α → ℝ≥0∞) :
    avg p (fun a => ∑ i, φ i a) = ∑ i, avg p (φ i) := by
  unfold avg; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_mono (p : PMF α) {φ ψ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ ψ a) : avg p φ ≤ avg p ψ :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
theorem avg_le_one (p : PMF α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : avg p φ ≤ 1 := (avg_mono p h).trans (avg_const p 1).le
theorem avg_ind (p : PMF Bool) : avg p indB = p true := by
  unfold avg; rw [tsum_fintype, Fintype.sum_bool]; simp [indB]
theorem ind_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
theorem avg_update {ι : Type} [Fintype ι] [Fintype β] [Nonempty β] {d : DecidableEq ι} (i : ι) (φ : (ι → β) → ℝ≥0∞) :
    avg (unif β) (fun b => avg (unif (ι → β)) fun x => φ (update x i b)) = avg (unif (ι → β)) φ := by
  let e : β × (ι → β) ≃ β × (ι → β) := Involutive.toPerm (fun z => (z.2 i, update z.2 i z.1)) fun z => by simp
  have two (ψ : β × (ι → β) → ℝ≥0∞) : avg (unif β) (fun b => avg (unif (ι → β)) fun x => ψ (b, x)) =
      ∑ z, (Fintype.card β : ℝ≥0∞)⁻¹ * ((Fintype.card (ι → β) : ℝ≥0∞)⁻¹ * ψ z) := by
    simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [two fun z => φ (update z.2 i z.1), ← avg_const (unif β) (avg _ φ), two fun z => φ z.2, ← e.sum_comp]
  exact Finset.sum_congr rfl fun z _ => by
    rw [show update (e z).2 i (e z).1 = z.2 from (update_idem ..).trans (update_eq_self ..)]

variable (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
@[simp] theorem val_ret (a : α) (s : σ) : val h fin (.ret a) s = fin a s := avg_pure _ _
@[simp] theorem val_pure (a : α) (s : σ) : val h fin (pure a) s = fin a s := avg_pure _ _
@[simp] theorem val_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    val h fin (.draw p k) s = avg p fun b => val h fin (k b) s := avg_bind' _ _ _
@[simp] theorem val_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := avg_bind' _ _ _
theorem val_bind' (p : Prog Q R β) (f : β → Prog Q R α) (s : σ) :
    val h fin (p.bind f) s = val h (fun b t => val h fin (f b) t) p s := by
  induction p generalizing s with
  | ret a => simp [Prog.bind]
  | draw p k ih => simp [Prog.bind, ih]
  | ask x k ih => simp [Prog.bind, ih]
theorem val_bind (p : Prog Q R β) (f : β → Prog Q R α) (s : σ) :
    val h fin (p >>= f) s = val h (fun b t => val h fin (f b) t) p s := val_bind' ..
theorem val_map (p : Prog Q R β) (f : β → α) (s : σ) : val h fin (f <$> p) s = val h (fun b t => fin (f b) t) p s :=
  (val_bind' h fin p _ s).trans (by simp)
theorem val_sample (p : PMF α) (s : σ) : val h fin (sample p) s = avg p fun a => fin a s := by simp [sample]
theorem val_le_one (hf : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 := avg_le_one _ fun _ => hf _ _

def tab (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : PMF (V z × Tab V) :=
  (T z).elim ((ν z).map fun v => (v, update T z (some v))) fun v => .pure (v, T)
theorem lazy_val (ν : (z : Z) → PMF (V z)) (φ : α → ℝ≥0∞) (p : Prog Z V α) (T : Tab V) :
    avg (lazy ν p T) φ = val (tab ν) (fun a _ => φ a) p T := by
  induction p generalizing T with
  | ret a => simp [lazy_ret, avg_pure]
  | draw p k ih => simp [lazy_draw, avg_bind', ih]
  | ask z k ih =>
    cases e : T z with
    | some v => simp [lazy_ask_some k e, tab, e, avg_pure, ih]
    | none => simp [lazy_ask_none k e, tab, e, avg_bind', avg_map, ih]
def both (ν : (z : Z) → PMF (V z)) : (c : Q ⊕ Z) → σ × Tab V → PMF (Two R V c × σ × Tab V)
  | .inl y, s => (h y s.1).map fun r => (r.1, r.2, s.2)
  | .inr z, s => (tab ν z s.2).map fun r => (r.1, s.1, r.2)
theorem val_down (ν : (z : Z) → PMF (V z)) (fin : α × Side V → σ → ℝ≥0∞) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Tab V) :
    val h fin (down ν p T) s = val (both h ν) (fun a t => fin (a, t.2) t.1) p (s, T) := by
  induction p generalizing s T with
  | ret a => simp [down]
  | draw p k ih => simp [down, ih]
  | ask c k ih =>
    rcases c with y | z
    · simp [down, both, avg_map, ih]
    · cases e : T z with
      | some v => simp [down_some _ k e, both, tab, e, avg_map, avg_pure, ih]
      | none => simp [down_none _ k e, both, tab, e, avg_map, ih]
theorem val_aside (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    val h fin (aside ν p) s = val (both h ν) (fun a t => fin a t.1) p (s, fun _ => none) := by
  rw [aside, val_map, serve_keeps, val_down]
def nil : (x : Empty) → Unit → PMF (Nothing x × Unit) := fun e => e.elim
theorem fixed_val (φ : α → ℝ≥0∞) (p : Closed α) : avg (fixed (fun _ => ()) p) φ = val nil (fun a _ => φ a) p () := by
  induction p with
  | ret a => simp [fixed, avg_pure]
  | draw p k ih => simp [fixed, avg_bind', ih]
  | ask e => exact e.elim
theorem odds_val (p : Closed Bool) : odds p = (val nil (fun b _ => indB b) p ()).toReal := by
  rw [odds, ← avg_ind, fixed_val]
theorem val_serve (g : (x : Q) → τ → R x × τ) (fin : α × τ → Unit → ℝ≥0∞) (p : Prog Q R α) (t : τ) :
    val nil fin (p.serve (fun x t => pure (g x t)) t) () = val (fun x t => .pure (g x t)) (fun a t => fin (a, t) ()) p t := by
  induction p generalizing t with
  | ret a => simp [Prog.serve]
  | draw p k ih => simp [Prog.serve, ih]
  | ask x k ih => simp [Prog.serve, val_bind', avg_pure, ih]
theorem val_via (g : (x : Q) → R x) (fin : α → Unit → ℝ≥0∞) (p : Prog Q R α) :
    val nil fin (p.via fun x => pure (g x)) () = val (fun x u => .pure (g x, u)) fin p () := by
  induction p with
  | ret a => simp [Prog.via]
  | draw p k ih => simp [Prog.via, ih]
  | ask x k ih => simp [Prog.via, val_bind', avg_pure, ih]
theorem val_project {υ : Type} {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → υ → PMF (R x × υ)} (φ : σ → τ → υ)
    (step : ∀ x s t (G : R x × υ → ℝ≥0∞), val g (fun r t' => G (r.1, φ r.2 t')) (h x s) t = avg (h' x (φ s t)) G)
    (fin : α → υ → ℝ≥0∞) (p : Prog Q R α) (s : σ) (t : τ) :
    val g (fun r t' => fin r.1 (φ r.2 t')) (p.serve h s) t = val h' fin p (φ s t) := by
  induction p generalizing s t with
  | ret a => simp [Prog.serve]
  | draw p k ih => simp [Prog.serve, ih]
  | ask x k ih => simp only [Prog.serve, val_bind', val_ask, ih]; exact step x s t fun r => val h' fin (k r.1) r.2
theorem chance_on (fixes : Fixes) {I : Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (val (tab ν) (fun b _ => indB b) (play f h l A) fun _ => none).toReal := by
  rw [(fixes I Q α Z σ R V ν f h l A).2.1, ← avg_ind, lazy_val]
end Graupel.Proof.Hops.Tool.Hyb
