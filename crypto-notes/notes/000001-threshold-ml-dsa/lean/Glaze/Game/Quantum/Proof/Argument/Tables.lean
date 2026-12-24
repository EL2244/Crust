import Glaze.Game.Quantum.Proof.Argument.Plan
import JointTest.Quantum.Proof.Pass
import Common.Hops.Proof.ExpandA.Exact
import Common.KeyOnly.Proof.Fixed
import Common.OracleGames.Proof.WholeTop
/-! # Chances as means over fixed tables, and counts with a budget -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Tables
open Common hiding Vec box
open Common.Hop Function Classical
open _root_.Quantum.Extract (Call)
open scoped ENNReal
section General
variable {I Q α I' Q' α' Z Z' Z₀ σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type}

/-! ## Steps in root form -/
theorem near_squeeze {a a' b b' x e : ℝ} (h : Near a' b' x e) (l : a ≤ a') (r : b' ≤ b) : Near a b x e :=
  (Real.sqrt_le_sqrt l).trans (h.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
theorem near_trans {a b c x e x' e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hx' : 0 ≤ x')
    (he' : 0 ≤ e') : Near a c (x + x') (e + e') := by
  unfold Near at *
  have u := Real.sqrt_nonneg (c + e'); have w := Real.sqrt_nonneg (c + (e + e'))
  have l : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
  have s := pow_le_pow_left₀ (Real.sqrt_nonneg b) h' 2
  rw [Real.sq_sqrt hb, add_sq, Real.sq_sqrt (by linarith)] at s
  have : √(b + e) ≤ √(c + (e + e')) + x' := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [add_sq, Real.sq_sqrt (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right l hx']⟩
  linarith

/-! ## Budgets -/
/-- A simulation whose relation knows how many marked calls are left. -/
theorem val_le_calls {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (c : Q → Bool) (Rel : ℕ → σ → τ → Prop) (last : ∀ a n s t, Rel n s t → fin a s ≤ fin' a t)
    (step : ∀ x n s t F F', (c x).toNat ≤ n → Rel n s t → (∀ r s' t', Rel (n - (c x).toNat) s' t' → F (r, s') ≤ F' (r, t')) →
      mean (h x s) F ≤ mean (h' x t) F') {p : Prog Q R α} {n s t} (u : Law.Calls c p n) (e : Rel n s t) :
    val h fin p s ≤ val h' fin' p t := by
  induction p generalizing n s t with
  | ret a => rw [val_ret, val_ret]; exact last a n s t e
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b (u b hb) e
  | ask x k ih => rw [val_ask, val_ask]; exact step x n s t _ _ u.1 e fun r s' t' e' => ih r (u.2 r) e'
/-- A layer's own calls, by a budget on states of an invariant. -/
theorem mine_of_left {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} (Inv : L.σ → Prop) (left : L.σ → ℕ → ℕ)
    (host : ∀ x s k, ¬ o x → Inv s → Law.Spends c (L.host x s) (left s (k + 1)) fun y r => Inv y.2 ∧ left y.2 k ≤ r)
    (last : ∀ a s k, Law.Calls c (L.last a s) (left s k)) {p : Prog Q R α} {s : L.σ} {N : ℕ} (h : Law.Calls (!o ·) p N) (i : Inv s) :
    L.Mine o c p s (left s N) := by
  induction p generalizing s N with
  | ret a => exact last a s N
  | draw q k ih => exact fun b hb => ih b (h b hb) i
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => by simpa [hx] using ih r (h2 r) i
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact (host x s N hx i).imp fun b m e => Pass.mine_mono (ih _ (h2 _) e.1) e.2

/-! ## Means over tables -/
/-- The number x is the mean of φ over a table drawn by ν. -/
def Has (ν : (z : Z) → PMF (V z)) (x : ℝ) (φ : ((z : Z) → V z) → ℝ≥0∞) : Prop :=
  ∃ p : Prog Z V Bool, x = (lazy ν p (fun _ => none) true).toReal ∧ ∀ g, fixed g p true = φ g
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {x y : ℝ} {φ ψ : ((z : Z) → V z) → ℝ≥0∞}
theorem Has.le [∀ z, Countable (V z)] (h : Has ν x φ) (h' : Has ν y ψ) (l : ∀ g, φ g ≤ ψ g) : x ≤ y := by
  obtain ⟨p, rfl, e⟩ := h; obtain ⟨p', rfl, e'⟩ := h'
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by
    rw [e, e', one_mul, add_zero]; exact (l g).trans le_self_add
theorem Has.congr (h : Has ν x φ) (e : ∀ g, φ g = ψ g) : Has ν x ψ := let ⟨p, u, w⟩ := h; ⟨p, u, fun g => (w g).trans (e g)⟩
theorem val_congr {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞} (e : ∀ x s, h x s = h' x s) (e' : ∀ a s, fin a s = fin' a s)
    (p : Prog Q R α) (s : σ) : val h fin p s = val h' fin' p s := by rw [funext₂ e, funext₂ e']
theorem pure_true (b : Bool) : PMF.pure b true = indB b := by cases b <;> simp [indB]
/-- The points may be read through a one-to-one map. -/
theorem Has.route (h : Has ν x φ) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z) :
    Has ν' x fun g => φ fun z => m z (g (e z)) := by
  obtain ⟨p, rfl, u⟩ := h
  refine ⟨p.via fun z => m z <$> call (e z), by rw [tables.1 _ _ _ _ _ ν ν' e m p inj law], fun g => ?_⟩
  rw [KeyOnly.fixed_via g _ (fun z => m z (g (e z))) (fun z => rfl), u]
theorem has_on (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : Unit → Prog Q R α) :
    Has ν ((Game.on ν (pure ((), s)) h l).chance A) fun g => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A ()) s :=
  ⟨_, chance_on .., fun g => fixed_run g h l (A ()) s⟩
theorem has_box (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (B : Caller R) :
    Has ν ((box ν s h fun _ => True).chance B) fun g => val (fun x s => fixed g (h x s)) (fun b _ => indB b) (B ()) s := by
  unfold box
  refine (has_on ν s h _ B).congr fun _ => val_congr (fun _ _ => rfl) (fun b _ => (pure_true _).trans ?_) _ _
  simp
/-- A layer with a first state and a verdict that reads the result alone. -/
def layer (ν₀ : (z : Z₀) → PMF (V₀ z)) (s : σ) (host : (x : Q) → σ → Prog (Q' ⊕ Z₀) (Two R' V₀) (R x × σ)) (out : α → Bool) :
    Layer Unit R α Unit R' Bool := ⟨σ, Z₀, V₀, ν₀, fun _ => pure ((), s), host, fun a _ => pure (out a)⟩
/-- What answers the calls of a layer over a box, at a fixed table. -/
def below (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (h : (x : Q') → τ → Prog Z V (R' x × τ)) : (y : Q' ⊕ Z₀) → τ → PMF (Two R' V₀ y × τ)
  | .inl x, t => fixed (fun z => g (.inr z)) (h x t)
  | .inr z, t => .pure (g (.inl z), t)
theorem has_layer (ν₀ : (z : Z₀) → PMF (V₀ z)) (s : σ) (host : (x : Q) → σ → Prog (Q' ⊕ Z₀) (Two R' V₀) (R x × σ)) (out : α → Bool)
    (ν : (z : Z) → PMF (V z)) (t : τ) (h : (x : Q') → τ → Prog Z V (R' x × τ)) (A : Unit → Prog Q R α) :
    Has (laws ν₀ ν) ((box ν t h fun _ => True).chance ((layer ν₀ s host out).run A)) fun g =>
      val (Common.under (below g h) host) (fun a _ => indB (out a)) (A ()) (s, t) := by
  unfold box
  rw [comp_on]
  refine (has_on (laws ν₀ ν) (s, t) (Law.nest host (Hop.under V₀ h)) _ A).congr fun g =>
    val_congr (fun x u => ?_) (fun a _ => (pure_true _).trans ?_) _ _
  swap; · simp [layer]
  refine (Hop.fixed_map ..).trans ?_
  rw [fixed_serve]
  refine congrArg (fun k => PMF.map _ (lawWith k _ _)) ?_
  funext y t
  rcases y with y | z
  · exact KeyOnly.fixed_via g _ _ (fun _ => rfl) _
  · rfl
end General

/-! ## The worlds at fixed tables -/
variable {Γ : Setting} {α β : Type}
abbrev Both (Γ : Setting) := Apart Γ ⊕ Cell Γ
abbrev Both.Ans : Both Γ → Type := Two Apart.Ans fun _ => Dig
def Both.law : (z : Both Γ) → PMF (Both.Ans z) := laws Apart.law fun _ => Common.unif Dig
instance (z : Both Γ) : Countable (Both.Ans z) := by
  rcases z with (z | z) | z
  · cases z <;> infer_instance
  all_goals infer_instance
/-- The answers to all calls of a front, where an extraction gives nothing. -/
def answers (g : (z : Both Γ) → Both.Ans z) : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → x.Reply Dig Apart.Ans
  | .hash c => g (.inr c) | .extract _ => none | .other z => g (.inl z)
theorem has_truly (F : _root_.Quantum.Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (D : Plays Γ) (E : β → Prop) :
    Has Both.law (truly F D E) fun g => val (fun x s => fixed (answers g) (F.host x s))
      (fun a s => mean (fixed (answers g) (F.last a s)) fun b => ind (E b)) D F.start := by
  refine ⟨(fun b => decide (E b)) <$> (F.run D).via fun | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x),
    ?_, fun g => ?_⟩
  · rw [truly, Env.Pr, Env.law_random, lazy_map, lazy_map, ExpandA.Swap.lazy_aside, ← mean_ind_true, map_true, mean_map]
    refine congrArg (fun f => (mean _ f).toReal) (funext fun b => ?_)
    by_cases h : E b <;> simp [indB, h]
  · rw [Hop.fixed_map, KeyOnly.fixed_via g _ (answers g) (fun x => by cases x <;> rfl), map_true, _root_.Quantum.Extract.Front.run, Hop.fixed_bind,
      fixed_serve, avg_bind]
    refine congrArg (mean _) (funext fun r => congrArg (mean _) (funext fun b => ?_))
    by_cases h : E b <;> simp [indB, h]
/-- The same for a world of the argument, whose verdict is the result. -/
theorem has_world {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ) :
    Has Both.law (truly (world₄ C cap run s fun a _ => a) D id) fun g =>
      val (fun x s => fixed (answers g) (serving C cap (fun z s => (·, s) <$> s.1.read z) run x s)) (fun a _ => indB (decide a)) D ({}, {}, s) :=
  (has_truly (world₄ C cap run s fun a _ => a) D id).congr fun _ => val_congr (fun _ _ => rfl)
    (fun a _ => (mean_pure a _).trans (by by_cases h : a <;> simp [indB, h])) _ _

end Glaze.Game.Quantum.Argument.Tables
