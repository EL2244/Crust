import Common.Tools.OracleTable
import Common.Tools.Prog
import Common.Tools.Calls
/-! # Two runs on random oracles, where each side may read ahead

`W p T F` is the mean of `F` after a run of `p` from the table `T`. A test is *even* if reading a new point does not change its
mean. Against even tests either run may read points that it does not use, so a value that one run draws early can be
matched with a value that the other reads late. -/
noncomputable section
open Common
namespace Flurry.Gated
open Classical Function Finset
open scoped ENNReal
variable {Z Z' Q α β γ α' β' σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

def W (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (F : α → Tab V → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (ro ν) p T) fun r => F r.1 r.2
/-- The table with the value `v` at `z`. -/
def upd (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem upd_self (T : Tab V) (z : Z) (v : V z) : upd T z v z = some v := update_self ..
@[simp] theorem upd_ne {T : Tab V} {y z : Z} {v : V z} (h : y ≠ z) : upd T z v y = T y := update_of_ne h ..
theorem upd_same {T : Tab V} {z : Z} {v : V z} (h : T z = some v) : T = upd T z v := (update_eq_self_iff.2 h.symm).symm
theorem upd_grows {T : Tab V} {z : Z} {v : V z} (h : ∀ w, T z = some w → v = w) : ∀ y w, T y = some w → upd T z v y = some w :=
  fun y w e => by
    by_cases c : y = z
    · subst c; rw [upd_self, h w e]
    · rwa [upd_ne c]
def Even (ν : (z : Z) → PMF (V z)) (F : Tab V → ℝ≥0∞) : Prop :=
  ∀ T z, T z = none → F T = mean (ν z) fun v => F (upd T z v)
/-- Each result and table that a run can reach meets `P`. -/
def Post (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (P : α → Tab V → Prop) : Prop :=
  ∀ r ∈ (lawWith (ro ν) p T).support, P r.1 r.2
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {T : Tab V} {T' : Tab V'}

section Unary
variable {F F₂ : α → Tab V → ℝ≥0∞} {p : Prog Z V α}
@[simp] theorem W_pure (a : α) : W ν (pure a) T F = F a T := mean_pure _ _
@[simp] theorem W_ret (a : α) : W ν (.ret a) T F = F a T := mean_pure _ _
theorem W_bind (p : Prog Z V β) (f : β → Prog Z V α) : W ν (p >>= f) T F = W ν p T fun b T => W ν (f b) T F :=
  mean_lawWith_seq _ _ _ _ _
theorem W_map (p : Prog Z V β) (f : β → α) : W ν (f <$> p) T F = W ν p T fun b T => F (f b) T := mean_lawWith_map _ _ _ _ _
theorem W_sample (l : PMF α) : W ν (sample l) T F = mean l fun a => F a T := mean_lawWith_sample _ _ _ _
theorem W_draw (l : PMF β) (k : β → Prog Z V α) : W ν (.draw l k) T F = mean l fun b => W ν (k b) T F := mean_bind _ _ _
theorem W_some {z : Z} {v : V z} (h : T z = some v) {F : V z → Tab V → ℝ≥0∞} : W ν (call z) T F = F v T := by
  rw [W, lawWith_call, ro_some ν h, mean_pure]
theorem W_none {z : Z} (h : T z = none) {F : V z → Tab V → ℝ≥0∞} :
    W ν (call z) T F = mean (ν z) fun v => F v (upd T z v) := by
  rw [W, lawWith_call, ro_none ν h, mean_map]; rfl
theorem W_ask (z : Z) (k : V z → Prog Z V α) : W ν (.ask z k) T F = W ν (call z) T fun v T => W ν (k v) T F :=
  W_bind (call z) k
theorem W_mono (h : Post ν p T fun a T => F a T ≤ F₂ a T) : W ν p T F ≤ W ν p T F₂ := mean_mono _ h
theorem W_mono' (h : ∀ a T, F a T ≤ F₂ a T) : W ν p T F ≤ W ν p T F₂ := mean_mono _ fun _ _ => h _ _
theorem W_le {c : ℝ≥0∞} (h : Post ν p T fun a T => F a T ≤ c) : W ν p T F ≤ c := mean_le _ h
theorem le_W {c : ℝ≥0∞} (h : Post ν p T fun a T => c ≤ F a T) : c ≤ W ν p T F := le_mean _ h
theorem W_mul (c : ℝ≥0∞) : W ν p T (fun a T => c * F a T) = c * W ν p T F := mean_mul _ _ _
theorem W_add : W ν p T (fun a T => F a T + F₂ a T) = W ν p T F + W ν p T F₂ := mean_add _ _ _
theorem W_const (c : ℝ≥0∞) : W ν p T (fun _ _ => c) = c := mean_const _ _
theorem W_mean (l : PMF β) (F : β → α → Tab V → ℝ≥0∞) :
    W ν p T (fun a T => mean l fun b => F b a T) = mean l fun b => W ν p T (F b) := mean_comm _ _ _
theorem Even.const (c : ℝ≥0∞) : Even ν fun _ => c := fun _ _ _ => (mean_const _ _).symm
theorem Even.mul {f : Tab V → ℝ≥0∞} (h : Even ν f) (c : ℝ≥0∞) : Even ν fun T => c * f T := fun T z e => by
  rw [mean_mul, ← h T z e]
theorem Even.add {f g : Tab V → ℝ≥0∞} (h : Even ν f) (h' : Even ν g) : Even ν fun T => f T + g T := fun T z e => by
  rw [mean_add, ← h T z e, ← h' T z e]
theorem Even.sum {ι : Type} (s : Finset ι) {f : ι → Tab V → ℝ≥0∞} (h : ∀ i, Even ν (f i)) : Even ν fun T => ∑ i ∈ s, f i T :=
  fun T z e => by rw [mean_sum]; exact sum_congr rfl fun i _ => h i T z e
theorem Even.W (hF : ∀ a, Even ν (F a)) (p : Prog Z V α) : Even ν fun T => W ν p T F := by
  intro T z₀ h₀
  beta_reduce
  induction p generalizing T with
  | ret a => simpa using hF a T z₀ h₀
  | draw l k ih =>
    simp only [W_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T h₀)
  | ask x k ih =>
    simp only [W_ask]
    by_cases hx : x = z₀
    · subst hx
      rw [W_none h₀]; exact congrArg _ (funext fun v => by rw [W_some (upd_self ..)])
    · have e : ∀ v : V z₀, upd T z₀ v x = T x := fun v => upd_ne hx
      rcases h : T x with _ | w
      · rw [W_none h, funext fun v => W_none (ν := ν) ((e v).trans h)]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (upd T x w) (by rw [upd_ne (Ne.symm hx)]; exact h₀)]
        exact congrArg _ (funext fun v => by rw [upd, upd, upd, upd, update_comm (Ne.symm hx)])
      · rw [W_some h, ih w T h₀]
        exact congrArg _ (funext fun v => by rw [W_some ((e v).trans h)])
/-- A run whose result is dropped leaves an even test as it is. -/
theorem Even.idle {f : Tab V → ℝ≥0∞} (h : Even ν f) (q : Prog Z V β) (T : Tab V) : Gated.W ν q T (fun _ T => f T) = f T := by
  induction q generalizing T with
  | ret a => exact W_ret a
  | draw l k ih => simp [W_draw, ih]
  | ask x k ih =>
    simp only [W_ask, ih]
    rcases e : T x with _ | w
    · rw [W_none e, ← h T x e]
    · rw [W_some e]

namespace Post
variable {P P' : α → Tab V → Prop}
theorem mono (h : Post ν p T P) (i : ∀ a T, P a T → P' a T) : Post ν p T P' := fun r hr => i _ _ (h r hr)
theorem and (h : Post ν p T P) (h' : Post ν p T P') : Post ν p T fun a T => P a T ∧ P' a T := fun r hr => ⟨h r hr, h' r hr⟩
theorem all (h : ∀ a T, P a T) : Post ν p T P := fun _ _ => h _ _
theorem pure {a : α} (h : P a T) : Post ν (pure a) T P := fun r hr => by rw [mem_lawWith_pure] at hr; subst hr; exact h
theorem bind {p : Prog Z V β} {f : β → Prog Z V α} {P₁ : β → Tab V → Prop} (h : Post ν p T P₁)
    (h' : ∀ b T, P₁ b T → Post ν (f b) T P) : Post ν (p >>= f) T P := fun r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr; exact h' _ _ (h x hx) r hr
theorem map {p : Prog Z V β} {f : β → α} (h : Post ν p T fun b T => P (f b) T) : Post ν (f <$> p) T P := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr; exact h x hx
theorem sample {l : PMF α} (h : ∀ a ∈ l.support, P a T) : Post ν (sample l) T P := fun r hr => by
  obtain ⟨a, e⟩ := mem_lawWith_sample.1 hr; rw [e]; exact h _ a
theorem call {z : Z} {P : V z → Tab V → Prop} (h : ∀ v, (∀ w, T z = some w → v = w) → P v (upd T z v)) :
    Post ν (call z) T P := fun r hr => by
  rw [lawWith_call] at hr; obtain ⟨e, e'⟩ := mem_ro ν hr; rw [e]; exact h _ e'
theorem leaves {P : α → Prop} (h : Leaves P p) : Post ν p T fun a _ => P a := lawWith_leaves h T
/-- Tables only grow. -/
theorem grows (p : Prog Z V α) (T : Tab V) : Post ν p T fun _ T₁ => ∀ z v, T z = some v → T₁ z = some v :=
  lawWith_inv (h := ro ν) (Inv := fun T₁ : Tab V => ∀ z v, T z = some v → T₁ z = some v) (fun x s i r hr z v e => by
    obtain ⟨e1, e2⟩ := mem_ro ν hr
    rw [e1]; by_cases h : z = x
    · subst h; rw [update_self, e2 v (i z v e)]
    · rw [update_of_ne h]; exact i z v e) p fun _ _ e => e
theorem serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {I : σ → Tab V → Prop}
    (hh : ∀ x s T, I s T → Post ν (h x s) T fun r T => I r.2 T) (p : Prog Q R α) {s : σ} (i : I s T) :
    Post ν (p.serve h s) T fun r T => I r.2 T := lawWith_serve_inv hh p i
end Post
end Unary

/-! ## Two runs -/
/-- Each test of `l` is at most `k` times a test of `l'` that dominates it along `Rel`. -/
def Cpl (k : ℝ≥0∞) (l : PMF α) (l' : PMF β) (Rel : α → β → Prop) : Prop :=
  ∀ g g', (∀ a b, Rel a b → g a ≤ g' b) → mean l g ≤ k * mean l' g'
theorem Cpl.of_map {l : PMF α} {l' : PMF β} (f : β → α) (e : l'.map f = l) : Cpl 1 l l' fun a b => a = f b := fun g g' h => by
  rw [← e, mean_map, one_mul]; exact mean_mono _ fun b _ => h _ _ rfl
theorem Cpl.same (l : PMF α) : Cpl 1 l l Eq := Cpl.of_map id (PMF.map_id l)
theorem Cpl.ratio {l l' : PMF α} {k : ℝ≥0∞} (h : ∀ a, l a ≤ k * l' a) : Cpl k l l' Eq := fun g g' e =>
  (mean_law_le h g).trans (by gcongr; exact mean_mono _ fun a _ => e a a rfl)
def Le (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (k : ℝ≥0∞) (p : Prog Z V α) (T : Tab V) (p' : Prog Z' V' β)
    (T' : Tab V') (Rel : α → Tab V → β → Tab V' → Prop) : Prop :=
  ∀ F F', (∀ a, Even ν (F a)) → (∀ b, Even ν' (F' b)) → (∀ a T b T', Rel a T b T' → F a T ≤ F' b T') →
    W ν p T F ≤ k * W ν' p' T' F'
namespace Le
variable {k k' : ℝ≥0∞} {p : Prog Z V α} {p' : Prog Z' V' β} {Rel Rel₂ : α → Tab V → β → Tab V' → Prop}
theorem mono (h : Le ν ν' k p T p' T' Rel) (i : ∀ a T b T', Rel a T b T' → Rel₂ a T b T') : Le ν ν' k p T p' T' Rel₂ :=
  fun F F' e e' d => h F F' e e' fun a T b T' r => d a T b T' (i a T b T' r)
theorem raise (h : Le ν ν' k p T p' T' Rel) (i : k ≤ k') : Le ν ν' k' p T p' T' Rel :=
  fun F F' e e' d => (h F F' e e' d).trans (by gcongr)
theorem pure {a : α} {b : β} (h : Rel a T b T') : Le ν ν' 1 (pure a) T (pure b) T' Rel := fun F F' _ _ d => by
  simpa using d _ _ _ _ h
theorem bind' {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → Prog Z V α} {f' : β' → Prog Z' V' β}
    {Mid : α' → Tab V → β' → Tab V' → Prop} (h : Le ν ν' k q T q' T' Mid)
    (h' : ∀ a T b T', Mid a T b T' → Le ν ν' k' (f a) T (f' b) T' Rel) : Le ν ν' (k * k') (q >>= f) T (q' >>= f') T' Rel := by
  intro F F' e e' d
  rw [W_bind, W_bind, mul_assoc, ← W_mul]
  exact h _ _ (fun a => Even.W e _) (fun b => (Even.W e' _).mul _) fun a T b T' m => h' a T b T' m F F' e e' d
theorem bind {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → Prog Z V α} {f' : β' → Prog Z' V' β}
    {Mid : α' → Tab V → β' → Tab V' → Prop} (h : Le ν ν' 1 q T q' T' Mid)
    (h' : ∀ a T b T', Mid a T b T' → Le ν ν' k (f a) T (f' b) T' Rel) : Le ν ν' k (q >>= f) T (q' >>= f') T' Rel := by
  simpa using h.bind' h'
theorem bind₁ {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → Prog Z V α} {f' : β' → Prog Z' V' β}
    {Mid : α' → Tab V → β' → Tab V' → Prop} (h : Le ν ν' k q T q' T' Mid)
    (h' : ∀ a T b T', Mid a T b T' → Le ν ν' 1 (f a) T (f' b) T' Rel) : Le ν ν' k (q >>= f) T (q' >>= f') T' Rel := by
  simpa using h.bind' h'
theorem map {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → α} {f' : β' → β}
    (h : Le ν ν' k q T q' T' fun a T b T' => Rel (f a) T (f' b) T') : Le ν ν' k (f <$> q) T (f' <$> q') T' Rel := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind₁ fun _ _ _ _ r => .pure r
theorem mapL {q : Prog Z V α'} {f : α' → α} (h : Le ν ν' k q T p' T' fun a T b T' => Rel (f a) T b T') :
    Le ν ν' k (f <$> q) T p' T' Rel := by simpa using h.map (f' := id)
theorem mapR {q' : Prog Z' V' β'} {f' : β' → β} (h : Le ν ν' k p T q' T' fun a T b T' => Rel a T (f' b) T') :
    Le ν ν' k p T (f' <$> q') T' Rel := by simpa using h.map (f := id)
/-- The left side runs alone. -/
theorem left {q : Prog Z V α'} {f : α' → Prog Z V α} (h : Post ν q T fun a T => Le ν ν' k (f a) T p' T' Rel) :
    Le ν ν' k (q >>= f) T p' T' Rel := fun F F' e e' d => by
  rw [W_bind]; exact W_le (h.mono fun a T l => l F F' e e' d)
/-- The right side runs alone. -/
theorem right {q' : Prog Z' V' β'} {f' : β' → Prog Z' V' β} (h : Post ν' q' T' fun b T' => Le ν ν' k p T (f' b) T' Rel) :
    Le ν ν' k p T (q' >>= f') T' Rel := fun F F' e e' d => by
  rw [W_bind, ← W_mul]; exact le_W (h.mono fun b T' l => l F F' e e' d)
/-- All ends are related. -/
theorem ends (h : Post ν p T fun a T => Post ν' p' T' fun b T' => Rel a T b T') : Le ν ν' 1 p T p' T' Rel :=
  fun F F' _ _ d => by rw [one_mul]; exact W_le (h.mono fun a T l => le_W (l.mono fun b T' r => d _ _ _ _ r))
theorem aheadL (q : Prog Z V γ) (h : Le ν ν' k (q >>= fun _ => p) T p' T' Rel) : Le ν ν' k p T p' T' Rel :=
  fun F F' e e' d => by have := h F F' e e' d; rwa [W_bind, (Even.W e p).idle] at this
theorem aheadR (q : Prog Z' V' γ) (h : Le ν ν' k p T (q >>= fun _ => p') T' Rel) : Le ν ν' k p T p' T' Rel :=
  fun F F' e e' d => by have := h F F' e e' d; rwa [W_bind, (Even.W e' p').idle] at this
theorem sample {l : PMF α} {l' : PMF β} {C : α → β → Prop} (c : Cpl k l l' C) :
    Le ν ν' k (sample l) T (sample l') T' fun a T₁ b T₁' => C a b ∧ T₁ = T ∧ T₁' = T' := fun F F' _ _ d => by
  rw [W_sample, W_sample]; exact c _ _ fun a b r => d _ _ _ _ ⟨r, rfl, rfl⟩
theorem sample_call {l : PMF α} {z : Z'} {C : α → V' z → Prop} (e : T' z = none) (c : Cpl k l (ν' z) C) :
    Le ν ν' k (Common.sample l) T (call z) T' fun a T₁ b T₁' => C a b ∧ T₁ = T ∧ T₁' = upd T' z b :=
  fun F F' _ _ d => by rw [W_sample, W_none e]; exact c _ _ fun a b r => d _ _ _ _ ⟨r, rfl, rfl⟩
theorem call_sample {l : PMF β} {z : Z} {C : V z → β → Prop} (e : T z = none) (c : Cpl k (ν z) l C) :
    Le ν ν' k (call z) T (Common.sample l) T' fun a T₁ b T₁' => C a b ∧ T₁ = upd T z a ∧ T₁' = T' :=
  fun F F' _ _ d => by rw [W_sample, W_none e]; exact c _ _ fun a b r => d _ _ _ _ ⟨r, rfl, rfl⟩
/-- Both sides read a point, where the left value is `g` of the right one. -/
theorem call {z : Z} {z' : Z'} (g : V' z' → V z) (e : T z = (T' z').map g) (l : (ν' z').map g = ν z) :
    Le ν ν' 1 (call z) T (call z') T' fun a T₁ b T₁' => a = g b ∧ T₁ = upd T z a ∧ T₁' = upd T' z' b := by
  intro F F' _ _ d
  rcases h : T' z' with _ | w
  · rw [h] at e; rw [W_none e, W_none h]; exact Cpl.of_map g l _ _ fun a b r => d _ _ _ _ ⟨r, rfl, rfl⟩
  · rw [h] at e; rw [W_some e, W_some h, one_mul]
    exact d _ _ _ _ ⟨rfl, upd_same e, upd_same h⟩
/-- Facts on the results alone may be added. -/
theorem knows {P : α → Prop} {P' : β → Prop} (h : Le ν ν' k p T p' T' Rel) (l : Post ν p T fun a _ => P a)
    (l' : Post ν' p' T' fun b _ => P' b) : Le ν ν' k p T p' T' fun a T b T' => Rel a T b T' ∧ P a ∧ P' b := by
  intro F F' e e' d
  have := h (fun a T => if P a then F a T else 0) (fun b T => if P' b then F' b T else ⊤)
    (fun a => by split_ifs; exacts [e a, .const _]) (fun b => by split_ifs; exacts [e' b, .const _]) fun a T b T' r => by
      split_ifs with x y y
      exacts [d _ _ _ _ ⟨r, x, y⟩, le_top, zero_le, le_top]
  refine le_trans (W_mono (l.mono fun a T x => by rw [if_pos x])) (this.trans ?_)
  gcongr; exact W_mono (l'.mono fun a T x => by rw [if_pos x])
theorem each {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z' V' β} {I : Tab V → Tab V' → Prop}
    {C : Fin n → α → β → Prop}
    (h : ∀ i T T', I T T' → Le ν ν' 1 (f i) T (f' i) T' fun a T b T' => C i a b ∧ I T T') (i : I T T') :
    Le ν ν' 1 (each n f) T (each n f') T' fun a T b T' => (∀ i, C i (a i) (b i)) ∧ I T T' := by
  induction n generalizing T T' with
  | zero => exact .pure ⟨fun i => i.elim0, i⟩
  | succ n ih =>
    refine (h 0 T T' i).bind fun a T b T' m => (ih (fun i => h i.succ) m.2).bind fun v T v' T' m' => .pure ⟨fun i => ?_, m'.2⟩
    exact Fin.cases m.1 (fun j => m'.1 j) i
end Le

/-- Two hosts along a whole run. The left run is lost once it is `Dead`, and the right run counts once it is `Bad`. -/
theorem W_serve_le {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)}
    {I : σ → Tab V → τ → Tab V' → Prop} {Dead : σ → Tab V → Prop} {Bad : τ → Tab V' → Prop} {o : Q → Bool} {κ : ℝ≥0∞}
    (hκ : 1 ≤ κ) {F : α × σ → Tab V → ℝ≥0∞} {F' : α × τ → Tab V' → ℝ≥0∞}
    (step : ∀ x s T t T', I s T t T' → Le ν ν' (κ ^ (o x).toNat) (h x s) T (h' x t) T' fun a T b T' =>
      Dead a.2 T ∨ Bad b.2 T' ∨ a.1 = b.1 ∧ I a.2 T b.2 T')
    (dead : ∀ x s T, Dead s T → Post ν (h x s) T fun r T => Dead r.2 T)
    (bad : ∀ x t T', Bad t T' → Post ν' (h' x t) T' fun r T' => Bad r.2 T')
    (e : ∀ a, Even ν (F a)) (e' : ∀ a, Even ν' (F' a)) (one : ∀ a T, F a T ≤ 1)
    (zero : ∀ a T, Dead a.2 T → F a T = 0) (full : ∀ a T', Bad a.2 T' → 1 ≤ F' a T')
    (last : ∀ a s T t T', I s T t T' → F (a, s) T ≤ F' (a, t) T') (p : Prog Q R α) :
    ∀ n s T t T', Law.Calls o p n → I s T t T' → W ν (p.serve h s) T F ≤ κ ^ n * W ν' (p.serve h' t) T' F' := by
  induction p with
  | ret a => intro n s T t T' _ i; exact (W_ret _).trans_le ((last a s T t T' i).trans
      ((W_ret _).ge.trans (le_mul_of_one_le_left' (one_le_pow₀ hκ))))
  | draw l k ih =>
    intro n s T t T' c i
    rw [Prog.serve, Prog.serve, W_draw, W_draw, ← mean_mul]; exact mean_mono _ fun b hb => ih b n s T t T' (c b hb) i
  | ask x k ih =>
    intro n s T t T' c i
    rw [Prog.serve, Prog.serve, ← Prog.bind_eq, ← Prog.bind_eq, W_bind, W_bind, ← Nat.add_sub_cancel' c.1, pow_add, mul_assoc,
      ← W_mul]
    refine step x s T t T' i _ _ (fun a => Even.W e _) (fun b => (Even.W e' _).mul _) fun a T b T' r => ?_
    rcases r with r | r | ⟨r, i⟩
    · exact (W_le ((Post.serve dead _ r).mono fun a T d => (zero a T d).le)).trans zero_le
    · exact (W_le (.all one)).trans ((le_W ((Post.serve bad _ r).mono full)).trans (le_mul_of_one_le_left' (one_le_pow₀ hκ)))
    · rw [← r]; exact ih a.1 _ _ _ _ _ (c.2 a.1) i
/-- A potential that marked calls raise by at most `δ` in the mean, under an invariant that reads a count of calls. -/
theorem W_serve_pot {h : (x : Q) → σ → Prog Z V (R x × σ)} {Ψ : σ → Tab V → ℝ≥0∞} {δ : ℝ≥0∞} {I : ℕ → σ → Tab V → Prop}
    {o c : Q → Bool} (hi : ∀ x s T n, (c x).toNat ≤ n → I n s T → Post ν (h x s) T fun r T => I (n - (c x).toNat) r.2 T)
    (hh : ∀ x s T n, (c x).toNat ≤ n → I n s T → W ν (h x s) T (fun r T => Ψ r.2 T) ≤ Ψ s T + (o x).toNat * δ)
    {p : Prog Q R α} {m n : ℕ} (hp : Law.Calls o p m) (hc : Law.Calls c p n) {s : σ} (i : I n s T) :
    W ν (p.serve h s) T (fun r T => Ψ r.2 T) ≤ Ψ s T + m * δ := by
  rw [W, mean_lawWith_serve]
  refine mean_lawWith_le_calls (h := under (ro ν) h) (Ψ := fun u => Ψ u.1 u.2) (Inv := fun n u => I n u.1 u.2)
    (fun x u n l i r hr => ?_) (fun x u n l i => ?_) hp hc i
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hi x u.1 u.2 n l i y hy
  · rw [under, mean_map]; exact hh x u.1 u.2 n l i
end Flurry.Gated
