import Gyre.Async.Proof.Fallback.LuckMulCore
import Gyre.Async.Proof.Keys.Field
import Gyre.Async.Proof.Signing.LuckShare
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Game
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Luck
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {e : ℕ}

abbrev thetaIn (e m : ℕ) (a : V L) : Fin m → field L e := thetaOf m (down e a)
abbrev colsIn (e : ℕ) (a : V L) : Fin 28 → field L e := fun b => nth (down e a) (28 + b)
abbrev zetaIn (e : ℕ) (a : V L) : field L e := zetaOf (down e a)
theorem nth_down (a : V L) (b : ℕ) : ((nth (down e a) b : field L e) : L) = (onto L e (nth a b) : L) := by
  unfold nth; split
  · rfl
  · simp
theorem alg_down (z : field L e) : algebraMap (field L e) (V L) z = diag (z : L) := rfl
theorem diag_nth_inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) (b : ℕ) :
    diag (nth (inField sid τ x) b) = algebraMap (field L (degree (sid x).committee)) (V L) (nth (down _ (τ x)) b) := by
  rw [alg_down, nth_down]
  congr 1
  unfold nth; split
  · rfl
  · simp
theorem diag_inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) :
    diag (inField sid τ x 0) = algebraMap (field L (degree (sid x).committee)) (V L) (down _ (τ x) 0) := rfl
theorem find_val {n : ℕ} (f : Fin n → field L e) :
    ((List.ofFn fun c => (f c : L)).find? (· ≠ 1)).getD 0 = ((((List.ofFn f).find? (· ≠ 1)).getD 0 : field L e) : L) := by
  rw [show (List.ofFn fun c => (f c : L)) = (List.ofFn f).map Subtype.val from List.map_ofFn.symm, List.find?_map]
  have hp : ((fun y : L => decide (y ≠ 1)) ∘ Subtype.val) = fun z : field L e => decide (z ≠ 1) := by
    funext z
    simp only [Function.comp, ne_eq, decide_eq_decide]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hp]
  cases List.find? _ _ <;> rfl
attribute [local irreducible] List.ofFn
theorem zetaOf_inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) :
    zetaOf (inField sid τ x) = (zetaIn (degree (sid x).committee) (τ x) : L) := by
  have e : inField sid τ x = fun c => ((down (degree (sid x).committee) (τ x) c : field L _) : L) := rfl
  rw [e]
  unfold zetaIn zetaOf
  convert find_val (L := L) (down (degree (sid x).committee) (τ x))
theorem zeta_inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) :
    diag (zetaOf (inField sid τ x)) = algebraMap (field L (degree (sid x).committee)) (V L) (zetaIn _ (τ x)) := by
  rw [zetaOf_inField]; rfl

variable [Fintype L]
theorem share_theta_in {m k : ℕ} (hm : m ≤ 3584) (B : (Fin m → field L e) → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card (field L e) ≤ k * Fintype.card (field L e) ^ m) :
    (uY (V L)).toOuterMeasure {a | B (thetaIn e m a)} ≤ k / (Fintype.card (field L e) : ℝ≥0∞) := by
  rw [show {a : V L | B (thetaIn e m a)} = {a | down e a ∈ {b | B (thetaOf m b)}} from rfl, share_down]
  exact share_theta hm B h
theorem share_cols_in {k : ℕ} (B : (Fin 28 → field L e) → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card (field L e) ≤ k * Fintype.card (field L e) ^ 28) :
    (uY (V L)).toOuterMeasure {a | B (colsIn e a)} ≤ k / (Fintype.card (field L e) : ℝ≥0∞) := by
  rw [show {a : V L | B (colsIn e a)} = {a | down e a ∈ {b | B fun j => nth b (28 + j)}} from rfl, share_down]
  exact share_window (by norm_num) B h
theorem share_first_in {k : ℕ} (B : field L e → Prop) [DecidablePred B] (h : (Finset.univ.filter B).card ≤ k) :
    (uY (V L)).toOuterMeasure {a | B (down e a 0)} ≤ k / (Fintype.card (field L e) : ℝ≥0∞) := by
  rw [show {a : V L | B (down e a 0)} = {a | down e a ∈ {b | B (b 0)}} from rfl, share_down]
  exact share_first B h
theorem share_zeta_in {k : ℕ} (B : field L e → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card (field L e) ≤ k * (Fintype.card (field L e) - 1)) :
    (uY (V L)).toOuterMeasure {a | B (zetaIn e a)} ≤ (k + 1 : ℕ) / (Fintype.card (field L e) : ℝ≥0∞) := by
  rw [show {a : V L | B (zetaIn e a)} = {a | down e a ∈ {b | B (zetaOf b)}} from rfl, share_down]
  exact share_zeta B h
theorem div_field (p : Setup L) (hd : p.Dims) (r : Committee ℕ) (k : ℕ) :
    (k : ℝ≥0∞) / (Fintype.card (field L (degree r)) : ℝ≥0∞) = ((k * q ^ (16 - degree r) : ℕ) : ℝ≥0∞) / ((q ^ 16 : ℕ) : ℝ≥0∞) := by
  rw [card_field p (hd r)]
  have h := degree_le r
  have e : q ^ 16 = q ^ degree r * q ^ (16 - degree r) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by simp [q]) (by simp)]

section Via
variable {X Y Q σ : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (D : Reader X Y Q R σ) (ψ : X → Y → Y)
def via : Reader X Y Q R σ := let φ (τ : X → Y) x := ψ x (τ x)
  ⟨fun τ => D.h (φ τ), fun τ => D.reads (φ τ), D.call, D.pre, fun τ => D.bad (φ τ), D.Ok, fun τ => D.E (φ τ)⟩
variable {D ψ} {w : ℕ} {ε : ℝ≥0∞}
theorem via_good (h : D.Good w ε) (hb : ∀ τ y a, ψ y a ∈ D.bad τ y → a ∈ D.bad τ y) : (via D ψ).Good w ε where
  loc U _ _ x s h1 h2 h3 := h.loc U _ _ x s h1 (fun y hy => congrArg (ψ y) (h2 y hy)) fun y hy => congrArg (ψ y) (h3 y hy)
  ord U _ _ x s j h1 h2 h3 := h.ord U _ _ x s j h1 (fun y hy => congrArg (ψ y) (h2 y hy)) fun y hy => congrArg (ψ y) (h3 y hy)
  len U _ := h.len U _
  isCall _ := h.isCall _
  before U _ := h.before U _
  badLoc _ _ y h2 h3 := h.badLoc _ _ y (fun y hy => congrArg (ψ y) (h2 y hy)) fun y hy => congrArg (ψ y) (h3 y hy)
  share _ := h.share _
  mono := h.mono
  keep U _ := h.keep U _
  last U _ s h1 h2 := h.last U _ s h1 fun y hy k => h2 y hy (hb _ y _ k)
theorem via_good₂ (h : D.Good₂ w ε) (hb : ∀ τ y a, ψ y a ∈ D.bad τ y → a ∈ D.bad τ y) : (via D ψ).Good₂ w ε where
  loc U _ _ x s h1 h2 h0 h3 := h.loc U _ _ x s h1 (fun y hy => congrArg (ψ y) (h2 y hy)) (fun y hy => congrArg (ψ y) (h0 y hy))
    fun y hy => congrArg (ψ y) (h3 y hy)
  ord U _ _ x s j h1 h2 h3 := h.ord U _ _ x s j h1 (fun y hy => congrArg (ψ y) (h2 y hy)) fun y hy => congrArg (ψ y) (h3 y hy)
  len U _ := h.len U _
  isCall _ := h.isCall _
  before U _ := h.before U _
  badLoc _ _ y h2 h3 := h.badLoc _ _ y (fun y hy => congrArg (ψ y) (h2 y hy)) fun y hy => congrArg (ψ y) (h3 y hy)
  share _ := h.share _
  mono := h.mono
  keep U _ := h.keep U _
  last U _ s h1 h2 := h.last U _ s h1 fun y hy k => h2 y hy (hb _ y _ k)
end Via
def drop (e : ℕ) (a : V L) : V L := fun c => onto L e (a c)
omit [Fintype L] in
theorem down_drop (a : V L) : down e (drop e a) = down e a := funext fun _ => onto_coe _
@[irreducible] def sixQ : ℝ≥0∞ := ((6 * q ^ 16 : ℕ) : ℝ≥0∞)
theorem div_le_six (p : Setup L) (hd : p.Dims) {r : Committee ℕ} {k n : ℕ} (h : 6 * (k * q ^ (16 - degree r)) ≤ n) :
    (k : ℝ≥0∞) / (Fintype.card (field L (degree r)) : ℝ≥0∞) ≤ n / sixQ := by
  rw [div_field p hd, sixQ]
  generalize k * q ^ (16 - degree r) = x at h
  generalize q ^ 16 = Q
  rw [← ENNReal.mul_div_mul_left (c := (6 : ℕ)) _ _ (by simp) (by simp), ← Nat.cast_mul, ← Nat.cast_mul]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
omit [Field L] [Algebra Fq L] [Fintype L] in
theorem six_le {n k : ℕ} (h : n ≤ 6 * k) : (n : ℝ≥0∞) / sixQ ≤ k / ((q ^ 16 : ℕ) : ℝ≥0∞) := by
  rw [sixQ]
  generalize q ^ 16 = Q
  rw [← ENNReal.mul_div_mul_left (c := (6 : ℕ)) (k : ℝ≥0∞) _ (by simp) (by simp), ← Nat.cast_mul, ← Nat.cast_mul]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
def Low (e : ℕ) (s : Sid ℕ (V L)) : Prop := 6 * q ^ (16 - degree s.committee) ≤ e
theorem Low.div (p : Setup L) (hd : p.Dims) {s : Sid ℕ (V L)} {n : ℕ} (h : Low n s) {k j : ℕ} (hk : k ≤ j) :
    (k : ℝ≥0∞) / (Fintype.card (field L (degree s.committee)) : ℝ≥0∞) ≤ (j * n : ℕ) / sixQ :=
  div_le_six p hd (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul hk h)
omit [Fintype L] in
theorem Lies.theta {X : Type} {sid : X → Sid ℕ (V L)} {τ : X → V L} (h : Lies sid τ) (x : X) (b : ℕ) :
    diag (nth (τ x) b) = algebraMap (field L (degree (sid x).committee)) (V L) (nth (down _ (τ x)) b) := by
  rw [← diag_nth_inField, h.fixed]
omit [Fintype L] in
theorem Lies.first {X : Type} {sid : X → Sid ℕ (V L)} {τ : X → V L} (h : Lies sid τ) (x : X) :
    diag (τ x 0) = algebraMap (field L (degree (sid x).committee)) (V L) (down _ (τ x) 0) := by
  rw [← diag_inField, h.fixed]
omit [Fintype L] in
theorem Lies.zeta {X : Type} {sid : X → Sid ℕ (V L)} {τ : X → V L} (h : Lies sid τ) (x : X) :
    diag (zetaOf (τ x)) = algebraMap (field L (degree (sid x).committee)) (V L) (zetaIn _ (τ x)) := by
  rw [← zeta_inField, h.fixed]
def roundsIn {X : Type} (e : ℕ) (τ : X → V L) (rp : List (V L) → X) (v : List (V L)) (m : ℕ) : Fin m → field L e :=
  fun b => if 2 * b.1 + 2 < v.length then down e (τ (rp (v.take (2 * b.1 + 2)))) 0 else 0
end Gyre.Async.Game
