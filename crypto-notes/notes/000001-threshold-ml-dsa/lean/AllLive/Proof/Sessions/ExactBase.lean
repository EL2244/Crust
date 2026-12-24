import AllLive.Proof.Sessions.Calls
/-! # Moments of two runs on lazily drawn tables, with a charge on the result -/
noncomputable section
namespace AllLive.Proof.Ex
open Classical Common Common.Hop Common.Hop.Moment Function
open Finset hiding image
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {a : ℝ} {ν ν' : (z : Z) → PMF (V z)}

theorem ex_le_ex {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem ex_neg_le_one {x : ℝ} (h : 0 ≤ x) : ex (-x) ≤ 1 := ex_zero ▸ ex_le_ex (neg_nonpos.2 h)
theorem moment_mul (P P' : PMF β) (w : β → ℝ≥0∞) (c : ℝ≥0∞) : moment a P P' (fun b => w b * c) = moment a P P' w * c := by
  simp only [moment, ← mul_assoc, ENNReal.tsum_mul_right]
theorem paid {P P' : PMF β} {c : ℝ} (h : moment a P P' 1 ≤ ex c) : moment a P P' (fun _ => ex (-c)) ≤ 1 := by
  rw [moment_const]
  exact (mul_le_mul_left h _).trans (by rw [← ex_add, add_neg_cancel, ex_zero])
variable (a ν ν') in
/-- The run of `p` under `ν` against the run of `p'` under `ν'` costs at most `w` at each result. -/
def Dear (p p' : Prog Z V α) (w : α → ℝ) : Prop := ∀ T, moment a (lazyT ν p T) (lazyT ν' p' T) (fun r => ex (-w r.1)) ≤ 1
namespace Dear
theorem mono {p p' : Prog Z V α} {w w' : α → ℝ} (h : Dear a ν ν' p p' w) (l : ∀ y, w y ≤ w' y) : Dear a ν ν' p p' w' :=
  fun T => (moment_mono _ _ _ fun r : α × Tab V => ex_le_ex (neg_le_neg (l r.1))).trans (h T)
variable (ha : 1 < a)
include ha
theorem pure' {x : α} {w : α → ℝ} (h : 0 ≤ w x) : Dear a ν ν' (pure x) (pure x) w := fun T => by
  rw [lazyT_pure, lazyT_pure, moment_self ha, avg_pure]; exact ex_neg_le_one h
theorem bind {p p' : Prog Z V α} {f f' : α → Prog Z V β} {c : ℝ} {w : β → ℝ} (h : Dear a ν ν' p p' fun _ => c)
    (h' : ∀ x, Dear a ν ν' (f x) (f' x) fun y => w y - c) : Dear a ν ν' (p >>= f) (p' >>= f') w := fun T => by
  rw [lazyT_bind, lazyT_bind]
  refine (moment_bind ha ..).trans ((moment_mono _ _ _ fun r => ?_).trans (h T))
  have e (y : β × Tab V) : ex (-w y.1) = ex (-(w y.1 - c)) * ex (-c) := by rw [← ex_add]; congr 1; ring
  simp only [e, moment_mul]
  exact (mul_le_mul_left (h' r.1 r.2) _).trans (one_mul _).le
theorem map {p p' : Prog Z V α} (f : α → β) {w : β → ℝ} (h : Dear a ν ν' p p' fun x => w (f x)) :
    Dear a ν ν' (f <$> p) (f <$> p') w := fun T => by
  rw [lazyT_map, lazyT_map]; exact (moment_map ha ..).trans (h T)
theorem sample {μ μ' : PMF α} {c : ℝ} (h : moment a μ μ' 1 ≤ ex c) : Dear a ν ν' (sample μ) (sample μ') fun _ => c := fun T =>
  (moment_map ha μ μ' (·, T) fun _ => ex (-c)).trans (paid h)
theorem call {z : Z} {c : ℝ} (h : moment a (ν z) (ν' z) 1 ≤ ex c) (c0 : 0 ≤ c) : Dear a ν ν' (call z) (call z) fun _ => c := fun T => by
  cases e : T z with
  | some v => rw [Common.call, lazyT_ask_some _ e, lazyT_ask_some _ e]; exact pure' ha (w := fun _ => c) c0 T
  | none =>
    rw [Common.call, lazyT_ask_none _ e, lazyT_ask_none _ e]
    exact (moment_map ha (ν z) (ν' z) (fun v => (v, update T z (some v))) fun _ => ex (-c)).trans (paid h)
theorem each {n : ℕ} {f f' : Fin n → Prog Z V α} {c : Fin n → ℝ} (h : ∀ i, Dear a ν ν' (f i) (f' i) fun _ => c i) :
    Dear a ν ν' (each n f) (each n f') fun _ => ∑ i, c i := by
  induction n with
  | zero => exact pure' ha (by simp)
  | succ n ih =>
    exact bind ha (h 0) fun _ => bind ha (ih fun i => h i.succ) fun _ => pure' ha (by rw [Fin.sum_univ_succ]; linarith)
end Dear
/-- A program that reads no marked cell has one law under two tables that differ at marked cells alone. -/
theorem lazyT_same {o : Z → Bool} (hν : ∀ z, o z = false → ν z = ν' z) {p : Prog Z V α} (h : Law.Calls o p 0) (T) :
    lazyT ν p T = lazyT ν' p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact bind_congr_support _ fun x hx => ih x (h x hx) T
  | ask z k ih =>
    have hz : o z = false := by simpa using h.1
    have hk (v) : Law.Calls o (k v) 0 := by simpa using h.2 v
    cases e : T z with
    | some v => rw [lazyT_ask_some k e, lazyT_ask_some k e, ih v (hk v)]
    | none => simp only [lazyT_ask_none k e, hν z hz, ih _ (hk _)]
theorem Dear.same (ha : 1 < a) {o : Z → Bool} (hν : ∀ z, o z = false → ν z = ν' z) {p : Prog Z V α} (h : Law.Calls o p 0) :
    Dear a ν ν' p p fun _ => 0 := fun T => by
  rw [lazyT_same hν h, moment_self ha]; simp [ex_zero, avg]

/-! ## Code with the kept records -/
variable {G : Setting} {ν ν' : (z : Low G) → PMF z.Ans}
variable (a ν ν') in
structure KD (p p' : KS G Low.Ans α) (w : α → ℝ) : Prop where run : ∀ K, Dear a ν ν' (p K) (p' K) fun r => w r.1
namespace KD
theorem mono {p p' : KS G Low.Ans α} {w w' : α → ℝ} (h : KD a ν ν' p p' w) (l : ∀ y, w y ≤ w' y) : KD a ν ν' p p' w' :=
  ⟨fun K => (h.run K).mono fun r => l r.1⟩
theorem ite {b : Prop} {_ : Decidable b} {p q p' q' : KS G Low.Ans α} {w} (h : b → KD a ν ν' p p' w) (h' : KD a ν ν' q q' w) :
    KD a ν ν' (if b then p else q) (if b then p' else q') w := by split_ifs with c; exacts [h c, h']
variable (ha : 1 < a)
include ha
theorem pure' {x : α} {w : α → ℝ} (h : 0 ≤ w x) : KD a ν ν' (pure x : KS G Low.Ans α) (pure x) w := ⟨fun _ => .pure' ha h⟩
theorem bind {p p' : KS G Low.Ans α} {f f' : α → KS G Low.Ans β} {c : ℝ} {w : β → ℝ} (h : KD a ν ν' p p' fun _ => c)
    (h' : ∀ x, KD a ν ν' (f x) (f' x) fun y => w y - c) : KD a ν ν' (p >>= f) (p' >>= f') w :=
  ⟨fun K => Dear.bind ha (p := p K) (p' := p' K) (h.run K) fun r => (h' r.1).run r.2⟩
theorem free {p p' : KS G Low.Ans α} {f f' : α → KS G Low.Ans β} {w : β → ℝ} (h : KD a ν ν' p p' fun _ => 0)
    (h' : ∀ x, KD a ν ν' (f x) (f' x) w) : KD a ν ν' (p >>= f) (p' >>= f') w :=
  bind ha h fun x => (h' x).mono fun _ => (sub_zero _).ge
theorem map {p p' : KS G Low.Ans α} (f : α → β) {c : ℝ} (h : KD a ν ν' p p' fun _ => c) :
    KD a ν ν' (f <$> p) (f <$> p') fun _ => c := bind ha h fun _ => pure' ha (sub_self c).ge
theorem mapFree {p p' : KS G Low.Ans α} {f : α → β} {w : β → ℝ} (h : KD a ν ν' p p' fun _ => 0) (l : ∀ x, 0 ≤ w (f x)) :
    KD a ν ν' (f <$> p) (f <$> p') w := free ha h fun x => pure' ha (l x)
theorem up {p p' : L G α} {w : α → ℝ} (h : Dear a ν ν' p p' w) : KD a ν ν' (up p) (up p') w := ⟨fun _ => .map ha _ h⟩
theorem modify' (f : Kept G → Kept G) : KD a ν ν' (modify f : KS G Low.Ans Unit) (modify f) fun _ => 0 := ⟨fun _ => .pure' ha le_rfl⟩
theorem each {n : ℕ} {f f' : Fin n → KS G Low.Ans α} {c : Fin n → ℝ} (h : ∀ i, KD a ν ν' (f i) (f' i) fun _ => c i) :
    KD a ν ν' (each n f) (each n f') fun _ => ∑ i, c i := by
  induction n with
  | zero => exact pure' ha (by simp)
  | succ n ih =>
    exact bind ha (h 0) fun _ => bind ha (ih fun i => h i.succ) fun _ => pure' ha (by rw [Fin.sum_univ_succ]; linarith)
theorem same {o : Low G → Bool} (hν : ∀ z, o z = false → ν z = ν' z) {p : KS G Low.Ans α} (h : KC o p 0) :
    KD a ν ν' p p fun _ => 0 := ⟨fun K => .same ha hν (h.run K)⟩
end KD
end AllLive.Proof.Ex
