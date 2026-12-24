import Seed.Statement.Prob
/-! # The mean pay of a program under a host with no draws of its own -/
noncomputable section
namespace Seed.Go
open Classical Common
open scoped ENNReal
variable {Ω Q Q' α β St St' σ : Type} {R : Q → Type} {R' : Q' → Type}

def go (h : (x : Q) → St → R x × St) (g : α → St → ℝ≥0∞) : Prog Q R α → St → ℝ≥0∞
  | .ret a, s => g a s
  | .draw p k, s => ∑' b, p b * go h g (k b) s
  | .ask x k, s => go h g (k (h x s).1) (h x s).2
/-- 1 on the event and 0 off it. -/
abbrev ind (P : Prop) : ℝ≥0∞ := @ite _ P (propDecidable P) 1 0
variable {h : (x : Q) → St → R x × St}

theorem law_go (E : α → St → Prop) (p : Prog Q R α) (s : St) :
    ((lawWith (fun x s => .pure (h x s)) p s).map fun r => E r.1 r.2) True =
      go h (fun a s => if E a s then 1 else 0) p s := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, go, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a s <;> simp [hE]
  | draw q k ih => simp only [lawWith, go, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih => simp only [lawWith, go, PMF.pure_bind, ih]
theorem chance_go [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (init : St) (𝒜 : Prog Q R α)
    (E : α → Ω → St → Prop) : chance h init 𝒜 E =
      ((∑ ω, go (h ω) (fun a s => if E a ω s then 1 else 0) 𝒜 init) / Fintype.card Ω).toReal := by
  unfold chance
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_go (fun a s => E a ω s) 𝒜 init
theorem go_le_one {g : α → St → ℝ≥0∞} (hg : ∀ a s, g a s ≤ 1) (p : Prog Q R α) (s : St) : go h g p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact hg a s
  | draw q k ih =>
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b s) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih => exact ih _ _
theorem go_mono {g g' : α → St → ℝ≥0∞} (hg : ∀ a s, g a s ≤ g' a s) (p : Prog Q R α) (s : St) :
    go h g p s ≤ go h g' p s := by
  induction p generalizing s with
  | ret a => exact hg a s
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b s) _
  | ask x k ih => exact ih _ _
theorem go_ind_le (E : α → St → Prop) (p : Prog Q R α) (s : St) : go h (fun a s => if E a s then 1 else 0) p s ≤ 1 :=
  go_le_one (fun a s => by split_ifs <;> simp) p s
/-- A pay that an invariant of the host makes 1. -/
theorem go_one {g : α → St → ℝ≥0∞} {I : St → Prop} (hI : ∀ x s, I s → I (h x s).2) (hg : ∀ a s, I s → g a s = 1)
    (p : Prog Q R α) (s : St) (hs : I s) : go h g p s = 1 := by
  induction p generalizing s with
  | ret a => exact hg a s hs
  | draw q k ih => simp only [go, ih _ s hs, mul_one, PMF.tsum_coe]
  | ask x k ih => exact ih _ _ (hI x s hs)
theorem go_zero {g : α → St → ℝ≥0∞} {I : St → Prop} (hI : ∀ x s, I s → I (h x s).2) (hg : ∀ a s, I s → g a s = 0)
    (p : Prog Q R α) (s : St) (hs : I s) : go h g p s = 0 := by
  induction p generalizing s with
  | ret a => exact hg a s hs
  | draw q k ih => simp only [go, ih _ s hs, mul_zero, tsum_zero]
  | ask x k ih => exact ih _ _ (hI x s hs)
/-- Two hosts that agree until a bad state, which h never leaves. -/
theorem go_until {h' : (x : Q) → St → R x × St} {Bad : St → Prop} (keep : ∀ x s, Bad s → Bad (h x s).2)
    (same : ∀ x s, ¬ Bad s → h' x s = h x s) {g : α → St → ℝ≥0∞} (hg : ∀ a s, g a s ≤ 1) (p : Prog Q R α) (s : St) :
    go h' g p s ≤ go h g p s + go h (fun _ s => if Bad s then 1 else 0) p s ∧
      go h g p s ≤ go h' g p s + go h (fun _ s => if Bad s then 1 else 0) p s := by
  induction p generalizing s with
  | ret a => exact ⟨le_self_add, le_self_add⟩
  | draw q k ih =>
    simp only [go, ← ENNReal.tsum_add, ← mul_add]
    exact ⟨ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b s).1 _,
      ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b s).2 _⟩
  | ask x k ih =>
    by_cases b : Bad s
    · rw [go_one keep (fun _ _ a => if_pos a) _ s b]
      exact ⟨(go_le_one hg _ _).trans le_add_self, (go_le_one hg _ _).trans le_add_self⟩
    · simp only [go, same x s b]
      exact ih _ _
/-- From two one-sided bounds to a bound on the difference. -/
theorem abs_le_of {a b c : ℝ≥0∞} {r : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hr : 0 ≤ r) (hc : c ≤ ENNReal.ofReal r)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) : |a.toReal - b.toReal| ≤ r := by
  have na := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have nb := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨nb, ENNReal.ofReal_ne_top⟩) (h1.trans (add_le_add le_rfl hc))
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨na, ENNReal.ofReal_ne_top⟩) (h2.trans (add_le_add le_rfl hc))
  rw [ENNReal.toReal_add nb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at e1
  rw [ENNReal.toReal_add na ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at e2
  rw [abs_le]
  constructor <;> linarith
theorem le_of_abs {a b : ℝ≥0∞} {r : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (h : |a.toReal - b.toReal| ≤ r) :
    a ≤ b + ENNReal.ofReal r := by
  have na := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have nb := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  rw [← ENNReal.ofReal_toReal na, ← ENNReal.ofReal_toReal nb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    ((abs_nonneg _).trans h)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])
theorem go_bind (g : β → St → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (s : St) :
    go h g (p.bind f) s = go h (fun a t => go h g (f a) t) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, go, ih]
  | ask x k ih => simp only [Prog.bind, go, ih]
/-- A program served by hd under the host H is paid as under h, along a relation that each call keeps. -/
theorem go_serve (H : (y : Q') → St' → R' y × St') (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (Rel : St → σ → St' → Prop)
    (hstep : ∀ x s u t, Rel s u t → ∃ u' t', (∀ g, go H g (hd x u) t = g ((h x s).1, u') t') ∧ Rel (h x s).2 u' t')
    (G : α → ℝ≥0∞) (p : Prog Q R α) (s : St) (u : σ) (t : St') (hr : Rel s u t) :
    go H (fun r _ => G r.1) (p.serve hd u) t = go h (fun a _ => G a) p s := by
  induction p generalizing s u t with
  | ret a => rfl
  | draw q k ih => simp only [Prog.serve, go, ih _ s u t hr]
  | ask x k ih =>
    obtain ⟨u', t', e, hr'⟩ := hstep x s u t hr
    rw [Prog.serve, go_bind, e, go]
    exact ih _ _ u' t' hr'

theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {m n : ℕ} (hp : p.Calls o m) (e : m ≤ n) : p.Calls o n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) e
  | ask x k ih => exact ⟨hp.1.trans e, fun r => ih r (hp.2 r) (Nat.sub_le_sub_right e _)⟩
theorem calls_congr {o o' : Q → Bool} {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (e : ∀ x, o' x = o x) :
    p.Calls o' n := funext e ▸ hp
theorem calls_bind {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (hp : p.Calls o m)
    (hf : ∀ a, (f a).Calls o n) : (p.bind f).Calls o (m + n) := by
  induction p generalizing m with
  | ret a => exact calls_mono (hf a) (Nat.le_add_left _ _)
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => calls_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem calls_serve {o : Q → Bool} {o' : Q' → Bool} {hd : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x u, (hd x u).Calls o' (o x).toNat) {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (u : σ) :
    (p.serve hd u).Calls o' m := by
  induction p generalizing m u with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) u
  | ask x k ih =>
    exact calls_mono (calls_bind (hh x u) fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem sum_draw (A : Finset Ω) (q : PMF β) (g : Ω → β → ℝ≥0∞) :
    ∑ ω ∈ A, ∑' b, q b * g ω b = ∑' b, q b * ∑ ω ∈ A, g ω b := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [Finset.mul_sum]

/-- The mean over a finite type. -/
def mean (T : Type) [Fintype T] (g : T → ℝ≥0∞) : ℝ≥0∞ := (∑ t, g t) / Fintype.card T
section Mean
variable {T T' : Type} [Fintype T] [Fintype T'] {g g' : T → ℝ≥0∞}
theorem mean_mono (h : ∀ t, g t ≤ g' t) : mean T g ≤ mean T g' :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun t _ => h t) _
theorem mean_add : mean T (fun t => g t + g' t) = mean T g + mean T g' := by
  simp only [mean, Finset.sum_add_distrib, ENNReal.add_div]
theorem mean_const [Nonempty T] (c : ℝ≥0∞) : mean T (fun _ => c) = c := by
  rw [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc,
    ENNReal.div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
theorem mean_le [Nonempty T] {c : ℝ≥0∞} (h : ∀ t, g t ≤ c) : mean T g ≤ c := (mean_mono h).trans (mean_const c).le
theorem mean_draw (q : PMF β) (g : T → β → ℝ≥0∞) : mean T (fun t => ∑' b, q b * g t b) = ∑' b, q b * mean T (g · b) :=
    by
  simp only [mean, sum_draw, div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
theorem mean_equiv (e : T' ≃ T) : mean T g = mean T' fun t => g (e t) := by
  rw [mean, mean, Equiv.sum_comp e g, Fintype.card_congr e]
theorem mean_prod [Nonempty T] [Nonempty T'] (g : T × T' → ℝ≥0∞) :
    mean (T × T') g = mean T fun a => mean T' fun b => g (a, b) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ← Finset.sum_mul]
  rw [ENNReal.mul_inv (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (.inl (ENNReal.natCast_ne_top _))]
  ring
theorem mean_three {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (I : Fintype (X × Y × Z)) (g : X × Y × Z → ℝ≥0∞) :
    @mean _ I g = mean Z fun c => mean X fun a => mean Y fun b => g (a, b, c) := by
  rw [@mean_equiv _ (Z × X × Y) I _ _ ⟨fun t => (t.2.1, t.2.2, t.1), fun t => (t.2.2, t.1, t.2.1), fun _ => rfl,
    fun _ => rfl⟩, mean_prod]
  simp only [mean_prod]
  rfl
end Mean
theorem chance_mean [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (init : St) (𝒜 : Prog Q R α)
    (E : α → Ω → St → Prop) : chance h init 𝒜 E =
      (mean Ω fun ω => go (h ω) (fun a s => if E a ω s then 1 else 0) 𝒜 init).toReal := chance_go h init 𝒜 E
end Seed.Go
