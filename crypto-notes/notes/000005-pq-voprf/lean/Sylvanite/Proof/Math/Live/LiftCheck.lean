import Sylvanite.Proof.Math.Live.LiftShift
import Sylvanite.Proof.Math.Live.LiftSearch
/-! Soundness of the moment certificates of LiftSearch. -/
namespace Sylvanite.Live.Lift
variable {p : ℕ} [hp : Fact p.Prime]

/-- The coordinate with multiplier `g`. -/
noncomputable def U (g : ℕ) (x : ZMod p) : ℝ := u (x * (g : ZMod p))

theorem abs_U_le (g : ℕ) (x : ZMod p) : |U g x| ≤ 1 := (abs_u_le _).trans (by norm_num)

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

theorem abs_mul_sub_le {a b a' b' : ℝ} (ha : |a'| ≤ 1) (hb : |b| ≤ 1) :
    |a' * b' - a * b| ≤ |a' - a| + |b' - b| := by
  rw [show a' * b' - a * b = (a' - a) * b + a' * (b' - b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) hb
  · exact mul_le_of_le_one_left (abs_nonneg _) ha

/-- What `good` establishes. -/
structure Moves (w : ZMod p) (A a : ℕ) (l : List ℕ) : Prop where
  step : w * a = A
  pos : 0 < A
  ne : (a : ZMod p) ≠ 0
  small : ∀ r < A, av (fun z : ZMod p => |u (z + ((r : ℕ) : ZMod p)) - u z|) ≤ 2 / 2 ^ 28
  fixed : ∀ g ∈ l, ∀ m : ℕ, m * A ≤ p →
    av (fun x : ZMod p => |U g (x + (m : ZMod p) * w) - U g x|) ≤ 2 / 2 ^ 28

theorem good_moves {w a b : ℕ} {l : List ℕ} (h : good p w a (b :: l) = true) :
    Moves (w : ZMod p) (w * a % p) a (b :: l) := by
  have hp0 := p_pos (p := p)
  simp only [good, force_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  set A := w * a % p
  have hA : 0 < A := Nat.zero_lt_of_lt (h2 b (by simp))
  have hs : (w : ZMod p) * a = A := by simp [A]
  refine ⟨hs, hA, fun h0 => ?_, fun r hr => (shift_nat r).trans ?_, fun g hg m hm => ?_⟩
  · rw [h0, mul_zero, eq_comm, ZMod.natCast_eq_zero_iff] at hs
    exact absurd (Nat.le_of_dvd hA hs) (Nat.mod_lt _ hp.out.pos).not_ge
  · have : (r : ℝ) * 2 ^ 28 ≤ p := by
      exact_mod_cast (Nat.mul_le_mul_right _ hr.le).trans h1
    rw [div_le_div_iff₀ hp0 (by positivity)]; linarith
  · by_cases h0 : (g : ZMod p) = 0
    · simp [U, h0, av]; positivity
    have hB := h2 g hg
    set B := dist p (w * g % p)
    have hk : (m : ZMod p) * w * g = (m * B : ℕ) ∨ (m : ZMod p) * w * g = -(m * B : ℕ) := by
      have hl := (Nat.mod_lt (w * g) hp.out.pos).le
      rcases min_choice (w * g % p) (p - w * g % p) with e | e
      · left; rw [show B = _ from e]; simp [mul_assoc]
      · right; rw [show B = _ from e]; push_cast [hl]; simp [mul_assoc]
    have := shift_le hk g h0
    simp only [U, add_mul]
    refine this.trans ?_
    have : (m * B : ℕ) * (2 : ℝ) ^ 28 ≤ p := by
      exact_mod_cast (by nlinarith : m * B * 2 ^ 28 ≤ p)
    rw [div_le_div_iff₀ hp0 (by positivity)]; linarith

theorem cert_moves {a b : Pt} {c d : ℕ} (h : cert p a b c d = true) :
    ∃ (w : ZMod p) (A : ℕ), Moves w A a.g [b.g, c, d] := by
  simp only [cert, force_eq, Bool.cond_eq_ite] at h
  split at h <;> exact ⟨_, _, good_moves h⟩

variable (h2 : p % 2 = 1) (hK : 2 ^ 28 ≤ p)
include h2

theorem single3 {a b : Pt} {c d : ℕ} (h : cert p a b c d = true) :
    |av fun x : ZMod p => U a.g x * (U b.g x * (U c x * U d x))| ≤ 1 / 2 ^ 25 := by
  obtain ⟨w, A, m⟩ := cert_moves h
  have := decouple m.step m.ne (φ := u) (Ψ := fun x => U b.g x * (U c x * U d x))
    (fun z => (abs_u_le z).trans (by norm_num))
    (fun z => abs_mul_le_one (abs_U_le ..) (abs_mul_le_one (abs_U_le ..) (abs_U_le ..)))
    (e₂ := 2 / 2 ^ 28 + (2 / 2 ^ 28 + 2 / 2 ^ 28)) m.pos m.small fun k hk => by
      refine le_trans (av_mono fun x => ?_) ((av_add _ _).trans_le (add_le_add
        (m.fixed b.g (by simp) k hk) ((av_add _ _).trans_le
          (add_le_add (m.fixed c (by simp) k hk) (m.fixed d (by simp) k hk)))))
      exact (abs_mul_sub_le (abs_U_le ..) (abs_mul_le_one (abs_U_le ..) (abs_U_le ..))).trans
        (add_le_add le_rfl (abs_mul_sub_le (abs_U_le ..) (abs_U_le ..)))
  rw [av_u h2, zero_mul, sub_zero] at this
  exact this.trans (by norm_num)

theorem single1 {a b : Pt} {c d : ℕ} (h : cert p a b c d = true) :
    |av fun x : ZMod p => U a.g x * U b.g x| ≤ 1 / 2 ^ 25 := by
  obtain ⟨w, A, m⟩ := cert_moves h
  have := decouple m.step m.ne (φ := u) (Ψ := U b.g) (fun z => (abs_u_le z).trans (by norm_num))
    (abs_U_le _) m.pos m.small (m.fixed b.g (by simp))
  rw [av_u h2, zero_mul, sub_zero] at this
  exact this.trans (by norm_num)

omit h2 in
theorem av_U {g : ℕ} (hg : (g : ZMod p) ≠ 0) (f : ℝ → ℝ) :
    (av fun x : ZMod p => f (U g x)) = av fun z : ZMod p => f (u z) := by
  simpa [U] using av_affine hg 0 fun z => f (u z)

include hK

omit h2 hp in
theorem inv_sq_le : 0 ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1 / 2 ^ 28 := by
  have : (2 : ℝ) ^ 28 ≤ p := by exact_mod_cast hK
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩

theorem double {a b : Pt} {c d : ℕ} (h : cert p a b c d = true) (hb : (b.g : ZMod p) ≠ 0) :
    |(av fun x : ZMod p => U a.g x ^ 2 * U b.g x ^ 2) - 5 / 720| ≤ 1 / 2 ^ 25 := by
  obtain ⟨w, A, m⟩ := cert_moves h
  have hu := fun z : ZMod p => (abs_u_le z).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have sq {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) : |a ^ 2 - b ^ 2| ≤ |a - b| := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((abs_add_le _ _).trans (by linarith))
  have := decouple m.step m.ne (φ := fun z => u z ^ 2) (Ψ := fun x => U b.g x ^ 2)
    (fun z => by rw [pow_two]; exact abs_mul_le_one (hu _) (hu _))
    (fun z => by rw [pow_two]; exact abs_mul_le_one (hu _) (hu _)) m.pos
    (fun r hr => (av_mono fun z => sq (abs_u_le _) (abs_u_le _)).trans (m.small r hr))
    fun k hk => (av_mono fun z => sq (abs_u_le _) (abs_u_le _)).trans (m.fixed b.g (by simp) k hk)
  rw [av_U hb (· ^ 2), av_u2 h2, show (1 : ℝ) / (12 * p ^ 2) = 1 / p ^ 2 / 12 by ring] at this
  obtain ⟨i0, i1⟩ := inv_sq_le hK
  rw [abs_le] at this ⊢
  simp only [U] at this ⊢
  constructor <;> nlinarith [this.1, this.2]

theorem m4_sound {a b c d : Pt} {v : ℤ} (h : m4 p a b c d = some v) (ha : (a.g : ZMod p) ≠ 0)
    (hb : (b.g : ZMod p) ≠ 0) (hc : (c.g : ZMod p) ≠ 0) :
    |(av fun x : ZMod p => U a.g x * U b.g x * (U c.g x * U d.g x)) - v / 720| ≤ 1 / 2 ^ 25 := by
  simp only [m4, Bool.cond_eq_ite] at h
  split_ifs at h with e1 e2 e3 e4 e5 e6 <;> obtain rfl := Option.some.inj h
  · rw [← e1.1, ← e1.2, ← e2, show (fun x : ZMod p => U a.g x * U a.g x * (U a.g x * U a.g x))
      = fun x => U a.g x ^ 4 by funext; ring, av_U ha (· ^ 4), av_u4 h2,
      show (1 : ℝ) / (24 * p ^ 2) = 1 / p ^ 2 / 24 by ring,
      show (7 : ℝ) / (240 * p ^ 4) = (1 / p ^ 2) ^ 2 * (7 / 240) by ring, abs_le]
    obtain ⟨i0, i1⟩ := inv_sq_le hK
    push_cast
    constructor <;> nlinarith
  · rw [← e1.1, ← e1.2]
    simpa only [pow_two, Int.cast_ofNat] using double h2 hK e3 hc
  · have := double h2 hK e5 hb
    rcases e4 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [← e, ← e'] <;> convert this using 3 <;>
      first | (congr 1; funext; ring) | norm_num
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at e6
    rw [Int.cast_zero, zero_div, sub_zero]
    rcases e6 with ((⟨-, e⟩ | ⟨-, e⟩) | ⟨-, e⟩) | e <;> convert single3 h2 e using 2 <;> congr 1 <;>
      funext <;> ring

theorem m2_sound {a b : Pt} {v : ℤ} (h : m2 p a b = some v) (ha : (a.g : ZMod p) ≠ 0) :
    |(av fun x : ZMod p => U a.g x * U b.g x) - v / 12| ≤ 1 / 2 ^ 25 := by
  simp only [m2, Bool.cond_eq_ite] at h
  split_ifs at h with e1 e2 <;> obtain rfl := Option.some.inj h
  · rw [← e1]
    simp only [← pow_two]
    rw [av_U ha (· ^ 2), av_u2 h2, show (1 : ℝ) / (12 * p ^ 2) = 1 / p ^ 2 / 12 by ring, abs_le]
    obtain ⟨i0, i1⟩ := inv_sq_le hK
    push_cast
    constructor <;> linarith
  · simpa using single1 h2 e2

omit h2 hK in
/-- Errors add up with the weights. -/
theorem wsum_sound {α : Type} {f : α → Option ℤ} {F : α → ZMod p → ℝ} {D ε : ℝ} :
    ∀ {l : List (ℤ × α)} {v : ℤ}, wsum f l = some v →
    (∀ t ∈ l, ∀ v, f t.2 = some v → |av (F t.2) - v / D| ≤ ε) →
    |(av fun x => (l.map fun t => t.1 * F t.2 x).sum) - v / D| ≤ (l.map fun t => |t.1|).sum * ε
  | [], v, h, _ => by obtain rfl := Option.some.inj h; simp [av]
  | t :: l, v, h, H => by
    simp only [wsum, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, s, hs, rfl⟩ := h
    have i1 := wsum_sound hs fun t ht => H t (by simp [ht])
    have i2 := H t (by simp) a ha
    simp only [List.map_cons, List.sum_cons, av_add, av_const_mul]
    push_cast at i1 ⊢
    rw [add_mul, add_div, add_sub_add_comm, mul_div_assoc, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ i1)
    rw [abs_mul]; gcongr

omit h2 hK hp in
theorem sq_eq_pairs (f : Pt → ℝ) (l : List (ℤ × Pt)) : (l.map fun t => t.1 * f t.2).sum ^ 2 =
    ((pairs l).map fun t => t.1 * (f t.2.1 * f t.2.2)).sum := by
  induction l with
  | nil => simp [pairs]
  | cons t l ih =>
    simp only [pairs, List.map_cons, List.sum_cons, List.map_append, List.sum_append, ← ih,
      List.map_map, Function.comp_def, List.cons_append]
    have : (l.map fun s => ((2 * t.1 * s.1 : ℤ) : ℝ) * (f t.2 * f s.2)).sum =
        2 * t.1 * f t.2 * (l.map fun s => s.1 * f s.2).sum := by
      rw [← List.sum_map_mul_left]; congr 2; funext s; push_cast; ring
    rw [this]; push_cast; ring

omit h2 hK hp in
theorem weight_pairs (l : List (ℤ × Pt)) :
    ((pairs l).map fun t => |t.1|).sum = (l.map fun t => |t.1|).sum ^ 2 := by
  induction l with
  | nil => simp [pairs]
  | cons t l ih =>
    simp only [pairs, List.map_cons, List.sum_cons, List.map_append, List.sum_append, ih,
      List.map_map, Function.comp_def, List.cons_append, abs_mul, List.sum_map_mul_left, abs_two]
    ring

omit h2 hK hp in
theorem mem_pairs {l : List (ℤ × Pt)} {P : Pt → Prop} (h : ∀ t ∈ l, P t.2) :
    ∀ t ∈ pairs l, P t.2.1 ∧ P t.2.2 := by
  induction l with
  | nil => simp [pairs]
  | cons s l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [pairs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rintro t (rfl | ⟨r, hr, rfl⟩ | ht)
    exacts [⟨h.1, h.1⟩, ⟨h.1, h.2 r hr⟩, ih h.2 t ht]

/-- The linear form `ℓ(x) = ∑ τ u(x y^j)`. -/
noncomputable def form (y : ZMod p) (T : List (ℤ × ℕ)) (x : ZMod p) : ℝ :=
  (T.map fun t => t.1 * u (x * y ^ t.2)).sum

omit hK in
theorem terms_spec {y : ℕ} (hy : (y : ZMod p) ≠ 0) (δ : ℕ) (T : List (ℤ × ℕ)) :
    ∃ L, (∀ k, terms p y δ T k = k L) ∧ (∀ t ∈ L, (t.2.g : ZMod p) ≠ 0) ∧
      (L.map fun t => |t.1|).sum = (T.map fun t => |t.1|).sum ∧
      ∀ x : ZMod p, (L.map fun t => t.1 * U t.2.g x).sum = form (y : ZMod p) T (x * (y : ZMod p) ^ δ) := by
  induction T with
  | nil => exact ⟨[], fun _ => rfl, by simp, rfl, fun _ => rfl⟩
  | cons t T ih =>
    obtain ⟨L, h1, h3, h4, h5⟩ := ih
    set g := y ^ (t.2 + δ) % p
    set i := y ^ (1024 - (t.2 + δ)) % p
    have hg : (g : ZMod p) = y ^ δ * y ^ t.2 := by simp [g, pow_add, mul_comm]
    have hg0 : (g : ZMod p) ≠ 0 := by rw [hg]; simp [hy]
    have hn : ((p - g : ℕ) : ZMod p) = -g := by
      rw [Nat.cast_sub (Nat.mod_lt _ hp.out.pos).le, ZMod.natCast_self, zero_sub]
    by_cases hc : Nat.ble (2 * g) p = true
    · refine ⟨(t.1, ⟨g, i⟩) :: L, fun k => ?_, ?_, ?_, fun x => ?_⟩
      · simp only [terms, force_eq, term, h1]; rw [hc]; rfl
      · simpa [hg0] using fun a b h => h3 (a, b) h
      · simp [h4]
      · rw [List.map_cons, List.sum_cons, h5]
        simp only [List.map_cons, List.sum_cons, form, U, hg, mul_assoc]
    · refine ⟨(-t.1, ⟨p - g, p - i⟩) :: L, fun k => ?_, ?_, ?_, fun x => ?_⟩
      · simp only [terms, force_eq, term, h1]; rw [Bool.eq_false_iff.2 hc]; rfl
      · simpa [hg0, hn] using fun a b h => h3 (a, b) h
      · simp [h4]
      · rw [List.map_cons, List.sum_cons, h5]
        simp only [List.map_cons, List.sum_cons, form, U, hn, hg, mul_assoc, mul_neg, u_neg h2]
        push_cast; ring

variable {y : ℕ} (hy : (y : ZMod p) ≠ 0) {T : List (ℤ × ℕ)} {W : ℤ}
  (hW : (T.map fun t => |t.1|).sum = W)
include hy hW

theorem mean_sound {v : ℤ} (h : mean p y T = some v) :
    |(av fun x : ZMod p => form (y : ZMod p) T x ^ 2) - v / 12| ≤ W ^ 2 / 2 ^ 25 := by
  obtain ⟨L, h1, h3, h4, h5⟩ := terms_spec h2 hy 0 T
  rw [mean, h1] at h
  have := wsum_sound (f := fun a : Pt × Pt => m2 p a.1 a.2) (D := 12) (ε := 1 / 2 ^ 25)
    (F := fun a (x : ZMod p) => U a.1.g x * U a.2.g x) h fun t ht v hv =>
    m2_sound h2 hK hv (mem_pairs (P := fun a => (a.g : ZMod p) ≠ 0) h3 t ht).1
  have e := fun x : ZMod p => sq_eq_pairs (fun a => U a.g x) L
  simp only [← e, h5, weight_pairs, h4, hW, pow_zero, mul_one] at this
  exact this.trans (le_of_eq (by push_cast; ring))

theorem cross_sound {δ : ℕ} {v : ℤ} (h : cross p y T δ = some v) :
    |(av fun x : ZMod p => form (y : ZMod p) T x ^ 2 * form (y : ZMod p) T (x * (y : ZMod p) ^ δ) ^ 2) - v / 720|
      ≤ W ^ 4 / 2 ^ 25 := by
  obtain ⟨L, h1, h3, h4, h5⟩ := terms_spec h2 hy 0 T
  obtain ⟨L', k1, k3, k4, k5⟩ := terms_spec h2 hy δ T
  rw [cross, h1, k1] at h
  have := wsum_sound (D := 720) (ε := ((pairs L').map fun t => |t.1|).sum * (1 / 2 ^ 25))
    (f := fun a : Pt × Pt => wsum (fun b : Pt × Pt => m4 p a.1 a.2 b.1 b.2) (pairs L'))
    (F := fun a (x : ZMod p) => ((pairs L').map fun b =>
      b.1 * (U a.1.g x * U a.2.g x * (U b.2.1.g x * U b.2.2.g x))).sum) h fun t ht v hv =>
    wsum_sound (D := 720) (ε := 1 / 2 ^ 25) (f := fun b : Pt × Pt => m4 p t.2.1 t.2.2 b.1 b.2)
      (F := fun b (x : ZMod p) => U t.2.1.g x * U t.2.2.g x * (U b.1.g x * U b.2.g x))
      hv fun s hs v hv =>
      have a := mem_pairs (P := fun a => (a.g : ZMod p) ≠ 0) h3 t ht
      m4_sound h2 hK hv a.1 a.2 (mem_pairs (P := fun a => (a.g : ZMod p) ≠ 0) k3 s hs).1
  have e := fun x : ZMod p => sq_eq_pairs (fun a => U a.g x) L
  have e' := fun x : ZMod p => sq_eq_pairs (fun a => U a.g x) L'
  have m (x : ZMod p) : ((pairs L).map fun a => a.1 * ((pairs L').map fun b =>
      b.1 * (U a.2.1.g x * U a.2.2.g x * (U b.2.1.g x * U b.2.2.g x))).sum).sum =
      form (y : ZMod p) T x ^ 2 * form (y : ZMod p) T (x * (y : ZMod p) ^ δ) ^ 2 := by
    have := h5 x
    rw [pow_zero, mul_one] at this
    rw [← this, ← k5, e, e', ← List.sum_map_mul_right]
    congr 2; funext a
    rw [mul_assoc, ← List.sum_map_mul_left (r := U a.2.1.g x * U a.2.2.g x)]
    congr 3; funext b; ring
  simp only [m, weight_pairs, h4, k4, hW] at this
  exact this.trans (le_of_eq (by push_cast; ring))

theorem crossSum_sound {lo n : ℕ} {v : ℤ} (h : crossSum p y T lo n = some v) :
    |(∑ i ∈ Finset.range n, av fun x : ZMod p =>
        form (y : ZMod p) T x ^ 2 * form (y : ZMod p) T (x * (y : ZMod p) ^ (lo + i)) ^ 2) - v / 720|
      ≤ n * W ^ 4 / 2 ^ 25 := by
  have := wsum_sound (F := fun δ (x : ZMod p) =>
    form (y : ZMod p) T x ^ 2 * form (y : ZMod p) T (x * (y : ZMod p) ^ δ) ^ 2) h
    fun t _ v hv => cross_sound h2 hK hy hW hv
  simp only [List.map_map, Function.comp_def, Int.cast_one, one_mul, abs_one, List.map_const',
    List.sum_replicate, List.range'_eq_map_range, List.length_range] at this
  rw [← av_sum]
  exact this.trans (le_of_eq (by simp; ring))

end Sylvanite.Live.Lift
