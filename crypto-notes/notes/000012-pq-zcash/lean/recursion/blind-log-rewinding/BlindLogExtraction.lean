import Mathlib
import BlindLogCores
/-! Links the cores of the extraction proof for blind logs to the extraction theorem. -/
open Finset Classical
set_option linter.deprecated false
namespace Blind

section ex
variable {D : Type} [Fintype D] (mu : D → ℝ)

theorem Ex_mono (h0 : ∀ d, 0 ≤ mu d) (L : ℕ) (f g : List D → ℝ) (h : ∀ l, f l ≤ g l) :
    Ex mu L f ≤ Ex mu L g := by
  induction L generalizing f g with
  | zero => exact h []
  | succ L ih =>
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih _ _ fun l => h _) (h0 d)

theorem Ex_const (h1 : ∑ d, mu d = 1) (L : ℕ) (c : ℝ) : Ex mu L (fun _ => c) = c := by
  have := Ex_add_const mu h1 L c (fun _ => 0)
  simpa [Ex_zero] using this

theorem Ex_add (L : ℕ) (f g : List D → ℝ) :
    Ex mu L (fun l => f l + g l) = Ex mu L f + Ex mu L g := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih => simp only [Ex, ih, mul_add, Finset.sum_add_distrib]

theorem Ex_sum {I : Type} [Fintype I] (w : I → ℝ) (L : ℕ) (f : I → List D → ℝ) :
    ∑ i, w i * Ex mu L (f i) = Ex mu L (fun l => ∑ i, w i * f i l) := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih =>
    simp only [Ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Ex_nonneg (h0 : ∀ d, 0 ≤ mu d) (L : ℕ) (f : List D → ℝ) (h : ∀ l, 0 ≤ f l) :
    0 ≤ Ex mu L f := by
  have := Ex_mono mu h0 L (fun _ => 0) f h
  rwa [Ex_zero] at this

/-! The general case. The prefix is kept newest first. -/
variable (New : List D → D → Prop) (c : D → ℝ)

noncomputable def pay (d : D) : List D → List D → ℝ
  | _, [] => 0
  | pre, h :: t => (if New pre d then c h else 0) + pay d (h :: pre) t

noncomputable def cnt : List D → List D → ℝ
  | _, [] => 0
  | pre, h :: t => (if New pre h then 1 else 0) + cnt (h :: pre) t

theorem pay_eq (h1 : ∑ d, mu d = 1) (L : ℕ) (pre : List D) :
    ∑ d, mu d * Ex mu L (pay New c d pre) = (∑ d, mu d * c d) * Ex mu L (cnt New pre) := by
  induction L generalizing pre with
  | zero => simp [Ex, pay, cnt]
  | succ L ih =>
    have a : ∀ d, Ex mu (L + 1) (pay New c d pre) = (if New pre d then 1 else 0) * (∑ h, mu h * c h)
        + ∑ h, mu h * Ex mu L (pay New c d (h :: pre)) := by
      intro d
      simp only [Ex, pay, Ex_add_const mu h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    have b : Ex mu (L + 1) (cnt New pre) = (∑ h, mu h * (if New pre h then 1 else 0))
        + ∑ h, mu h * Ex mu L (cnt New (h :: pre)) := by
      simp only [Ex, cnt, Ex_add_const mu h1, mul_add, Finset.sum_add_distrib]
    have e : ∑ d, mu d * ∑ h, mu h * Ex mu L (pay New c d (h :: pre))
        = (∑ d, mu d * c d) * ∑ h, mu h * Ex mu L (cnt New (h :: pre)) := by
      have e1 : ∑ d, mu d * ∑ h, mu h * Ex mu L (pay New c d (h :: pre))
          = ∑ h, mu h * ∑ d, mu d * Ex mu L (pay New c d (h :: pre)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => by ring
      rw [e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [ih]; ring
    rw [b, mul_add, ← e]
    simp only [a, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum (s := univ) (f := fun h => mu h * (if New pre h then (1 : ℝ) else 0))]
    exact Finset.sum_congr rfl fun d _ => by ring

/-- After a new draw no later draw is new. -/
def Once : Prop := ∀ pre d, New pre d → ∀ ext d', ¬ New (ext ++ d :: pre) d'

omit [Fintype D] in
theorem cnt_zero (pre l : List D) (h : ∀ ext d', ¬ New (ext ++ pre) d') : cnt New pre l = 0 := by
  induction l generalizing pre with
  | nil => rfl
  | cons a t ih =>
    have h0 : ¬ New pre a := h [] a
    have := ih (a :: pre) fun ext d' => by simpa using h (ext ++ [a]) d'
    simp [cnt, h0, this]

omit [Fintype D] in
theorem cnt_once (ho : Once New) (pre l : List D) : cnt New pre l ≤ 1 := by
  induction l generalizing pre with
  | nil => simp [cnt]
  | cons a t ih =>
    by_cases h : New pre a
    · simp [cnt, h, cnt_zero New (a :: pre) t (ho pre a h)]
    · simpa [cnt, h] using ih (a :: pre)

theorem pay_once (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (hc : ∀ d, 0 ≤ c d) (ho : Once New)
    (L : ℕ) : ∑ d, mu d * Ex mu L (pay New c d []) ≤ ∑ d, mu d * c d := by
  rw [pay_eq mu New c h1]
  have a : Ex mu L (cnt New []) ≤ 1 := by
    have := Ex_mono mu h0 L _ (fun _ => 1) (cnt_once New ho [])
    rwa [Ex_const mu h1] at this
  have C0 : 0 ≤ ∑ d, mu d * c d := Finset.sum_nonneg fun d _ => mul_nonneg (h0 d) (hc d)
  nlinarith
end ex

/-! One line of the reading procedure. A draw has a place, may vote, and its votes have errors (0 = true). -/
section line
variable {D K : Type} [Fintype D] [Fintype K] [Field K] (mu : D → ℝ) (vote : D → Prop) (pl : D → K)
  (errs : D → Finset K)

def tru (d : D) : Prop := vote d ∧ 0 ∈ errs d

/-- 1 if one of the first k voting draws meets S or an earlier voting place. -/
noncomputable def rep : ℕ → Finset K → List D → ℝ
  | _, _, [] => 0
  | 0, _, _ :: _ => 0
  | k + 1, S, d :: l =>
    if vote d then (if pl d ∈ S then 1 else rep k (insert (pl d) S) l) else rep (k + 1) S l

def Pair (i : ℕ) (V : Finset (K × K)) (x : K) : Prop :=
  ∃ p ∈ V ×ˢ V, p.1.1 ≠ p.2.1 ∧ p.1.2 * (p.2.1 - x) ^ i = p.2.2 * (p.1.1 - x) ^ i

noncomputable def mass (E : D → Prop) : ℝ := ∑ d, if E d then mu d else 0

omit [Field K] [Fintype K] in
theorem mass_places (iK : ℝ) (hpl : ∀ x, mass mu (fun d => pl d = x) ≤ iK) (S : Finset K) :
    mass mu (fun d => pl d ∈ S) ≤ S.card * iK := by
  have : mass mu (fun d => pl d ∈ S) = ∑ x ∈ S, mass mu (fun d => pl d = x) := by
    unfold mass
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by simp
  rw [this]
  simpa using Finset.sum_le_card_nsmul S _ iK fun x _ => hpl x

omit [Field K] [Fintype K] in
theorem rep_bound (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (iK : ℝ) (hi : 0 ≤ iK)
    (hpl : ∀ x, mass mu (fun d => pl d = x) ≤ iK) (L k : ℕ) (S : Finset K) :
    mass mu vote * Ex mu L (rep vote pl k S) ≤ (k * S.card + k * (k - 1) / 2 : ℝ) * iK := by
  set m := mass mu vote with hm
  have m0 : 0 ≤ m := Finset.sum_nonneg fun d _ => by split_ifs <;> simp [h0 d]
  have nn : ∀ (k s : ℕ), (0 : ℝ) ≤ (k * s + k * (k - 1) / 2 : ℝ) * iK := by
    intro k s
    refine mul_nonneg ?_ hi
    cases k with
    | zero => simp
    | succ k => push_cast; have : (0:ℝ) ≤ k := Nat.cast_nonneg k
                have : (0:ℝ) ≤ s := Nat.cast_nonneg s
                nlinarith
  induction L generalizing k S with
  | zero =>
    have z := nn k S.card
    have e : Ex mu 0 (rep vote pl k S) = 0 := by cases k <;> simp [Ex, rep]
    rw [e, mul_zero]; exact z
  | succ L ih =>
    cases k with
    | zero => simp [Ex, rep, Ex_zero]
    | succ k =>
      set b1 : ℝ := (((k + 1 : ℕ) : ℝ) * S.card + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * iK
        with hb1
      set b0 : ℝ := ((k : ℝ) * ((S.card + 1 : ℕ) : ℝ) + k * (k - 1) / 2) * iK with hb0
      have key : ∀ d, m * (mu d * Ex mu L (fun l => rep vote pl (k + 1) S (d :: l)))
          ≤ mu d * b1 + (if vote d then mu d else 0) * (b0 - b1)
            + (if pl d ∈ S then mu d else 0) * m := by
        intro d
        have p0 := h0 d
        have z0 : 0 ≤ b0 := nn k _
        by_cases hv : vote d <;> by_cases hs : pl d ∈ S <;>
          simp only [rep, hv, hs, ite_true, ite_false]
        · rw [Ex_const mu h1]; nlinarith [mul_nonneg p0 z0]
        · have := ih k (insert (pl d) S)
          rw [Finset.card_insert_of_notMem hs] at this
          have := mul_le_mul_of_nonneg_left this p0
          nlinarith
        · have := mul_le_mul_of_nonneg_left (ih (k + 1) S) p0
          nlinarith [mul_nonneg p0 m0]
        · have := mul_le_mul_of_nonneg_left (ih (k + 1) S) p0
          nlinarith
      have s := Finset.sum_le_sum fun d (_ : d ∈ univ) => key d
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, h1] at s
      have t := mul_le_mul_of_nonneg_right (mass_places mu pl iK hpl S) m0
      have u : b0 - b1 + S.card * iK = 0 := by rw [hb0, hb1]; push_cast; ring
      have s' : m * Ex mu (L + 1) (rep vote pl (k + 1) S)
          ≤ 1 * b1 + m * (b0 - b1) + mass mu (fun d => pl d ∈ S) * m := by
        have e : mass mu (fun d => pl d ∈ S) = ∑ d, if pl d ∈ S then mu d else 0 :=
          Finset.sum_congr rfl fun d _ => by simp
        rw [e]; exact s
      have : m * (b0 - b1) + S.card * iK * m = 0 := by linear_combination m * u
      linarith

end line

/-! Forks: on the event thr, context, run and tape are independent, the tape iid with the law of
the run. -/
structure Fork {R : Type} [Fintype R] (pr : R → ℝ) (Z D : Type) [Fintype Z] [Fintype D] (L : ℕ) where
  thr : R → Prop
  ctx : R → Z
  run : R → D
  tape : R → List D
  q : ℝ
  nu : Z → ℝ
  mu : D → ℝ
  q0 : 0 ≤ q
  nu0 : ∀ z, 0 ≤ nu z
  nu1 : ∑ z, nu z = 1
  mu0 : ∀ d, 0 ≤ mu d
  mu1 : ∑ d, mu d = 1
  law : ∀ f : Z → D → List D → ℝ,
    ∑ r, pr r * (if thr r then f (ctx r) (run r) (tape r) else 0)
      = q * ∑ z, nu z * ∑ d, mu d * Ex mu L (f z d)

section fork
variable {R Z D : Type} [Fintype R] [Fintype Z] [Fintype D] {pr : R → ℝ} {L : ℕ}

noncomputable def Fork.on (F : Fork pr Z D L) (f : Z → D → List D → ℝ) (r : R) : ℝ :=
  if F.thr r then f (F.ctx r) (F.run r) (F.tape r) else 0

theorem Fork.le (F : Fork pr Z D L) (f : Z → D → List D → ℝ) (b : ℝ)
    (h : ∀ z, ∑ d, F.mu d * Ex F.mu L (f z d) ≤ b) : ∑ r, pr r * F.on f r ≤ F.q * b := by
  unfold Fork.on
  rw [F.law]
  refine mul_le_mul_of_nonneg_left ?_ F.q0
  calc _ ≤ ∑ z, F.nu z * b :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (F.nu0 z)
    _ = b := by rw [← Finset.sum_mul, F.nu1, one_mul]

theorem Fork.mean (F : Fork pr Z D L) (g : D → ℝ) :
    F.q * ∑ d, F.mu d * g d = ∑ r, pr r * (if F.thr r then g (F.run r) else 0) := by
  rw [F.law (fun _ d _ => g d)]
  simp only [Ex_const F.mu F.mu1, ← Finset.sum_mul, F.nu1, one_mul]

theorem sum_swap {C : Type} [Fintype C] (g : C → R → ℝ) :
    ∑ r, pr r * ∑ c, g c r = ∑ c, ∑ r, pr r * g c r := by
  simp only [Finset.mul_sum]; exact Finset.sum_comm

theorem Pr_le (hp : ∀ r, 0 ≤ pr r) (E : R → Prop) (g : R → ℝ) (g0 : ∀ r, 0 ≤ g r)
    (h : ∀ r, E r → 1 ≤ g r) : Pr pr E ≤ ∑ r, pr r * g r := by
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hp r)
  split_ifs with e
  · exact h r e
  · exact g0 r

theorem Pr_ex (hp : ∀ r, 0 ≤ pr r) {C : Type} [Fintype C] (E : R → Prop) (g : C → R → ℝ)
    (g0 : ∀ c r, 0 ≤ g c r) (h : ∀ r, E r → ∃ c, 1 ≤ g c r) :
    Pr pr E ≤ ∑ c, ∑ r, pr r * g c r := by
  rw [← sum_swap]
  refine Pr_le hp E _ (fun r => Finset.sum_nonneg fun c _ => g0 c r) fun r e => ?_
  obtain ⟨c, hc⟩ := h r e
  exact hc.trans (Finset.single_le_sum (f := fun c => g c r) (fun c _ => g0 c r) (mem_univ c))

omit [Fintype D] in
theorem paid_nonneg (tr : D → Prop) (k : ℕ) (l : List D) : 0 ≤ paid tr k l := by
  induction l generalizing k with
  | nil => cases k <;> simp [paid]
  | cons d l ih =>
    cases k with
    | zero => simp [paid]
    | succ k =>
      have := ih k; have := ih (k + 1)
      simp only [paid]; split_ifs <;> linarith

/-- Draws a true run pays on a line. -/
noncomputable def ideal (tr : Z → D → Prop) (z : Z) (d : D) (l : List D) : ℝ :=
  if tr z d then paid (tr z) 2 l else 0

theorem ideal_le {C : Type} [Fintype C] (F : C → Fork pr Z D L) (tr : C → Z → D → Prop) :
    ∑ r, pr r * ∑ c, (F c).on (ideal (tr c)) r ≤ 2 * ∑ c, (F c).q := by
  rw [sum_swap, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_comm]
  refine (F c).le _ 2 fun z => le_trans (le_of_eq ?_) (two_draws (F c).mu (tr c z) (F c).mu0 (F c).mu1 L)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases t : tr c z d
  · have : ideal (tr c) z d = paid (tr c z) 2 := by funext l; simp [ideal, t]
    simp [this, t]
  · have : ideal (tr c) z d = fun _ => 0 := by funext l; simp [ideal, t]
    simp [this, t, Ex_zero]

/-- The probability of a bad challenge. -/
theorem bad_le (hp : ∀ r, 0 ≤ pr r) {A : Type} [Fintype A] (H : A → Fork pr Z D L)
    (bad : A → Z → D → Prop) (eps : A → ℝ) (hb : ∀ a z, mass (H a).mu (bad a z) ≤ eps a) :
    Pr pr (fun r => ∃ a, (H a).thr r ∧ bad a ((H a).ctx r) ((H a).run r))
      ≤ ∑ a, (H a).q * eps a := by
  refine (Pr_ex hp _ (fun a => (H a).on fun z d _ => if bad a z d then 1 else 0) ?_ ?_).trans ?_
  · intro a r; simp only [Fork.on]; split_ifs <;> simp
  · rintro r ⟨a, t, b⟩; exact ⟨a, by simp [Fork.on, t, b]⟩
  · refine Finset.sum_le_sum fun a _ => (H a).le _ _ fun z => le_trans (le_of_eq ?_) (hb a z)
    unfold mass
    exact Finset.sum_congr rfl fun d _ => by rw [Ex_const _ (H a).mu1]; simp

/-- The jobs of the finder: a probe costs T, plus Ext if it holds the job. -/
noncomputable def probe (T : ℝ) (held : D → Prop) (dr : D → ℝ) (d : D) : ℝ :=
  T + (if held d then T * dr d else 0)

theorem jobs_le {A : Type} [Fintype A] (G : A → Fork pr Z D L) (New : A → Z → List D → D → Prop)
    (ho : ∀ a z, Once (New a z)) (held : A → D → Prop) (dr : D → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ d, 0 ≤ dr d) :
    ∑ r, pr r * ∑ a, (G a).on (fun z d l => pay (New a z) (probe T (held a) dr) d [] l) r
      ≤ T * ∑ a, (G a).q + ∑ a, ∑ r, pr r *
        (if (G a).thr r ∧ held a ((G a).run r) then T * dr ((G a).run r) else 0) := by
  rw [sum_swap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have c0 : ∀ d, 0 ≤ probe T (held a) dr d := fun d => by
    have := hd d
    unfold probe; split_ifs <;> positivity
  refine ((G a).le _ _ fun z => pay_once _ _ _ (G a).mu0 (G a).mu1 c0 (ho a z) L).trans (le_of_eq ?_)
  have m := (G a).mean fun d => if held a d then T * dr d else 0
  simp only [probe, mul_add (( G a).mu _), Finset.sum_add_distrib, ← Finset.sum_mul, (G a).mu1]
  rw [mul_add, m, one_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases t : (G a).thr r <;> simp [t]

theorem held_mass (hp : ∀ r, 0 ≤ pr r) (h1 : ∑ r, pr r = 1) {C : Type} [Fintype C]
    (F : C → Fork pr Z D L) (g : C → D → ℝ) (M : ℝ)
    (hM : ∀ r, ∑ c, (if (F c).thr r then g c ((F c).run r) else 0) ≤ M) :
    ∑ c, (F c).q * ∑ d, (F c).mu d * g c d ≤ M := by
  simp only [Fork.mean]
  rw [← sum_swap]
  calc _ ≤ ∑ r, pr r * M := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hM r) (hp r)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]
end fork

/-! The reading procedure on one line, votes counted with multiplicity
(nv d of them, errors in errs d), the line is erased past nu votes. A vote is the true entry plus
err / (place - x0) ^ i (vote1-3), so votes are compared by these offsets. -/
section proc
variable {D K : Type} [Field K] (nv : D → ℕ) (pl : D → K) (errs : D → Finset K) (i : ℕ) (x0 : K)

def votes (d : D) : Prop := nv d ≠ 0
noncomputable def prs (d : D) : Finset (K × K) := (errs d).image fun e => (pl d, e)
def Meet (P : Finset (K × K)) (d : D) (e : K) : Prop :=
  e ∈ errs d ∧ ∃ p ∈ P, e / (pl d - x0) ^ i = p.2 / (p.1 - x0) ^ i

/-- The line is erased, or may return a wrong element. An exhausted tape is the cap B. -/
def endsBad : ℕ → Finset K → Finset (K × K) → List D → Prop
  | _, _, _, [] => False
  | k, S, P, d :: l =>
    if nv d = 0 then endsBad k S P l
    else if k < nv d ∨ pl d ∈ S then True
    else if ∃ e, Meet pl errs i x0 P d e then ∃ e, Meet pl errs i x0 P d e ∧ e ≠ 0
    else endsBad (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P) l

/-- Draws made. -/
noncomputable def steps : ℕ → Finset K → Finset (K × K) → List D → ℝ
  | _, _, _, [] => 0
  | k, S, P, d :: l =>
    1 + if nv d = 0 then steps k S P l
    else if k < nv d ∨ pl d ∈ S then 0
    else if ∃ e, Meet pl errs i x0 P d e then 0
    else steps (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P) l

/-- Votes inside the budget. -/
noncomputable def bv : ℕ → List D → Finset (K × K)
  | _, [] => ∅
  | k, d :: l => if nv d = 0 then bv k l else if k < nv d then ∅ else prs pl errs d ∪ bv (k - nv d) l

omit [Field K] in
theorem bv_card (hc : ∀ d, (errs d).card ≤ nv d) (k : ℕ) (l : List D) :
    (bv nv pl errs k l).card ≤ k := by
  induction l generalizing k with
  | nil => simp [bv]
  | cons d l ih =>
    simp only [bv]
    split_ifs with a b
    · exact ih k
    · simp
    · have := Finset.card_union_le (prs pl errs d) (bv nv pl errs (k - nv d) l)
      have c : (prs pl errs d).card ≤ nv d := Finset.card_image_le.trans (hc d)
      have := ih (k - nv d)
      omega

theorem meet_zero (P : Finset (K × K)) (d : D) (h : ∃ p ∈ P, p.2 = 0) (t : 0 ∈ errs d) :
    Meet pl errs i x0 P d 0 := by
  obtain ⟨p, hp, z⟩ := h
  exact ⟨t, p, hp, by simp [z]⟩

theorem steps_le (j k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D)
    (hj : j = 1 ∨ (j = 0 ∧ ∃ p ∈ P, p.2 = 0)) :
    steps nv pl errs i x0 k S P l ≤ paid (tru (votes nv) errs) (j + 1) l := by
  induction l generalizing j k S P with
  | nil => simp [steps, paid]
  | cons d l ih =>
    have n1 := paid_nonneg (tru (votes nv) errs) j l
    have n2 := paid_nonneg (tru (votes nv) errs) (j + 1) l
    simp only [steps, paid]
    by_cases t : tru (votes nv) errs d
    · have a : ¬ nv d = 0 := t.1
      simp only [t, a, ite_true, ite_false]
      split_ifs with b c
      · linarith
      · linarith
      · rcases hj with rfl | ⟨_, h⟩
        · have := ih 0 (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P) (Or.inr ⟨rfl, (pl d, 0),
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, t.2, rfl⟩), rfl⟩)
          simpa using this
        · exact absurd ⟨0, meet_zero pl errs i x0 P d h t.2⟩ c
    · simp only [t, ite_false]
      split_ifs with a b c
      · have := ih j k S P hj; linarith
      · linarith
      · linarith
      · have := ih j (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P)
          (hj.imp id fun h => ⟨h.1, h.2.imp fun p q => ⟨Finset.mem_union_right _ q.1, q.2⟩⟩)
        linarith

theorem paidC_nonneg (tr : D → Prop) (c : D → ℝ) (hc : ∀ d, 0 ≤ c d) (k : ℕ) (l : List D) :
    0 ≤ paidC tr c k l := by
  induction l generalizing k with
  | nil => cases k <;> simp [paidC]
  | cons d l ih =>
    cases k with
    | zero => simp [paidC]
    | succ k =>
      have := ih k; have := ih (k + 1); have := hc d
      simp only [paidC]; split_ifs <;> linarith

noncomputable def nz (P : Finset (K × K)) : Finset (K × K) := P.filter fun p => p.2 ≠ 0

theorem endsBad_cases (j k k' : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D)
    (hj : j = 1 ∨ (j = 0 ∧ ∃ p ∈ P, p.2 = 0)) (hk : k ≤ k') (h0 : x0 ∈ S)
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.1 ≠ x0) (h : endsBad nv pl errs i x0 k S P l) :
    Pair i (nz (bv nv pl errs k l ∪ P)) x0 ∨ 1 ≤ rep (votes nv) pl k' S l
      ∨ (k : ℝ) + 1 ≤ paidC (tru (votes nv) errs) (fun d => (nv d : ℝ)) (j + 1) l := by
  induction l generalizing j k k' S P with
  | nil => exact absurd h (by simp [endsBad])
  | cons d l ih =>
    have n1 := paidC_nonneg (tru (votes nv) errs) (fun d => (nv d : ℝ)) (fun _ => by positivity) j l
    have n2 := paidC_nonneg (tru (votes nv) errs) (fun d => (nv d : ℝ)) (fun _ => by positivity)
      (j + 1) l
    simp only [endsBad] at h
    by_cases a : nv d = 0
    · have v : ¬ votes nv d := fun q => q a
      have t : ¬ tru (votes nv) errs d := fun q => v q.1
      rw [if_pos a] at h
      rcases ih j k k' S P hj hk h0 hP h with q | q | q
      · left; simpa only [bv, a, ite_true] using q
      · right; left
        cases k' with
        | zero => cases l <;> simp [rep] at q <;> linarith
        | succ k' => simpa only [rep, v, ite_false] using q
      · right; right; simp only [paidC, t, ite_false, a]; simpa using q
    · have v : votes nv d := a
      rw [if_neg a] at h
      by_cases b : k < nv d
      · right; right
        have : (k : ℝ) + 1 ≤ nv d := by exact_mod_cast b
        simp only [paidC]; split_ifs <;> linarith
      obtain ⟨k', rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
      by_cases s : pl d ∈ S
      · right; left; simp [rep, v, s]
      rw [if_neg (by simp [b, s])] at h
      have dx : pl d ≠ x0 := fun q => s (q ▸ h0)
      have eb : bv nv pl errs k (d :: l) = prs pl errs d ∪ bv nv pl errs (k - nv d) l := by
        simp only [bv, a, b, ite_false]
      by_cases c : ∃ e, Meet pl errs i x0 P d e
      · rw [if_pos c] at h
        obtain ⟨e, ⟨he, p, hp, q⟩, e0⟩ := h
        have d1 : (pl d - x0) ^ i ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 dx)
        have d2 : (p.1 - x0) ^ i ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hP p hp).2)
        rw [div_eq_div_iff d1 d2] at q
        have p0 : p.2 ≠ 0 := by
          intro z; rw [z, zero_mul] at q; exact mul_ne_zero e0 d2 q
        left
        refine ⟨((pl d, e), p), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨?_, e0⟩,
          Finset.mem_filter.2 ⟨Finset.mem_union_right _ hp, p0⟩⟩, fun z => s ?_, q⟩
        · rw [eb]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
        · have z' : pl d = p.1 := z
          rw [z']; exact (hP p hp).1
      · rw [if_neg c] at h
        have hP' : ∀ p ∈ prs pl errs d ∪ P, p.1 ∈ insert (pl d) S ∧ p.1 ≠ x0 := by
          intro p hp
          rcases Finset.mem_union.1 hp with q | q
          · obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 q
            exact ⟨Finset.mem_insert_self _ _, dx⟩
          · exact ⟨Finset.mem_insert_of_mem (hP p q).1, (hP p q).2⟩
        have ck : ((k - nv d : ℕ) : ℝ) = k - nv d := Nat.cast_sub (by omega)
        have eu : bv nv pl errs (k - nv d) l ∪ (prs pl errs d ∪ P)
            = bv nv pl errs k (d :: l) ∪ P := by
          rw [eb, ← Finset.union_assoc, Finset.union_comm (bv nv pl errs (k - nv d) l)]
        by_cases t : tru (votes nv) errs d
        · rcases hj with rfl | ⟨_, g⟩
          · rcases ih 0 (k - nv d) k' _ _ (Or.inr ⟨rfl, (pl d, 0), Finset.mem_union_left _
              (Finset.mem_image.2 ⟨0, t.2, rfl⟩), rfl⟩) (by omega) (Finset.mem_insert_of_mem h0) hP' h
              with q | q | q
            · left; rw [← eu]; exact q
            · right; left; simpa only [rep, v, s, ite_true, ite_false] using q
            · right; right; simp only [paidC, t, ite_true]; rw [ck] at q
              simp only [zero_add] at q; linarith
          · exact absurd ⟨0, meet_zero pl errs i x0 P d g t.2⟩ c
        · rcases ih j (k - nv d) k' _ _
            (hj.imp id fun h => ⟨h.1, h.2.imp fun p q => ⟨Finset.mem_union_right _ q.1, q.2⟩⟩)
            (by omega) (Finset.mem_insert_of_mem h0) hP' h with q | q | q
          · left; rw [← eu]; exact q
          · right; left; simpa only [rep, v, s, ite_true, ite_false] using q
          · right; right; simp only [paidC, t, ite_false]; rw [ck] at q; linarith

/-- The line may return a wrong element. -/
def endsWrong : ℕ → Finset K → Finset (K × K) → List D → Prop
  | _, _, _, [] => False
  | k, S, P, d :: l =>
    if nv d = 0 then endsWrong k S P l
    else if k < nv d ∨ pl d ∈ S then False
    else if ∃ e, Meet pl errs i x0 P d e then ∃ e, Meet pl errs i x0 P d e ∧ e ≠ 0
    else endsWrong (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P) l

theorem wrong_bad (k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D)
    (h : endsWrong nv pl errs i x0 k S P l) : endsBad nv pl errs i x0 k S P l := by
  induction l generalizing k S P with
  | nil => exact h
  | cons d l ih =>
    simp only [endsBad, endsWrong] at h ⊢
    split_ifs at h ⊢
    exacts [ih _ _ _ h, h, ih _ _ _ h]

theorem wrong_pair (k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D) (h0 : x0 ∈ S)
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.1 ≠ x0) (h : endsWrong nv pl errs i x0 k S P l) :
    Pair i (nz (bv nv pl errs k l ∪ P)) x0 := by
  induction l generalizing k S P with
  | nil => exact absurd h (by simp [endsWrong])
  | cons d l ih =>
    simp only [endsWrong] at h
    by_cases a : nv d = 0
    · rw [if_pos a] at h
      simpa only [bv, a, ite_true] using ih k S P h0 hP h
    rw [if_neg a] at h
    by_cases bs : k < nv d ∨ pl d ∈ S
    · rw [if_pos bs] at h; exact h.elim
    rw [if_neg bs] at h
    have b : ¬ k < nv d := fun q => bs (Or.inl q)
    have s : pl d ∉ S := fun q => bs (Or.inr q)
    have dx : pl d ≠ x0 := fun q => s (q ▸ h0)
    have eb : bv nv pl errs k (d :: l) = prs pl errs d ∪ bv nv pl errs (k - nv d) l := by
      simp only [bv, a, b, ite_false]
    by_cases c : ∃ e, Meet pl errs i x0 P d e
    · rw [if_pos c] at h
      obtain ⟨e, ⟨he, p, hp, q⟩, e0⟩ := h
      have d1 : (pl d - x0) ^ i ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 dx)
      have d2 : (p.1 - x0) ^ i ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hP p hp).2)
      rw [div_eq_div_iff d1 d2] at q
      have p0 : p.2 ≠ 0 := by
        intro z; rw [z, zero_mul] at q; exact mul_ne_zero e0 d2 q
      refine ⟨((pl d, e), p), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨?_, e0⟩,
        Finset.mem_filter.2 ⟨Finset.mem_union_right _ hp, p0⟩⟩, fun z => s ?_, q⟩
      · rw [eb]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
      · have z' : pl d = p.1 := z
        rw [z']; exact (hP p hp).1
    · rw [if_neg c] at h
      have eu : bv nv pl errs (k - nv d) l ∪ (prs pl errs d ∪ P)
          = bv nv pl errs k (d :: l) ∪ P := by
        rw [eb, ← Finset.union_assoc, Finset.union_comm (bv nv pl errs (k - nv d) l)]
      rw [← eu]
      refine ih _ _ _ (Finset.mem_insert_of_mem h0) (fun p hp => ?_) h
      rcases Finset.mem_union.1 hp with q | q
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 q
        exact ⟨Finset.mem_insert_self _ _, dx⟩
      · exact ⟨Finset.mem_insert_of_mem (hP p q).1, (hP p q).2⟩
end proc

theorem half_places {K : Type} [Field K] [Fintype K] [CharP K 2] (i : ℕ) (hi : i = 1 ∨ i = 2)
    (V : Finset (K × K)) (hV : ∀ p ∈ V, p.2 ≠ 0) :
    2 * (univ.filter fun x => Pair i V x).card ≤ V.card ^ 2 := by
  induction V using Finset.induction_on with
  | empty => simp [Pair]
  | insert a V ha ih =>
    have a0 := hV a (Finset.mem_insert_self _ _)
    have i1 := ih fun p hp => hV p (Finset.mem_insert_of_mem hp)
    have sub : (univ.filter fun x => Pair i (insert a V) x) ⊆ (univ.filter fun x => Pair i V x) ∪
        V.biUnion fun p => univ.filter fun x : K =>
          a.1 ≠ p.1 ∧ a.2 * (p.1 - x) ^ i = p.2 * (a.1 - x) ^ i := by
      intro x hx
      obtain ⟨⟨p, q⟩, hp, n, e⟩ := (Finset.mem_filter.1 hx).2
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rcases Finset.mem_insert.1 h1 with u | u <;> rcases Finset.mem_insert.1 h2 with v | v
      · exact absurd (congrArg Prod.fst (u.trans v.symm)) n
      · have u' : p = a := u
        subst u'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨q, v, Finset.mem_filter.2 ⟨mem_univ _, n, e⟩⟩)
      · have v' : q = a := v
        subst v'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, u, Finset.mem_filter.2 ⟨mem_univ _, Ne.symm n, e.symm⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨mem_univ _, (p, q), Finset.mem_product.2 ⟨u, v⟩, n, e⟩)
    have c2 : (V.biUnion fun p => univ.filter fun x : K =>
          a.1 ≠ p.1 ∧ a.2 * (p.1 - x) ^ i = p.2 * (a.1 - x) ^ i).card ≤ V.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _p ∈ V, 1 := by
            refine Finset.sum_le_sum fun p _ => Finset.card_le_one.2 fun x hx x' hx' => ?_
            have s := (Finset.mem_filter.1 hx).2
            have s' := (Finset.mem_filter.1 hx').2
            rcases hi with rfl | rfl
            · exact one_place1 _ _ _ _ _ _ a0 s.1 (by simpa using s.2) (by simpa using s'.2)
            · exact one_place2 _ _ _ _ _ _ a0 s.1 s.2 s'.2
        _ = V.card := by simp
    have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

section miss
variable {D K : Type} [Fintype D] [Fintype K] [Field K] [CharP K 2] (mu : D → ℝ) (nv : D → ℕ)
  (pl : D → K) (errs : D → Finset K)

omit [Fintype D] [Fintype K] [Field K] [CharP K 2] in
theorem rep_nonneg (vote : D → Prop) (k : ℕ) (S : Finset K) (l : List D) :
    0 ≤ rep vote pl k S l := by
  induction l generalizing k S with
  | nil => cases k <;> simp [rep]
  | cons d l ih =>
    cases k with
    | zero => simp [rep]
    | succ k => simp only [rep]; split_ifs; exacts [zero_le_one, ih _ _, ih _ _]

omit [Fintype K] [Field K] [CharP K 2] in
theorem Ex_div (L : ℕ) (f : List D → ℝ) (a : ℝ) : Ex mu L (fun l => f l / a) = Ex mu L f / a := by
  have := Ex_sum mu (I := Unit) (fun _ => a⁻¹) L (fun _ => f)
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  simp only [div_eq_inv_mul]; exact this.symm

/-- The run is true and its line ends badly. -/
def missed1 (i nu : ℕ) (d : D) (l : List D) : Prop :=
  tru (votes nv) errs d ∧ endsBad nv pl errs i (pl d) nu {pl d} ∅ l

theorem pair_mass (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (iK : ℝ) (hi : 0 ≤ iK)
    (hpl : ∀ x, mass mu (fun d => pl d = x) ≤ iK) (hc : ∀ d, (errs d).card ≤ nv d)
    (i : ℕ) (hi' : i = 1 ∨ i = 2) (nu L : ℕ) : ∑ d, mu d * Ex mu L
      (fun l => if Pair i (nz (bv nv pl errs nu l ∪ ∅)) (pl d) then 1 else 0)
      ≤ (nu : ℝ) ^ 2 / 2 * iK := by
  rw [Ex_sum, ← Ex_const mu h1 L ((nu : ℝ) ^ 2 / 2 * iK)]
  refine Ex_mono mu h0 L _ _ fun l => ?_
  set V := nz (bv nv pl errs nu l ∪ ∅) with hV
  have cV : V.card ≤ nu := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.union_empty]; exact bv_card nv pl errs hc nu l
  have c1 := half_places i hi' V (fun p hp => (Finset.mem_filter.1 hp).2)
  have c2' : 2 * ((univ.filter fun x => Pair i V x).card : ℝ) ≤ (nu : ℝ) ^ 2 := by
    exact_mod_cast c1.trans (Nat.pow_le_pow_left cV 2)
  have c2 : ((univ.filter fun x => Pair i V x).card : ℝ) ≤ (nu : ℝ) ^ 2 / 2 := by linarith
  have c3 := mass_places mu pl iK hpl (univ.filter fun x => Pair i V x)
  refine le_trans (le_of_eq ?_) (c3.trans (mul_le_mul_of_nonneg_right c2 hi))
  unfold mass
  exact Finset.sum_congr rfl fun d _ => by simp

theorem wrong_line (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (iK : ℝ) (hi : 0 ≤ iK)
    (hpl : ∀ x, mass mu (fun d => pl d = x) ≤ iK) (hc : ∀ d, (errs d).card ≤ nv d)
    (i : ℕ) (hi' : i = 1 ∨ i = 2) (nu L : ℕ) : ∑ d, mu d * Ex mu L
      (fun l => if endsWrong nv pl errs i (pl d) nu {pl d} ∅ l then 1 else 0)
      ≤ (nu : ℝ) ^ 2 / 2 * iK := by
  refine le_trans (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (Ex_mono mu h0 L _ _ fun l => ?_) (h0 d)) (pair_mass mu nv pl errs h0 h1 iK hi hpl hc i hi' nu L)
  by_cases e : endsWrong nv pl errs i (pl d) nu {pl d} ∅ l
  · rw [if_pos e, if_pos (wrong_pair nv pl errs i (pl d) nu {pl d} ∅ l
      (Finset.mem_singleton_self _) (by simp) e)]
  · rw [if_neg e]; split_ifs <;> simp

/-- Misses on one line. -/
theorem miss_line (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (iK : ℝ) (hi : 0 ≤ iK)
    (hpl : ∀ x, mass mu (fun d => pl d = x) ≤ iK) (hc : ∀ d, (errs d).card ≤ nv d)
    (i : ℕ) (hi' : i = 1 ∨ i = 2) (nu L : ℕ) :
    ∑ d, mu d * Ex mu L (fun l => if missed1 nv pl errs i nu d l then 1 else 0)
      ≤ 3 / 2 * (nu : ℝ) ^ 2 * iK + 2 / (nu + 1) * ∑ d, mu d * nv d := by
  set m := mass mu (votes nv) with hm
  set m1 := mass mu (tru (votes nv) errs) with hm1
  have w0 : ∀ d, 0 ≤ (if tru (votes nv) errs d then mu d else 0) := fun d => by
    split_ifs <;> simp [h0 d]
  have a0 : 0 ≤ m1 := Finset.sum_nonneg fun d _ => w0 d
  have a1 : m1 ≤ m := Finset.sum_le_sum fun d _ => by
    by_cases t : tru (votes nv) errs d
    · simp [t, t.1]
    · simp only [t, ite_false]; split_ifs <;> simp [h0 d]
  have m0 : 0 ≤ m := a0.trans a1
  have x1 : m1 / m ≤ 1 := div_le_one_of_le₀ a1 m0
  set b : ℝ := (nu : ℝ) ^ 2 * iK with hb
  have b0 : 0 ≤ b := by positivity
  have A := pair_mass mu nv pl errs h0 h1 iK hi hpl hc i hi' nu L
  have B : ∀ d, (if tru (votes nv) errs d then mu d else 0) * Ex mu L (rep (votes nv) pl nu {pl d})
      ≤ (if tru (votes nv) errs d then mu d else 0) * (b / m) := by
    intro d
    by_cases z : m = 0
    · have : (if tru (votes nv) errs d then mu d else 0) = 0 := by
        have q : m1 = 0 := le_antisymm (z ▸ a1) a0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => w0 d)).1 q d (Finset.mem_univ d)
      simp [this]
    · refine mul_le_mul_of_nonneg_left ?_ (w0 d)
      rw [le_div_iff₀ (lt_of_le_of_ne m0 (Ne.symm z)), mul_comm]
      refine (rep_bound mu _ pl h0 h1 iK hi hpl L nu {pl d}).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hi
      have : (nu : ℝ) ≤ (nu : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero nu
      simp only [Finset.card_singleton]; push_cast; nlinarith
  have C := exchange_cost mu (tru (votes nv) errs) (fun d => (nv d : ℝ)) h0 h1
    (fun _ => by positivity) L 2
  have np : (0 : ℝ) < nu + 1 := by positivity
  have split : ∀ d, mu d * Ex mu L (fun l => if missed1 nv pl errs i nu d l then 1 else 0)
      ≤ mu d * Ex mu L (fun l => if Pair i (nz (bv nv pl errs nu l ∪ ∅)) (pl d) then 1 else 0)
        + (if tru (votes nv) errs d then mu d else 0) * Ex mu L (rep (votes nv) pl nu {pl d})
        + (if tru (votes nv) errs d then mu d else 0)
          * (Ex mu L (paidC (tru (votes nv) errs) (fun d => (nv d : ℝ)) 2) / (nu + 1)) := by
    intro d
    by_cases t : tru (votes nv) errs d
    · simp only [t, ite_true]
      rw [← mul_add, ← mul_add, ← Ex_div, ← Ex_add, ← Ex_add]
      refine mul_le_mul_of_nonneg_left (Ex_mono mu h0 L _ _ fun l => ?_) (h0 d)
      have r0 := rep_nonneg pl (votes nv) nu {pl d} l
      have p0 := div_nonneg (paidC_nonneg (tru (votes nv) errs) (fun d => (nv d : ℝ))
        (fun _ => by positivity) 2 l) np.le
      by_cases e : missed1 nv pl errs i nu d l
      · rw [if_pos e]
        rcases endsBad_cases nv pl errs i (pl d) 1 nu nu {pl d} ∅ l (Or.inl rfl) le_rfl
          (Finset.mem_singleton_self _) (by simp) e.2 with q | q | q
        · rw [if_pos q]; linarith
        · split_ifs <;> linarith
        · have := (one_le_div np).2 q
          split_ifs <;> linarith
      · rw [if_neg e]; split_ifs <;> linarith
    · have : (fun l => if missed1 nv pl errs i nu d l then (1 : ℝ) else 0) = fun _ => 0 := by
        funext l; exact if_neg fun q => t q.1
      rw [this, Ex_zero]
      simp only [t, ite_false, zero_mul, add_zero, mul_zero]
      exact mul_nonneg (h0 d) (Ex_nonneg mu h0 L _ fun l => by split_ifs <;> simp)
  refine (Finset.sum_le_sum fun d _ => split d).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  have B' := Finset.sum_le_sum fun d (_ : d ∈ univ) => B d
  rw [← Finset.sum_mul (a := b / m)] at B'
  have B2 : m1 * (b / m) ≤ b := by
    have : m1 * (b / m) = m1 / m * b := by ring
    rw [this]; nlinarith
  have e1 : (∑ d, if tru (votes nv) errs d then mu d else 0) = m1 := rfl
  rw [e1] at B' C ⊢
  have C2 := div_le_div_of_nonneg_right C np.le
  have e2 : ((2 : ℕ) : ℝ) * (∑ d, mu d * (nv d : ℝ)) / (nu + 1)
      = 2 / (nu + 1) * ∑ d, mu d * nv d := by push_cast; ring
  rw [e2, mul_div_assoc] at C2
  have e3 : 3 / 2 * (nu : ℝ) ^ 2 * iK = (nu : ℝ) ^ 2 / 2 * iK + b := by rw [hb]; ring
  linarith
end miss

/-! Jobs with a context (a column job reads the listed value from it), finite tapes, and the
events Dev, Col, Short made explicit. -/
section first
variable {D : Type} [Fintype D] (mu : D → ℝ) (hit : D → Prop)

def NewHit (pre : List D) (d : D) : Prop := hit d ∧ ∀ h ∈ pre, ¬ hit h

omit [Fintype D] in
theorem once_hit : Once (NewHit hit) := fun _ d h _ _ h' => h'.2 d (by simp) h.1

theorem nohit (h1 : ∑ d, mu d = 1) (L : ℕ) :
    Ex mu L (fun l => if ∀ h ∈ l, ¬ hit h then 1 else 0) = (1 - mass mu hit) ^ L := by
  induction L with
  | zero => simp [Ex]
  | succ L ih =>
    have k : ∀ d, mu d * Ex mu L (fun l => if ∀ h ∈ d :: l, ¬ hit h then (1 : ℝ) else 0)
        = (mu d - if hit d then mu d else 0) * (1 - mass mu hit) ^ L := by
      intro d
      by_cases t : hit d
      · simp [t, Ex_zero]
      · rw [← ih]; simp [t]
    have : Ex mu (L + 1) (fun l => if ∀ h ∈ l, ¬ hit h then (1 : ℝ) else 0)
        = ∑ d, mu d * Ex mu L (fun l => if ∀ h ∈ d :: l, ¬ hit h then (1 : ℝ) else 0) := rfl
    rw [this, Finset.sum_congr rfl fun d _ => k d, ← Finset.sum_mul, Finset.sum_sub_distrib, h1]
    unfold mass; ring

theorem bern (x : ℝ) (h1 : x ≤ 1) (L : ℕ) : (1 - x) ^ L * (1 + L * x) ≤ 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have a : 0 ≤ (1 - x) ^ L := pow_nonneg (by linarith) L
    have b : 0 ≤ (1 - x) ^ L * (((L : ℝ) + 1) * x ^ 2) := by positivity
    push_cast; rw [pow_succ]; nlinarith

/-- The run has the value but no probe on the tape shows one. -/
def Short (d : D) (l : List D) : Prop := hit d ∧ ∀ h ∈ l, ¬ hit h

theorem short_le (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1) (L : ℕ) (hL : 0 < L) :
    ∑ d, mu d * Ex mu L (fun l => if Short hit d l then 1 else 0) ≤ 1 / L := by
  have k : ∀ d, mu d * Ex mu L (fun l => if Short hit d l then (1 : ℝ) else 0)
      = (if hit d then mu d else 0) * (1 - mass mu hit) ^ L := by
    intro d
    by_cases t : hit d
    · rw [← nohit mu hit h1]; simp [Short, t]
    · simp [Short, t, Ex_zero]
  have m1 : mass mu hit ≤ 1 := by
    rw [← h1]; exact Finset.sum_le_sum fun d _ => by split_ifs <;> simp [h0 d]
  rw [Finset.sum_congr rfl fun d _ => k d, ← Finset.sum_mul]
  have b := bern _ m1 L
  have a : 0 ≤ (1 - mass mu hit) ^ L := pow_nonneg (by linarith) L
  have e : (∑ d, if hit d then mu d else 0) = mass mu hit := rfl
  rw [e, le_div_iff₀ (by exact_mod_cast hL)]
  nlinarith

variable {V : Type} (data : D → V)
/-- Dev or Col: the first probe that hits shows other data than the run. -/
def Differs (d : D) (l : List D) : Prop :=
  hit d ∧ ∃ a h b, l = a ++ h :: b ∧ (∀ g ∈ a, ¬ hit g) ∧ hit h ∧ data h ≠ data d
/-- The run shows the listed data. -/
def Agrees (d : D) (l : List D) : Prop :=
  hit d → ∃ a h b, l = a ++ h :: b ∧ (∀ g ∈ a, ¬ hit g) ∧ hit h ∧ data h = data d

omit [Fintype D] in
theorem first_hit (l : List D) (h : ¬ ∀ g ∈ l, ¬ hit g) :
    ∃ a h b, l = a ++ h :: b ∧ (∀ g ∈ a, ¬ hit g) ∧ hit h := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases t : hit x
    · exact ⟨[], x, l, rfl, by simp, t⟩
    · obtain ⟨a, g, b, e, n, q⟩ := ih fun z => h (by simpa [t] using z)
      exact ⟨x :: a, g, b, by simp [e], by simpa [t] using n, q⟩

omit [Fintype D] in
theorem agrees (d : D) (l : List D) (h1 : ¬ Differs hit data d l) (h2 : ¬ Short hit d l) :
    Agrees hit data d l := by
  intro t
  obtain ⟨a, g, b, e, n, q⟩ := first_hit hit l fun z => h2 ⟨t, z⟩
  exact ⟨a, g, b, e, n, q, by by_contra z; exact h1 ⟨t, a, g, b, e, n, q, z⟩⟩
end first

theorem Pr_or {R : Type} [Fintype R] {pr : R → ℝ} (hp : ∀ r, 0 ≤ pr r) (E a b : R → Prop)
    (h : ∀ r, E r → a r ∨ b r) : Pr pr E ≤ Pr pr a + Pr pr b := by
  unfold Pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp r)
  split_ifs with p q s <;> try norm_num
  rcases h r p with g | g <;> contradiction

/-- The sum over tapes of length L of f, each tape weighted by the product of mu over its draws, is Ex mu L f. -/
theorem Ex_pi {D : Type} [Fintype D] (mu : D → ℝ) (L : ℕ) (f : List D → ℝ) :
    ∑ t : Fin L → D, (∏ i, mu (t i)) * f (List.ofFn t) = Ex mu L f := by
  induction L generalizing f with
  | zero => simp [Ex]
  | succ L ih =>
    rw [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]
    simp only [Ex, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

theorem marginal {C Y : Type} [Fintype C] [Fintype Y] (w : C → Y → ℝ) (hw : ∀ c, ∑ y, w c y = 1)
    (c0 : C) (g : Y → ℝ) : ∑ T : C → Y, (∏ c, w c (T c)) * g (T c0) = ∑ y, w c0 y * g y := by
  have a : ∀ T : C → Y, (∏ c, w c (T c)) * g (T c0)
      = ∏ c, (w c (T c) * if c = c0 then g (T c) else 1) := by
    intro T; rw [Finset.prod_mul_distrib]; simp
  simp only [a]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
    (fun c y => w c y * if c = c0 then g y else 1), Finset.prod_eq_single c0]
  · simp
  · intro c _ h; simp [h, hw]
  · simp

noncomputable def Fork.ofEvent {Z D C : Type} [Fintype Z] [Fintype D] [Fintype C] (L : ℕ)
    (nu : Z → ℝ) (p : D → ℝ) (ev : C → D → Prop) (nu0 : ∀ z, 0 ≤ nu z) (nu1 : ∑ z, nu z = 1)
    (p0 : ∀ d, 0 ≤ p d) (pos : ∀ c, 0 < mass p (ev c)) (c0 : C) :
    Fork (fun r : Z × D × (C → Fin L → D) => nu r.1 * p r.2.1 *
      ∏ c, ∏ i, (if ev c (r.2.2 c i) then p (r.2.2 c i) else 0) / mass p (ev c)) Z D L where
  thr r := ev c0 r.2.1
  ctx r := r.1
  run r := r.2.1
  tape r := List.ofFn (r.2.2 c0)
  q := mass p (ev c0)
  nu := nu
  mu d := (if ev c0 d then p d else 0) / mass p (ev c0)
  q0 := (pos c0).le
  nu0 := nu0
  nu1 := nu1
  mu0 d := div_nonneg (by split_ifs <;> simp [p0 d]) (pos c0).le
  mu1 := by rw [← Finset.sum_div]; exact div_self (pos c0).ne'
  law f := by
    have m1 : ∀ c, ∑ d, (if ev c d then p d else 0) / mass p (ev c) = 1 := fun c => by
      rw [← Finset.sum_div]; exact div_self (pos c).ne'
    have hw : ∀ c, ∑ t : Fin L → D, ∏ i, (if ev c (t i) then p (t i) else 0) / mass p (ev c) = 1 :=
      fun c => by
        have := Ex_pi (fun d => (if ev c d then p d else 0) / mass p (ev c)) L (fun _ => 1)
        rw [Ex_const _ (m1 c)] at this
        simpa using this
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Ex_pi, ← marginal _ hw c0 fun t => f z d (List.ofFn t)]
    by_cases t : ev c0 d
    · simp only [t, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have := (pos c0).ne'
      field_simp
    · simp [t]

section ret
variable {D K : Type} [Field K] (nv : D → ℕ) (pl : D → K) (errs : D → Finset K) (i : ℕ) (x0 : K)
/-- The line ends at a meeting of two votes, and every element met there is the true entry. -/
def endsTrue : ℕ → Finset K → Finset (K × K) → List D → Prop
  | _, _, _, [] => False
  | k, S, P, d :: l =>
    if nv d = 0 then endsTrue k S P l
    else if k < nv d ∨ pl d ∈ S then False
    else if ∃ e, Meet pl errs i x0 P d e then ∀ e, Meet pl errs i x0 P d e → e = 0
    else endsTrue (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P) l

theorem ends (k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D)
    (h : ¬ endsBad nv pl errs i x0 k S P l) (hs : steps nv pl errs i x0 k S P l < l.length) :
    endsTrue nv pl errs i x0 k S P l := by
  induction l generalizing k S P with
  | nil => simp [steps] at hs
  | cons d l ih =>
    simp only [endsBad, steps, endsTrue, List.length_cons] at h hs ⊢
    push_cast at hs
    split_ifs at h hs ⊢ with a b c
    · exact ih _ _ _ h (by linarith)
    · exact h trivial
    · intro e q; by_contra z; exact h ⟨e, q, z⟩
    · exact ih _ _ _ h (by linarith)

theorem steps_nonneg (k : ℕ) (S : Finset K) (P : Finset (K × K)) (l : List D) :
    0 ≤ steps nv pl errs i x0 k S P l := by
  induction l generalizing k S P with
  | nil => simp [steps]
  | cons d l ih =>
    have := ih k S P
    have := ih (k - nv d) (insert (pl d) S) (prs pl errs d ∪ P)
    simp only [steps]; split_ifs <;> linarith
end ret

/-- The closing step for any cap with y B ≤ 1/2. -/
theorem closing_small (p e y X z m B F : ℝ) (hp0 : 0 ≤ p) (hm : 0 ≤ z) (hy : y * B ≤ 1 / 2)
    (hp : p ≤ e + y * (X + (p + z) * B)) (hF : F ≤ p + m + X / B) :
    F ≤ 2 * e + 2 * y * X + z + m + X / B := by
  have := mul_le_mul_of_nonneg_left hy (add_nonneg hp0 hm)
  nlinarith

theorem mainRewind {R S : Type} [Fintype R] [Fintype S] (pr draws x : R → ℝ) (caught wrong missed fail : R → Prop) (held : S → R → Prop)
    (M : ℕ) (T W B X z m e0 c0 time : ℝ)
    (hp : ∀ r, 0 ≤ pr r) (_h1 : ∑ r, pr r = 1) (hT : 0 < T) (hW : 0 < W) (hB : 0 < B)
    (hyB : (M + 1) * T / W * B ≤ 1 / 2)
    (hd0 : ∀ r, 0 ≤ draws r) (hx0 : ∀ r, 0 ≤ x r) (hdB : ∀ r, draws r ≤ B)
    (hdx : ∀ r, ¬ caught r → ¬ wrong r → draws r ≤ x r)
    (hX : ∑ r, pr r * x r ≤ X) (hz : Pr pr wrong ≤ z) (hm : Pr pr missed ≤ m)
    (hf : ∀ r, fail r → caught r ∨ missed r ∨ B ≤ x r)
    (hM : ∀ r, (univ.filter fun s => held s r).card ≤ M)
    (htime : time ≤ c0 + ∑ r, pr r * (T * draws r)
      + ∑ s, ∑ r, pr r * (if held s r then T * draws r else 0))
    (hfind : Pr pr caught ≤ e0 + time / W) :
    Pr pr fail ≤ 2 * (e0 + c0 / W) + 2 * ((M + 1) * T / W) * X + z + m + X / B := by
  have nn : ∀ E : R → Prop, 0 ≤ Pr pr E := fun E =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hp r) (by split_ifs <;> simp)
  have hheld := held_sum pr (fun r => T * draws r) held M hp
    (fun r => by have := hd0 r; positivity) hM
  have hE : ∑ r, pr r * (T * draws r) ≤ T * (X + (Pr pr caught + z) * B) := by
    have a : ∀ r, pr r * (T * draws r) ≤ T * (pr r * x r
        + (pr r * (if caught r then 1 else 0) + pr r * (if wrong r then 1 else 0)) * B) := by
      intro r
      have b : draws r ≤ x r + ((if caught r then 1 else 0) + (if wrong r then 1 else 0)) * B := by
        have := hdB r; have := hx0 r
        by_cases c : caught r <;> by_cases d : wrong r <;> simp only [c, d, ite_true, ite_false]
        · linarith
        · linarith
        · linarith
        · have := hdx r c d; linarith
      have := mul_le_mul_of_nonneg_left b (mul_nonneg hT.le (hp r))
      nlinarith
    refine (Finset.sum_le_sum fun r _ => a r).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    have : (Pr pr caught + Pr pr wrong) * B ≤ (Pr pr caught + z) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB.le
    unfold Pr at this ⊢
    linarith
  have hF : Pr pr fail ≤ Pr pr caught + m + X / B := by
    have a : ∀ r, pr r * (if fail r then 1 else 0) ≤ pr r * (if caught r then 1 else 0)
        + pr r * (if missed r then 1 else 0) + pr r * x r / B := by
      intro r
      have q : 0 ≤ x r / B := div_nonneg (hx0 r) hB.le
      have b : (if fail r then (1 : ℝ) else 0) ≤ (if caught r then 1 else 0)
          + (if missed r then 1 else 0) + x r / B := by
        by_cases f : fail r <;> by_cases c : caught r <;> by_cases d : missed r <;>
          simp only [f, c, d, ite_true, ite_false] <;> try linarith
        rcases hf r f with g | g | g
        · exact absurd g c
        · exact absurd g d
        · have : 1 ≤ x r / B := (one_le_div hB).2 g
          linarith
      have := mul_le_mul_of_nonneg_left b (hp r)
      rw [mul_div_assoc]; linarith [mul_add (pr r) ((if caught r then (1 : ℝ) else 0)
        + (if missed r then 1 else 0)) (x r / B), mul_add (pr r) (if caught r then (1 : ℝ) else 0)
        (if missed r then 1 else 0)]
    have s := Finset.sum_le_sum fun r (_ : r ∈ univ) => a r
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at s
    have t : (∑ r, pr r * x r) / B ≤ X / B := div_le_div_of_nonneg_right hX hB.le
    unfold Pr at hm ⊢
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ht : time ≤ c0 + (M + 1) * (T * (X + (Pr pr caught + z) * B)) := by
    have := mul_le_mul_of_nonneg_left hE hM0
    linarith
  have hc : Pr pr caught ≤ (e0 + c0 / W)
      + (M + 1) * T / W * (X + (Pr pr caught + z) * B) := by
    have u := div_le_div_of_nonneg_right ht hW.le
    have v : (c0 + (M + 1) * (T * (X + (Pr pr caught + z) * B))) / W
        = c0 / W + (M + 1) * T / W * (X + (Pr pr caught + z) * B) := by ring
    linarith
  exact closing_small _ _ _ _ _ _ _ _ (nn _) ((nn _).trans hz) hyB hc hF

/-- Ground queries: among Q fresh answers, each passing with mass at most g, the mean number that
pass is at most Q g, whatever the adaptive rule ask that decides to query. -/
theorem ground {D : Type} [Fintype D] (mu : D → ℝ) (h0 : ∀ d, 0 ≤ mu d) (h1 : ∑ d, mu d = 1)
    (pass : D → Prop) (ask : List D → Prop) (g : ℝ) (hg : mass mu pass ≤ g) (Q : ℕ) (pre : List D) :
    Ex mu Q (cnt (fun p d => ask p ∧ pass d) pre) ≤ Q * g := by
  induction Q generalizing pre with
  | zero => simp [Ex, cnt]
  | succ Q ih =>
    have k : ∀ d, mu d * Ex mu Q (fun l => cnt (fun p d => ask p ∧ pass d) pre (d :: l))
        ≤ (if pass d then mu d else 0) + mu d * (Q * g) := by
      intro d
      simp only [cnt, Ex_add_const mu h1]
      have a := mul_le_mul_of_nonneg_left (ih (d :: pre)) (h0 d)
      have b := h0 d
      by_cases p : pass d <;> by_cases q : ask pre <;> simp [p, q] <;> nlinarith
    have s := Finset.sum_le_sum fun d (_ : d ∈ univ) => k d
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1] at s
    have e : (∑ d, if pass d then mu d else 0) = mass mu pass := rfl
    rw [e] at s
    have : Ex mu (Q + 1) (cnt (fun p d => ask p ∧ pass d) pre)
      = ∑ d, mu d * Ex mu Q (fun l => cnt (fun p d => ask p ∧ pass d) pre (d :: l)) := rfl
    rw [this]; push_cast; linarith

/-- The error of Theorem 1 for one label, without the final proof and clashes: nl lines a site,
N steps, Q sites a round, js tapes of probes a site, round errors se, M sites charged to a run,
field size k. -/
noncomputable def err (nl N Q js se T W B : ℝ) (L' nu M k : ℕ) : ℝ :=
  2 * (nl * Q) / B + 2 * (Q * se + js * Q / L' + (1 + js * Q) * T / W
    + (M + 1) * T / W * (2 * (nl * Q)) + nl * Q * (nu : ℝ) ^ 2 / k) + nl * (2 * N / (nu + 1))

/-- The theorem. C: cells (site, direction, line); A: jobs (a site of a round, or a site of round 1
with a position, on a second tape, the listed value in Y); Bd: sites with their challenges;
Z: what the tapes fix (candidates). -/
theorem blind {R Z Y D E Co C A Bd V U Wd K : Type} [Fintype R] [Fintype Z] [Fintype D]
    [Fintype E] [Fintype Co] [Fintype C] [Fintype A] [Fintype Y] [Fintype Bd]
    [Fintype K] [Field K] [CharP K 2] (pr : R → ℝ) (hp : ∀ r, 0 ≤ pr r) (h1 : ∑ r, pr r = 1)
    (L L' nu M : ℕ) (T W B nl N Q js se : ℝ) (hT : 0 < T) (hW : 0 < W) (hB : 0 < B)
    (hyB : (M + 1) * T / W * B ≤ 1 / 2) (hL : 0 < L')
    -- lines
    (F : C → Fork pr Z D L) (nv : C → D → ℕ) (pl : C → D → K) (errs : C → Z → D → Finset K)
    (ex : C → ℕ) (hex : ∀ c, ex c = 1 ∨ ex c = 2) (herr : ∀ c z d, (errs c z d).card ≤ nv c d)
    (hpl : ∀ c x, mass (F c).mu (fun d => pl c d = x) ≤ 1 / Fintype.card K)
    (hq : ∑ c, (F c).q ≤ nl * Q)
    (hN : ∀ r, ∑ c, (if (F c).thr r then (nv c ((F c).run r) : ℝ) else 0) ≤ nl * N)
    -- tapes of probes
    (G : A → Fork pr Y E L') (ext : R → E) (hrun : ∀ a r, (G a).run r = ext r)
    (hit : A → Y → E → Prop) (data : A → E → V)
    (held : A → E → Prop) (dr : E → ℝ) (hd0 : ∀ e, 0 ≤ dr e) (hdB : ∀ e, dr e ≤ B)
    (hqG : ∑ a, (G a).q ≤ js * Q)
    (hM : ∀ r, (univ.filter fun a => (G a).thr r ∧ held a (ext r)).card ≤ M)
    -- bad challenges
    (H : Bd → Fork pr Z Co 0) (bad : Bd → Z → Co → Prop) (eps : Bd → ℝ)
    (hb : ∀ a z, mass (H a).mu (bad a z) ≤ eps a) (hqH : ∑ a, (H a).q * eps a ≤ Q * se)
    -- the finder and the work factor
    (imm : R → Prop) (ft : R → ℝ)
    (hft : ∀ r, ft r ≤ T + T * dr (ext r) + ∑ a, (G a).on (fun y d l =>
      pay (NewHit (hit a y)) (probe T (held a) dr) d [] l) r)
    (hwork : Pr pr (fun r => imm r ∨ ∃ a, (G a).thr r ∧
      Differs (hit a ((G a).ctx r)) (data a) (ext r) ((G a).tape r)) ≤ (∑ r, pr r * ft r) / W)
    -- the walk
    (top opened anch : R → U → Prop) (cells : R → U → C → Prop) (read star : R → U → Wd)
    (child : R → Wd → U → Prop)
    (valid : R → U → Wd → Prop) (tm : R → U → ℕ) (st : R → ℝ)
    (hst : ∀ r, st r = ∑ c, (F c).on (fun z d l => if tru (votes (nv c)) (errs c z) d then
      steps (nv c) (pl c) (errs c z) (ex c) (pl c d) nu {pl c d} ∅ l else 0) r)
    (ht : ∀ r, ¬ imm r → dr (ext r) < B → (∀ u, opened r u → valid r u (read r u)) →
      ∀ u, top r u → opened r u)
    -- property (D): an opened item with listed entries and columns and no bad challenge has a true evaluation, and its matrix star is valid
    (hN' : ∀ r u, opened r u → ¬ imm r →
      (∀ a, (G a).thr r → Agrees (hit a ((G a).ctx r)) (data a) (ext r) ((G a).tape r)) →
      (∀ a, (H a).thr r → ¬ bad a ((H a).ctx r) ((H a).run r)) →
      (valid r u (star r u) ∧ anch r u) ∧ ∀ c, cells r u c →
        (F c).thr r ∧ tru (votes (nv c)) (errs c ((F c).ctx r)) ((F c).run r))
    -- tapes outlast the cap; lines that end truly give star; it draws on these lines only;
    -- below the cap it opens children
    (hlen : ∀ c r, B ≤ ((F c).tape r).length)
    (hread : ∀ r u, dr (ext r) < B → opened r u → anch r u → (∀ c, cells r u c →
      tru (votes (nv c)) (errs c ((F c).ctx r)) ((F c).run r) ∧ endsTrue (nv c) (pl c) (errs c ((F c).ctx r)) (ex c)
      (pl c ((F c).run r)) nu {pl c ((F c).run r)} ∅ ((F c).tape r)) → read r u = star r u)
    (hdx : ∀ r, (∀ u, opened r u → anch r u) → (∀ u c, opened r u → cells r u c →
      ((F c).thr r ∧ tru (votes (nv c)) (errs c ((F c).ctx r)) ((F c).run r)) ∧
      ¬ endsWrong (nv c) (pl c) (errs c ((F c).ctx r)) (ex c) (pl c ((F c).run r)) nu
        {pl c ((F c).run r)} ∅ ((F c).tape r)) → dr (ext r) ≤ st r)
    (hc : ∀ r, ¬ imm r → dr (ext r) < B → (∀ u, opened r u → valid r u (read r u)) →
      ∀ u v, opened r u → child r (read r u) v → opened r v)
    (hfall : ∀ r u v, valid r u (read r u) → child r (read r u) v → tm r v < tm r u) :
    Pr pr (fun r => ¬ (dr (ext r) < B ∧ ∀ u, top r u → Comp (read r) (child r) (valid r) u))
      ≤ err nl N Q js se T W B L' nu M (Fintype.card K) := by
  unfold err
  refine le_trans ?_ (le_of_eq (by ring :
      2 * (Q * se + js * Q / L' + (1 + js * Q) * T / W) + 2 * ((M + 1) * T / W) * (2 * (nl * Q))
        + (nu : ℝ) ^ 2 / 2 * (1 / Fintype.card K) * (nl * Q)
        + nl * (2 * N / (nu + 1) + 3 / 2 * (nu : ℝ) ^ 2 * Q / Fintype.card K)
        + 2 * (nl * Q) / B = _))
  set x : R → ℝ := fun r => ∑ c, (F c).on (ideal fun z => tru (votes (nv c)) (errs c z)) r with hx
  have sx : ∀ r, st r ≤ x r := fun r => by
    rw [hst]
    refine Finset.sum_le_sum fun c _ => ?_
    simp only [Fork.on, ideal]
    split_ifs
    · exact steps_le _ _ _ _ _ 1 _ _ _ _ (Or.inl rfl)
    · exact le_rfl
    · exact le_rfl
  have x0 : ∀ r, 0 ≤ x r := fun r => Finset.sum_nonneg fun c _ => by
    simp only [Fork.on, ideal]
    split_ifs
    · exact paid_nonneg _ _ _
    · exact le_rfl
    · exact le_rfl
  have iK : (0 : ℝ) ≤ 1 / Fintype.card K := by positivity
  set ca : R → Prop := fun r => (imm r ∨ ∃ a, (G a).thr r ∧
      Differs (hit a ((G a).ctx r)) (data a) (ext r) ((G a).tape r)) ∨
      ((∃ a, (H a).thr r ∧ bad a ((H a).ctx r) ((H a).run r)) ∨
      ∃ a, (G a).thr r ∧ Short (hit a ((G a).ctx r)) (ext r) ((G a).tape r)) with hca
  set mi : R → Prop := fun r => ∃ c, (F c).thr r ∧
      missed1 (nv c) (pl c) (errs c ((F c).ctx r)) (ex c) nu ((F c).run r) ((F c).tape r) with hmi
  have cl := fun r u (o : opened r u) (n : ¬ ca r) =>
    hN' r u o (fun q => n (Or.inl (Or.inl q)))
      (fun a t => agrees _ _ _ _ (fun q => n (Or.inl (Or.inr ⟨a, t, q⟩)))
        (fun q => n (Or.inr (Or.inr ⟨a, t, q⟩))))
      (fun a t q => n (Or.inr (Or.inl ⟨a, t, q⟩)))
  set wr : R → Prop := fun r => ∃ c, (F c).thr r ∧ endsWrong (nv c) (pl c) (errs c ((F c).ctx r))
      (ex c) (pl c ((F c).run r)) nu {pl c ((F c).run r)} ∅ ((F c).tape r) with hwr
  have dw : ∀ r, ¬ ca r → ¬ wr r → dr (ext r) ≤ st r := fun r n m =>
    hdx r (fun u o => (cl r u o n).1.2) fun u c o h => ⟨(cl r u o n).2 c h, fun q => m ⟨c, ((cl r u o n).2 c h).1, q⟩⟩
  have dx : ∀ r, ¬ ca r → ¬ mi r → dr (ext r) ≤ st r := fun r n m =>
    hdx r (fun u o => (cl r u o n).1.2) fun u c o h => ⟨(cl r u o n).2 c h, fun q => m ⟨c, ((cl r u o n).2 c h).1,
      ((cl r u o n).2 c h).2, wrong_bad _ _ _ _ _ _ _ _ _ q⟩⟩
  have hv : ∀ r, ¬ ca r → ¬ mi r → st r < B → ∀ u, opened r u → valid r u (read r u) := by
    intro r n m s u o
    rw [hread r u ((dx r n m).trans_lt s) o (cl r u o n).1.2 fun c h => ⟨((cl r u o n).2 c h).2, ?_⟩]
    · exact (cl r u o n).1.1
    obtain ⟨t1, t2⟩ := (cl r u o n).2 c h
    refine ends _ _ _ _ _ _ _ _ _ (fun q => m ⟨c, t1, t2, q⟩) (lt_of_lt_of_le (lt_of_le_of_lt ?_ s)
      (hlen c r))
    rw [hst]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun c _ => ?_) (mem_univ c))
    · simp [Fork.on, t1, t2]
    · simp only [Fork.on]
      split_ifs
      exacts [steps_nonneg _ _ _ _ _ _ _ _ _, le_rfl, le_rfl]
  refine mainRewind pr (fun r => dr (ext r)) x ca wr mi _
    (fun a r => (G a).thr r ∧ held a (ext r)) M T W B _ _ _ _ ((1 + js * Q) * T) (∑ r, pr r * ft r)
    hp h1 hT hW hB hyB (fun r => hd0 _) x0
    (fun r => hdB _) (fun r a b => (dw r a b).trans (sx r)) ?_ ?_ ?_ ?_
    (fun r => by convert hM r) ?_ ?_
  · have := ideal_le F fun c z => tru (votes (nv c)) (errs c z)
    simp only [hx]; linarith
  · refine (Pr_ex hp _ (fun c => (F c).on fun z d l =>
      if endsWrong (nv c) (pl c) (errs c z) (ex c) (pl c d) nu {pl c d} ∅ l then 1 else 0)
      ?_ ?_).trans ?_
    · intro c r; simp only [Fork.on]; split_ifs <;> simp
    · rintro r ⟨c, t, e⟩
      exact ⟨c, by simp [Fork.on, t, e]⟩
    · refine (Finset.sum_le_sum fun c (_ : c ∈ univ) => (F c).le _ _ fun z =>
        wrong_line (F c).mu (nv c) (pl c) (errs c z) (F c).mu0 (F c).mu1 _ iK (hpl c) (herr c z)
          (ex c) (hex c) nu L).trans ?_
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
  · refine (Pr_ex hp _ (fun c => (F c).on fun z d l =>
      if missed1 (nv c) (pl c) (errs c z) (ex c) nu d l then 1 else 0) ?_ ?_).trans ?_
    · intro c r; simp only [Fork.on]; split_ifs <;> simp
    · rintro r ⟨c, t, e⟩
      exact ⟨c, by simp [Fork.on, t, e]⟩
    · have a := Finset.sum_le_sum fun c (_ : c ∈ univ) => (F c).le _ _ fun z =>
        miss_line (F c).mu (nv c) (pl c) (errs c z) (F c).mu0 (F c).mu1 _ iK (hpl c) (herr c z)
          (ex c) (hex c) nu L
      refine a.trans ?_
      have b := held_mass hp h1 F (fun c d => (nv c d : ℝ)) _ hN
      have e : ∑ c, (F c).q * (3 / 2 * (nu : ℝ) ^ 2 * (1 / Fintype.card K)
            + 2 / (nu + 1) * ∑ d, (F c).mu d * nv c d)
          = 3 / 2 * (nu : ℝ) ^ 2 * (1 / Fintype.card K) * ∑ c, (F c).q
            + 2 / (nu + 1) * ∑ c, (F c).q * ∑ d, (F c).mu d * nv c d := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [e]
      have u1 := mul_le_mul_of_nonneg_left hq
        (by positivity : (0 : ℝ) ≤ 3 / 2 * (nu : ℝ) ^ 2 * (1 / Fintype.card K))
      have u2 := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 2 / (nu + 1))
      have e2 : nl * (2 * N / (nu + 1) + 3 / 2 * (nu : ℝ) ^ 2 * Q / Fintype.card K)
          = 3 / 2 * (nu : ℝ) ^ 2 * (1 / Fintype.card K) * (nl * Q) + 2 / (nu + 1) * (nl * N) := by ring
      linarith
  · intro r hr
    by_contra hn
    have n1 : ¬ ca r := fun q => hn (Or.inl q)
    have n2 : ¬ mi r := fun q => hn (Or.inr (Or.inl q))
    have n3 : st r < B := (sx r).trans_lt (lt_of_not_ge fun q => hn (Or.inr (Or.inr q)))
    have op : ∀ w, Reach (top r) (read r) (child r) w → opened r w := fun w hw => by
      induction hw with
      | top h => exact ht r (fun q => n1 (Or.inl (Or.inl q))) ((dx r n1 n2).trans_lt n3) (hv r n1 n2 n3) _ h
      | step _ h ih => exact hc r (fun q => n1 (Or.inl (Or.inl q))) ((dx r n1 n2).trans_lt n3) (hv r n1 n2 n3) _ _ ih h
    exact hr ⟨(dx r n1 n2).trans_lt n3, fun u tu =>
      complies (top r) (read r) (child r) (valid r) (tm r) (hfall r)
        (fun w hw => hv r n1 n2 n3 w (op w hw)) u (Reach.top tu)⟩
  · have a := Finset.sum_le_sum fun r (_ : r ∈ univ) => mul_le_mul_of_nonneg_left (hft r) (hp r)
    simp only [mul_add (pr _), Finset.sum_add_distrib] at a
    rw [← Finset.sum_mul, h1] at a
    have b := jobs_le G (fun a y => NewHit (hit a y)) (fun a y => once_hit _) held dr T hT.le hd0
    simp only [hrun] at b
    have c := mul_le_mul_of_nonneg_left hqG hT.le
    have e : (∑ s, ∑ r, pr r * (@ite ℝ ((G s).thr r ∧ held s (ext r)) (propDecidable _)
          (T * dr (ext r)) 0))
        = ∑ s, ∑ r, pr r * (if (G s).thr r ∧ held s (ext r) then T * dr (ext r) else 0) := by
      congr!
    rw [e]; linarith
  · have a := bad_le hp H bad eps hb
    have b := Pr_or hp ca _ _ fun r h => h
    have c := Pr_or hp _ (fun r => ∃ a, (H a).thr r ∧ bad a ((H a).ctx r) ((H a).run r))
      (fun r => ∃ a, (G a).thr r ∧ Short (hit a ((G a).ctx r)) (ext r) ((G a).tape r)) fun r h => h
    have s : Pr pr (fun r => ∃ a, (G a).thr r ∧ Short (hit a ((G a).ctx r)) (ext r) ((G a).tape r))
        ≤ js * Q / L' := by
      refine (Pr_ex hp _ (fun a => (G a).on fun y d l =>
        if Short (hit a y) d l then 1 else 0) ?_ ?_).trans ?_
      · intro c r; simp only [Fork.on]; split_ifs <;> simp
      · rintro r ⟨a, t, e⟩
        exact ⟨a, by simp [Fork.on, t, e, hrun]⟩
      · refine (Finset.sum_le_sum fun a (_ : a ∈ univ) => (G a).le _ _ fun y =>
          short_le (G a).mu (hit a y) (G a).mu0 (G a).mu1 L' hL).trans ?_
        rw [← Finset.sum_mul, mul_one_div]
        exact div_le_div_of_nonneg_right hqG (by positivity)
    linarith

#print axioms blind
#print axioms Fork.ofEvent
#print axioms ground
#print axioms miss_line
#print axioms jobs_le
end Blind
