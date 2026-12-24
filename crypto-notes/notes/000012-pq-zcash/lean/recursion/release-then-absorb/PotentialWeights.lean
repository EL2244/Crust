import Mathlib
import RepeatOnOneKey

/-! Potential weights, thinned solver, assembly, choice of al. -/
open Finset
namespace PotentialWeights
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- One run. Items are identified with their fork points (at most one item per point). -/
structure Run (V : Type*) where
  /-- fork points reached -/
  R : Finset V
  /-- needed items -/
  A : Finset V
  /-- designated parent; none = a top -/
  par : V → Option V
  junk : V → Prop
  /-- Get returns a valid word -/
  ok : V → Prop

variable {V : Type*}

def Phi (al Psi : V → ℝ) (v : V) : ℝ := al v + (1 + al v) * Psi v

namespace Run
variable (r : Run V)
noncomputable def J := r.A.filter r.junk
noncomputable def TF := r.A.filter fun v => ¬ r.junk v ∧ ¬ r.ok v
/-- some needed item is junk or its Get fails -/
def Fail : Prop := ∃ v ∈ r.A, r.junk v ∨ ¬ r.ok v
/-- E(v): junk and Get(par v) ok (a junk top counts) -/
noncomputable def E := r.A.filter fun v => r.junk v ∧ ∀ p, r.par v = some p → r.ok p
noncomputable def kids (p : V) := r.A.filter fun c => r.par c = some p

structure Good (lvl : V → ℕ) (al Psi : V → ℝ) : Prop where
  cl : ∀ v ∈ r.A, ∀ p, r.par v = some p → p ∈ r.A
  up : ∀ v ∈ r.A, ∀ p, r.par v = some p → lvl v < lvl p
  pot : ∀ p ∈ r.A, ∑ c ∈ r.kids p, Phi al Psi c ≤ Psi p

variable {r}

theorem by_parent (cl : ∀ v ∈ r.A, ∀ p, r.par v = some p → p ∈ r.A) (w g : V → ℝ) :
    ∑ v ∈ r.A, w v * (r.par v).elim 0 g = ∑ p ∈ r.A, (∑ c ∈ r.kids p, w c) * g p := by
  simp only [kids, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  cases h : r.par v with
  | none => simp
  | some p =>
    rw [sum_eq_single p]
    · simp
    · intro b _ hb
      have : ¬ (p = b) := fun e => hb e.symm
      simp [this]
    · intro hp; exact absurd (cl v hv p h) hp

variable {lvl : V → ℕ} {al Psi : V → ℝ}

theorem Phi_nonneg (ha : ∀ v, 0 ≤ al v) (hP : ∀ v, 0 ≤ Psi v) (v : V) : 0 ≤ Phi al Psi v := by
  have := ha v; have := hP v; unfold Phi; positivity

/-- weight of items whose parent lies in a set is at most the potential of that set -/
theorem charge (G : r.Good lvl al Psi) (ha : ∀ v, 0 ≤ al v) (hP : ∀ v, 0 ≤ Psi v)
    (S P : V → Prop) (h : ∀ v ∈ r.A, S v → ∃ p, r.par v = some p ∧ P p) :
    ∑ v ∈ r.A.filter S, Phi al Psi v ≤ ∑ p ∈ r.A.filter P, Psi p := by
  have n := Phi_nonneg ha hP
  calc _ ≤ ∑ v ∈ r.A, Phi al Psi v * (r.par v).elim 0 (fun p => if P p then 1 else 0) := by
        rw [sum_filter]
        refine sum_le_sum fun v hv => ?_
        split_ifs with hs
        · obtain ⟨p, hp, hPp⟩ := h v hv hs
          simp [hp, hPp]
        · refine mul_nonneg (n v) ?_
          cases r.par v with
          | none => simp
          | some p => simp only [Option.elim]; split_ifs <;> simp
    _ = _ := by_parent G.cl _ _
    _ ≤ _ := by
        rw [sum_filter]
        refine sum_le_sum fun p hp => ?_
        split_ifs
        · simpa using G.pot p hp
        · simp

/-- sum_J al(1+Psi) <= sum_E Phi + sum_TF Psi, in every run -/
theorem potential (G : r.Good lvl al Psi) (ha : ∀ v, 0 ≤ al v) (hP : ∀ v, 0 ≤ Psi v) :
    ∑ v ∈ r.J, al v * (1 + Psi v) ≤ ∑ v ∈ r.E, Phi al Psi v + ∑ v ∈ r.TF, Psi v := by
  have h := charge G ha hP (fun v => r.junk v ∧ ¬ ∀ p, r.par v = some p → r.ok p)
    (fun p => r.junk p ∨ ¬ r.ok p) (by
      intro v _ hv
      have := hv.2
      push Not at this
      obtain ⟨p, h1, h2⟩ := this
      exact ⟨p, h1, Or.inr h2⟩)
  simp only [J, E, TF, sum_filter] at h ⊢
  rw [← sub_nonneg] at h ⊢
  rw [← sum_sub_distrib] at h
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine h.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
  by_cases h1 : r.junk v <;> by_cases h2 : r.ok v <;>
    by_cases h3 : ∀ p, r.par v = some p → r.ok p <;>
    simp only [h1, h2, h3, Phi, not_true, not_false_iff, true_and, false_and, and_true, and_false,
      true_or, false_or, or_true, if_true, if_false, implies_true, eq_self, and_self, or_self] <;>
    first | ring1 | (rw [if_pos h3]; simp only [if_neg (not_not.2 h3)]; ring1)

/-- a highest element of F is in E or in TF -/
theorem highest (G : r.Good lvl al Psi) (h : r.Fail) : r.E.Nonempty ∨ r.TF.Nonempty := by
  obtain ⟨v, hv, hf⟩ := h
  obtain ⟨u, hu, hmax⟩ := exists_max_image (r.A.filter fun u => r.junk u ∨ ¬ r.ok u) lvl
    ⟨v, mem_filter.2 ⟨hv, hf⟩⟩
  obtain ⟨huA, huf⟩ := mem_filter.1 hu
  by_cases hj : r.junk u
  · refine Or.inl ⟨u, mem_filter.2 ⟨huA, hj, fun p hp => ?_⟩⟩
    by_contra hn
    have := hmax p (mem_filter.2 ⟨G.cl u huA p hp, Or.inr hn⟩)
    have := G.up u huA p hp
    omega
  · exact Or.inr ⟨u, mem_filter.2 ⟨huA, hj, huf.resolve_left hj⟩⟩

theorem ind_le {p : Prop} {S T : Finset V} (h : p → S.Nonempty ∨ T.Nonempty) :
    (if p then (1:ℝ) else 0) ≤ S.card + T.card := by
  split_ifs with hp
  · have : 1 ≤ S.card + T.card := by
      rcases h hp with h | h <;> have := card_pos.2 h <;> omega
    exact_mod_cast this
  · positivity

/-- per run, parent side -/
theorem run_bound (G : r.Good lvl al Psi) (ha : ∀ v, 0 ≤ al v) (hP : ∀ v, 0 ≤ Psi v) :
    (if r.Fail then (1:ℝ) else 0) + ∑ v ∈ r.J, al v * (1 + Psi v)
      ≤ ∑ v ∈ r.E, (1 + Phi al Psi v) + ∑ v ∈ r.TF, (1 + Psi v) := by
  have h1 := potential G ha hP
  have h2 := ind_le (highest G)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith

theorem kids_par {c p : V} (h : c ∈ r.kids p) : r.par c = some p := (mem_filter.1 h).2

theorem E_sub {v : V} (h : v ∈ r.E) : v ∈ r.A := (mem_filter.1 h).1

/-- Get(p) is charged sum_c (1+Phi c) <= sig + Psi p -/
theorem get_charge (G : r.Good lvl al Psi) (sig : V → ℝ)
    (hs : ∀ p ∈ r.A, ((r.kids p).card : ℝ) ≤ sig p)
    (g : V → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ v ∈ r.A, (1 + Phi al Psi v) * (r.par v).elim 0 g ≤ ∑ p ∈ r.A, (sig p + Psi p) * g p := by
  rw [by_parent G.cl]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (hg p)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith [hs p hp, G.pot p hp]

end Run

section prob
variable {Ω V : Type*} [Fintype Ω] [Fintype V] (pr : Ω → ℝ)

/-- E[ c(ω,v) ; v ∈ S ω ] for one fork point v -/
noncomputable def At (S : Ω → Finset V) (c : Ω → V → ℝ) (v : V) : ℝ :=
  ∑ ω, pr ω * if v ∈ S ω then c ω v else 0
/-- Pr[ v ∈ S ω ] -/
noncomputable abbrev Pr (S : Ω → Finset V) (v : V) : ℝ := At pr S (fun _ _ => 1) v

theorem exch (S : Ω → Finset V) (c : Ω → V → ℝ) (w : V → ℝ) :
    ∑ ω, pr ω * ∑ v ∈ S ω, w v * c ω v = ∑ v, w v * At pr S c v := by
  simp only [At, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_subset (subset_univ (S ω)) (fun v _ hv => by simp [hv])]
  exact sum_congr rfl fun v hv => by simp only [hv, if_true]; ring

theorem exch1 (S : Ω → Finset V) (w : V → ℝ) :
    ∑ ω, pr ω * ∑ v ∈ S ω, w v = ∑ v, w v * Pr pr S v := by
  simpa using exch pr S (fun _ _ => 1) w

variable {pr}

theorem reach (h0 : ∀ ω, 0 ≤ pr ω) (h1 : ∑ ω, pr ω = 1) (R : Ω → Finset V) (Q : ℕ)
    (hQ : ∀ ω, (R ω).card ≤ Q) (w : V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ v, w v ≤ M) :
    ∑ v, w v * Pr pr R v ≤ Q * M := by
  rw [← exch1]
  calc _ ≤ ∑ ω, pr ω * (Q * M) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (h0 ω)
        refine (sum_le_card_nsmul _ _ M fun v _ => hM v).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ ω) hM0
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-- subtraction step, for any per-run charge X -/
theorem subtract (h0 : ∀ ω, 0 ≤ pr ω) (h1 : ∑ ω, pr ω = 1) (r : Ω → Run V) (Q : ℕ)
    (hQ : ∀ ω, (r ω).R.card ≤ Q) (al Psi zeta : V → ℝ) (hP : ∀ v, 0 ≤ Psi v)
    (dec : ∀ s, Pr pr (fun ω => (r ω).TF) s ≤
      al s * Pr pr (fun ω => (r ω).J) s + zeta s * Pr pr (fun ω => (r ω).R) s)
    (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ : ∀ s, (1 + Psi s) * zeta s ≤ Z) (X : Ω → ℝ)
    (hX : ∀ ω, (if (r ω).Fail then (1:ℝ) else 0) + ∑ v ∈ (r ω).J, al v * (1 + Psi v)
      ≤ X ω + ∑ v ∈ (r ω).TF, (1 + Psi v)) :
    ∑ ω with (r ω).Fail, pr ω ≤ ∑ ω, pr ω * X ω + Q * Z := by
  have a := sum_le_sum fun ω (_ : ω ∈ univ) => mul_le_mul_of_nonneg_left (hX ω) (h0 ω)
  have b : ∑ ω with (r ω).Fail, pr ω = ∑ ω, pr ω * if (r ω).Fail then (1:ℝ) else 0 := by
    simp [sum_filter]
  have c := reach h0 h1 (fun ω => (r ω).R) Q hQ _ Z hZ0 hZ
  have d : ∑ v, (1 + Psi v) * Pr pr (fun ω => (r ω).TF) v ≤
      ∑ v, al v * (1 + Psi v) * Pr pr (fun ω => (r ω).J) v
        + ∑ v, (1 + Psi v) * zeta v * Pr pr (fun ω => (r ω).R) v := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (dec v) (show 0 ≤ 1 + Psi v by linarith [hP v])
    linarith
  rw [← exch1 pr (fun ω => (r ω).TF), ← exch1 pr (fun ω => (r ω).J)] at d
  have e1 : ∀ f g : Ω → ℝ, ∑ ω, pr ω * (f ω + g ω) = ∑ ω, pr ω * f ω + ∑ ω, pr ω * g ω :=
    fun f g => by rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => mul_add _ _ _
  rw [e1, e1] at a
  linarith

/-- Weights, parent side: Pr[F nonempty] <= E sum_E (1+Phi) + Q max (1+Psi) zeta.
The potential's decrease condition is used multiplied by the probability of reaching s. -/
theorem weights (h0 : ∀ ω, 0 ≤ pr ω) (h1 : ∑ ω, pr ω = 1) (r : Ω → Run V) (Q : ℕ)
    (hQ : ∀ ω, (r ω).R.card ≤ Q) (lvl : Ω → V → ℕ) (al Psi zeta : V → ℝ) (ha : ∀ v, 0 ≤ al v)
    (hP : ∀ v, 0 ≤ Psi v) (G : ∀ ω, (r ω).Good (lvl ω) al Psi)
    (dec : ∀ s, Pr pr (fun ω => (r ω).TF) s ≤
      al s * Pr pr (fun ω => (r ω).J) s + zeta s * Pr pr (fun ω => (r ω).R) s)
    (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ : ∀ s, (1 + Psi s) * zeta s ≤ Z) :
    ∑ ω with (r ω).Fail, pr ω ≤ ∑ ω, pr ω * ∑ v ∈ (r ω).E, (1 + Phi al Psi v) + Q * Z :=
  subtract h0 h1 r Q hQ al Psi zeta hP dec Z hZ0 hZ _ fun ω => Run.run_bound (G ω) ha hP

/-- Thinning step: an inequality that holds for each race state (summed over the items that can
come out of it) survives weights that are functions of the race state. -/
theorem thin (st : V → V) (w a b : V → ℝ) (w0 : ∀ v, 0 ≤ w v)
    (hw : ∀ v v', st v = st v' → w v = w v')
    (h : ∀ t, ∑ v with st v = t, a v ≤ ∑ v with st v = t, b v) :
    ∑ v, w v * a v ≤ ∑ v, w v * b v := by
  rw [← sum_fiberwise univ st fun v => w v * a v, ← sum_fiberwise univ st fun v => w v * b v]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : ∃ u, st u = t
  · obtain ⟨u, hu⟩ := ht
    have e : ∀ c : V → ℝ, ∑ v with st v = t, w v * c v = w u * ∑ v with st v = t, c v := fun c => by
      rw [mul_sum]
      exact sum_congr rfl fun v hv => by rw [hw v u ((mem_filter.1 hv).2.trans hu.symm)]
    rw [e, e]; exact mul_le_mul_of_nonneg_left (h t) (w0 u)
  · rw [filter_false_of_mem fun v _ hv => ht ⟨v, hv⟩]; simp

/-- Race bounds at K=1 for a thinned entry: trials stop with probability a and cost x on average
(x = 1 when counting trials); trial n+1 is made with probability (1-a)^n; entry mass <= w a. -/
theorem thinned_race (a x w entry : ℝ) (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 ≤ x)
    (he : entry ≤ w * a) : entry * ∑' n : ℕ, (1 - a) ^ n * x ≤ w * x := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel]
  calc _ ≤ w * a * (a⁻¹ * x) := by gcongr
    _ = _ := by field_simp

/-- Without that condition thin fails: one race state, two equally likely items with
(weight, cost) = (64,1), (1,64); a rerun costs the mean 65/2; charged 64, real 1056.25. -/
theorem thin_needs_state : ∃ w a b : Bool → ℝ, (∀ v, 1 ≤ w v) ∧ ∑ v, a v = ∑ v, b v ∧
    ∑ v, w v * a v = 1056.25 ∧ ∑ v, w v * b v = 64 :=
  ⟨fun v => if v then 64 else 1, fun _ => 1 / 2 * (65 / 2), fun v => 1 / 2 * if v then 1 else 64,
    fun v => by cases v <;> norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Q slots list the set A, each element exactly once -/
def Slots {Q : ℕ} (sl : Fin Q → Option V) (A : Finset V) : Prop :=
  (∀ v, v ∈ A ↔ ∃ i, sl i = some v) ∧ ∀ i j v, sl i = some v → sl j = some v → i = j

omit [Fintype V] in
theorem slots_exist (Q : ℕ) (A : Finset V) (h : A.card ≤ Q) :
    ∃ sl : Fin Q → Option V, Slots sl A := by
  refine ⟨fun i => A.toList[i.val]?, fun v => ?_, fun i j v hi hj => ?_⟩
  · rw [← mem_toList, List.mem_iff_getElem?]
    constructor
    · rintro ⟨i, hi⟩
      have := (List.getElem?_eq_some_iff.1 hi).1
      rw [length_toList] at this
      exact ⟨⟨i, by omega⟩, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
  · obtain ⟨a, ha⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.1 hj
    exact Fin.ext (((nodup_toList A).getElem_inj_iff).1 (ha.trans hb.symm))

omit [Fintype V] in
theorem slot_sum {Q : ℕ} {sl : Fin Q → Option V} {A : Finset V} (h : Slots sl A) (f : V → ℝ) :
    ∑ i, (sl i).elim 0 f = ∑ v ∈ A, f v := by
  have : ∀ i, (sl i).elim 0 f = ∑ v ∈ A, if sl i = some v then f v else 0 := fun i => by
    cases hi : sl i with
    | none => simp
    | some u =>
      have hu : u ∈ A := (h.1 u).2 ⟨i, hi⟩
      simp [hu]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨i, hi⟩ := (h.1 v).1 hv
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    exact if_neg fun e => hj (h.2 j i v e hi)
  · simp

variable (pr) in
/-- Expectation over one try: a run ω, a uniform slot of Q, an independent coin keeping item v
with probability keep v; payoff base, plus c ω v if kept. -/
noncomputable def Try {Q : ℕ} (sl : Ω → Fin Q → Option V) (keep : V → ℝ) (base : ℝ)
    (c : Ω → V → ℝ) : ℝ :=
  ∑ ω, ∑ i, pr ω * (1 / (Q:ℝ)) *
    (sl ω i).elim base fun v => keep v * (base + c ω v) + (1 - keep v) * base

omit [Fintype V] in
theorem try_eq (h1 : ∑ ω, pr ω = 1) {Q : ℕ} (hQ : 0 < Q) (sl : Ω → Fin Q → Option V)
    (A : Ω → Finset V) (hs : ∀ ω, Slots (sl ω) (A ω)) (w : V → ℝ) (C base : ℝ) (c : Ω → V → ℝ) :
    Try pr sl (fun v => w v / C) base c
      = base + (∑ ω, pr ω * ∑ v ∈ A ω, w v * c ω v) / (Q * C) := by
  have hQ' : (Q:ℝ) ≠ 0 := by positivity
  have e : ∀ ω i, ((sl ω i).elim base fun v => w v / C * (base + c ω v) + (1 - w v / C) * base)
      = base + (sl ω i).elim 0 fun v => w v * c ω v / C := fun ω i => by
    cases sl ω i with
    | none => simp
    | some v => simp only [Option.elim]; ring
  have e2 : base = ∑ ω, pr ω * base := by rw [← sum_mul, h1, one_mul]
  simp only [Try, e]
  conv_rhs => rw [e2, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum, sum_add_distrib, slot_sum (hs ω), ← sum_div]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← div_div]
  field_simp
end prob

/-- Everything the assembled bound assumes for ONE key. Times are in units of one run (T).
g ω p = trials of Get(p); gc ω v = cost of B(v)'s calls of Get(par v); own ω v = B(v)'s other cost. -/
structure Key (Ω V : Type*) [Fintype Ω] [Fintype V] (Q : ℕ) (C cN K M Z : ℝ) where
  pr : Ω → ℝ
  r : Ω → Run V
  lvl : Ω → V → ℕ
  al : V → ℝ
  Psi : V → ℝ
  zeta : V → ℝ
  n : V → ℝ
  sig : V → ℝ
  /-- the state at which B(v)'s races are entered (v's first point) -/
  st : V → V
  Bad : Ω → Finset V
  Sol : Ω → V → Prop
  g : Ω → V → ℝ
  gc : Ω → V → ℝ
  own : Ω → V → ℝ
  sl : Ω → Fin Q → Option V
  h0 : ∀ ω, 0 ≤ pr ω
  h1 : ∑ ω, pr ω = 1
  hQ : ∀ ω, (r ω).R.card ≤ Q
  ha : ∀ v, 0 ≤ al v
  hP : ∀ v, 0 ≤ Psi v
  good : ∀ ω, (r ω).Good (lvl ω) al Psi
  hsig : ∀ ω, ∀ p ∈ (r ω).A, (((r ω).kids p).card : ℝ) ≤ sig p
  hs : ∀ p, 0 ≤ sig p
  hst : ∀ v v', st v = st v' → Phi al Psi v = Phi al Psi v'
  dec : ∀ s, Pr pr (fun ω => (r ω).TF) s ≤
      al s * Pr pr (fun ω => (r ω).J) s + zeta s * Pr pr (fun ω => (r ω).R) s
  hg : ∀ ω p, 0 ≤ g ω p
  decT : ∀ s, At pr (fun ω => (r ω).A) g s ≤ n s * Pr pr (fun ω => (r ω).R) s
  lift : ∀ ω, ∀ v ∈ (r ω).E, v ∈ Bad ω ∨ Sol ω v
  liftT : ∀ t, ∑ v with st v = t, At pr (fun ω => (r ω).A) gc v ≤ ∑ v with st v = t,
      cN * At pr (fun ω => (r ω).A) (fun ω v => ((r ω).par v).elim 0 (g ω)) v
  hown : ∀ ω v, 0 ≤ own ω v
  ownT : ∑ ω, pr ω * ∑ v ∈ (r ω).A, own ω v ≤ K * Q
  slots : ∀ ω, Slots (sl ω) (r ω).A
  hC : ∀ v, 1 + Phi al Psi v ≤ C
  hM : ∀ p, (sig p + Psi p) * n p ≤ M
  hZ : ∀ s, (1 + Psi s) * zeta s ≤ Z

namespace Key
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {Q : ℕ} {C cN K M Z : ℝ}
  (k : Key Ω V Q C cN K M Z)

noncomputable def keep (v : V) : ℝ := (1 + Phi k.al k.Psi v) / C
noncomputable def fail : ℝ := ∑ ω with (k.r ω).Fail, k.pr ω
noncomputable def bad : ℝ := ∑ ω, k.pr ω * (k.Bad ω).card
/-- e = E sum_Sol (1+Phi) -/
noncomputable def e : ℝ :=
  ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A.filter (k.Sol ω), (1 + Phi k.al k.Psi v)
/-- probability that one try of the thinned solver wins -/
noncomputable def win : ℝ := Try k.pr k.sl k.keep 0 fun ω v => if k.Sol ω v then 1 else 0
/-- expected time of one try, in runs -/
noncomputable def time : ℝ := Try k.pr k.sl k.keep 1 fun ω v => k.gc ω v + k.own ω v

theorem keep_prob (v : V) : 0 ≤ k.keep v ∧ k.keep v ≤ 1 := by
  have a := Run.Phi_nonneg k.ha k.hP v
  have b := k.hC v
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 b⟩

theorem win_eq (hQ : 0 < Q) : k.win = k.e / (Q * C) := by
  have := try_eq k.h1 hQ k.sl _ k.slots (fun v => 1 + Phi k.al k.Psi v) C 0
    fun ω v => if k.Sol ω v then 1 else 0
  rw [win, show k.keep = fun v => (1 + Phi k.al k.Psi v) / C from rfl, this, zero_add, e]
  simp only [sum_filter, mul_ite, mul_one, mul_zero]

/-- time of a try <= f Q/(Q C), f = cN M + C (K+1) -/
theorem time_le (hQ : 0 < Q) (hC : 0 < C) (hc : 0 ≤ cN) (hM : 0 ≤ M) :
    k.time ≤ (cN * M + C * (K + 1)) * Q / (Q * C) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have w0 : ∀ v, 0 ≤ 1 + Phi k.al k.Psi v := fun v => by linarith [Run.Phi_nonneg k.ha k.hP v]
  have t := try_eq k.h1 hQ k.sl _ k.slots (fun v => 1 + Phi k.al k.Psi v) C 1
    fun ω v => k.gc ω v + k.own ω v
  rw [time, show k.keep = fun v => (1 + Phi k.al k.Psi v) / C from rfl, t]
  have s : ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, (1 + Phi k.al k.Psi v) * (k.gc ω v + k.own ω v)
      = ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, (1 + Phi k.al k.Psi v) * k.gc ω v
       + ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, (1 + Phi k.al k.Psi v) * k.own ω v := by
    simp only [mul_add (1 + Phi k.al k.Psi _), sum_add_distrib, mul_add (k.pr _)]
  have a : ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, (1 + Phi k.al k.Psi v) * k.own ω v ≤ Q * (C * K) := by
    calc _ ≤ C * ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, k.own ω v := by
          rw [mul_sum]
          refine sum_le_sum fun ω _ => ?_
          rw [mul_left_comm, mul_sum _ _ C]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (k.hC v) (k.hown ω v)) (k.h0 ω)
      _ ≤ C * (K * Q) := mul_le_mul_of_nonneg_left k.ownT hC.le
      _ = _ := by ring
  have b : ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, (1 + Phi k.al k.Psi v) * k.gc ω v ≤ cN * (Q * M) := by
    rw [exch k.pr (fun ω => (k.r ω).A)]
    calc _ ≤ cN * ∑ v, (1 + Phi k.al k.Psi v) * At k.pr (fun ω => (k.r ω).A)
            (fun ω v => ((k.r ω).par v).elim 0 (k.g ω)) v := by
          rw [mul_sum]
          refine (thin k.st _ _ _ w0 (fun v v' h => by rw [k.hst v v' h]) k.liftT).trans
            (le_of_eq (sum_congr rfl fun v _ => mul_left_comm _ _ _))
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          rw [← exch]
          refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (Run.get_charge (k.good ω) k.sig (k.hsig ω) (k.g ω) (k.hg ω)) (k.h0 ω)).trans ?_
          rw [exch k.pr (fun ω => (k.r ω).A) k.g (fun p => k.sig p + k.Psi p)]
          refine le_trans (sum_le_sum fun v _ => ?_) (reach k.h0 k.h1 (fun ω => (k.r ω).R) Q k.hQ
            (fun v => (k.sig v + k.Psi v) * k.n v) _ hM k.hM)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (k.decT v) (add_nonneg (k.hs v) (k.hP v))
  rw [s, add_div' _ _ _ (by positivity)]
  gcongr
  nlinarith

/-- all Gets take at most Q max n runs in expectation -/
theorem gets_time (nmax : ℝ) (h0 : 0 ≤ nmax) (hn : ∀ s, k.n s ≤ nmax) :
    ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).A, k.g ω v ≤ Q * nmax := by
  have := exch k.pr (fun ω => (k.r ω).A) k.g (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  exact (sum_le_sum fun v _ => k.decT v).trans
    (reach k.h0 k.h1 (fun ω => (k.r ω).R) Q k.hQ k.n _ h0 hn)

theorem fail_le (hC : 0 ≤ C) (hZ : 0 ≤ Z) : k.fail ≤ C * k.bad + Q * Z + min 1 k.e := by
  have w0 : ∀ v, 0 ≤ 1 + Phi k.al k.Psi v := fun v => by linarith [Run.Phi_nonneg k.ha k.hP v]
  have b0 : 0 ≤ k.bad := sum_nonneg fun ω _ => mul_nonneg (k.h0 ω) (by positivity)
  have a : k.fail ≤ 1 := k.h1 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun ω _ _ => k.h0 ω
  have b := weights k.h0 k.h1 k.r Q k.hQ k.lvl k.al k.Psi k.zeta k.ha k.hP k.good k.dec Z hZ k.hZ
  have c : ∑ ω, k.pr ω * ∑ v ∈ (k.r ω).E, (1 + Phi k.al k.Psi v) ≤ C * k.bad + k.e := by
    rw [bad, e, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (k.h0 ω)
    rw [← sum_filter_add_sum_filter_not (k.r ω).E (fun v => v ∈ k.Bad ω)]
    refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => w0 v)
    · refine (sum_le_card_nsmul _ _ C fun v _ => k.hC v).trans ?_
      rw [nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact_mod_cast card_le_card fun v hv => (mem_filter.1 hv).2
    · obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨Run.E_sub h1, (k.lift ω v h1).resolve_left h2⟩
  have : 0 ≤ C * k.bad + Q * Z := by positivity
  have b' : k.fail ≤ _ := b
  rcases le_total 1 k.e with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith
end Key

namespace Key
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {Q : ℕ} {C cN K M Z : ℝ}
  (k : Key Ω V Q C cN K M Z)
/-- law of one try: (run, slot, keep coin) -/
noncomputable def tw (x : Ω × Fin Q × Bool) : ℝ :=
  k.pr x.1 * (1 / (Q:ℝ)) *
    if x.2.2 then (k.sl x.1 x.2.1).elim 0 k.keep else 1 - (k.sl x.1 x.2.1).elim 0 k.keep
/-- the try wins: the slot holds an item, it is kept, and B finds a solution -/
noncomputable def twin (x : Ω × Fin Q × Bool) : Bool :=
  decide (x.2.2 = true ∧ ∃ v, k.sl x.1 x.2.1 = some v ∧ k.Sol x.1 v)
/-- its time: one run, plus B's runs if kept, each of T steps -/
noncomputable def tt (T : ℝ) (x : Ω × Fin Q × Bool) : ℝ :=
  (1 + if x.2.2 then (k.sl x.1 x.2.1).elim 0 (fun v => k.gc x.1 v + k.own x.1 v) else 0) * T

/-- One try at a slot that holds v, spelled out: how often v is kept, what it costs, when it wins. -/
theorem try_spec (T : ℝ) (ω : Ω) (i : Fin Q) (v : V) (h : k.sl ω i = some v) :
    k.tw (ω, i, true) = k.pr ω / Q * ((1 + Phi k.al k.Psi v) / C) ∧
    k.tt T (ω, i, true) = (1 + k.gc ω v + k.own ω v) * T ∧ k.tt T (ω, i, false) = T ∧
    (k.twin (ω, i, true) = true ↔ k.Sol ω v) ∧ k.twin (ω, i, false) = false := by
  simp [tw, tt, twin, keep, h, add_assoc, div_eq_mul_inv]

theorem tw_nonneg (x) : 0 ≤ k.tw x := by
  refine mul_nonneg (mul_nonneg (k.h0 _) (by positivity)) ?_
  cases k.sl x.1 x.2.1 with
  | none => split_ifs <;> simp
  | some v => have := k.keep_prob v; split_ifs <;> simp [this.1, this.2]

theorem tw_try (base : ℝ) (c : Ω → V → ℝ) :
    ∑ x, k.tw x * (base + if x.2.2 then (k.sl x.1 x.2.1).elim 0 (c x.1) else 0)
      = Try k.pr k.sl k.keep base c := by
  simp only [Try, Fintype.sum_prod_type, Fintype.sum_bool, tw]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun i _ => ?_
  cases k.sl ω i with
  | none => simp
  | some v => simp; ring

theorem tw_sum (hQ : 0 < Q) : ∑ x, k.tw x = 1 := by
  have a := k.tw_try 1 fun _ _ => 0
  have b := try_eq k.h1 hQ k.sl _ k.slots (fun v => 1 + Phi k.al k.Psi v) C 1 fun _ _ => 0
  rw [show k.keep = fun v => (1 + Phi k.al k.Psi v) / C from rfl, b] at a
  simp only [mul_zero, sum_const_zero, zero_div, add_zero] at a
  rw [← a]
  refine sum_congr rfl fun x _ => ?_
  cases k.sl x.1 x.2.1 <;> simp

theorem pw_eq : OneKeyRepeats.pw k.tw k.twin = k.win := by
  rw [win, ← tw_try, OneKeyRepeats.pw]
  refine sum_congr rfl fun x _ => ?_
  rcases Option.eq_none_or_eq_some (k.sl x.1 x.2.1) with hs | ⟨v, hs⟩
  · simp [twin, hs]
  · by_cases hb : x.2.2 = true <;> by_cases h : k.Sol x.1 v <;> simp [twin, hs, hb, h]

theorem et_eq (T : ℝ) : OneKeyRepeats.et k.tw (k.tt T) = k.time * T := by
  rw [time, ← tw_try, OneKeyRepeats.et, sum_mul]
  exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
end Key

open OneKeyRepeats Filter Topology in
/-- Repeating tries on one key, when a win is followed by work t0: OneKeyRepeats.retry_form with
(t + t0)/W as the bound for time t. -/
theorem retry_after {K : Type*} [Fintype K] {Ω : K → Type*} [∀ κ, Fintype (Ω κ)]
    (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ)
    (w : ∀ κ, Ω κ → ℝ) (hw : ∀ κ ω, 0 ≤ w κ ω) (h1 : ∀ κ, ∑ ω, w κ ω = 1)
    (win : ∀ κ, Ω κ → Bool) (τ : ∀ κ, Ω κ → ℝ) (hτ : ∀ κ ω, 0 ≤ τ κ ω)
    (e y Z : K → ℝ) (hZ : ∀ κ, 0 < Z κ)
    (he : ∀ κ, e κ / Z κ ≤ pw (w κ) (win κ)) (hy : ∀ κ, et (w κ) (τ κ) ≤ y κ / Z κ)
    (W t0 : ℝ) (hW : 0 < W)
    (level : ∀ n t, 0 < t → ∑ κ, π κ * succ (w κ) (win κ) (τ κ) n t ≤ (t + t0) / W) :
    ∑ κ, π κ * min 1 (e κ) ≤ 2 * Real.sqrt ((∑ κ, π κ * y κ) / W) + t0 / W := by
  have y0 : ∀ κ, 0 ≤ y κ := fun κ => by
    have h0 : 0 ≤ et (w κ) (τ κ) := sum_nonneg fun ω _ => mul_nonneg (hw κ ω) (hτ κ ω)
    have := h0.trans (hy κ)
    by_contra hc
    push Not at hc
    exact absurd (div_neg_of_neg_of_pos hc (hZ κ)) (not_lt.2 this)
  rw [← sub_le_iff_le_add]
  apply opt _ _ _ (sum_nonneg fun κ _ => mul_nonneg (hπ κ) (y0 κ)) hW
  intro t ht
  -- residual term
  let r : ℕ → K → ℝ := fun n κ => if 0 < e κ then (1 - pw (w κ) (win κ)) ^ n else 0
  have hk : ∀ n κ, min 1 (e κ) ≤ succ (w κ) (win κ) (τ κ) n t + r n κ + y κ / t := by
    intro n κ
    have s0 := succ_nonneg (w κ) (hw κ) (win κ) (τ κ) n t
    have yt : 0 ≤ y κ / t := div_nonneg (y0 κ) ht.le
    obtain ⟨p0, p1⟩ := pw_bounds (w κ) (hw κ) (h1 κ) (win κ)
    by_cases hp : 0 < e κ
    · have x0 : 0 ≤ Ex (w κ) n (Tm (win κ) (τ κ)) :=
        sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw κ _) (Tm_nonneg _ _ (hτ κ) _)
      have hwd := wald (w κ) (hw κ) (h1 κ) (win κ) (τ κ) (hτ κ) n
      have hxy : e κ * Ex (w κ) n (Tm (win κ) (τ κ)) ≤ y κ := by
        have a := (mul_le_mul_of_nonneg_right (he κ) x0).trans (hwd.trans (hy κ))
        rw [div_mul_eq_mul_div] at a
        exact (div_le_div_iff_of_pos_right (hZ κ)).1 a
      have m := min_le _ _ _ t hp.le x0 hxy ht
      have sg := succ_ge (w κ) (hw κ) (h1 κ) (win κ) (τ κ) (hτ κ) n t ht
      have r0 : 0 ≤ (1 - pw (w κ) (win κ)) ^ n := pow_nonneg (sub_nonneg.2 p1) n
      have : max 0 (1 - Ex (w κ) n (Tm (win κ) (τ κ)) / t)
          ≤ succ (w κ) (win κ) (τ κ) n t + (1 - pw (w κ) (win κ)) ^ n :=
        max_le (by linarith) (by linarith)
      simp only [r, hp, ite_true]; linarith
    · have := min_le_right 1 (e κ)
      simp only [r, hp, ite_false]; linarith [not_lt.1 hp]
  have hn : ∀ n, ∑ κ, π κ * min 1 (e κ) ≤ (t + t0) / W + (∑ κ, π κ * y κ) / t + ∑ κ, π κ * r n κ := by
    intro n
    calc _ ≤ ∑ κ, π κ * (succ (w κ) (win κ) (τ κ) n t + r n κ + y κ / t) :=
          sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (hk n κ) (hπ κ)
      _ = ∑ κ, π κ * succ (w κ) (win κ) (τ κ) n t + (∑ κ, π κ * y κ) / t + ∑ κ, π κ * r n κ := by
          rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun κ _ => by ring
      _ ≤ _ := by linarith [level n t ht]
  have hlim : Tendsto (fun n => ∑ κ, π κ * r n κ) atTop (𝓝 (∑ κ : K, π κ * 0)) := by
    refine tendsto_finsetSum _ fun κ _ => Tendsto.const_mul _ ?_
    by_cases hp : 0 < e κ
    · simp only [r, hp, ite_true]
      obtain ⟨p0, p1⟩ := pw_bounds (w κ) (hw κ) (h1 κ) (win κ)
      have : 0 < pw (w κ) (win κ) := (div_pos hp (hZ κ)).trans_le (he κ)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    · simp only [r, hp, ite_false]; exact tendsto_const_nhds
  have := ge_of_tendsto' (hlim.const_add ((t + t0) / W + (∑ κ, π κ * y κ) / t)) hn
  simp only [mul_zero, sum_const_zero, add_zero, add_div] at this
  linarith

open OneKeyRepeats Filter Topology in
/-- retry_after for tries of unbounded time, through their cuts, as in OneKeyRepeats.retry_limit. -/
theorem retry_after_limit {K : Type*} [Fintype K] {Ω : ℕ → K → Type*} [∀ s κ, Fintype (Ω s κ)]
    (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ)
    (w : ∀ s κ, Ω s κ → ℝ) (hw : ∀ s κ ω, 0 ≤ w s κ ω) (h1 : ∀ s κ, ∑ ω, w s κ ω = 1)
    (win : ∀ s κ, Ω s κ → Bool) (τ : ∀ s κ, Ω s κ → ℝ) (hτ : ∀ s κ ω, 0 ≤ τ s κ ω)
    (e y Z p : K → ℝ) (hZ : ∀ κ, 0 < Z κ)
    (hp : ∀ κ, Tendsto (fun s => pw (w s κ) (win s κ)) atTop (𝓝 (p κ)))
    (he : ∀ κ, e κ / Z κ ≤ p κ) (hy : ∀ s κ, et (w s κ) (τ s κ) ≤ y κ / Z κ)
    (W t0 : ℝ) (hW : 0 < W)
    (level : ∀ s n t, 0 < t → ∑ κ, π κ * succ (w s κ) (win s κ) (τ s κ) n t ≤ (t + t0) / W) :
    ∑ κ, π κ * min 1 (e κ) ≤ 2 * Real.sqrt ((∑ κ, π κ * y κ) / W) + t0 / W :=
  of_limit π hπ e Z p hZ _ hp he _ fun s => retry_after π hπ (w s) (hw s) (h1 s) (win s) (τ s) (hτ s) _ y Z hZ
    (fun κ => (mul_div_cancel_left₀ _ (hZ κ).ne').le) (hy s) W t0 hW (level s)

/-- Theorem 8 without its void runs. Keys κ have law pk. The only hardness hypothesis is that the
solver repeating i.i.d. thinned tries on one key (at most n, cut at time t, then work t0) wins with
probability at most (t + t0)/W. Here f = cN M + C (K+1), M = max (sig+Psi) n, Z = max (1+Psi) zeta;
the page has K = 2 (cN + R) + 1. -/
theorem thinned_tries_full {Keys : Type*} [Fintype Keys] {Ω V : Keys → Type*} [∀ κ, Fintype (Ω κ)]
    [∀ κ, Fintype (V κ)] {Q : ℕ} {C cN K M Z : ℝ} (k : ∀ κ, Key (Ω κ) (V κ) Q C cN K M Z)
    (pk : Keys → ℝ) (p0 : ∀ κ, 0 ≤ pk κ) (p1 : ∑ κ, pk κ = 1)
    (hQ : 0 < Q) (hC : 0 < C) (hc : 0 ≤ cN) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hgc : ∀ κ ω v, 0 ≤ (k κ).gc ω v)
    (eps T W t0 : ℝ) (hT : 0 ≤ T) (hW : 0 < W) (hbad : ∑ κ, pk κ * (k κ).bad ≤ Q * eps)
    (level : ∀ n t, 0 < t →
      ∑ κ, pk κ * OneKeyRepeats.succ (k κ).tw (k κ).twin ((k κ).tt T) n t ≤ (t + t0) / W) :
    ∑ κ, pk κ * (k κ).fail ≤
      C * Q * eps + Q * Z + 2 * √((cN * M + C * (K + 1)) * Q * T / W) + t0 / W := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have h := retry_after pk p0 (fun κ => (k κ).tw) (fun κ => (k κ).tw_nonneg)
    (fun κ => (k κ).tw_sum hQ) (fun κ => (k κ).twin) (fun κ => (k κ).tt T) (fun κ x => by
      refine mul_nonneg (add_nonneg zero_le_one ?_) hT
      split_ifs
      · cases (k κ).sl x.1 x.2.1 with
        | none => simp
        | some v => exact add_nonneg (hgc κ _ v) ((k κ).hown _ v)
      · exact le_rfl)
    (fun κ => (k κ).e) (fun _ => (cN * M + C * (K + 1)) * Q * T) (fun _ => Q * C)
    (fun _ => by positivity)
    (fun κ => by rw [Key.pw_eq, Key.win_eq _ hQ])
    (fun κ => by
      rw [Key.et_eq, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right ((k κ).time_le hQ hC hc hM) hT) W t0 hW level
  rw [← sum_mul, p1, one_mul] at h
  calc _ ≤ ∑ κ, pk κ * (C * (k κ).bad + Q * Z + min 1 (k κ).e) :=
        sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ((k κ).fail_le hC.le hZ) (p0 κ)
    _ = C * ∑ κ, pk κ * (k κ).bad + (∑ κ, pk κ) * (Q * Z) + ∑ κ, pk κ * min 1 (k κ).e := by
        rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hbad hC.le
        rw [p1]; linarith

/-- A two-item chain (top = true, child = false), al = 1, four runs of mass 1/8, 1/8, 1/4, 1/2. -/
def exRun (ω : Fin 4) : Run Bool where
  R := univ
  A := univ
  par v := if v then none else some true
  junk v := if v then ω = 0 else ω = 0 ∨ ω = 1
  ok v := if v then ω = 2 ∨ ω = 3 else ω = 3

noncomputable def exKey : Key (Fin 4) Bool 2 4 1 1 2 0 where
  pr := ![1/8, 1/8, 1/4, 1/2]
  r := exRun
  lvl _ v := if v then 1 else 0
  al _ := 1
  Psi v := if v then 1 else 0
  zeta _ := 0
  n _ := 1
  sig _ := 1
  st := id
  Bad _ := ∅
  Sol ω v := ω = 0 ∧ v = true
  g _ _ := 1
  gc _ v := if v then 0 else 1
  own _ _ := 1
  sl _ i := some (i = 0)
  h0 ω := by fin_cases ω <;> norm_num
  h1 := by norm_num [Fin.sum_univ_succ]
  hQ ω := by simp [exRun]
  ha _ := by norm_num
  hP v := by cases v <;> simp
  good ω := ⟨by simp [exRun], by simp [exRun], fun p _ => by
    simp only [Run.kids, sum_filter]; cases p <;> simp [exRun, Phi]⟩
  hsig ω p _ := by
    have : ((exRun ω).kids p) ⊆ {false} := fun c hc => by
      simp only [Run.kids, mem_filter] at hc
      cases c <;> simp_all [exRun]
    exact_mod_cast card_le_card this
  hs _ := by norm_num
  hst v v' h := by rw [show v = v' from h]
  dec s := by
    cases s <;> simp [Pr, At, Run.TF, Run.J, exRun, Fin.sum_univ_four] <;> norm_num
  hg _ _ := by norm_num
  decT s := by simp [Pr, exRun]
  lift ω v hv := by
    simp only [Run.E, mem_filter] at hv
    cases v <;> fin_cases ω <;> simp_all [exRun]
  liftT t := le_of_eq (sum_congr rfl fun v _ => by cases v <;> simp [At, exRun])
  hown _ _ := by norm_num
  ownT := by simp [exRun, Fin.sum_univ_four]; norm_num
  slots ω := ⟨fun v => by cases v <;> simp [exRun, Fin.exists_fin_two], fun i j v hi hj => by
    fin_cases i <;> fin_cases j <;> cases v <;> simp_all⟩
  hC v := by cases v <;> norm_num [Phi]
  hM v := by cases v <;> norm_num
  hZ v := by simp

/-- the hypotheses are satisfiable and the weight bound is attained: fail = e = 1/2, bad = 0 -/
theorem tight : exKey.fail = 1 / 2 ∧ exKey.e = 1 / 2 ∧ exKey.bad = 0 := by
  refine ⟨?_, ?_, by simp [Key.bad, exKey]⟩
  · simp only [Key.fail, sum_filter]
    simp [exKey, Run.Fail, exRun, Fin.sum_univ_four]; norm_num
  · simp only [Key.e, sum_filter]
    simp [exKey, exRun, Fin.sum_univ_four, Phi]; norm_num

/-! ### One path of depth 64, at the page's parameters -/

/-- the decoder's parameter m at each height -/
def m64 (h : ℕ) : ℕ := [114, 112, 111, 109, 107, 106, 104, 102, 100, 99, 97, 95, 94, 92, 90, 89, 87, 85, 84, 82, 80, 78,
  77, 75, 73, 72, 70, 68, 66, 65, 63, 61, 60, 58, 56, 55, 53, 51, 49, 48, 46, 44, 43, 41, 39, 37, 36,
  34, 32, 31, 29, 27, 25, 24, 22, 20, 18, 17, 15, 13, 11, 9, 8, 6].getD h 6
/-- 10^4 (1 + Psi) at each height -/
def x64 (h : ℕ) : ℕ := [10000, 10150, 10306, 10465, 10630, 10801, 10976, 11157, 11345, 11540, 11740, 11948, 12164,
  12387, 12619, 12860, 13109, 13369, 13640, 13920, 14213, 14520, 14841, 15174, 15524, 15892, 16274,
  16677, 17102, 17551, 18020, 18517, 19045, 19597, 20185, 20813, 21473, 22181, 22942, 23763, 24631,
  25572, 26595, 27685, 28878, 30190, 31640, 33204, 34948, 36906, 39045, 41475, 44263, 47497, 51125,
  55420, 60593, 66956, 74456, 84079, 96921, 115013, 142617, 182550, 259221].getD h 0

theorem table64 : (∀ h < 64, 6 ≤ m64 h ∧ 10000 ≤ x64 h ∧ x64 h * (32 * m64 h) ≤ 36670000 ∧
      x64 h * (100 * m64 h) ≤ x64 (h + 1) * (100 * m64 h) + x64 h * 32 - x64 (h + 1) * 200 ∧
      x64 (h + 1) * 200 ≤ x64 (h + 1) * (100 * m64 h) + x64 h * 32) ∧
    ∀ j ≤ 64, x64 j ≤ 260000 ∧ ∀ i ≤ j, x64 i ≤ x64 j := by decide +kernel

noncomputable def al64 (h : ℕ) : ℝ := 1.68 / ((m64 h : ℝ) - 2)
noncomputable def Psi64 (h : ℕ) : ℝ := x64 h / 10000 - 1

/-- With al = 1.68/(m-2) and n = 2km from Lemma 7 at k = 16, these weights serve a path of 64
levels, which may skip levels, with C = 26 and max (1+Psi) n = 3667. -/
theorem path64 {V : Type*} (h : V → ℕ) (hh : ∀ v, h v < 64) :
    (∀ v, 6 ≤ m64 (h v) ∧ 0 ≤ al64 (h v) ∧ 0 ≤ Psi64 (h v) ∧
      1 + Phi (al64 ∘ h) (Psi64 ∘ h) v ≤ 26 ∧ (1 + Psi64 (h v)) * (2 * 16 * m64 (h v)) ≤ 3667) ∧
    ∀ c p, h c < h p → Phi (al64 ∘ h) (Psi64 ∘ h) c ≤ Psi64 (h p) := by
  have step : ∀ v, 1 + Phi (al64 ∘ h) (Psi64 ∘ h) v ≤ x64 (h v + 1) / 10000 := fun v => by
    obtain ⟨a, -, -, d, e⟩ := table64.1 _ (hh v)
    have a' : (6:ℝ) ≤ m64 (h v) := by exact_mod_cast a
    have d' : (x64 (h v) : ℝ) * (100 * m64 (h v)) + x64 (h v + 1) * 200
        ≤ x64 (h v + 1) * (100 * m64 (h v)) + x64 (h v) * 32 := by
      exact_mod_cast (Nat.le_sub_iff_add_le e).1 d
    have m2 : (0:ℝ) < m64 (h v) - 2 := by linarith
    have : 1 + Phi (al64 ∘ h) (Psi64 ∘ h) v
        = x64 (h v) / 10000 * (m64 (h v) - 0.32) / (m64 (h v) - 2) := by
      simp only [Phi, al64, Psi64, Function.comp]; field_simp; ring
    rw [this, div_le_iff₀ m2]; nlinarith
  refine ⟨fun v => ?_, fun c p hcp => ?_⟩
  · obtain ⟨a, b, c, -⟩ := table64.1 _ (hh v)
    have a' : (6:ℝ) ≤ m64 (h v) := by exact_mod_cast a
    have b' : (10000:ℝ) ≤ x64 (h v) := by exact_mod_cast b
    have c' : (x64 (h v) : ℝ) * (32 * m64 (h v)) ≤ 36670000 := by exact_mod_cast c
    have d' : (x64 (h v + 1) : ℝ) ≤ 260000 := by exact_mod_cast (table64.2 _ (hh v)).1
    refine ⟨a, div_nonneg (by norm_num) (by linarith), by unfold Psi64; linarith,
      by linarith [step v], by unfold Psi64; nlinarith⟩
  · have : (x64 (h c + 1) : ℝ) ≤ x64 (h p) := by exact_mod_cast (table64.2 _ (hh p).le).2 _ hcp
    have := step c
    unfold Psi64 at *; linarith

/-- At these weights, cN = 14, R = 2, Q = T = 2^84, W = 2^186 and t0 = 2^75, the bound of Theorem 8
is below 0.9. -/
theorem depth64 {Keys : Type*} [Fintype Keys] {Ω V : Keys → Type*} [∀ κ, Fintype (Ω κ)]
    [∀ κ, Fintype (V κ)] (k : ∀ κ, Key (Ω κ) (V κ) (2 ^ 84) 26 14 33 3667 (1 / 2 ^ 200))
    (pk : Keys → ℝ) (p0 : ∀ κ, 0 ≤ pk κ) (p1 : ∑ κ, pk κ = 1) (hgc : ∀ κ ω v, 0 ≤ (k κ).gc ω v)
    (hbad : ∑ κ, pk κ * (k κ).bad ≤ 2 ^ 84 * (1 / 2 ^ 129))
    (level : ∀ n t, 0 < t → ∑ κ, pk κ *
      OneKeyRepeats.succ (k κ).tw (k κ).twin ((k κ).tt (2 ^ 84)) n t ≤ (t + 2 ^ 75) / 2 ^ 186) :
    ∑ κ, pk κ * (k κ).fail < 0.9 := by
  have h := thinned_tries_full k pk p0 p1 (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) hgc (1 / 2 ^ 129) (2 ^ 84) (2 ^ 186) (2 ^ 75) (by positivity) (by positivity)
    (by exact_mod_cast hbad) level
  have s : √((14 * 3667 + 26 * (33 + 1)) * ((2 ^ 84 : ℕ) : ℝ) * 2 ^ 84 / 2 ^ 186) ≤ 0.447 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine h.trans_lt ?_
  have : (26:ℝ) * ((2 ^ 84 : ℕ) : ℝ) * (1 / 2 ^ 129) + ((2 ^ 84 : ℕ) : ℝ) * (1 / 2 ^ 200)
      + 2 ^ 75 / 2 ^ 186 < 0.005 := by norm_num
  linarith

/-- A path of 64 nodes, each below the next. Every Get succeeds, and the top is junk if b is set. -/
def chain (b : Bool) : Run (Fin 64) where
  R := univ
  A := univ
  par v := if h : v.1 + 1 < 64 then some ⟨v.1 + 1, h⟩ else none
  junk v := b = true ∧ v = 63
  ok _ := True

theorem chain_par {b : Bool} {c p : Fin 64} (h : (chain b).par c = some p) : c.1 + 1 = p.1 := by
  simp only [chain] at h
  split_ifs at h
  exact congrArg Fin.val (Option.some.inj h)

theorem chain_kids (b : Bool) (p : Fin 64) : ((chain b).kids p).card ≤ 1 :=
  card_le_one.2 fun a ha c hc => by
    have := chain_par (Run.kids_par ha)
    have := chain_par (Run.kids_par hc)
    exact Fin.ext (by omega)

/-- An attacker with the weights of path64, whose top is junk with probability p, and then hands
its solver a solution. -/
noncomputable def chainKey (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    Key Bool (Fin 64) (2 ^ 84) 26 14 33 3667 (1 / 2 ^ 200) where
  pr b := if b then p else 1 - p
  r := chain
  lvl _ v := v.1
  al := al64 ∘ Fin.val
  Psi := Psi64 ∘ Fin.val
  zeta _ := 1 / 2 ^ 220
  n v := 2 * 16 * m64 v.1
  sig _ := 1
  st := id
  Bad _ := ∅
  Sol b v := b = true ∧ v = 63
  g _ v := 2 * 16 * m64 v.1
  gc _ v := 14 * ((chain true).par v).elim (0:ℝ) fun p => 2 * 16 * (m64 p.1 : ℝ)
  own _ _ := 33
  sl _ := (slots_exist (2 ^ 84) (univ : Finset (Fin 64)) (by simp)).choose
  h0 b := by cases b <;> simp [p0, p1]
  h1 := by simp
  hQ _ := by simp [chain]
  ha v := ((path64 Fin.val Fin.isLt).1 v).2.1
  hP v := ((path64 Fin.val Fin.isLt).1 v).2.2.1
  good b := ⟨fun _ _ _ _ => mem_univ _, fun v _ p h => by have := chain_par h; omega, fun p _ => by
    rcases card_le_one_iff_subset_singleton.1 (chain_kids b p) with ⟨c, hc⟩
    rcases subset_singleton_iff.1 hc with h | h
    · rw [h, sum_empty]; exact ((path64 Fin.val Fin.isLt).1 p).2.2.1
    · have : c ∈ (chain b).kids p := h ▸ mem_singleton_self c
      have := chain_par (Run.kids_par this)
      rw [h, sum_singleton]; exact (path64 Fin.val Fin.isLt).2 c p (by omega)⟩
  hsig b p _ := by exact_mod_cast chain_kids b p
  hs _ := zero_le_one
  hst v v' h := by rw [show v = v' from h]
  dec s := by
    have a := ((path64 Fin.val Fin.isLt).1 s).2.1
    have nn : ∀ S : Bool → Finset (Fin 64), 0 ≤ Pr (fun b : Bool => if b then p else 1 - p) S s :=
      fun S => sum_nonneg fun b _ => mul_nonneg (by cases b <;> simp [p0, p1]) (by split_ifs <;> simp)
    have z : Pr (fun b : Bool => if b then p else 1 - p) (fun b => (chain b).TF) s = 0 := by
      simp [Pr, At, Run.TF, chain]
    rw [z]
    exact add_nonneg (mul_nonneg a (nn _)) (mul_nonneg (by positivity) (nn _))
  hg _ _ := by positivity
  decT s := le_of_eq (by simp [Pr, At, chain]; ring)
  lift b v hv := by simp only [Run.E, mem_filter] at hv; exact Or.inr hv.2.1
  liftT t := le_of_eq (sum_congr rfl fun v _ => by simp [At, chain]; ring)
  hown _ _ := by norm_num
  ownT := by simp [chain]; linarith
  slots _ := (slots_exist (2 ^ 84) (univ : Finset (Fin 64)) (by simp)).choose_spec
  hC v := ((path64 Fin.val Fin.isLt).1 v).2.2.2.1
  hM v := ((path64 Fin.val Fin.isLt).1 v).2.2.2.2
  hZ v := by
    have a := ((path64 Fin.val Fin.isLt).1 v).2.2.2.1
    have b := ((path64 Fin.val Fin.isLt).1 v).2.1
    have c := ((path64 Fin.val Fin.isLt).1 v).2.2.1
    simp only [Phi, Function.comp] at *
    have : 1 + Psi64 v.1 ≤ 26 := by nlinarith [mul_nonneg b c]
    calc _ ≤ (26:ℝ) * (1 / 2 ^ 220) := by gcongr
      _ ≤ _ := by norm_num

open OneKeyRepeats in
/-- If every try takes time at least T, then time t wins with probability at most pw t / T. -/
theorem succ_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (win : Ω → Bool) (τ : Ω → ℝ) (T : ℝ) (hT : 0 < T) (hτ : ∀ ω, T ≤ τ ω) (n : ℕ) :
    ∀ t, succ w win τ n t ≤ pw w win * max 0 t / T := by
  obtain ⟨q0, q1⟩ := pw_bounds w hw h1 win
  induction n with
  | zero => intro t; simp only [succ, Ex_zero, Won]; simp; positivity
  | succ n ih =>
    intro t
    have step : ∀ ω, Ex w n (fun l => if Won win (ω :: l) ∧ Tm win τ (ω :: l) ≤ t then (1:ℝ) else 0)
        ≤ if T ≤ t then (if win ω then 1 else 0) + pw w win * (t - T) / T else 0 := fun ω => by
      have a := hτ ω
      cases h : win ω
      · have := ih (t - τ ω)
        have e : Ex w n (fun l => if Won win (ω :: l) ∧ Tm win τ (ω :: l) ≤ t then (1:ℝ) else 0)
            = succ w win τ n (t - τ ω) := by
          simp only [succ, Won, Tm, h, Bool.false_or, Bool.false_eq_true, if_false, le_sub_iff_add_le']
        rw [e]; refine this.trans ?_
        split_ifs with ht hf
        · exact absurd hf (by simp)
        · rw [zero_add]; gcongr; exact max_le (by linarith) (by linarith)
        · rw [max_eq_left (by linarith)]; simp
      · have e : Ex w n (fun l => if Won win (ω :: l) ∧ Tm win τ (ω :: l) ≤ t then (1:ℝ) else 0)
            = if τ ω ≤ t then 1 else 0 := by
          simp only [Won, Tm, h, Bool.true_or, if_true, add_zero, true_and, Ex_const w h1]
        rw [e]
        by_cases ht : T ≤ t
        · have : 0 ≤ pw w win * (t - T) / T := by have := sub_nonneg.2 ht; positivity
          rw [if_pos ht]; split_ifs <;> simp_all <;> linarith
        · rw [if_neg ht, if_neg (by linarith)]
    rw [succ, Ex_succ]
    refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (step ω) (hw ω)).trans ?_
    by_cases ht : T ≤ t
    · simp only [if_pos ht, mul_add, sum_add_distrib, ← sum_mul, h1, mul_ite, mul_one, mul_zero]
      rw [max_eq_right (by linarith)]
      exact le_of_eq (by rw [pw]; field_simp; ring)
    · simp only [if_neg ht, mul_zero, sum_const_zero]; positivity

variable {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)

theorem chain_gc (b : Bool) (v : Fin 64) : 0 ≤ (chainKey p p0 p1).gc b v := by
  simp only [chainKey]; cases (chain true).par v <;> simp <;> positivity

/-- The attacker fails the extraction with probability p, with no bad challenge. -/
theorem chain_fail : (chainKey p p0 p1).fail = p ∧ (chainKey p p0 p1).bad = 0 := by
  refine ⟨?_, by simp [Key.bad, chainKey]⟩
  simp only [Key.fail, sum_filter]
  simp [chainKey, Run.Fail, chain]

/-- Up to p = QT/W = 2^-18 the hardness hypothesis of depth64 holds for it. So the hypotheses hold
together with failures far above the other terms of the bound. -/
theorem chain_hard (hp : p ≤ 1 / 2 ^ 18) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    OneKeyRepeats.succ (chainKey p p0 p1).tw (chainKey p p0 p1).twin
      ((chainKey p p0 p1).tt (2 ^ 84)) n t ≤ (t + 2 ^ 75) / 2 ^ 186 := by
  set k := chainKey p p0 p1 with hk
  have h := succ_le k.tw k.tw_nonneg (k.tw_sum (by positivity)) k.twin (k.tt (2 ^ 84)) (2 ^ 84)
    (by positivity) (fun x => by
      refine le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ?_)
      split_ifs
      · cases k.sl x.1 x.2.1 with
        | none => simp
        | some v => exact add_nonneg (chain_gc p0 p1 _ v) (k.hown _ v)
      · exact le_rfl) n t
  have e : k.e ≤ p * 26 := by
    have := k.hC 63
    simp only [Key.e, sum_filter]
    simp only [hk, chainKey, chain] at this ⊢
    simp
    exact mul_le_mul_of_nonneg_left this p0
  rw [Key.pw_eq, Key.win_eq _ (by positivity), max_eq_right ht.le] at h
  refine h.trans ?_
  have : k.e / (((2 ^ 84 : ℕ) : ℝ) * 26) ≤ 1 / 2 ^ 102 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  calc _ ≤ 1 / 2 ^ 102 * t / 2 ^ 84 := by gcongr
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- An attacker that fails the extraction with probability 0.9 or more breaks that hypothesis. -/
theorem chain_breaks (hp : 0.9 ≤ p) : ∃ n t, 0 < t ∧ (t + 2 ^ 75) / 2 ^ 186 <
    OneKeyRepeats.succ (chainKey p p0 p1).tw (chainKey p p0 p1).twin
      ((chainKey p p0 p1).tt (2 ^ 84)) n t := by
  by_contra h
  push Not at h
  have := depth64 (Keys := Unit) (fun _ => chainKey p p0 p1) (fun _ => 1) (by simp) (by simp)
    (fun _ => chain_gc p0 p1) (by simp [(chain_fail p0 p1).2]) (by simpa using h)
  simp only [univ_unique, sum_singleton, one_mul, (chain_fail p0 p1).1] at this
  linarith

section choice
open Real
variable {V : Type*}

/-- Path (sig = 1, al = x/lam, x = 1+Psi): x at the parent is 1+Phi = x(1+x/lam). -/
noncomputable def px (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => px lam n * (1 + px lam n / lam)

theorem px_ge (lam : ℝ) (hl : 0 < lam) (n : ℕ) : 1 ≤ px lam n := by
  induction n with
  | zero => simp [px]
  | succ n ih =>
    have : 0 ≤ px lam n / lam := by positivity
    simp only [px]; nlinarith

theorem px_mono (lam : ℝ) (hl : 0 < lam) : Monotone (px lam) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have := px_ge lam hl n
  have : 0 ≤ px lam n / lam := by positivity
  simp only [px]; nlinarith

theorem px_inv (lam : ℝ) (hl : 0 < lam) (n : ℕ) : 1 - n / lam ≤ 1 / px lam n := by
  induction n with
  | zero => simp [px]
  | succ n ih =>
    have h := px_ge lam hl n
    have e : 1 / px lam (n + 1) = 1 / px lam n - 1 / (lam + px lam n) := by
      simp only [px]; field_simp; ring
    have : 1 / (lam + px lam n) ≤ 1 / lam := one_div_le_one_div_of_le hl (by linarith)
    rw [e]; push_cast; rw [add_div]; linarith

/-- Path: heights 0..L-1, at most one needed child, lam = L/(1-1/C): Psi = px(height)-1 is a
potential for al = (1+Psi)/lam and 1+Phi <= C. -/
theorem path_choice (L : ℕ) (hL : 1 ≤ L) (C : ℝ) (hC : 1 < C) (h : V → ℕ) (hh : ∀ v, h v < L) :
    let lam := L / (1 - 1 / C)
    let Psi := fun v => px lam (h v) - 1
    let al := fun v => (1 + Psi v) / lam
    (∀ v, 0 ≤ Psi v) ∧ (∀ v, 0 < al v) ∧ (∀ v, 1 + Phi al Psi v ≤ C) ∧
    ∀ (p : V) (S : Finset V), S.card ≤ 1 → (∀ c ∈ S, h c < h p) →
      ∑ c ∈ S, Phi al Psi c ≤ Psi p := by
  intro lam Psi al
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have h1 : 0 < 1 - 1 / C := by rw [sub_pos, div_lt_one (by linarith)]; exact hC
  have hl : 0 < lam := div_pos hL' h1
  have hP : ∀ v, 0 ≤ Psi v := fun v => sub_nonneg.2 (px_ge lam hl _)
  have e : ∀ v, 1 + Phi al Psi v = px lam (h v + 1) := fun v => by
    simp only [Phi, al, Psi, px]; ring
  refine ⟨hP, fun v => div_pos (by linarith [hP v]) hl, fun v => ?_, fun p S hS hc => ?_⟩
  · rw [e]
    refine (px_mono lam hl (show h v + 1 ≤ L from hh v)).trans ?_
    have a := px_inv lam hl L
    have b : (L:ℝ) / lam = 1 - 1 / C := by simp only [lam]; field_simp
    have c := px_ge lam hl L
    rw [b] at a
    exact (one_div_le_one_div (by linarith) (by linarith)).1 (by linarith)
  · have : Nonempty V := ⟨p⟩
    rcases card_le_one_iff_subset_singleton.1 hS with ⟨c, hc'⟩
    rcases subset_singleton_iff.1 hc' with rfl | rfl
    · simpa using hP p
    · have := px_mono lam hl (show h c + 1 ≤ h p from hc c (mem_singleton_self c))
      have := e c
      simp only [sum_singleton, Psi] at *; linarith

/-- L counts the levels with al > 0: with one more level the potential exceeds C (L=1, C=2, lam=2). -/
theorem path_levels : (2:ℝ) < px ((1:ℕ) / (1 - 1 / 2)) 2 := by norm_num [px]

/-- All leaves. h = height <= L, nu = unfolded size <= N. The potential is explicit and depends
on (height, size) only. -/
theorem all_choice (L : ℕ) (hL : 1 ≤ L) (sig N : ℝ) (hs : 0 < sig) (h : V → ℕ) (nu : V → ℝ)
    (hh : ∀ v, h v ≤ L) (h1 : ∀ v, 1 ≤ nu v) (hN : ∀ v, nu v ≤ N) :
    let lam := (sig + exp 1) * L + √(exp 1 * sig * N * L)
    let B := exp 1 * sig / (lam - exp 1 * L)
    let al := fun v => (sig + B * nu v) / lam
    let Psi := fun v => (1 + 1 / (L:ℝ)) ^ h v * (sig * (nu v - 1) + B * h v * nu v) / lam
    (∀ v, 0 ≤ Psi v) ∧ (∀ v, 0 < al v) ∧ (∀ v, al v ≤ 1 / L) ∧ (∀ v, Psi v ≤ B * nu v) ∧
    (∀ v, sig + Psi v ≤ al v * lam) ∧
    (∀ v, 1 + Phi al Psi v ≤ 2 * (1 + √(exp 1 * sig * N / L))) ∧
    ∀ (p : V) (S : Finset V), (∀ c ∈ S, h c < h p) → 1 + ∑ c ∈ S, nu c ≤ nu p →
      ∑ c ∈ S, Phi al Psi c ≤ Psi p := by
  intro lam B al Psi
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0:ℝ) < L := by linarith
  have he := exp_pos 1
  set s := √(exp 1 * sig * N * L) with hsd
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hl : 0 < lam := by simp only [lam]; positivity
  have hd : lam - exp 1 * L = sig * L + s := by simp only [lam]; ring
  have hd0 : 0 < sig * L + s := by positivity
  have hB : B * (sig * L + s) = exp 1 * sig := by simp only [B, hd]; field_simp
  have hB0 : 0 < B := by simp only [B, hd]; positivity
  have hBl : B * lam = exp 1 * sig + exp 1 * B * L := by
    have : lam = sig * L + s + exp 1 * L := by linarith
    rw [this]; linarith
  have hrho : (1:ℝ) ≤ 1 + 1 / (L:ℝ) := by simp
  have hP : ∀ v, 0 ≤ Psi v := fun v => by
    have := sub_nonneg.2 (h1 v); have : 0 ≤ nu v := by linarith
    simp only [Psi]; positivity
  have ha : ∀ v, 0 < al v := fun v => by
    have : 0 ≤ nu v := by linarith [h1 v]
    simp only [al]; positivity
  have hBN : ∀ v, B * nu v * L ≤ s := fun v => by
    have hN0 : 0 < N := by linarith [h1 v, hN v]
    have ss : s * s = exp 1 * sig * N * L := mul_self_sqrt (by positivity)
    have a : B * nu v * L ≤ B * N * L := by have := hN v; gcongr
    refine a.trans (le_of_mul_le_mul_right ?_ hd0)
    have : B * N * L * (sig * L + s) = s * s := by rw [ss, ← hB]; ring
    rw [this]; nlinarith [mul_nonneg hs0 (mul_pos hs hL').le]
  have haL : ∀ v, al v ≤ 1 / L := fun v => by
    simp only [al]; rw [div_le_div_iff₀ hl hL']
    have := hBN v; have := mul_pos he hL'
    simp only [lam]; nlinarith
  have hpow : ∀ v, (1 + 1 / (L:ℝ)) ^ h v ≤ exp 1 := fun v => by
    refine (pow_le_pow_right₀ hrho (hh v)).trans ?_
    calc (1 + 1 / (L:ℝ)) ^ L ≤ (exp (1 / L)) ^ L := by
          gcongr; linarith [add_one_le_exp (1 / (L:ℝ))]
      _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
  have hPB : ∀ v, Psi v ≤ B * nu v := fun v => by
    have n0 : 0 ≤ nu v := by linarith [h1 v]
    have n1 := sub_nonneg.2 (h1 v)
    have hv : (h v : ℝ) ≤ L := by exact_mod_cast hh v
    simp only [Psi]; rw [div_le_iff₀ hl]
    calc _ ≤ exp 1 * (sig * nu v + B * L * nu v) := by
          have := hpow v
          gcongr; linarith
      _ = nu v * (B * lam) := by rw [hBl]; ring
      _ = _ := by ring
  refine ⟨hP, ha, haL, hPB, fun v => ?_, fun v => ?_, fun p S hc hn => ?_⟩
  · simp only [al]; rw [div_mul_cancel₀ _ hl.ne']; linarith [hPB v]
  · have hN0 : 0 < N := by linarith [h1 v, hN v]
    have a : √(exp 1 * sig * N / L) = s / L := by
      rw [show exp 1 * sig * N / L = exp 1 * sig * N * L / L ^ 2 by field_simp,
        sqrt_div' _ (by positivity), sqrt_sq hL'.le]
    have b : Psi v ≤ s / L := (hPB v).trans ((le_div_iff₀ hL').2 (hBN v))
    have c : al v ≤ 1 := (haL v).trans ((div_le_one hL').2 hL1)
    rw [a]; simp only [Phi]; nlinarith [hP v, ha v]
  · have step : ∀ c ∈ S, Phi al Psi c ≤
        (1 + 1 / (L:ℝ)) ^ h p * (sig + B * h p) / lam * nu c := fun c hcS => by
      have n0 : 0 ≤ nu c := by linarith [h1 c]
      have n1 := sub_nonneg.2 (h1 c)
      have hv : (h c : ℝ) + 1 ≤ h p := by exact_mod_cast hc c hcS
      have q1 : (1:ℝ) ≤ (1 + 1 / (L:ℝ)) ^ h p := one_le_pow₀ hrho
      have q2 : (1 + 1 / (L:ℝ)) ^ (h c + 1) ≤ (1 + 1 / (L:ℝ)) ^ h p :=
        pow_le_pow_right₀ hrho (hc c hcS)
      calc Phi al Psi c ≤ al c + (1 + 1 / (L:ℝ)) * Psi c := by
            simp only [Phi]; have := haL c; have := hP c; gcongr
        _ = (1 * (sig + B * nu c) + (1 + 1 / (L:ℝ)) ^ (h c + 1) *
              (sig * (nu c - 1) + B * h c * nu c)) / lam := by simp only [al, Psi]; ring
        _ ≤ ((1 + 1 / (L:ℝ)) ^ h p * (sig + B * nu c) + (1 + 1 / (L:ℝ)) ^ h p *
              (sig * (nu c - 1) + B * h c * nu c)) / lam := by gcongr
        _ = (1 + 1 / (L:ℝ)) ^ h p * (sig + B * (h c + 1)) / lam * nu c := by ring
        _ ≤ _ := by gcongr
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum]
    calc _ ≤ (1 + 1 / (L:ℝ)) ^ h p * (sig + B * h p) / lam * (nu p - 1) := by
          gcongr; linarith
      _ = (1 + 1 / (L:ℝ)) ^ h p * (sig * (nu p - 1) + B * h p * (nu p - 1)) / lam := by ring
      _ ≤ _ := by simp only [Psi]; gcongr; linarith

/-- The weights of Lemma 8(b) of the four-challenge merge: node v has sg v <= sig slots, nu counts
every slot, and lam = (sig+e)L + sqrt(e N L). -/
theorem all_choice_slots (L : ℕ) (hL : 1 ≤ L) (sig N : ℝ) (hs : 0 < sig) (h : V → ℕ) (nu sg : V → ℝ)
    (hh : ∀ v, h v ≤ L) (g0 : ∀ v, 0 ≤ sg v) (g1 : ∀ v, sg v ≤ sig) (h2 : ∀ v, 1 + sg v ≤ nu v)
    (hN : ∀ v, nu v ≤ N) :
    let lam := (sig + exp 1) * L + √(exp 1 * N * L)
    let B := exp 1 / (lam - exp 1 * L)
    let al := fun v => (sg v + B * nu v) / lam
    let Psi := fun v => (1 + 1 / (L:ℝ)) ^ h v * (nu v - 1 - sg v + B * h v * (nu v - 1)) / lam
    (∀ v, 0 ≤ Psi v) ∧ (∀ v, 0 < al v) ∧ (∀ v, al v ≤ 1 / L) ∧ (∀ v, Psi v ≤ B * nu v) ∧
    (∀ v, sg v + Psi v ≤ al v * lam) ∧
    (∀ v, 1 + Phi al Psi v ≤ 2 * (1 + √(exp 1 * N / L))) ∧
    ∀ (p : V) (S : Finset V), (∀ c ∈ S, h c < h p) → S.card ≤ sg p →
      1 + ∑ c ∈ S, nu c + (sg p - S.card) ≤ nu p → ∑ c ∈ S, Phi al Psi c ≤ Psi p := by
  intro lam B al Psi
  have h1 : ∀ v, 1 ≤ nu v := fun v => by linarith [h2 v, g0 v]
  have h3 : ∀ v, 0 ≤ nu v - 1 - sg v := fun v => by linarith [h2 v]
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0:ℝ) < L := by linarith
  have he := exp_pos 1
  set s := √(exp 1 * N * L) with hsd
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hl : 0 < lam := by simp only [lam]; positivity
  have hd : lam - exp 1 * L = sig * L + s := by simp only [lam]; ring
  have hd0 : 0 < sig * L + s := by positivity
  have hB : B * (sig * L + s) = exp 1 := by simp only [B, hd]; field_simp
  have hB0 : 0 < B := by simp only [B, hd]; positivity
  have hBl : B * lam = exp 1 + exp 1 * B * L := by
    have : lam = sig * L + s + exp 1 * L := by linarith
    rw [this]; linarith
  have hrho : (1:ℝ) ≤ 1 + 1 / (L:ℝ) := by simp
  have hP : ∀ v, 0 ≤ Psi v := fun v => by
    have := sub_nonneg.2 (h1 v); have := h3 v
    simp only [Psi]; positivity
  have ha : ∀ v, 0 < al v := fun v => by
    have : 0 < nu v := by linarith [h1 v]
    have := g0 v
    simp only [al]; positivity
  have hBN : ∀ v, B * nu v * L ≤ s := fun v => by
    have hN0 : 0 < N := by linarith [h1 v, hN v]
    have ss : s * s = exp 1 * N * L := mul_self_sqrt (by positivity)
    have a : B * nu v * L ≤ B * N * L := by have := hN v; gcongr
    refine a.trans (le_of_mul_le_mul_right ?_ hd0)
    have : B * N * L * (sig * L + s) = s * s := by rw [ss]; linear_combination N * L * hB
    rw [this]; nlinarith [mul_nonneg hs0 (mul_pos hs hL').le]
  have haL : ∀ v, al v ≤ 1 / L := fun v => by
    simp only [al]; rw [div_le_div_iff₀ hl hL']
    have := hBN v; have := mul_pos he hL'
    have := mul_le_mul_of_nonneg_right (g1 v) hL'.le
    simp only [lam]; nlinarith
  have hpow : ∀ v, (1 + 1 / (L:ℝ)) ^ h v ≤ exp 1 := fun v => by
    refine (pow_le_pow_right₀ hrho (hh v)).trans ?_
    calc (1 + 1 / (L:ℝ)) ^ L ≤ (exp (1 / L)) ^ L := by
          gcongr; linarith [add_one_le_exp (1 / (L:ℝ))]
      _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
  have hPB : ∀ v, Psi v ≤ B * nu v := fun v => by
    have n0 : 0 ≤ nu v := by linarith [h1 v]
    have n1 := sub_nonneg.2 (h1 v)
    have hv : (h v : ℝ) ≤ L := by exact_mod_cast hh v
    simp only [Psi]; rw [div_le_iff₀ hl]
    calc _ ≤ exp 1 * (nu v + B * L * nu v) := by
          have := hpow v; have := h3 v; have := g0 v
          gcongr <;> linarith
      _ = nu v * (B * lam) := by rw [hBl]; ring
      _ = _ := by ring
  refine ⟨hP, ha, haL, hPB, fun v => ?_, fun v => ?_, fun p S hc hS hn => ?_⟩
  · simp only [al]; rw [div_mul_cancel₀ _ hl.ne']; linarith [hPB v]
  · have hN0 : 0 < N := by linarith [h1 v, hN v]
    have a : √(exp 1 * N / L) = s / L := by
      rw [show exp 1 * N / L = exp 1 * N * L / L ^ 2 by field_simp,
        sqrt_div' _ (by positivity), sqrt_sq hL'.le]
    have b : Psi v ≤ s / L := (hPB v).trans ((le_div_iff₀ hL').2 (hBN v))
    have c : al v ≤ 1 := (haL v).trans ((div_le_one hL').2 hL1)
    rw [a]; simp only [Phi]; nlinarith [hP v, ha v]
  · have step : ∀ c ∈ S, Phi al Psi c ≤
        (1 + 1 / (L:ℝ)) ^ h p / lam * ((1 + B * h p) * nu c - 1) := fun c hcS => by
      have n0 : 0 ≤ nu c := by linarith [h1 c]
      have n1 := sub_nonneg.2 (h1 c)
      have n2 := h3 c
      have n3 := g0 c
      have hv : (h c : ℝ) + 1 ≤ h p := by exact_mod_cast hc c hcS
      have q1 : (1:ℝ) ≤ (1 + 1 / (L:ℝ)) ^ h p := one_le_pow₀ hrho
      have q2 : (1 + 1 / (L:ℝ)) ^ (h c + 1) ≤ (1 + 1 / (L:ℝ)) ^ h p :=
        pow_le_pow_right₀ hrho (hc c hcS)
      calc Phi al Psi c ≤ al c + (1 + 1 / (L:ℝ)) * Psi c := by
            simp only [Phi]; have := haL c; have := hP c; gcongr
        _ = (1 * (sg c + B * nu c) + (1 + 1 / (L:ℝ)) ^ (h c + 1) *
              (nu c - 1 - sg c + B * h c * (nu c - 1))) / lam := by simp only [al, Psi]; ring
        _ ≤ ((1 + 1 / (L:ℝ)) ^ h p * (sg c + B * nu c) + (1 + 1 / (L:ℝ)) ^ h p *
              (nu c - 1 - sg c + B * h c * nu c)) / lam := by gcongr; linarith
        _ = (1 + 1 / (L:ℝ)) ^ h p / lam * ((1 + B * (h c + 1)) * nu c - 1) := by ring
        _ ≤ _ := by gcongr
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have b0 : 0 ≤ B * h p := by positivity
    have : (1 + B * h p) * ∑ c ∈ S, nu c - S.card ≤ nu p - 1 - sg p + B * h p * (nu p - 1) := by
      have := mul_le_mul_of_nonneg_left (show ∑ c ∈ S, nu c ≤ nu p - 1 by linarith) b0
      linarith
    calc _ ≤ (1 + 1 / (L:ℝ)) ^ h p / lam * (nu p - 1 - sg p + B * h p * (nu p - 1)) := by gcongr
      _ = _ := by simp only [Psi]; ring

/-- The integer m for a wanted al < 1/2: m >= 6, 1.68/(m-2) <= al, and
(sig+Psi) n <= k lam (3.36 + 6 al) when sig+Psi <= al lam, n = 2km. -/
theorem f_factor (al x lam k : ℝ) (ha : 0 < al) (h2 : al < 1 / 2)
    (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : x ≤ al * lam) :
    ∃ m : ℕ, 6 ≤ m ∧ 1.68 / ((m:ℝ) - 2) ≤ al ∧ x * (2 * k * m) ≤ k * lam * (3.36 + 6 * al) := by
  have c1 := Nat.le_ceil (1.68 / al)
  have c2 := (Nat.ceil_lt_add_one (show 0 ≤ 1.68 / al by positivity)).le
  have c3 : (3:ℝ) < 1.68 / al := by rw [lt_div_iff₀ ha]; linarith
  have c4 : 3 < ⌈1.68 / al⌉₊ := by exact_mod_cast c3.trans_le c1
  refine ⟨⌈1.68 / al⌉₊ + 2, by omega, ?_, ?_⟩
  · push_cast; rw [add_sub_cancel_right, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ ha] at c1; linarith
  · push_cast
    have e : al * (1.68 / al) = 1.68 := by field_simp
    have : al * (2 * ((⌈1.68 / al⌉₊:ℝ) + 2)) ≤ 3.36 + 6 * al := by
      have := mul_le_mul_of_nonneg_left c2 ha.le
      nlinarith
    calc _ ≤ al * lam * (2 * k * ((⌈1.68 / al⌉₊:ℝ) + 2)) := by gcongr
      _ = k * lam * (al * (2 * ((⌈1.68 / al⌉₊:ℝ) + 2))) := by ring
      _ ≤ _ := by gcongr
end choice

#print axioms weights
#print axioms Key.try_spec
#print axioms Key.win_eq
#print axioms Key.time_le
#print axioms path_choice
#print axioms all_choice
#print axioms f_factor
#print axioms retry_after
#print axioms retry_after_limit
#print axioms thinned_tries_full
#print axioms thin
#print axioms thinned_race
#print axioms thin_needs_state
#print axioms slots_exist
#print axioms Key.gets_time
#print axioms tight
#print axioms path64
#print axioms depth64
#print axioms chain_fail
#print axioms chain_hard
#print axioms chain_breaks
#print axioms all_choice_slots
end PotentialWeights
