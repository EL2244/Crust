import FiniteWeights.FiniteProbability
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset Classical ChallengeRewinding
noncomputable section
namespace Fork
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- mass of a pair event under two independent draws -/
def Pr2 (w : Ω → ℝ) (C : Ω → Ω → Prop) : ℝ := ∑ ω, w ω * Pr w (C ω)

lemma Pr_congr {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) : Pr w A = Pr w B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]

lemma Pr_fiber {ι : Type*} (I : Finset ι) (A : Ω → Prop) (f : Ω → ι) (h : ∀ ω, A ω → f ω ∈ I) :
    Pr w A = ∑ i ∈ I, Pr w (fun ω => A ω ∧ f ω = i) := by
  unfold Pr; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω
  · simp [hA, h ω hA]
  · simp [hA]

/-- A value other than the plurality value leaves at least the non-plurality mass. -/
lemma plurality_leaves {α : Type*} (t : Ω → Prop) (val : Ω → α) (p u : α)
    (hp : Pr w (fun ω => t ω ∧ val ω = u) ≤ Pr w (fun ω => t ω ∧ val ω = p)) :
    Pr w (fun ω => t ω ∧ val ω ≠ p) ≤ Pr w (fun ω => t ω ∧ val ω ≠ u) := by
  have h1 := Pr_split (w := w) t (fun ω => val ω = u)
  have h2 := Pr_split (w := w) t (fun ω => val ω = p)
  simp only [ne_eq]; linarith

/-- Two-run lemma, abstract form. Items i in I; D = "differs from the table"; fst names one item at
which a differing run touches with a non-plurality value. -/
theorem two_run {ι α : Type*} (hw : ∀ ω, 0 ≤ w ω) (I : Finset ι) (t : ι → Ω → Prop) (val : ι → Ω → α)
    (p : ι → α) (D : Ω → Prop)
    (hp : ∀ i ω, t i ω → Pr w (fun x => t i x ∧ val i x = val i ω) ≤ Pr w (fun x => t i x ∧ val i x = p i))
    (hD : ∀ ω, D ω → ∃ i ∈ I, t i ω ∧ val i ω ≠ p i) :
    Pr w D ^ 2 ≤ I.card * Pr2 w (fun ω x => ∃ i ∈ I, t i ω ∧ t i x ∧ val i x ≠ val i ω) := by
  by_cases hI : I.Nonempty
  swap
  · have : Pr w D = 0 := by
      unfold Pr; refine sum_eq_zero fun ω _ => if_neg fun h => ?_
      obtain ⟨i, hi, _⟩ := hD ω h; exact hI ⟨i, hi⟩
    rw [not_nonempty_iff_eq_empty] at hI
    simp [this, hI]
  obtain ⟨i0, _⟩ := hI
  have : ∀ ω, ∃ i, D ω → i ∈ I ∧ t i ω ∧ val i ω ≠ p i := fun ω => by
    by_cases h : D ω
    · obtain ⟨i, h1, h2⟩ := hD ω h; exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨i0, fun h' => absurd h' h⟩
  choose fst hf using this
  set mu : ι → ℝ := fun i => Pr w (fun ω => D ω ∧ fst ω = i) with hmu
  rw [Pr_fiber I D fst fun ω h => (hf ω h).1]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∑ i ∈ I, mu i ^ 2 = ∑ ω, w ω * (if D ω then mu (fst ω) else 0) := by
    have : ∀ i, mu i ^ 2 = ∑ ω, if D ω ∧ fst ω = i then w ω * mu i else 0 := fun i => by
      rw [sq]; nth_rewrite 1 [hmu]; simp only [Pr]; rw [sum_mul]
      exact sum_congr rfl fun ω _ => by split_ifs <;> simp
    simp_rw [this]; rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : D ω
    · simp [h, (hf ω h).1]
    · simp [h]
  refine e.le.trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω))
  split_ifs with h
  · obtain ⟨h1, h2, _⟩ := hf ω h
    calc mu (fst ω) ≤ Pr w (fun x => t (fst ω) x ∧ val (fst ω) x ≠ p (fst ω)) :=
          Pr_mono hw fun x ⟨a, b⟩ => b ▸ (hf x a).2
      _ ≤ _ := plurality_leaves _ _ _ _ (hp _ ω h2)
      _ ≤ _ := Pr_mono hw fun x ⟨a, b⟩ => ⟨fst ω, h1, h2, a, b⟩
  · exact Pr_nonneg hw _

/-- A hash-tree shape: nodes V, preimages A, digests Dg. -/
structure Shape (V A Dg : Type*) where
  par : V → Option V
  dep : V → ℕ
  dep_lt : ∀ v p, par v = some p → dep p < dep v
  h : V → A → Dg
  slot : V → A → Dg

/-- op is a valid partial opening under root digest r -/
def Shape.Valid {V A Dg : Type*} (S : Shape V A Dg) (r : Dg) (op : V → Option A) : Prop :=
  ∀ v a, op v = some a → (S.par v = none → S.h v a = r) ∧
    ∀ p, S.par v = some p → ∃ b, op p = some b ∧ S.h v a = S.slot v b

/-- Opening any set of nodes that is closed under parents, in a tree that was built correctly, is valid. -/
theorem Shape.valid_of_tree {V A Dg : Type*} (S : Shape V A Dg) (r : Dg) (lab : V → A) (O : V → Prop)
    (h0 : ∀ v, S.par v = none → S.h v (lab v) = r) (h1 : ∀ v p, S.par v = some p → S.h v (lab v) = S.slot v (lab p))
    (hO : ∀ v p, S.par v = some p → O v → O p) : S.Valid r fun v => if O v then some (lab v) else none := by
  intro v a h
  simp only [ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false] at h
  obtain ⟨o, rfl⟩ := h
  exact ⟨h0 v, fun p hp => ⟨lab p, if_pos (hO v p hp o), h1 v p hp⟩⟩

/-- two openings hold a node collision -/
def Shape.Coll {V A Dg : Type*} (S : Shape V A Dg) (op op' : V → Option A) : Prop :=
  ∃ v a a', op v = some a ∧ op' v = some a' ∧ a ≠ a' ∧ S.h v a = S.h v a'

lemma topdown {V A Dg B : Type*} (S : Shape V A Dg) (F : V → Option B → B) :
    ∃ π : V → B, ∀ v, π v = F v ((S.par v).map π) := by
  let G : ∀ v, (∀ u, S.dep u < S.dep v → B) → B := fun v ih =>
    match hp : S.par v with
    | none => F v none
    | some p => F v (some (ih p (S.dep_lt v p hp)))
  have wf : WellFounded (fun u v : V => S.dep u < S.dep v) := (measure S.dep).wf
  refine ⟨wf.fix G, fun v => ?_⟩
  rw [wf.fix_eq]
  simp only [G]
  split <;> rename_i hp <;> simp [hp]

/-- The two-run lemma for hash trees at one fork state, one plurality tree per ROOT. U = useful with a listed
preimage, R = listed roots. The table depends on (w, U, rt, op) only. -/
theorem tree_two_run {V A Dg : Type*} [Fintype V] (hw : ∀ ω, 0 ≤ w ω) (S : Shape V A Dg)
    (U : Ω → Prop) (rt : Ω → Dg) (op : Ω → V → Option A) (R : Finset Dg)
    (hR : ∀ ω, U ω → rt ω ∈ R) (hv : ∀ ω, U ω → S.Valid (rt ω) (op ω)) :
    ∃ π : Dg → V → Option A,
      Pr w (fun ω => U ω ∧ ∃ v, op ω v ≠ none ∧ op ω v ≠ π (rt ω) v) ^ 2 ≤
        (R.card * Fintype.card V : ℕ) * Pr2 w (fun ω x => U ω ∧ U x ∧ S.Coll (op ω) (op x)) := by
  let t0 : Dg → V → Option (Option A) → Ω → Prop := fun r v b ω =>
    U ω ∧ rt ω = r ∧ op ω v ≠ none ∧ (S.par v).map (op ω) = b
  have ex : ∀ r v b, ∃ a : Option A, ∀ ω, Pr w (fun x => t0 r v b x ∧ op x v = op ω v) ≤
      Pr w (fun x => t0 r v b x ∧ op x v = a) := by
    intro r v b
    by_cases hne : Nonempty Ω
    · obtain ⟨m, _, hm⟩ := exists_max_image univ
        (fun ω => Pr w (fun x => t0 r v b x ∧ op x v = op ω v)) univ_nonempty
      exact ⟨op m v, fun ω => hm ω (mem_univ _)⟩
    · exact ⟨none, fun ω => absurd ⟨ω⟩ hne⟩
  choose F hF using ex
  choose π hπ using fun r => topdown S (F r)
  refine ⟨π, ?_⟩
  have := two_run hw (R ×ˢ (univ : Finset V))
    (fun i ω => t0 i.1 i.2 ((S.par i.2).map (π i.1)) ω) (fun i ω => op ω i.2) (fun i => π i.1 i.2)
    (fun ω => U ω ∧ ∃ v, op ω v ≠ none ∧ op ω v ≠ π (rt ω) v)
    (fun i ω _ => by rw [hπ i.1 i.2]; exact hF _ _ _ ω) ?_
  · rw [card_product, card_univ] at this
    refine this.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (Pr_mono hw ?_) (hw ω)) (by positivity))
    rintro x ⟨⟨r, v⟩, _, ⟨u1, r1, n1, p1⟩, ⟨u2, r2, n2, p2⟩, hne⟩
    simp only at *
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 n1
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 n2
    refine ⟨u1, u2, v, a, a', ha, ha', fun e => hne (by rw [ha, ha', e]), ?_⟩
    obtain ⟨c1, c2⟩ := hv ω u1 v a ha
    obtain ⟨d1, d2⟩ := hv x u2 v a' ha'
    cases hp : S.par v with
    | none => rw [c1 hp, d1 hp, r1, r2]
    | some p =>
      obtain ⟨b, hb, e⟩ := c2 p hp
      obtain ⟨b', hb', e'⟩ := d2 p hp
      rw [hp] at p1 p2
      simp only [Option.map_some, Option.some.injEq] at p1 p2
      have : b = b' := by rw [hb] at p1; rw [hb'] at p2; exact Option.some.inj (p1.trans p2.symm)
      rw [e, e', this]
  · rintro ω ⟨hU, v0, hv0⟩
    obtain ⟨v, hvm, hmin⟩ := exists_min_image
      (univ.filter fun v => op ω v ≠ none ∧ op ω v ≠ π (rt ω) v) S.dep ⟨v0, by simpa using hv0⟩
    have hvm' := (mem_filter.1 hvm).2
    refine ⟨(rt ω, v), by simp [hR ω hU], ⟨hU, rfl, hvm'.1, ?_⟩, hvm'.2⟩
    cases hp : S.par v with
    | none => simp
    | some p =>
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hvm'.1
      obtain ⟨b, hb, _⟩ := (hv ω hU v a ha).2 p hp
      simp only [Option.map_some, Option.some.injEq]
      by_contra hne
      have := hmin p (by simp [hne, hb]; rw [← hb]; exact hne)
      have := S.dep_lt v p hp
      omega

/-- Success probability of B: run the main line, pick one of nn indices, rerun once from that
leaf's fork state (law of the run conditioned on visiting it), win if C. -/
def advB {S : Type*} (w : Ω → ℝ) (vis : S → Ω → Prop) (nn : ℕ) (idx : Ω → Fin nn → Option S)
    (C : S → Ω → Ω → Prop) : ℝ :=
  ∑ ω, w ω * ((∑ j, (idx ω j).elim 0 fun s => Pr w (fun x => vis s x ∧ C s ω x) / Pr w (vis s)) / nn)

/-- Cauchy-Schwarz over fork states. -/
theorem df_sum {S : Type*} [Fintype S] (hw : ∀ ω, 0 ≤ w ω) (vis : S → Ω → Prop) (nn : ℕ) (hnn : 0 < nn)
    (idx : Ω → Fin nn → Option S) (C : S → Ω → Ω → Prop) (d : S → ℝ) (M Q : ℝ) (hM : 0 ≤ M)
    (hC : ∀ s ω x, C s ω x → (∃ j, idx ω j = some s) ∧ vis s x)
    (hd : ∀ s, d s ^ 2 ≤ M * Pr2 w (C s)) (hQ : ∑ s, Pr w (vis s) ≤ Q) :
    ∑ s, d s ≤ √(Q * M * nn * advB w vis nn idx C) := by
  have hnn' : (0:ℝ) < nn := by exact_mod_cast hnn
  have hP2 : ∀ s, 0 ≤ Pr2 w (C s) := fun s => sum_nonneg fun ω _ => mul_nonneg (hw ω) (Pr_nonneg hw _)
  have h1 : ∑ s, Pr2 w (C s) / Pr w (vis s) ≤ nn * advB w vis nn idx C := by
    have e0 : ∀ s, Pr2 w (C s) / Pr w (vis s) = ∑ ω, w ω * (Pr w (C s ω) / Pr w (vis s)) := fun s => by
      unfold Pr2; rw [sum_div]; simp_rw [mul_div_assoc]
    simp_rw [e0]
    unfold advB
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hnn'.ne']
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw ω)
    have nn0 : ∀ s, 0 ≤ Pr w (fun x => vis s x ∧ C s ω x) / Pr w (vis s) :=
      fun s => div_nonneg (Pr_nonneg hw _) (Pr_nonneg hw _)
    calc _ ≤ ∑ s, ∑ j, if idx ω j = some s then Pr w (fun x => vis s x ∧ C s ω x) / Pr w (vis s) else 0 := by
          refine sum_le_sum fun s _ => ?_
          have hn : ∀ j ∈ (univ : Finset (Fin nn)), 0 ≤ (if idx ω j = some s then
              Pr w (fun x => vis s x ∧ C s ω x) / Pr w (vis s) else 0) :=
            fun j _ => by split_ifs; exact nn0 s; rfl
          by_cases h : ∃ j, idx ω j = some s
          · obtain ⟨j, hj⟩ := h
            have := single_le_sum hn (mem_univ j)
            rw [if_pos hj] at this
            refine le_trans (le_of_eq ?_) this
            rw [Pr_congr (B := fun x => vis s x ∧ C s ω x) fun x => ⟨fun c => ⟨(hC s ω x c).2, c⟩, fun c => c.2⟩]
          · have : Pr w (C s ω) = 0 := sum_eq_zero fun x _ => if_neg fun c => h (hC s ω x c).1
            rw [this, zero_div]; exact sum_nonneg hn
      _ = _ := by
          rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
          cases idx ω j <;> simp
  apply Real.le_sqrt_of_sq_le
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset S) (r := d) (f := fun s => Pr w (vis s))
    (g := fun s => M * (Pr2 w (C s) / Pr w (vis s))) (fun s _ => Pr_nonneg hw _)
    (fun s _ => mul_nonneg hM (div_nonneg (hP2 s) (Pr_nonneg hw _))) (fun s _ => by
      by_cases h0 : Pr w (vis s) = 0
      · have : Pr2 w (C s) = 0 := sum_eq_zero fun ω _ => by
          have := Pr_mono hw (fun x c => (hC s ω x c).2)
          have h2 := Pr_nonneg hw (C s ω)
          have : Pr w (C s ω) = 0 := by linarith
          simp [this]
        have h3 := hd s
        simpa [this, h0] using h3
      · rw [mul_left_comm, mul_div_cancel₀ _ h0]; exact hd s)
  rw [← mul_sum] at cs
  refine cs.trans ?_
  have a0 : 0 ≤ ∑ s, Pr2 w (C s) / Pr w (vis s) := sum_nonneg fun s _ => div_nonneg (hP2 s) (Pr_nonneg hw _)
  have q0 : 0 ≤ ∑ s, Pr w (vis s) := sum_nonneg fun s _ => Pr_nonneg hw _
  calc _ ≤ Q * (M * (nn * advB w vis nn idx C)) := by gcongr; linarith
    _ = _ := by ring

#print axioms two_run
#print axioms tree_two_run
#print axioms df_sum
end Fork
