import Sylvanite.Proof.Math.Uc.MeaningBaseMore
import Sylvanite.Proof.Math.Oracle.Bridge
/-! Testing guesses of values of a random function that were not read. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} (bytes : O → Bytes) {α : Type}

abbrev R₂ (R : Q → Type) (O : Type) : Q ⊕ Point → Type := SumR R fun _ => O
/-- Queries, and tests of a point against a string. -/
abbrev TQ' (Q : Type) := (Q ⊕ Point) ⊕ Point × Bytes
abbrev TR' (R : Q → Type) (O : Type) : TQ' Q → Type := SumR (R₂ R O) fun _ => Bool

def askPt (p : Point) : Comp (Q ⊕ Point) (R₂ R O) O := ask (R := R₂ R O) (.inr p)

def pts : Q ⊕ Point → List Point
  | .inl _ => []
  | .inr p => [p]

/-- The state lists the points read, and whether a test passed at an unread point. -/
def tests : ∀ q : TQ' Q, List Point × Bool → Comp (Q ⊕ Point) (R₂ R O) (TR' R O q × List Point × Bool)
  | .inl q, s => (·, pts q ++ s.1, s.2) <$> ask q
  | .inr (p, y), s => (fun o => (decide (bytes o = y), s.1,
      s.2 || (decide (bytes o = y) && decide (p ∉ s.1)))) <$> askPt p

/-- Tests at unread points fail and are put aside. -/
def defer : ∀ q : TQ' Q, List Point × List (Point × Bytes) →
    Comp (Q ⊕ Point) (R₂ R O) (TR' R O q × List Point × List (Point × Bytes))
  | .inl q, s => (·, pts q ++ s.1, s.2) <$> ask q
  | .inr (p, y), s => if p ∈ s.1 then (fun o => (decide (bytes o = y), s)) <$> askPt p
      else .pure (false, s.1, (p, y) :: s.2)

def anyTrue : List (Point × Bytes) → Comp (Q ⊕ Point) (R₂ R O) Bool
  | [] => .pure false
  | a :: l => askPt a.1 >>= fun o => if bytes o = a.2 then .pure true else anyTrue l

theorem eval_anyTrue (H : ∀ q, R₂ R O q) (l : List (Point × Bytes)) :
    (anyTrue bytes l).eval H = PMF.pure (l.any fun a => bytes (H (.inr a.1)) = a.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [anyTrue, askPt, eval_bind, eval_ask, PMF.pure_bind, List.any_cons]
    split_ifs with h <;> simp [h, ih]

theorem tests_le_defer (H : ∀ q, R₂ R O q) (c : Comp (TQ' Q) (TR' R O) α) :
    Pr ((c.sim (tests bytes) ([], false)).eval H) (·.2.2 = true) ≤
      Pr ((c.sim (defer bytes) ([], []) >>= fun o => anyTrue bytes o.2.2).eval H) (· = true) := by
  rw [eval_bind, eval_sim, eval_sim]
  simp only [eval_anyTrue]
  let bad : List Point × List (Point × Bytes) → Prop := fun t => ∃ a ∈ t.2, bytes (H (.inr a.1)) = a.2
  have := run_until_bad (h := fun q s => (tests bytes q s).eval H) (h' := fun q s => (defer bytes q s).eval H)
    (fun s t => s.1 = t.1 ∧ s.2 = false) (fun _ => False) bad (by simp) ?_ ?_ c
    (s := ([], false)) (t := ([], [])) ⟨rfl, rfl⟩
  · have e := this.pr_le (E := (·.2.2 = true)) (E' := fun o => bad o.2) (by
      rintro a b (h | h | h) ha
      exacts [h.elim, h, by simp [h.2.2] at ha])
    rw [add_zero] at e
    refine e.trans (le_of_eq ?_)
    refine Eq.trans ?_ (PMF.toOuterMeasure_map_apply ..).symm
    congr 1; ext o; simp [bad]
  · rintro (q | ⟨p, y⟩) t ⟨a, ha, e⟩ o ho
    · simp [defer, PMF.pure_map] at ho; subst ho; exact ⟨a, ha, e⟩
    · simp only [defer] at ho
      split_ifs at ho <;> simp [askPt, PMF.pure_map] at ho <;> subst ho
      exacts [⟨a, ha, e⟩, ⟨a, by simp [ha], e⟩]
  · rintro (q | ⟨p, y⟩) ⟨u, h⟩ ⟨_, l⟩ ⟨rfl, rfl⟩ - -
    · simp only [tests, defer, eval_map, eval_ask, PMF.pure_map]
      exact Lift.pure (by simp)
    · simp only [tests, defer]
      split_ifs with hp <;> simp only [askPt, eval_map, eval_ask, PMF.pure_map, eval_pure] <;>
        refine Lift.pure ?_
      · simp [hp]
      · by_cases e : bytes (H (.inr p)) = y
        · exact .inr (.inl ⟨(p, y), by simp, e⟩)
        · simp [e]

variable [DecidableEq Q] [Fintype O] [Nonempty O] [∀ q, Fintype (R₂ R O q)] [∀ q, Nonempty (R₂ R O q)]

/-- The chance that a test put aside passes. -/
noncomputable def chance (L : Log (Q ⊕ Point) (R₂ R O)) (a : Point × Bytes) : ℝ≥0∞ :=
  (L.get (.inr a.1)).elim (Fintype.card O : ℝ≥0∞)⁻¹ fun o => if bytes o = a.2 then 1 else 0

variable {bytes} (hb : Function.Injective bytes)
include hb

omit [DecidableEq Q] in
theorem ex_fresh (p : Point) (y : Bytes) :
    Ex (unif (R₂ R O) (.inr p)) (fun o : O => if bytes o = y then 1 else 0) ≤ (Fintype.card O : ℝ≥0∞)⁻¹ := by
  have : unif (R₂ R O) (.inr p) = PMF.uniformOfFintype O := by unfold unif; congr!
  have k : Ex (PMF.uniformOfFintype O) (fun o => if bytes o = y then 1 else 0) ≤
      (Fintype.card O : ℝ≥0∞)⁻¹ := by
    by_cases h : ∃ o, bytes o = y
    · obtain ⟨o, rfl⟩ := h
      rw [Ex, tsum_eq_single o fun a ha => by simp [hb.ne ha]]; simp
    · push Not at h; simp [Ex, h]
  exact this ▸ k

theorem ex_read (L : Log (Q ⊕ Point) (R₂ R O)) (a : Point × Bytes) :
    Ex (ro (unif (R₂ R O)) (.inr a.1) L) (fun o => if bytes o.1 = a.2 then 1 else 0) ≤ chance bytes L a := by
  cases h : L.get (.inr a.1) with
  | some r => rw [ro_of_some _ h, ex_pure]; simp [chance, h]
  | none => rw [ro_of_none _ h, ex_map]; simpa [chance, h] using ex_fresh hb a.1 a.2

theorem ex_chance (q) (L : Log (Q ⊕ Point) (R₂ R O)) (a : Point × Bytes) :
    Ex (ro (unif (R₂ R O)) q L) (fun o => chance bytes o.2 a) ≤ chance bytes L a := by
  cases h : L.get q with
  | some r => rw [ro_of_some _ h, ex_pure]
  | none =>
    rw [ro_of_none _ h, ex_map]
    by_cases e : .inr a.1 = q
    · subst e; simpa [chance, h] using ex_fresh hb a.1 a.2
    · simp only [chance, Log.get_cons_ne e, ex_const, le_refl]

theorem ex_chances (q) (L : Log (Q ⊕ Point) (R₂ R O)) (l : List (Point × Bytes)) :
    Ex (ro (unif (R₂ R O)) q L) (fun o => (l.map (chance bytes o.2)).sum) ≤ (l.map (chance bytes L)).sum := by
  induction l with
  | nil => simp [ex_const]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ex_add]; exact add_le_add (ex_chance hb ..) ih

theorem anyTrue_le (l : List (Point × Bytes)) (L : Log (Q ⊕ Point) (R₂ R O)) :
    Pr ((anyTrue bytes l).run (ro (unif _)) L) (·.1 = true) ≤ (l.map (chance bytes L)).sum := by
  induction l generalizing L with
  | nil => exact (pr_eq_zero (by simp [anyTrue])).le.trans zero_le
  | cons a l ih =>
    rw [anyTrue, run_bind, askPt, run_ask, pr_bind_ex, List.map_cons, List.sum_cons]
    refine le_trans (ex_mono _ (g := fun o => (if bytes o.1 = a.2 then 1 else 0) +
      (l.map (chance bytes o.2)).sum) fun o _ => ?_) ?_
    · split_ifs
      · exact (Privacy.Pr_le_one _ _).trans le_self_add
      · rw [zero_add]; exact ih _
    · rw [ex_add]; exact add_le_add (ex_read hb ..) (ex_chances hb ..)

theorem defer_le {c : Comp (TQ' Q) (TR' R O) α} {n} (hc : c.Cost (Sum.elim (fun _ => 0) fun _ => 1) n) :
    Pr (out (unif _) (c.sim (defer bytes) ([], []) >>= fun o => anyTrue bytes o.2.2) []) (· = true) ≤
      n / Fintype.card O := by
  have key := run_potential (h := compose (defer bytes) (ro (unif (R₂ R O))))
    (w := Sum.elim (fun _ => 0) fun _ => 1) (ε := (Fintype.card O : ℝ≥0∞)⁻¹)
    (fun s => (s.1.2.map (chance bytes s.2)).sum)
    (fun s => ∀ p, p ∉ s.1.1 → s.2.get (.inr p) = none) ?_ ?_ hc (([], []), []) (by simp)
  · refine (PMF.toOuterMeasure_map_apply ..).le.trans ?_
    rw [run_bind]
    refine (pr_bind_ex _ _ fun o : Bool × _ => o.1 = true).le.trans ?_
    rw [run_sim, ex_map]
    refine (ex_mono _ fun o _ => anyTrue_le hb _ _).trans (key.trans ?_)
    simp [div_eq_mul_inv]
  · rintro (q | ⟨p, y⟩) ⟨⟨u, l⟩, L⟩ hs o ho p' hp'
    · simp only [compose, defer, run_map, run_ask, PMF.map_comp, PMF.mem_support_map_iff] at ho
      obtain ⟨a, ha, rfl⟩ := ho
      have hq : .inr p' ≠ q := by rintro rfl; simp [pts] at hp'
      have := hs p' fun h => hp' (by simp [h])
      exact (ro_get_ne _ ha hq).trans this
    · simp only [compose, defer] at ho
      split_ifs at ho with hp
      · simp only [askPt, run_map, run_ask, PMF.map_comp, PMF.mem_support_map_iff] at ho
        obtain ⟨a, ha, rfl⟩ := ho
        exact (ro_get_ne _ ha (by rintro ⟨⟩; exact hp' hp)).trans (hs _ hp')
      · simp [PMF.pure_map] at ho; subst ho; exact hs _ hp'
  · rintro (q | ⟨p, y⟩) ⟨⟨u, l⟩, L⟩ hs
    · simp only [compose, defer, run_map, run_ask, ex_map]
      simpa using ex_chances hb q L l
    · simp only [compose, defer]
      split_ifs with hp
      · simp only [askPt, run_map, run_ask, ex_map]
        exact (ex_chances hb _ L l).trans le_self_add
      · simp [ex_map, ex_pure, chance, hs p hp, add_comm]

/-- With at most `n` tests, a test passes at an unread point with probability at most `n` over the number of values. -/
theorem guess_le {c : Comp (TQ' Q) (TR' R O) α} {n} (hc : c.Cost (Sum.elim (fun _ => 0) fun _ => 1) n) :
    Pr (out (unif _) (c.sim (tests bytes) ([], false)) []) (·.2.2 = true) ≤ n / Fintype.card O :=
  (ro_le_of_eval _ fun H _ => tests_le_defer bytes H c).trans (defer_le hb hc)

end Sylvanite.Final.Uc
