import Graupel.Adaptive.Keygen.Proof.Committees.Hall
import Common.Ladder.Proof.LowPart
import Common.Ladder.Proof.Shapes
import Moulin.Proof.Engine.EndRows
/-! # Many committees: a win is a win in the game of one committee -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs draws)
open Moulin.Engine.End (stringP lawM_string familyP_eq)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (map_same of_left)
open Net (Base Tables tables)
open Many (Stand plainly)
open scoped ENNReal

/-! ## The common string -/
theorem each_fill {α : Type} {a b : ℕ} (l : a ≤ b) (μ : PMF α) : ((each a fun _ => μ).bind fun x => (each b fun _ => μ).map
    fun y (j : Fin b) => if q : j.val < a then x ⟨j, q⟩ else y j) = each b fun _ => μ := by
  rw [← Ladder.each_part μ (Fin.castLE_injective l), PMF.bind_map]
  have e := Ladder.each_bind (fun _ : Fin b => μ) fun j x => μ.map fun y => if j.val < a then x else y
  simp only [Ladder.each_map _ (fun _ : Fin b => μ)] at e
  refine Eq.trans (congrArg (PMF.bind _) (funext fun x => congrArg (PMF.map · _) (funext fun y => funext fun j => ?_)))
    (e.symm.trans (congrArg (each b) (funext fun j => ?_)))
  · split_ifs <;> rfl
  · split_ifs
    exacts [(congrArg μ.bind (funext fun x => PMF.map_const μ x)).trans μ.bind_pure, (PMF.bind_const ..).trans μ.map_id]
theorem mean_filled {N : ℕ} (l : N ≤ 128) (φ : Crs (Base 128) → ℝ≥0∞) :
    mean (stringP (Base 128)) φ = mean (stringP (Base N)) fun s => mean (stringP (Base 128)) fun z => φ (filled s z) := by
  simp only [stringP, mean_bind, mean_pure, filled, mean_const]
  iterate 6 refine congrArg _ (funext fun _ => ?_)
  rw [familyP_eq (a := 128), familyP_eq (a := N)]
  conv_lhs => rw [← each_fill l]
  simp only [mean_bind, mean_map]
theorem reading_filled {N : ℕ} (l : N ≤ 128) (s : Crs (Base N)) (z) : reading N (filled s z) = s := by
  refine congrArg (Crs.mk s.a s.ka s.ca s.cb s.cm s.Ae) (funext fun j => ?_)
  have e := Net.party_val l j
  simp only [filled]
  rw [dif_pos (e.trans_lt j.2)]
  exact congrArg s.W (Fin.ext e)

/-! ## One move in a committee -/
section
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
theorem law_hall (z x) (u : Hall T N loads D F c) (t : Answers) :
    lawWith (ro (tables N)) (loosely loads c n (reading N z) x u.1) (merge t u.2) =
      (lawWith (ro dist) (inHall T N loads D F c n z x u) t).map fun r => ((r.1.1, r.1.2.1), merge r.2 r.1.2.2) := by
  rw [law_keeps, inHall, lawWith_map, PMF.map_comp]; rfl
end

variable {K : ℕ} {T N : Fin K → ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {k : Fin K}
abbrev Far (k : Fin K) := Halls T N loads D F c × Stand (T k) (N k) D F × Tables (N k)
/-- Committee k has had T falls. -/
def Lost (k : Fin K) (u : Halls T N loads D F c × Answers) : Prop := T k ≤ (u.1 k).1.2.1.length
/-- The layer holds all other committees, and the game of Many holds committee k. -/
def Alike (u : Halls T N loads D F c × Answers) (v : Far (loads := loads) (c := c) (T := T) (N := N) (D := D) (F := F) k) : Prop :=
  (∀ j ≠ k, u.1 j = v.1 j) ∧ (u.1 k).1 = v.2.1 ∧ v.2.2 = merge u.2 (u.1 k).2 ∧ Few v.2.1
theorem near_eq (z j x) (u : Halls T N loads D F c) (t : Answers) : under (ro dist) (answer T N loads D F c n z) ⟨j, x⟩ (u, t) =
    (lawWith (ro dist) (inHall (T j) (N j) loads D F c n z x (u j)) t).map fun r => (r.1.1, update u j r.1.2, r.2) :=
  (congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..)
theorem stays (z x u) (lost : Lost k u) : ∀ r ∈ (under (ro dist) (answer T N loads D F c n z) x u).support, Lost k r.2 := fun r hr => by
  obtain ⟨j, x⟩ := x
  obtain ⟨u, t⟩ := u
  rw [near_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  by_cases e : k = j
  · subst e
    have := loosely_grows ((congrArg (_ ∈ PMF.support ·) (law_hall z x (u k) t)).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩))
    show T k ≤ (update u k y.1.2 k).1.2.1.length
    rw [update_self]; exact lost.trans this
  · show T k ≤ (update u j y.1.2 k).1.2.1.length
    rw [update_of_ne e]; exact lost
theorem law_asks {α : Type} (s) (p : Keygen.Code α) (v : Stand (T k) (N k) D F) (t τ) :
    lawWith (under (ro (tables (N k))) (plainly loads c n s)) (p.via fun y => call (R := Many.Move.Ans (T k) (N k) D F) (.ask y)) (v, merge t τ) =
      (lawWith (ro dist) p t).map fun r => (r.1, v, merge r.2 τ) := by
  rw [lawWith_via]
  refine (lawWith_abs (h := ro dist) (fun t => (v, merge t τ)) (fun y t => ?_) p t).symm
  obtain ⟨w, L, S⟩ := v
  rw [lawWith_call, under, Many.plainly_ask, lawWith_map, Net.law_later, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
variable (loads c n) in
abbrev far (k : Fin K) (z : Crs (Base 128)) := under (under (ro (tables (N k))) (plainly (T := T k) (D := D) (F := F) loads c n (reading (N k) z)))
  (serving T N loads D F c n k z)
theorem far_own (z x) (u : Halls T N loads D F c) (v X) : far loads c n k z ⟨k, x⟩ (u, v, X) =
    (lawWith (ro (tables (N k))) (plainly loads c n (reading (N k) z) x v) X).map fun r => (r.1.1, u, r.1.2, r.2) := by
  rw [far, under, show serving T N loads D F c n k z ⟨k, x⟩ u = (·, u) <$> call x from dif_pos rfl, lawWith_map, lawWith_call, under,
    PMF.map_comp, PMF.map_comp]; rfl
theorem far_other {j} (e : j ≠ k) (z x) (u : Halls T N loads D F c) (v t τ) : far loads c n k z ⟨j, x⟩ (u, v, merge t τ) =
    (lawWith (ro dist) (inHall (T j) (N j) loads D F c n z x (u j)) t).map fun r => (r.1.1, update u j r.1.2, v, merge r.2 τ) := by
  rw [far, under, show serving T N loads D F c n k z ⟨j, x⟩ u = (answer T N loads D F c n z ⟨j, x⟩ u).via _ from dif_neg e, law_asks,
    answer, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem step (z x u v) (e : Alike u v) : Coupled (fun r r' => Lost k r.2 ∨ r.1 = r'.1 ∧ Alike r.2 r'.2) 1 0
    (under (ro dist) (answer T N loads D F c n z) x u) (far loads c n k z x v) := by
  obtain ⟨u, t⟩ := u
  obtain ⟨u', v, X⟩ := v
  obtain ⟨others, e₁, e₂, few⟩ := e
  obtain ⟨j, x⟩ := x
  dsimp only at others e₁ e₂ few
  rw [near_eq]
  by_cases e : j = k
  · subst e
    have hall := law_hall (n := n) z x (u j) t
    rw [e₁, ← e₂] at hall
    rw [far_own]
    rcases loosely_eq (loads := loads) (c := c) (n := n) (s := reading (N j) z) (x := x) few X with q | ⟨-, q⟩
    · have same := q.symm.trans hall
      refine (congrArg (Coupled _ 1 0 _) ((congrArg (PMF.map _) same).trans (PMF.map_comp ..))).mpr (map_same _ fun r hr =>
        .inr ⟨rfl, fun i ne => (update_of_ne ne ..).trans (others i ne), ?_, ?_,
          plainly_few few ((congrArg (_ ∈ PMF.support ·) same).mpr ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩))⟩)
      · exact congrArg Prod.fst (update_self j r.1.2 u)
      · exact congrArg (fun y : Hall _ _ loads D F c => merge r.2 y.2) (update_self j r.1.2 u).symm
    · refine of_left _ fun a ha _ => .inl ?_
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      show T j ≤ (update u j r.1.2 j).1.2.1.length
      rw [update_self]; exact q _ ((congrArg (_ ∈ PMF.support ·) hall).mpr ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩))
  · rw [e₂, far_other e, ← others j e]
    refine map_same _ fun r _ => .inr ⟨rfl, fun i ne => ?_, ?_, ?_, few⟩
    · show update u j r.1.2 i = update u' j r.1.2 i
      by_cases q : i = j
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne q, others i ne]
    · exact (congrArg Prod.fst (update_of_ne (Ne.symm e) r.1.2 u)).trans e₁
    · exact congrArg (fun y : Hall _ _ loads D F c => merge r.2 y.2) (update_of_ne (Ne.symm e) r.1.2 u).symm

theorem mean_later {N : ℕ} (p : Keygen.Code Prop) (t τ) : mean (lawWith (ro (tables N)) (Net.later N p) (merge t τ)) (fun r => ind r.1) =
    mean (lawWith (ro dist) p t) fun r => ind r.1 := by rw [Net.law_later, mean_map]

/-! ## The two games -/
variable (loads c) in
def final (f : Fin K × ℕ × Forgery types) (u : Halls T N loads D F c) : Keygen.Code Prop :=
  ((u f.1).1.2.1.length < T f.1 ∧ ·) <$> (u f.1).1.2.2[f.2.1]?.elim (pure False) fun v => (host (T f.1) (N f.1) loads D F c).last f.2.2 v.2
variable (loads c) in
def verdict (f : Fin K × ℕ × Forgery types) (u : Halls T N loads D F c × Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (final loads c f u.1) u.2) fun r => ind r.1
variable (A : Adversary T N D F)
variable (loads c n) in
def run (z : Crs (Base 128)) := lawWith (under (ro dist) (answer T N loads D F c n z)) (A z) (fun _ => .start .., fun _ => none)
theorem forge_eq : .ofReal (forge T N loads D F c n A) = mean (stringP (Base 128)) fun z =>
    mean (run loads c n A z) fun r => verdict loads c r.1 r.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((Net.mean_draws ..).trans ?_)
  rw [lawM_string]
  exact congrArg _ (funext fun z => (mean_lawWith_seq (ro dist) _ ((A z).serve (answer T N loads D F c n z) fun _ => .start ..)
    (fun r => final loads c r.1 r.2) _).trans (mean_lawWith_serve ..))
theorem share_le (z) : (mean (run loads c n A z) fun r => ind (r.1.1 = k) * verdict loads c r.1 r.2) ≤
    mean (lawWith (under (under (ro (tables (N k))) (plainly loads c n (reading (N k) z))) (serving T N loads D F c n k z)) (A z)
      (fun _ => .start .., Many.start, fun _ => none)) fun r => Many.verdict loads c r.1.2 r.2.2.1 r.2.2.2 := by
  by_cases pos : 0 < T k
  swap
  · refine le_of_eq_of_le ((mean_congr _ fun r _ => ?_).trans (mean_const ..)) zero_le
    by_cases q : r.1.1 = k
    · rw [verdict, final, mean_lawWith_map]
      exact mul_eq_zero_of_right _ ((mean_congr _ fun y _ => ind_neg fun l => pos (q ▸ l.1.pos)).trans (mean_const ..))
    · exact mul_eq_zero_of_left (ind_neg q) _
  have go := Keygen.Whole.Mirror.run (stays (k := k) z) (step (loads := loads) (c := c) (n := n) z) (A z)
    (s := (fun _ => .start .., fun _ => none)) (t := (fun _ => .start .., Many.start, fun _ => none))
    ⟨fun _ _ => rfl, rfl, merge_none.symm, pos, nofun⟩
  refine (go _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨⟨j, i, f⟩, u, t⟩ ⟨f', u', v, X⟩ e
  by_cases q : j = k
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  subst q
  rw [ind_pos rfl, one_mul]
  refine (mean_lawWith_map ..).trans_le ?_
  obtain e | ⟨rfl, -, rfl, rfl, -⟩ := e
  · exact le_of_eq_of_le ((mean_congr _ fun y _ => ind_neg fun l => l.1.not_ge e).trans (mean_const ..)) zero_le
  refine (mean_mono _ fun y _ => ind_mono And.right).trans_eq ?_
  show mean (lawWith _ (Option.elim (u j).1.2.2[i]? _ _) t) _ = mean (lawWith _ (Option.elim (u j).1.2.2[i]? _ _) (merge t (u j).2)) _
  cases (u j).1.2.2[i]? with
  | none => exact (mean_pure ..).trans (mean_pure (_, merge t (u j).2) fun r : Prop × Tables (N j) => ind r.1).symm
  | some y => exact (mean_later ..).symm
attribute [local irreducible] Moulin.Engine.crs in
theorem layer_eq (l : N k ≤ 128) : .ofReal (Many.forge (T k) (N k) loads D F c n (layer T N loads D F c n k A)) =
    mean (stringP (Base 128)) fun z => mean (lawWith (under (under (ro (tables (N k))) (plainly loads c n (reading (N k) z)))
      (serving T N loads D F c n k z)) (A z) (fun _ => .start .., Many.start, fun _ => none)) fun r =>
        Many.verdict loads c r.1.2 r.2.2.1 r.2.2.2 := by
  rw [Many.forge_eq, mean_filled l]
  refine congrArg _ (funext fun s => (Net.mean_draws ..).trans ?_)
  rw [lawM_string]
  refine congrArg _ (funext fun z => ?_)
  rw [reading_filled l, mean_lawWith_map, mean_lawWith_serve]
omit A in
theorem splits : Splits := fun K T N loads D E F c n A fit => by
  have nonneg (k) : 0 ≤ Many.forge (T k) (N k) loads D F c n (layer T N loads D F c n k A) := Env.pr_nonneg ..
  dsimp only
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun k _ => nonneg k), ENNReal.ofReal_sum_of_nonneg fun k _ => nonneg k, forge_eq]
  refine le_trans ?_ (sum_le_sum fun k _ => (mean_mono _ fun z _ => share_le A z).trans_eq (layer_eq A (fit k).2.2).symm)
  simp only [← mean_sum]
  refine mean_mono _ fun z _ => mean_mono _ fun r _ => ?_
  exact le_trans (by rw [ind_pos rfl, one_mul]) (single_le_sum (f := fun k => ind (r.1.1 = k) * verdict loads c r.1 r.2)
    (fun _ _ => zero_le) (mem_univ r.1.1))
end Graupel.Adaptive.Keygen.Committees
