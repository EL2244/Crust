import OneRound.Split

/-! The attack that tests a password after a first move on another one. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {D K Pub C C₁ C₂ : Type} [Fintype C]
variable {P : Split Y D K Pub C C₁ C₂} {q e : ℕ}

namespace Split

/-- The key that `cand` finds is right. The adversary has sent the first move on `pw₀` with coins `c₀` to the first part. -/
def Finds (P : Split Y D K Pub C C₁ C₂) (cand : Pub → P.St₂ → C → P.R₁ → Oracle Y → C₂ → Alg Y (Option K)) (pw pw₀ : D) :
    (C × Oracle Y × C₂) × Oracle Y × C × C₁ → Prop
  | ((c₀, F, c₂), O, cu, c₁) =>
    let u := (P.setup pw cu).run O
    let r₁ := (P.part₁ u (P.msg₁ ((P.first pw₀ (P.pub u) c₀).run O)) c₁).run O
    (cand (P.pub u) (P.st₂ u) c₀ r₁ F c₂).run O = some (P.key u)

section

variable (P q e) (pw pw₀ : D) (s : P.Transcript → C × Oracle Y)

/-- The answers of the view `v` on its own queries, and the fresh values `F` on the points of `Q₀` that were not learned. -/
noncomputable def patch (τ : P.Transcript) (v : C × Oracle Y) (Q₀ : Finset X) (F : Oracle Y) : Part Y := fun x =>
  if x ∈ (P.first pw τ.pub v.1).queried (τ.E₀.fill v.2) then some (τ.E₀.fill v.2 x)
  else if x ∈ Q₀ \ τ.E.dom then some (F x) else none

/-- Repeats the first move, runs the learner, and ends the recovery with the view `s τ` on the patched oracle. -/
noncomputable def cand (pub : Pub) (st : P.St₂) (c₀ : C) (r : P.R₁) (F : Oracle Y) (c₂ : C₂) : Alg Y (Option K) :=
  (P.first pw₀ pub c₀).trace.bind fun v₀ => (P.learner q e pw pw₀ pub (P.msg₁ v₀.1)).bind fun τ =>
    (P.rest st ((P.first pw τ.pub (s τ).1).run (τ.E₀.fill (s τ).2)) r c₂).over (P.patch pw τ (s τ) v₀.2 F)

theorem cand_queries (hq : P.Queries q) (pub st c₀ r F c₂) :
    (P.cand q e pw pw₀ s pub st c₀ r F c₂).Queries (μ q e + ν q e + 2 * q) :=
  ((hq.first ..).trace.bind fun _ => (P.learner_queries ..).bind fun _ => (hq.rest ..).over _).mono (by omega)

variable (u v₀ : C × Oracle Y) (R' : Oracle Y)

local notation "t₁" => Split.phase₁ P q e pw u
local notation "τ₀" => Split.phase₂ P q e pw pw₀ false v₀ t₁
local notation "B₀" => Split.read₂ P q e pw pw₀ false v₀ t₁
local notation "Q₀" => Scene.asked (Split.scene₂ P pw pw₀ (Prod.fst t₁) (Prod.snd t₁)) (false, v₀)

/-- The oracle `E ∪ U ∪ V₀ ∪ R'` of the attack. -/
noncomputable def real : Oracle Y := (P.read₁ q e pw u).piecewise u.2 ((B₀).piecewise v₀.2 R')

/-- The fresh values of the adversary, which are those of `R'` on the points read in phase 2. -/
noncomputable def fresh : Oracle Y := (B₀).piecewise R' v₀.2

/-- In the common experiment the first part meets a query of `V₀` that phase 2 did not learn. -/
def MeetsFirst (r : Oracle Y × C₁ × C₂) : Prop :=
  P.Done q e pw pw₀ τ₀ ∧ ¬ Disjoint (P.asked₁ pw u τ₀ r.1 r.2.1) (Q₀ \ (τ₀).E.dom)

/-- The attack can be drawn from the views of `W*` and the oracle and coins of the common experiment. -/
theorem Pr_finds_eq [∀ x, Nonempty (Y x)] [Fintype C₁] [Fintype C₂] (cand) :
    Pr (P.Finds cand pw pw₀) = 𝔼 u, 𝔼 v₀, Pr fun r : Oracle Y × C₁ × C₂ =>
    P.Finds cand pw pw₀ ((v₀.1, P.fresh q e pw pw₀ u v₀ r.1, r.2.2), P.real q e pw pw₀ u v₀ r.1, u.1, r.2.1) := by
  let order : (Oracle Y × C × C) × Oracle Y × C₁ × C₂ ≃ (C × Oracle Y × C₂) × Oracle Y × C × C₁ :=
    ⟨fun ((O, cu, c₀), F, c₁, c₂) => ((c₀, F, c₂), O, cu, c₁), fun ((c₀, F, c₂), O, cu, c₁) => ((O, cu, c₀), F, c₁, c₂),
      fun _ => rfl, fun _ => rfl⟩
  rw [← Pr_equiv order, Pr_prod, P.expect_redraw₁ q e pw]
  refine expect_congr rfl fun u _ => ?_
  simp only [expect_prod, Pr_prod (A := Oracle Y)]
  exact expect_congr rfl fun c₀ _ => expect_swap (P.stopping_read₂ q e pw pw₀ false c₀ _) _

/-- The first move and phase 2 of `W*` meet no query of the set-up that phase 1 did not learn. -/
def Apart : Prop := Disjoint B₀ ((P.scene₁ pw).asked u \ (t₁).2.dom)

variable {P q e pw pw₀ u v₀} (setup : P.Apart q e pw pw₀ u v₀)
include setup

theorem real_eq_fill : ∀ x ∈ B₀, P.real q e pw pw₀ u v₀ R' x = (t₁).2.fill v₀.2 x := fun x hx => by
  have h := disjoint_left.1 setup hx
  simp only [real, P.piecewise_read₁ q e pw u _ h, Part.fill, piecewise_eq_of_mem _ _ _ hx]

theorem agrees_real : (τ₀).E.Agrees (P.real q e pw pw₀ u v₀ R') :=
  (P.phase₂_agrees q e pw pw₀ false v₀ _).congr fun x hx => real_eq_fill R' setup x (mem_union_right _ hx)

/-- The oracle of the attack differs from that of the first part in the common experiment only on `Q(V₀) \ E`. -/
theorem real_eq {x : X} (hx : x ∉ Q₀ \ (τ₀).E.dom) :
    P.real q e pw pw₀ u v₀ R' x = (P.read₁ q e pw u).piecewise u.2 ((τ₀).E.fill R') x := by
  by_cases h₁ : x ∈ P.read₁ q e pw u
  · simp [real, h₁]
  by_cases hE : x ∈ (τ₀).E.dom
  · rw [piecewise_eq_of_notMem _ _ _ h₁, (agrees_real R' setup).eq_on (Part.agrees_fill _ R') hE]
  · have : x ∉ B₀ := by simp_all [read₂]
    simp [real, h₁, this, Part.fill_of_notMem hE]

/-- The patched oracle is the oracle `E ∪ U ∪ V ∪ R'` of the second part in the common experiment. -/
theorem fill_patch {v : C × Oracle Y} (hv : (τ₀).E.Agrees ((τ₀).E₀.fill v.2))
    (view : Disjoint ((P.first pw (τ₀).pub v.1).queried ((τ₀).E₀.fill v.2) ∪ (τ₀).E.dom) (P.read₁ q e pw u \ (t₁).2.dom)) :
    (P.patch pw τ₀ v Q₀ (P.fresh q e pw pw₀ u v₀ R')).fill (P.real q e pw pw₀ u v₀ R') =
      (P.read₁ q e pw u).piecewise u.2
        (((P.first pw (τ₀).pub v.1).queried ((τ₀).E₀.fill v.2) ∪ (τ₀).E.dom).piecewise ((τ₀).E₀.fill v.2) R') := by
  funext x
  rw [Part.fill, patch]
  split_ifs with hV h₀
  · have : x ∉ (P.scene₁ pw).asked u \ (t₁).2.dom := fun h =>
      disjoint_left.1 view (mem_union_left _ hV) (sdiff_subset_sdiff subset_union_left Subset.rfl h)
    by_cases hE₀ : x ∈ (t₁).2.dom
    · rw [P.piecewise_read₁ q e pw u _ this]
      exact (Part.agrees_fill _ _).eq_on (Part.agrees_fill _ _) hE₀
    · simp [P.piecewise_read₁ q e pw u _ this, Part.fill_of_notMem hE₀, hV]
  · have hB : x ∈ B₀ := mem_union_left _ (mem_sdiff.1 h₀).1
    have hE := (mem_sdiff.1 h₀).2
    have hE₀ : x ∉ (t₁).2.dom := fun h => hE ((Scene.dom_learn ..).ge (mem_union_left _ h))
    simp [P.piecewise_read₁ q e pw u _ (disjoint_left.1 setup hB), Part.fill_of_notMem hE₀, fresh, hB, hV, hE]
  · rw [Option.getD_none, real_eq R' setup h₀]
    by_cases hE : x ∈ (τ₀).E.dom
    · simp [piecewise, hE, hv.eq_on (Part.agrees_fill _ R') hE]
    · simp [piecewise, hE, hV, Part.fill_of_notMem hE]

/-- The attack agrees with the common experiment unless `V₀` meets a query of the set-up or of the first part. -/
theorem finds_of_succeeds {c₁ : C₁} {c₂ : C₂} (h : P.Succeeds q e pw pw₀ τ₀ u (s τ₀) (R', c₁, c₂))
    (part : Disjoint (P.asked₁ pw u τ₀ R' c₁) (Q₀ \ (τ₀).E.dom)) :
    P.Finds (P.cand q e pw pw₀ s) pw pw₀ ((v₀.1, P.fresh q e pw pw₀ u v₀ R', c₂), P.real q e pw pw₀ u v₀ R', u.1, c₁) := by
  obtain ⟨-, view, disj, h⟩ := h
  have read₁ : ∀ x ∈ P.read₁ q e pw u, P.real q e pw pw₀ u v₀ R' x = u.2 x := fun _ => piecewise_eq_of_mem _ _ _
  have U := (P.setup pw u.1).run_congr fun x hx => read₁ x (mem_union_left _ hx)
  have asked := fun x hx => real_eq_fill R' setup x (mem_union_left _ hx)
  have V₀ := (P.first pw₀ (P.pub ((P.setup pw u.1).run u.2)) v₀.1).run_congr asked
  have Q := (P.first pw₀ (P.pub ((P.setup pw u.1).run u.2)) v₀.1).queried_congr asked
  have τ : P.W q e pw pw₀ pw pw₀ (_, u.1, v₀.1) = τ₀ :=
    P.W_eq_phase₂ q e pw pw₀ false (P.phase₁_congr q e pw u.1 read₁) (real_eq_fill R' setup)
  have r₁ := Alg.run_congr _ fun x hx => real_eq R' setup (disjoint_left.1 part hx)
  simp only [W, U, V₀] at τ
  simp only [Finds, cand, Alg.run_bind, Alg.run_trace, Alg.run_over, U, V₀, Q, τ]
  exact fill_patch R' setup (mem_filter.1 (mem_filter.1 view).2).2.2 disj ▸ r₁ ▸ h

omit setup
variable (P q e pw pw₀ u v₀) [Fintype C₁] [Fintype C₂]

/-- The union bound for fixed views of `W*`. -/
theorem Pr_succeeds_le : Pr (P.Succeeds q e pw pw₀ τ₀ u (s τ₀)) ≤
    (Pr fun r : Oracle Y × C₁ × C₂ => P.Finds (P.cand q e pw pw₀ s) pw pw₀
      ((v₀.1, P.fresh q e pw pw₀ u v₀ r.1, r.2.2), P.real q e pw pw₀ u v₀ r.1, u.1, r.2.1)) +
    Pr (P.MeetsFirst q e pw pw₀ u v₀) +
    if (P.scene₁ pw).Done (η q e) (t₁).1 (t₁).2 ∧ ¬ P.Apart q e pw pw₀ u v₀ then 1 else 0 := by
  split_ifs with h
  · exact (Pr_le_one _).trans (le_add_of_nonneg_left (add_nonneg (Pr_nonneg _) (Pr_nonneg _)))
  · refine (Pr_mono fun r hr => or_iff_not_imp_right.2 fun part => ?_).trans ((Pr_or _ _).trans_eq (add_zero _).symm)
    exact finds_of_succeeds s r.1 (not_not.1 (not_and.1 h hr.1.1)) hr (not_not.1 (not_and.1 part hr.1))

end

variable [∀ x, Nonempty (Y x)] [Fintype C₁] [Fintype C₂] [Nonempty C] [Nonempty C₁] [Nonempty C₂]

theorem attack (hq : P.Queries q) (q1 : 1 ≤ q) (e1 : 1 ≤ e) (pw pw₀ : D) :
    ∃ cand, (∀ pub st c₀ r F c₂, (cand pub st c₀ r F c₂).Queries (μ q e + ν q e + 2 * q)) ∧
      (𝔼 w, P.g q e pw pw₀ (P.W q e pw pw₀ pw pw₀ w)) - 3 / e ≤ Pr (P.Finds cand pw pw₀) := by
  obtain ⟨s, hs⟩ := exists_choice (fun w : _ × _ => P.Wstar q e pw pw₀ false w.1 w.2) (P.views pw pw₀)
    (fun w v => Pr (P.Succeeds q e pw pw₀ (P.Wstar q e pw pw₀ false w.1 w.2) w.1 v)) fun _ _ => Pr_nonneg _
  refine ⟨P.cand q e pw pw₀ s, P.cand_queries q e pw pw₀ s hq, ?_⟩
  have star := (abs_le.1 (star pw pw₀ hq q1 e1 false)).2
  have succeeds := expect_le_expect (s := univ) fun u _ => expect_le_expect (s := univ) fun v₀ _ =>
    Pr_succeeds_le P q e pw pw₀ s u v₀
  have setup := meets_setup pw pw₀ hq q1 e1 false
  simp only [expect_add_distrib, expect_indicator, ← Pr_finds_eq] at succeeds setup
  simp only [expect_prod (A := C × Oracle Y), ← expect_g_star] at hs
  have := hs.trans (succeeds.trans (add_le_add_three le_rfl
    (expect_le univ_nonempty fun u _ => meets_asked₁ pw pw₀ hq q1 e1 false u) setup))
  simp only [Bool.false_eq_true, ↓reduceIte] at star
  rw [show (3 : ℝ) / e = 1 / e + 1 / e + 1 / e by ring]
  linarith

end Split
end OneRound
