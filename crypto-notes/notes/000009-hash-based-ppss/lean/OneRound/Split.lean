import OneRound.Learner

/-! The experiments in the proof of the lower bound, for servers split into two parts. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

/-- A protocol seen as four algorithms: the set-up, the first move, the servers of the first part, and the servers of
the second part with the output step. -/
structure Split {X : Type} (Y : X → Type) (D K Pub C C₁ C₂ : Type) where
  (U V M₁ R₁ St₂ : Type)
  setup : D → C → Alg Y U
  key : U → K
  pub : U → Pub
  st₂ : U → St₂
  first : D → Pub → C → Alg Y V
  msg₁ : V → M₁
  part₁ : U → M₁ → C₁ → Alg Y R₁
  rest : St₂ → V → R₁ → C₂ → Alg Y (Option K)

variable {X : Type} {Y : X → Type} {D K Pub C C₁ C₂ : Type} (P : Split Y D K Pub C C₁ C₂)

namespace Split

structure Queries (q : ℕ) : Prop where
  setup : ∀ pw c, (P.setup pw c).Queries q
  first : ∀ pw pub c, (P.first pw pub c).Queries q
  part₁ : ∀ u m c, (P.part₁ u m c).Queries q
  rest : ∀ st v r c, (P.rest st v r c).Queries q

def Recovers (pw : D) : Oracle Y × C × C × C₁ × C₂ → Prop
  | (O, cu, cv, c₁, c₂) =>
    let u := (P.setup pw cu).run O
    let v := (P.first pw (P.pub u) cv).run O
    (P.rest (P.st₂ u) v ((P.part₁ u (P.msg₁ v) c₁).run O) c₂).run O = some (P.key u)

/-! The parameters, for `ε = 1 / e`. -/
def ν (q e : ℕ) : ℕ := 4 * q ^ 2 * e ^ 2
def μ (q e : ℕ) : ℕ := q * e ^ 2 * (q + ν q e)
noncomputable def θ (q e : ℕ) : ℝ := 1 / (2 * q * e)
noncomputable def η (q e : ℕ) : ℝ := 1 / (e * (q + ν q e))

variable (q e : ℕ) (pw pw₀ : D)

/-- Phase 1: the set-up on `pw`. -/
noncomputable def scene₁ : Scene Y (C × Oracle Y) Pub where
  oracle u := u.2
  seen u := P.pub ((P.setup pw u.1).run u.2)
  asked u := (P.setup pw u.1).queried u.2

/-- Phase 2: the first move on `pw` or `pw₀`, by a fair bit, on an oracle that agrees with `E₀`. -/
noncomputable def scene₂ (pub : Pub) (E₀ : Part Y) : Scene Y (Bool × C × Oracle Y) P.M₁ where
  oracle v := E₀.fill v.2.2
  seen v := P.msg₁ ((P.first (if v.1 then pw else pw₀) pub v.2.1).run (E₀.fill v.2.2))
  asked v := (P.first (if v.1 then pw else pw₀) pub v.2.1).queried (E₀.fill v.2.2)

theorem agrees_scene₁ (u) : Part.Agrees (fun _ => none) ((P.scene₁ pw).oracle u) := fun _ _ h => nomatch h

theorem agrees_scene₂ (pub) (E₀ : Part Y) (v) : E₀.Agrees ((P.scene₂ pw pw₀ pub E₀).oracle v) := E₀.agrees_fill _

/-- What the learner sees and learns. -/
structure Transcript where
  pub : Pub
  E₀ : Part Y
  m₁ : P.M₁
  E : Part Y

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype C]

noncomputable def learner (pub : Pub) (m₁ : P.M₁) : Alg Y P.Transcript :=
  ((P.scene₁ pw).learn (η q e) pub (μ q e) fun _ => none).bind fun E₀ =>
    ((P.scene₂ pw pw₀ pub E₀).learn (θ q e) m₁ (ν q e) E₀).bind fun E => .ret ⟨pub, E₀, m₁, E⟩

/-- The experiment `W(α, β)`. -/
noncomputable def W (α β : D) : Oracle Y × C × C → P.Transcript
  | (O, cu, cv) =>
    let pub := P.pub ((P.setup α cu).run O)
    (P.learner q e pw pw₀ pub (P.msg₁ ((P.first β pub cv).run O))).run O

/-- The experiment `W*`: the first move and phase 2 run on `E₀ ∪ R`. -/
noncomputable def Wstar (β : Bool) (u v : C × Oracle Y) : P.Transcript :=
  let h₁ := (P.scene₁ pw).history (η q e) (μ q e) (fun _ => none) u
  let h₂ := (P.scene₂ pw pw₀ h₁.1 h₁.2).history (θ q e) (ν q e) h₁.2 (β, v)
  ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

def Done (τ : P.Transcript) : Prop :=
  (P.scene₁ pw).Done (η q e) τ.pub τ.E₀ ∧ (P.scene₂ pw pw₀ τ.pub τ.E₀).Done (θ q e) τ.m₁ τ.E

/-- The views of the first move on `pw` that fit the transcript. -/
noncomputable def views (τ : P.Transcript) : Finset (C × Oracle Y) :=
  univ.filter fun v => (true, v) ∈ (P.scene₂ pw pw₀ τ.pub τ.E₀).fits τ.m₁ τ.E

/-- The common experiment succeeds. -/
def Succeeds (τ : P.Transcript) (u v : C × Oracle Y) : Oracle Y × C₁ × C₂ → Prop
  | (R', c₁, c₂) =>
    let U := (P.setup pw u.1).run u.2
    let A := (P.setup pw u.1).queried u.2 ∪ τ.E₀.dom
    let V := (P.first pw τ.pub v.1).run (τ.E₀.fill v.2)
    let B := (P.first pw τ.pub v.1).queried (τ.E₀.fill v.2) ∪ τ.E.dom
    P.Done q e pw pw₀ τ ∧ v ∈ P.views pw pw₀ τ ∧ Disjoint B (A \ τ.E₀.dom) ∧
      (P.rest (P.st₂ U) V ((P.part₁ U τ.m₁ c₁).run (A.piecewise u.2 (τ.E.fill R'))) c₂).run
        (A.piecewise u.2 (B.piecewise (τ.E₀.fill v.2) R')) = some (P.key U)

section
variable [Fintype C₁] [Fintype C₂]

noncomputable def g (τ : P.Transcript) : ℝ :=
  𝔼 u ∈ (P.scene₁ pw).fits τ.pub τ.E₀, 𝔼 v ∈ P.views pw pw₀ τ, Pr (P.Succeeds q e pw pw₀ τ u v)

theorem g_nonneg (τ) : 0 ≤ P.g q e pw pw₀ τ :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => Pr_nonneg _

theorem g_le_one (τ) : P.g q e pw pw₀ τ ≤ 1 :=
  expect_le_of_nonneg zero_le_one fun _ _ => expect_le_of_nonneg zero_le_one fun _ _ => Pr_le_one _

theorem g_of_not_done {τ} (h : ¬ P.Done q e pw pw₀ τ) : P.g q e pw pw₀ τ = 0 :=
  expect_eq_zero fun _ _ => expect_eq_zero fun _ _ => expect_eq_zero fun _ _ => ite_eq_right fun s => h s.1

end

theorem learner_queries (pub m₁) : (P.learner q e pw pw₀ pub m₁).Queries (μ q e + ν q e) :=
  (Scene.learn_queries ..).bind fun _ => (Scene.learn_queries ..).map _

/-- What the learner holds after phase 1. -/
noncomputable def phase₁ (u : C × Oracle Y) : Pub × Part Y :=
  (P.scene₁ pw).history (η q e) (μ q e) (fun _ => none) u

/-- The transcript of `W*`, from what the learner holds after phase 1. -/
noncomputable def phase₂ (β : Bool) (v : C × Oracle Y) (t : Pub × Part Y) : P.Transcript :=
  let h := (P.scene₂ pw pw₀ t.1 t.2).history (θ q e) (ν q e) t.2 (β, v)
  ⟨t.1, t.2, h.1, h.2⟩

theorem Wstar_eq (β u v) : P.Wstar q e pw pw₀ β u v = P.phase₂ q e pw pw₀ β v (P.phase₁ q e pw u) := rfl

theorem fibre_phase₁ (u) : fibre (P.phase₁ q e pw) (P.phase₁ q e pw u) =
    (P.scene₁ pw).fits (P.phase₁ q e pw u).1 (P.phase₁ q e pw u).2 :=
  Scene.fibre_history _ _ _ (P.agrees_scene₁ pw) u

theorem phase₁_agrees (u : C × Oracle Y) : (P.phase₁ q e pw u).2.Agrees u.2 :=
  Scene.learn_agrees _ _ _ _ (P.agrees_scene₁ pw u)

theorem phase₂_agrees (β v t) : (P.phase₂ q e pw pw₀ β v t).E.Agrees (t.2.fill v.2) :=
  Scene.learn_agrees _ _ _ _ (t.2.agrees_fill _)

/-- The points that the set-up and phase 1 read. -/
noncomputable def read₁ (u : C × Oracle Y) : Finset X := (P.scene₁ pw).asked u ∪ (P.phase₁ q e pw u).2.dom

/-- The points that the first move and phase 2 of `W*` read. -/
noncomputable def read₂ (β : Bool) (v : C × Oracle Y) (t : Pub × Part Y) : Finset X :=
  (P.scene₂ pw pw₀ t.1 t.2).asked (β, v) ∪ (P.phase₂ q e pw pw₀ β v t).E.dom

/-- The oracle `E ∪ U ∪ R'`. -/
noncomputable def glue₁ (u : C × Oracle Y) (τ : P.Transcript) (R' : Oracle Y) : Oracle Y :=
  ((P.scene₁ pw).asked u ∪ τ.E₀.dom).piecewise u.2 (τ.E.fill R')

/-- The points that the first part queries in the common experiment. -/
noncomputable def asked₁ (u : C × Oracle Y) (τ : P.Transcript) (R' : Oracle Y) (c₁ : C₁) : Finset X :=
  (P.part₁ ((P.setup pw u.1).run u.2) τ.m₁ c₁).queried (P.glue₁ pw u τ R')

theorem phase₁_congr (c : C) {O O' : Oracle Y} (h : ∀ x ∈ P.read₁ q e pw (c, O), O' x = O x) :
    P.phase₁ q e pw (c, O') = P.phase₁ q e pw (c, O) := by
  have seen : (P.scene₁ pw).seen (c, O') = (P.scene₁ pw).seen (c, O) :=
    congrArg P.pub (Alg.run_congr _ fun x hx => h x (mem_union_left _ hx))
  refine Prod.ext seen ?_
  simp only [phase₁, Scene.history, seen]
  exact Scene.learn_of_agrees _ _ _ _ _
    ((P.phase₁_agrees q e pw (c, O)).congr fun x hx => h x (mem_union_right _ hx))

theorem stopping_read₁ (c : C) : Stopping fun O => P.read₁ q e pw (c, O) := fun O O' h => by
  have asked : (P.scene₁ pw).asked (c, O') = (P.scene₁ pw).asked (c, O) :=
    Alg.queried_congr _ fun x hx => h x (mem_union_left _ hx)
  simp only [read₁, asked, P.phase₁_congr q e pw c h]

theorem stopping_read₂ (β : Bool) (c : C) (t : Pub × Part Y) : Stopping fun R => P.read₂ q e pw pw₀ β (c, R) t := by
  intro R R' h
  have fill : ∀ x ∈ P.read₂ q e pw pw₀ β (c, R) t, t.2.fill R' x = t.2.fill R x := fun x hx => by
    simp only [Part.fill, h x hx]
  have asked := fun x hx => fill x (mem_union_left _ hx)
  have learn := Scene.learn_of_agrees _ _ _ _ _
    ((P.phase₂_agrees q e pw pw₀ β (c, R) t).congr fun x hx => fill x (mem_union_right _ hx))
  simp only [read₂, phase₂, Scene.history, scene₂] at learn ⊢
  rw [Alg.queried_congr _ asked, Alg.run_congr _ asked, learn]

/-- An oracle is a view of the set-up on the points read in phase 1, and independent of it elsewhere. -/
theorem expect_redraw₁ [∀ x, Nonempty (Y x)] (f : Oracle Y × C × C → ℝ) :
    𝔼 w, f w = 𝔼 u : C × Oracle Y, 𝔼 v : C × Oracle Y, f ((P.read₁ q e pw u).piecewise u.2 v.2, u.1, v.1) := by
  simp only [expect_prod]
  rw [expect_comm]
  refine expect_congr rfl fun c _ => ?_
  rw [expect_redraw (P.stopping_read₁ q e pw c)]
  exact expect_congr rfl fun _ _ => expect_comm ..

/-- `W` runs phase 2 as `W*` does if the oracles agree on the points read. -/
theorem W_eq_phase₂ (β : Bool) {O : Oracle Y} {c : C} {v : C × Oracle Y} {t : Pub × Part Y}
    (ht : P.phase₁ q e pw (c, O) = t) (h : ∀ x ∈ P.read₂ q e pw pw₀ β v t, O x = t.2.fill v.2 x) :
    P.W q e pw pw₀ pw (if β then pw else pw₀) (O, c, v.1) = P.phase₂ q e pw pw₀ β v t := by
  subst ht
  have first := Alg.run_congr (P.first (if β then pw else pw₀) _ v.1) fun x hx => h x (mem_union_left _ hx)
  have learn := Scene.learn_of_agrees _ _ _ _ _
    ((P.phase₂_agrees q e pw pw₀ β v _).congr fun x hx => h x (mem_union_right _ hx))
  simp only [W, learner, Alg.run_bind, Alg.run]
  exact congr(Transcript.mk _ _ (P.msg₁ $first) $(first ▸ learn))

/-- Away from the unlearned queries of the set-up, the redrawn oracle is `E₀ ∪ R`. -/
theorem piecewise_read₁ (u : C × Oracle Y) (R : Oracle Y) {x : X}
    (hx : x ∉ (P.scene₁ pw).asked u \ (P.phase₁ q e pw u).2.dom) :
    (P.read₁ q e pw u).piecewise u.2 R x = (P.phase₁ q e pw u).2.fill R x := by
  cases hE : (P.phase₁ q e pw u).2 x with
  | none => simp_all [read₁, Part.dom, Part.fill]
  | some y => simp [read₁, Part.dom, Part.fill, hE, P.phase₁_agrees q e pw u x y hE]

theorem W_eq_Wstar (β : Bool) (u v : C × Oracle Y)
    (h : Disjoint (P.read₂ q e pw pw₀ β v (P.phase₁ q e pw u)) ((P.scene₁ pw).asked u \ (P.phase₁ q e pw u).2.dom)) :
    P.W q e pw pw₀ pw (if β then pw else pw₀) ((P.read₁ q e pw u).piecewise u.2 v.2, u.1, v.1) =
      P.Wstar q e pw pw₀ β u v :=
  P.W_eq_phase₂ q e pw pw₀ β (P.phase₁_congr q e pw u.1 fun _ => piecewise_eq_of_mem _ _ _)
    fun _ hx => P.piecewise_read₁ q e pw u v.2 (disjoint_left.1 h hx)

/-- If phase 1 runs out of queries, it does so in `W` too. -/
theorem not_done_W (β : D) (u v : C × Oracle Y)
    (h : ¬ (P.scene₁ pw).Done (η q e) (P.phase₁ q e pw u).1 (P.phase₁ q e pw u).2) :
    ¬ P.Done q e pw pw₀ (P.W q e pw pw₀ pw β ((P.read₁ q e pw u).piecewise u.2 v.2, u.1, v.1)) := fun d => by
  rw [← P.phase₁_congr q e pw u.1 (O' := (P.read₁ q e pw u).piecewise u.2 v.2) fun _ => piecewise_eq_of_mem _ _ _] at h
  simp only [W, learner, Alg.run_bind, Alg.run] at d
  exact h d.1

/-- In `W*` the view of the set-up has the law that `g` averages over. -/
theorem expect_g_star [Fintype C₁] [Fintype C₂] (β : Bool) :
    𝔼 u, 𝔼 v₀, P.g q e pw pw₀ (P.Wstar q e pw pw₀ β u v₀) =
      𝔼 u, 𝔼 v₀, 𝔼 v ∈ P.views pw pw₀ (P.Wstar q e pw pw₀ β u v₀),
        Pr (P.Succeeds q e pw pw₀ (P.Wstar q e pw pw₀ β u v₀) u v) := by
  simp only [Wstar_eq]
  rw [expect_resample (P.phase₁ q e pw) fun u t => 𝔼 v₀, 𝔼 v ∈ P.views pw pw₀ (P.phase₂ q e pw pw₀ β v₀ t),
    Pr (P.Succeeds q e pw pw₀ (P.phase₂ q e pw pw₀ β v₀ t) u v)]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm, fibre_phase₁]
  rfl

variable {P q e} (hq : P.Queries q) (q1 : 1 ≤ q) (e1 : 1 ≤ e)

include hq in
theorem card_read₂ (β v t) : (P.read₂ q e pw pw₀ β v t \ t.2.dom).card ≤ q + ν q e := by
  refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (add_le_add
    ((hq.first (if β then pw else pw₀) t.1 v.1).card_queried (t.2.fill v.2))
    (((P.scene₂ pw pw₀ t.1 t.2).learn_queries (θ q e) ((P.scene₂ pw pw₀ t.1 t.2).seen (β, v)) _ t.2).card_queried
      (t.2.fill v.2))))
  simp only [read₂, phase₂, Scene.history, Scene.dom_learn, mem_sdiff, mem_union] at hx ⊢
  tauto

include hq q1 e1

/-- The first move and phase 2 of `W*` rarely meet a query of the set-up that phase 1 did not learn. -/
theorem meets_setup (β : Bool) :
    𝔼 u, 𝔼 v, (if (P.scene₁ pw).Done (η q e) (P.Wstar q e pw pw₀ β u v).pub (P.Wstar q e pw pw₀ β u v).E₀ ∧
      ¬ Disjoint ((P.scene₂ pw pw₀ (P.Wstar q e pw pw₀ β u v).pub (P.Wstar q e pw pw₀ β u v).E₀).asked (β, v) ∪
          (P.Wstar q e pw pw₀ β u v).E.dom)
        ((P.scene₁ pw).asked u \ (P.Wstar q e pw pw₀ β u v).E₀.dom) then (1 : ℝ) else 0) ≤ 1 / e := by
  rw [expect_comm]
  refine expect_le_of_nonneg (by positivity) fun v _ => ?_
  rw [expect_indicator]
  refine ((P.scene₁ pw).Pr_meets (η q e) (by unfold η; positivity) (μ q e) (P.agrees_scene₁ pw)
    (P.read₂ q e pw pw₀ β v) (card_read₂ pw pw₀ hq β v)).trans_eq ?_
  unfold η
  push_cast
  field_simp

omit hq in
/-- A set of `q` points chosen from the transcript rarely meets a query of the first move that phase 2 did not learn. -/
theorem meets_first (β : Bool) (u : C × Oracle Y) (Z : P.Transcript → Finset X) (hZ : ∀ τ, (Z τ).card ≤ q) :
    Pr (fun v => P.Done q e pw pw₀ (P.Wstar q e pw pw₀ β u v) ∧ ¬ Disjoint (Z (P.Wstar q e pw pw₀ β u v))
      ((P.scene₂ pw pw₀ (P.Wstar q e pw pw₀ β u v).pub (P.Wstar q e pw pw₀ β u v).E₀).asked (β, v) \
        (P.Wstar q e pw pw₀ β u v).E.dom)) ≤ 1 / e := by
  simp only [Wstar_eq]
  generalize P.phase₁ q e pw u = t
  have bound := (P.scene₂ pw pw₀ t.1 t.2).Pr_meets (θ q e) (by unfold θ; positivity) (ν q e)
    (P.agrees_scene₂ pw pw₀ t.1 t.2) (fun h => Z ⟨t.1, t.2, h.1, h.2⟩)
    fun _ => (card_le_card sdiff_subset).trans (hZ _)
  refine (Pr_mono fun v h => ⟨h.1.2, h.2⟩).trans
    ((Pr_bit_le _ β).trans ((mul_le_mul_of_nonneg_left bound zero_le_two).trans_eq ?_))
  unfold θ
  field_simp

theorem not_done₁ : Pr (fun u => ¬ (P.scene₁ pw).Done (η q e) (P.phase₁ q e pw u).1 (P.phase₁ q e pw u).2) ≤ 1 / e := by
  refine ((P.scene₁ pw).Pr_not_done (η q e) (by unfold η; positivity) (by unfold μ; positivity)
    (fun u => (hq.setup pw u.1).card_queried u.2) (P.agrees_scene₁ pw)).trans_eq ?_
  unfold η μ
  push_cast
  field_simp

theorem not_done₂ (β : Bool) (t : Pub × Part Y) :
    Pr (fun v => ¬ (P.scene₂ pw pw₀ t.1 t.2).Done (θ q e) (P.phase₂ q e pw pw₀ β v t).m₁ (P.phase₂ q e pw pw₀ β v t).E) ≤
      1 / e := by
  have bound := (P.scene₂ pw pw₀ t.1 t.2).Pr_not_done (θ q e) (n := ν q e) (by unfold θ; positivity)
    (by unfold ν; positivity) (fun _ => (hq.first ..).card_queried _) (P.agrees_scene₂ pw pw₀ t.1 t.2)
  refine (Pr_bit_le _ β).trans ((mul_le_mul_of_nonneg_left bound zero_le_two).trans_eq ?_)
  unfold θ ν
  push_cast
  field_simp
  norm_num

variable [∀ x, Nonempty (Y x)]

/-- The first part rarely meets `Q(V) \ E` in the common experiment. -/
theorem meets_asked₁ [Fintype C₁] [Fintype C₂] [Nonempty C₁] [Nonempty C₂] (β : Bool) (u : C × Oracle Y) :
    (𝔼 v, Pr fun w : Oracle Y × C₁ × C₂ => P.Done q e pw pw₀ (P.Wstar q e pw pw₀ β u v) ∧
      ¬ Disjoint (P.asked₁ pw u (P.Wstar q e pw pw₀ β u v) w.1 w.2.1)
        ((P.scene₂ pw pw₀ (P.Wstar q e pw pw₀ β u v).pub (P.Wstar q e pw pw₀ β u v).E₀).asked (β, v) \
          (P.Wstar q e pw pw₀ β u v).E.dom)) ≤ 1 / e := by
  simp only [Pr]
  rw [expect_comm]
  exact expect_le univ_nonempty fun w _ =>
    meets_first pw pw₀ q1 e1 β u (fun τ => P.asked₁ pw u τ w.1 w.2.1) fun _ => (hq.part₁ ..).card_queried _

theorem not_done [Nonempty C] (β : Bool) :
    𝔼 u, 𝔼 v, (if ¬ P.Done q e pw pw₀ (P.Wstar q e pw pw₀ β u v) then (1 : ℝ) else 0) ≤ 2 / e := by
  have step (t : Pub × Part Y) : Pr (fun v => ¬ P.Done q e pw pw₀ (P.phase₂ q e pw pw₀ β v t)) ≤
      (if ¬ (P.scene₁ pw).Done (η q e) t.1 t.2 then 1 else 0) + 1 / e := by
    by_cases h : (P.scene₁ pw).Done (η q e) t.1 t.2
    · simp only [h, not_true, ↓reduceIte, zero_add]
      exact (Pr_mono fun _ d => not_and.1 d h).trans (not_done₂ pw pw₀ hq q1 e1 β t)
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact (Pr_le_one _).trans (le_add_of_nonneg_right (by positivity))
  refine (expect_le_expect fun u _ => (expect_indicator _).trans_le (step (P.phase₁ q e pw u))).trans ?_
  rw [expect_add_distrib, expect_indicator, Fintype.expect_const, ← one_add_one_eq_two, add_div]
  exact add_le_add (not_done₁ pw hq q1 e1) le_rfl

/-- Step 1. -/
theorem star [Fintype C₁] [Fintype C₂] (β : Bool) :
    |(𝔼 w, P.g q e pw pw₀ (P.W q e pw pw₀ pw (if β then pw else pw₀) w)) -
      𝔼 u, 𝔼 v, P.g q e pw pw₀ (P.Wstar q e pw pw₀ β u v)| ≤ 1 / e := by
  rw [P.expect_redraw₁ q e pw, ← expect_sub_distrib]
  refine (abs_expect_le ..).trans (le_trans (expect_le_expect fun u _ => ?_) (meets_setup pw pw₀ hq q1 e1 β))
  rw [← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le_expect fun v _ => ?_)
  refine le_indicator (abs_sub_le_of_nonneg_of_le (g_nonneg ..) (g_le_one ..) (g_nonneg ..) (g_le_one ..)) fun h => ?_
  rw [abs_eq_zero, sub_eq_zero]
  rcases not_and_or.1 h with h | h
  · exact (P.g_of_not_done q e pw pw₀ (P.not_done_W q e pw pw₀ _ u v h)).trans
      (P.g_of_not_done q e pw pw₀ fun d => h d.1).symm
  · rw [P.W_eq_Wstar q e pw pw₀ β u v (not_not.1 h)]

end Split
end OneRound
