import GyreHelped.Engine.Proof.Hide.Runs
import GyreHelped.Engine.Proof.Hide.Tri
import GyreHelped.Engine.Proof.Deal.Batch
/-! # Hides, from the check's half

The program's half: on the honest helpers, whose points of the program's random sharings are those of polynomials `T`, every
show of the program is the point of a show of the program run on `T`, and after the move the point of the program run on
`T + lift C' e`. Both runs open the values of the clear run, so the change of each show's value has zero lanes and is zero on
`C'`, and the show's cover takes it. The check's half is `Check`, applied to the program's log; the map is the triangle
`tri`. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial
open scoped BigOperators

section Defs
variable (g : Geometry) (Ch C' : Finset (Fin g.M)) (P : Program g.κ) (e : ℕ → Fin g.κ → Fq)

/-- The first `D₀ + 1` honest helpers. -/
def base : Finset (Fin g.M) := firstOf (univ \ Ch) g.D₀
/-- The polynomials through the base's points of a tape. -/
def polyOf (τ : Fin g.M → ℕ → Fq) (u : ℕ) : Fq[X] := Lagrange.interpolate (base g Ch) helperPt fun j => τ j u
/-- The same, moved by `lift C' e`. -/
def polyOf₁ (τ : Fin g.M → ℕ → Fq) (u : ℕ) : Fq[X] := polyOf g Ch τ u + Deal.lift C' (e u)
/-- The openings of the run in the clear on the lanes of `polyOf`. -/
def opensOf (τ : Fin g.M → ℕ → Fq) : List (List (Fin g.κ → Fq)) :=
  Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf g Ch τ u))
/-- The program's log on polynomials along those openings, before and after the move. -/
def logOf (τ : Fin g.M → ℕ → Fq) : List (Show Fq[X] × (Fin g.κ → Fq)) :=
  (feed (P.circ (lanePoly g.κ) (polyOf g Ch τ)) (opensOf g Ch P τ)).2
def logOf₁ (τ : Fin g.M → ℕ → Fq) : List (Show Fq[X] × (Fin g.κ → Fq)) :=
  (feed (P.circ (lanePoly g.κ) (polyOf₁ g Ch C' e τ)) (opensOf g Ch P τ)).2
/-- The change of a show, pair by pair. -/
def diffShow (x y : Show Fq[X]) : Show Fq[X] :=
  ⟨(x.pairs.zip y.pairs).map fun p => (p.2.1 - p.1.1, p.2.2 - p.1.2), y.lin - x.lin⟩
/-- The changes of the logged shows. -/
def dOf (τ : Fin g.M → ℕ → Fq) : List (Show Fq[X]) :=
  List.zipWith (fun x y => diffShow x.1 y.1) (logOf g Ch P τ) (logOf₁ g Ch C' P e τ)
/-- The change at each helper of the value of logged show number `p`. -/
def graw (τ : Fin g.M → ℕ → Fq) (p : ℕ) (j : Fin g.M) : Fq :=
  (((logOf₁ g Ch C' P e τ).getD p (⟨[], 0⟩, 0)).1.value - ((logOf g Ch P τ).getD p (⟨[], 0⟩, 0)).1.value).eval (helperPt j)
/-- A vector made zero at the corrupt helpers and stripped of its lanes: a change that a cover can take. -/
def proj (G : Fin g.M → Fq) : Fin g.M → Fq :=
  (fun j => if j ∈ Ch then 0 else G j) - toHelpers g.M (Deal.lift C' (throughLanes g.κ univ fun j => if j ∈ Ch then 0 else G j))
/-- The move of the covers of the first take. -/
def gcov (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) (p : ℕ) : Fq := if p < P.nC then proj g Ch C' (graw g Ch C' P e τ p) j else 0
/-- The log of helper `j`: the points at `j` of the program's log on polynomials. -/
def logAt (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) : List (Show Fq × (Fin g.κ → Fq)) :=
  (logOf g Ch P τ).map (Prod.map (Show.map (evalAt (helperPt j))) id)
/-- The rest of the view after the program: the check's part. -/
def checkView (V : List (Input g.κ)) (τ : Fin g.M → ℕ → Fq) : List (Input g.κ) := V.drop (2 + (opensOf g Ch P τ).length)
/-- The view reaches the check: it starts with the dealing, the take and the rounds of the clear run; and the clear run opens
the same values after the move. -/
def Reaches (V : List (Input g.κ)) (τ : Fin g.M → ℕ → Fq) : Prop :=
  V.take (2 + (opensOf g Ch P τ).length) = [.dealt, .taken] ++ shownInputs (opensOf g Ch P τ) ∧
    Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u)) = opensOf g Ch P τ
end Defs

section Facts
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem card_base (hg : g.Ok) (hCh : #Ch ≤ g.h) : #(base g Ch) = g.D₀ + 1 := by
  have hf := Deal.ok_facts hg
  unfold base
  refine card_firstOf ?_
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  apply Nat.lt_sub_of_add_lt
  have : #Ch ≤ g.h := hCh
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold Geometry.D₀ at *
  omega

theorem base_honest {j : Fin g.M} (hj : j ∈ base g Ch) : j ∉ Ch :=
  (mem_sdiff.1 (firstOf_subset _ _ hj)).2

theorem natDegree_polyOf (hg : g.Ok) (hCh : #Ch ≤ g.h) (τ : Fin g.M → ℕ → Fq) (u : ℕ) : (polyOf g Ch τ u).natDegree ≤ g.D₀ :=
  Deal.natDegree_interpolate_le _ _ (Deal.helper_inj (Deal.hM hg)).injOn _ (by rw [card_base hg hCh])

theorem polyOf_eq (hg : g.Ok) (hCh : #Ch ≤ g.h) {τ : Fin g.M → ℕ → Fq} {u : ℕ} {T : Fq[X]} (hT : T.natDegree ≤ g.D₀)
    (h : ∀ j ∉ Ch, τ j u = T.eval (helperPt j)) : polyOf g Ch τ u = T :=
  Deal.interpolate_eq_of_agree _ _ (Deal.helper_inj (Deal.hM hg)).injOn _
    (Deal.degree_lt_of_natDegree_le hT (by rw [card_base hg hCh]; omega)) fun j hj => h j (base_honest hj)

theorem lift_low (hg : g.Ok) (hcard : #C' = g.h) (ℓ : Fin g.κ → Fq) : LowMove g C' (Deal.lift C' ℓ) := by
  have hf := Deal.ok_facts hg
  exact ⟨(Deal.natDegree_lift (Deal.hM hg) (Deal.hκ hg) C' ℓ).trans (by omega),
    fun j hj => Deal.lift_eval_helper (Deal.hM hg) (Deal.hκ hg) C' ℓ hj⟩

theorem natDegree_polyOf₁ (hg : g.Ok) (hCh : #Ch ≤ g.h) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) (u : ℕ) :
    (polyOf₁ g Ch C' e τ u).natDegree ≤ g.D₀ :=
  (natDegree_add_le _ _).trans (max_le (natDegree_polyOf hg hCh τ u) (lift_low hg hcard (e u)).1)

theorem polyOf₁_eval_C' (hg : g.Ok) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) (u : ℕ) {c : Fin g.M} (hc : c ∈ C') :
    (polyOf₁ g Ch C' e τ u).eval (helperPt c) = (polyOf g Ch τ u).eval (helperPt c) := by
  rw [polyOf₁, eval_add, (lift_low hg hcard (e u)).2 c hc, add_zero]

theorem shape_logs (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) :
    (logOf g Ch P τ).map (fun x => (x.1.pairs.length, x.2)) = (logOf₁ g Ch C' P e τ).map (fun x => (x.1.pairs.length, x.2)) :=
  (feed_shape (circ_shape P hP _ _ _ _) _).1

theorem length_logs (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) : (logOf g Ch P τ).length = (logOf₁ g Ch C' P e τ).length := by
  have := congrArg List.length (shape_logs (Ch := Ch) (C' := C') (e := e) hP τ)
  simpa using this

end Facts

section Logs
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem zip_move (x : Fq) : ∀ (l l₁ : List (Fq[X] × Fq[X])), l.length = l₁.length →
    ((l.map (Prod.map (evalAt x) (evalAt x))).zip ((l.zip l₁).map fun p => (p.2.1 - p.1.1, p.2.2 - p.1.2))).map
      (fun p => (p.1.1 + p.2.1.eval x, p.1.2 + p.2.2.eval x)) = l₁.map (Prod.map (evalAt x) (evalAt x))
  | [], [], _ => rfl
  | a :: l, b :: l₁, h => by
    simp only [List.map_cons, List.zip_cons_cons, Prod.map, List.cons.injEq]
    refine ⟨?_, zip_move x l l₁ (by simpa using h)⟩
    simp only [evalAt_apply, eval_sub, Prod.mk.injEq]
    constructor <;> ring

theorem moveShow_diff (x : Fq) (y y₁ : Show Fq[X]) (h : y.pairs.length = y₁.pairs.length) :
    moveShow x (y.map (evalAt x)) (diffShow y y₁) = y₁.map (evalAt x) := by
  simp only [moveShow, Show.map, diffShow]
  congr 1
  · exact zip_move x _ _ h
  · simp [evalAt_apply]

theorem zip_map_self {A B : Type} (f : A → B) : ∀ v : List A, v.zip (v.map f) = v.map fun a => (a, f a)
  | [] => rfl
  | a :: v => by simp [zip_map_self f v]

theorem feed_opened {κ : ℕ} {α : Type} : ∀ (c : Circ κ (Fin κ → Fq) α), ∀ x ∈ (feed c (Circ.opened c)).2, x.1.value = x.2
  | .ret a => by simp [Circ.opened, Circ.run, feed_nil]
  | .ask v k => by
    intro x hx
    simp only [Circ.opened, Circ.run, List.map_cons, feed, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [zip_map_self] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl
    · exact feed_opened (k (v.map Show.value)) x hx

end Logs

section Step
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

/-- At a helper of `C'`, the logs before and after the move have the same points. -/
theorem logs_at_C' (hP : P.Natural) (hg : g.Ok) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) {c : Fin g.M} (hc : c ∈ C') :
    (logOf g Ch P τ).map (Prod.map (Show.map (evalAt (helperPt c))) id) =
      (logOf₁ g Ch C' P e τ).map (Prod.map (Show.map (evalAt (helperPt c))) id) := by
  have h0 := circ_at P hP (polyOf g Ch τ) (fun u => (polyOf g Ch τ u).eval (helperPt c)) (helperPt c) fun _ _ => rfl
  have h1 := circ_at P hP (polyOf₁ g Ch C' e τ) (fun u => (polyOf g Ch τ u).eval (helperPt c)) (helperPt c)
    fun u _ => (polyOf₁_eval_C' hg hcard τ u hc).symm
  have e1 := congrArg (fun c' => (feed c' (opensOf g Ch P τ)).2) (h0.symm.trans h1)
  unfold logOf logOf₁
  simpa only [feed_map] using e1

theorem logs_low (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) :
    (∀ x ∈ logOf g Ch P τ, x.1.lin.natDegree ≤ g.D₀ ∧ ∀ p ∈ x.1.pairs, p.1.natDegree ≤ g.D₀ ∧ p.2.natDegree ≤ g.D₀) ∧
    ∀ x ∈ logOf₁ g Ch C' P e τ, x.1.lin.natDegree ≤ g.D₀ ∧ ∀ p ∈ x.1.pairs, p.1.natDegree ≤ g.D₀ ∧ p.2.natDegree ≤ g.D₀ := by
  have hf := Deal.ok_facts hg
  exact ⟨(circ_low P hP (Deal.hκ hg) (by omega) _ (natDegree_polyOf hg hCh τ) _).1,
    (circ_low P hP (Deal.hκ hg) (by omega) _ (natDegree_polyOf₁ hg hCh hcard τ) _).1⟩

theorem logs_clear (hP : P.Natural) (hg : g.Ok) (τ : Fin g.M → ℕ → Fq) :
    ∀ x ∈ logOf g Ch P τ, toLanes g.κ x.1.value = x.2 := by
  intro x hx
  have hc := circ_clear P hP (Deal.hκ hg) (polyOf g Ch τ)
  have hm : ∀ y ∈ (feed (P.circ LinearMap.id fun u => toLanes g.κ (polyOf g Ch τ u)) (opensOf g Ch P τ)).2, y.1.value = y.2 :=
    feed_opened _
  rw [hc, feed_map] at hm
  have := hm _ (List.mem_map_of_mem (f := Prod.map (Show.map (toLanes g.κ)) id) hx)
  rwa [Prod.map_fst, Prod.map_snd, Show.value_toLanes] at this

theorem logs₁_clear (hP : P.Natural) (hg : g.Ok) (τ : Fin g.M → ℕ → Fq)
    (hR : Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u)) = opensOf g Ch P τ) :
    ∀ x ∈ logOf₁ g Ch C' P e τ, toLanes g.κ x.1.value = x.2 := by
  intro x hx
  have hc := circ_clear P hP (Deal.hκ hg) (polyOf₁ g Ch C' e τ)
  have hm := feed_opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u))
  rw [hR, hc, feed_map] at hm
  have := hm _ (List.mem_map_of_mem (f := Prod.map (Show.map (toLanes g.κ)) id) hx)
  rwa [Prod.map_fst, Prod.map_snd, Show.value_toLanes] at this

end Step

section Apply
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem echoBound_const {κ M : ℕ} (Ch : Finset (Fin M)) (V : List (Input κ)) : EchoBound Ch (fun _ => V) :=
  fun _ _ _ _ W h => (List.prefix_append W _).trans h

theorem coinBound_const {κ M : ℕ} (Ch : Finset (Fin M)) (V : List (Input κ)) : CoinBound Ch (fun _ => V) := by
  intro _ _ _ _ W r r' h h'
  have e1 := List.prefix_of_prefix_length_le h h' (by simp)
  have e2 := e1.eq_of_length (by simp)
  simpa using e2

theorem natDegree_value_le {d : ℕ} (y : Show Fq[X]) (hl : y.lin.natDegree ≤ d)
    (hp : ∀ p ∈ y.pairs, p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d) : y.value.natDegree ≤ 2 * d := by
  obtain ⟨ps, l⟩ := y
  simp only [Show.value] at hp hl ⊢
  refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hp a (by simp)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by omega)) (ih fun p hp' => hp p (by simp [hp'])))

theorem getD_of_map_eq {A B : Type} {F : A → B} {l l₁ : List A} (h : l.map F = l₁.map F) (t : ℕ) (d : A)
    (ht : t < l.length) : F (l.getD t d) = F (l₁.getD t d) := by
  have hl : l.length = l₁.length := by simpa using congrArg List.length h
  have := congrArg (fun l' => l'.getD t (F d)) h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem (hl ▸ ht)] at *
  simpa [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (hl ▸ ht)] using this

end Apply

section Premises
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem length_dOf (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) : (dOf g Ch C' P e τ).length = (logOf g Ch P τ).length := by
  simp [dOf, List.length_zipWith, length_logs (Ch := Ch) (C' := C') (e := e) hP τ]

theorem dOf_getD (τ : Fin g.M → ℕ → Fq) {t : ℕ} (ht : t < (dOf g Ch C' P e τ).length) :
    (dOf g Ch C' P e τ).getD t ⟨[], 0⟩ =
      diffShow ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1 ((logOf₁ g Ch C' P e τ).getD t (⟨[], 0⟩, 0)).1 := by
  have ht' := ht
  simp only [dOf, List.length_zipWith] at ht'
  simp [dOf, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (lt_min_iff.1 ht').1,
    List.getElem?_eq_getElem (lt_min_iff.1 ht').2]

theorem pairs_length_logs (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) (t : ℕ) :
    ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1.pairs.length = ((logOf₁ g Ch C' P e τ).getD t (⟨[], 0⟩, 0)).1.pairs.length := by
  by_cases ht : t < (logOf g Ch P τ).length
  · have := getD_of_map_eq (shape_logs (Ch := Ch) (C' := C') (e := e) hP τ) t (⟨[], 0⟩, 0) ht
    simpa using congrArg Prod.fst this
  · have hl := length_logs (Ch := Ch) (C' := C') (e := e) hP τ
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem mem_dOf {τ : Fin g.M → ℕ → Fq} {s : Show Fq[X]} (hs : s ∈ dOf g Ch C' P e τ) :
    ∃ t < (dOf g Ch C' P e τ).length, s = diffShow ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1
      ((logOf₁ g Ch C' P e τ).getD t (⟨[], 0⟩, 0)).1 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hs
  refine ⟨t, ht, ?_⟩
  rw [← dOf_getD τ ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  rfl

theorem getD_mem {A : Type} {l : List A} {t : ℕ} {d : A} (ht : t < l.length) : l.getD t d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht

/-- The changes of the logged shows are moves of degree at most `D₀` that are zero on `C'`. -/
theorem dOf_low (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) :
    ∀ s ∈ dOf g Ch C' P e τ, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_dOf hs
  have ht0 : t < (logOf g Ch P τ).length := by rwa [length_dOf hP] at ht
  have ht1 : t < (logOf₁ g Ch C' P e τ).length := by rwa [← length_logs hP]
  set y := ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1
  set y₁ := ((logOf₁ g Ch C' P e τ).getD t (⟨[], 0⟩, 0)).1
  have hlow := logs_low (e := e) (C' := C') hP hg hCh hcard τ
  have hy := hlow.1 _ (getD_mem (d := (⟨[], 0⟩, 0)) ht0)
  have hy₁ := hlow.2 _ (getD_mem (d := (⟨[], 0⟩, 0)) ht1)
  have hat : ∀ c ∈ C', y.map (evalAt (helperPt c)) = y₁.map (evalAt (helperPt c)) := fun c hc => by
    have := getD_of_map_eq (logs_at_C' (Ch := Ch) (e := e) hP hg hcard τ hc) t (⟨[], 0⟩, 0) ht0
    exact congrArg Prod.fst this
  refine ⟨⟨(natDegree_sub_le _ _).trans (max_le hy₁.1 hy.1), fun c hc => ?_⟩, fun p hp => ?_⟩
  · have := congrArg Show.lin (hat c hc)
    simp only [Show.map, evalAt_apply] at this
    simp [diffShow, this]
  · simp only [diffShow] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_map, List.getElem_zip]
    have hi' : i < y.pairs.length := by simp at hi; omega
    have hi₁ : i < y₁.pairs.length := by simp at hi; omega
    have hm0 := hy.2 _ (List.getElem_mem hi')
    have hm1 := hy₁.2 _ (List.getElem_mem hi₁)
    have hpt : ∀ c ∈ C', (y.pairs[i]).1.eval (helperPt c) = (y₁.pairs[i]).1.eval (helperPt c) ∧
        (y.pairs[i]).2.eval (helperPt c) = (y₁.pairs[i]).2.eval (helperPt c) := fun c hc => by
      have h2 := congrArg (fun z => z.pairs[i]?) (hat c hc)
      simp only [Show.map, List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi₁,
        Option.map_some, Option.some.injEq, Prod.map, evalAt_apply, Prod.mk.injEq] at h2
      exact h2
    exact ⟨⟨(natDegree_sub_le _ _).trans (max_le hm1.1 hm0.1), fun c hc => by simp [(hpt c hc).1]⟩,
      ⟨(natDegree_sub_le _ _).trans (max_le hm1.2 hm0.2), fun c hc => by simp [(hpt c hc).2]⟩⟩

end Premises

section Premises2
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem logAt_getD (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) {t : ℕ} (ht : t < (logOf g Ch P τ).length) :
    (logAt g Ch P τ j).getD t (⟨[], 0⟩, 0) =
      (((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1.map (evalAt (helperPt j)), ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).2) := by
  simp [logAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht]
  rfl

theorem shapes_dOf (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) :
    (logAt g Ch P τ j).map (·.1.pairs.length) = (dOf g Ch C' P e τ).map (·.pairs.length) := by
  apply List.ext_getElem
  · simp [logAt, length_dOf hP]
  · intro t h1 h2
    have ht : t < (logOf g Ch P τ).length := by simpa [logAt] using h1
    have htd : t < (dOf g Ch C' P e τ).length := by simpa using h2
    have ht1 : t < (logOf₁ g Ch C' P e τ).length := by rwa [← length_logs hP]
    have hpl := pairs_length_logs (Ch := Ch) (C' := C') (e := e) hP τ t
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht1] at hpl
    simp only [Option.getD_some] at hpl
    simp only [logAt, dOf, List.getElem_map, List.getElem_zipWith, Prod.map_fst, Show.map, diffShow, List.length_map,
      List.length_zip, hpl, min_self]

/-- Under the clear runs' agreement, each logged show's change of value has zero lanes. -/
theorem lanes_dOf (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq)
    (hR : Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u)) = opensOf g Ch P τ) :
    ∀ t < (dOf g Ch C' P e τ).length, throughLanes g.κ univ (fun j => if j ∈ Ch then 0 else
      (moveShow (helperPt j) ((logAt g Ch P τ j).getD t (⟨[], 0⟩, 0)).1 ((dOf g Ch C' P e τ).getD t ⟨[], 0⟩)).value -
        ((logAt g Ch P τ j).getD t (⟨[], 0⟩, 0)).1.value) = 0 := by
  intro t htd
  have hf := Deal.ok_facts hg
  have ht0 : t < (logOf g Ch P τ).length := by rwa [length_dOf hP] at htd
  have ht1 : t < (logOf₁ g Ch C' P e τ).length := by rwa [← length_logs hP]
  set y := ((logOf g Ch P τ).getD t (⟨[], 0⟩, 0)).1 with hy
  set y₁ := ((logOf₁ g Ch C' P e τ).getD t (⟨[], 0⟩, 0)).1 with hy₁
  have hat : ∀ c ∈ C', y.map (evalAt (helperPt c)) = y₁.map (evalAt (helperPt c)) := fun c hc => by
    have := getD_of_map_eq (logs_at_C' (Ch := Ch) (e := e) hP hg hcard τ hc) t (⟨[], 0⟩, 0) ht0
    exact congrArg Prod.fst this
  have hlow := logs_low (e := e) (C' := C') hP hg hCh hcard τ
  have d0 := hlow.1 _ (getD_mem (d := (⟨[], 0⟩, 0)) ht0)
  have d1 := hlow.2 _ (getD_mem (d := (⟨[], 0⟩, 0)) ht1)
  set D := y₁.value - y.value with hD
  have hv : (fun j => if j ∈ Ch then (0 : Fq) else
      (moveShow (helperPt j) ((logAt g Ch P τ j).getD t (⟨[], 0⟩, 0)).1 ((dOf g Ch C' P e τ).getD t ⟨[], 0⟩)).value -
        ((logAt g Ch P τ j).getD t (⟨[], 0⟩, 0)).1.value) = toHelpers g.M D := by
    funext j
    rw [toHelpers_apply, logAt_getD τ j ht0, dOf_getD τ htd, ← hy, ← hy₁,
      moveShow_diff _ _ _ (pairs_length_logs (Ch := Ch) (C' := C') (e := e) hP τ t), Show.value_evalAt, Show.value_evalAt,
      hD, eval_sub]
    split_ifs with hj
    · have := congrArg Show.value (hat j (hC hj))
      rw [Show.value_evalAt, Show.value_evalAt] at this
      rw [this, sub_self]
    · rfl
  rw [hv, Deal.throughLanes_toHelpers (Deal.hM hg) g.κ univ D (Deal.degree_lt_of_natDegree_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_value_le y₁ d1.1 d1.2) (natDegree_value_le y d0.1 d0.2)))
      (by rw [card_univ, Fintype.card_fin]; obtain ⟨h1, h2, h3, h4⟩ := hg; omega))]
  rw [hD, map_sub, logs_clear hP hg τ _ (getD_mem ht0), logs₁_clear hP hg τ hR _ (getD_mem ht1)]
  have := getD_of_map_eq (shape_logs (Ch := Ch) (C' := C') (e := e) hP τ) t (⟨[], 0⟩, 0) ht0
  rw [congrArg Prod.snd this, sub_self]

end Premises2

section Map
variable (g : Geometry) (Ch C' : Finset (Fin g.M)) (P : Program g.κ) (e : ℕ → Fin g.κ → Fq) (V : List (Input g.κ))

/-- The check's half applies to the tape: the view reaches the check, the clear run after the move opens the same values, and
the check's caps do not stop it. -/
structure Ready (τ : Fin g.M → ℕ → Fq) : Prop where
  nocap : ¬ 2 ^ 24 < P.n + P.nC
  reach : Reaches g Ch C' P e V τ
  caps : ¬ (2 ^ 24 < P.n + (logOf g Ch P τ).length ∨ 16 ^ 8 < ((logOf g Ch P τ).map (·.1.pairs.length)).sum)

theorem card_Ch {Ch C' : Finset (Fin g.M)} (hC : Ch ⊆ C') (hcard : #C' = g.h) : #Ch ≤ g.h := hcard ▸ card_le_card hC

/-- The check's map for the tape: the check's half when it applies, and else the identity. -/
def checkMap (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) :
    ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) ≃ ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) :=
  if h : Ready g Ch C' P e V τ then
    Classical.choose (hH g Ch C' P.n (fun _ => checkView g Ch P V τ) (logAt g Ch P τ) (dOf g Ch C' P e τ)
      (fun u => Deal.lift C' (e u)) τ (α := P.Out Fq) hg hC hcard (echoBound_const _ _) (coinBound_const _ _)
      (dOf_low hP hg (card_Ch g hC hcard) hcard τ) (fun u => lift_low hg hcard (e u)) (fun j _ => shapes_dOf hP τ j)
      (lanes_dOf hP hg (card_Ch g hC hcard) hC hcard τ h.reach.2))
  else Equiv.refl _

/-- The moves of the covers of the first take: none if the batch stops at once. -/
def coverMove (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) (p : ℕ) : Fq :=
  if 2 ^ 24 < P.n + P.nC then 0 else gcov g Ch C' P e τ j p

/-- The map of Hides. -/
def psi (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) : Tapes g.M ≃ Tapes g.M :=
  tri (fun j u => (Deal.lift C' (e u)).eval (helperPt j)) (coverMove g Ch C' P e)
    (checkMap g Ch C' P e V hH hP hg hC hcard)

end Map

section Deals
variable {κ : ℕ} {S α β : Type}

theorem plan_run_shown (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (os : List (List (Fin κ → Fq))), Fed c os →
      (c.plan k log).run (shownInputs os) = (feed c os).1.plan k (log ++ (feed c os).2)
  | c, log, [], _ => by simp [shownInputs, feed_nil, Plan.run]
  | .ret a, log, _ :: _, h => absurd h id
  | .ask v k', log, o :: os, h => by
    obtain ⟨ho, hf⟩ := h
    rw [shownInputs_cons, Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos ho, plan_run_shown k (k' o) _ os hf]
    simp [feed, List.append_assoc]

/-- The counts of the dealings at the nodes before the end of a view. -/
def dealsBefore : Plan κ S α → List (Input κ) → List Deal.Count
  | _, [] => []
  | c, i :: V => dealAt c ++ dealsBefore (c.after i) V

theorem dealings_append : ∀ (c : Plan κ S α) (A B : List (Input κ)),
    dealings c (A ++ B) = dealsBefore c A ++ dealings (c.run A) B
  | c, [], B => by simp [dealsBefore, Plan.run]
  | c, i :: A, B => by
    rw [List.cons_append, dealings, dealsBefore, dealings_append (c.after i) A B, List.append_assoc]
    rfl

theorem dealsBefore_plan (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (os : List (List (Fin κ → Fq))), Fed c os →
      dealsBefore (c.plan k log) (shownInputs os) = []
  | c, log, [], _ => rfl
  | .ret a, log, _ :: _, h => absurd h id
  | .ask v k', log, o :: os, h => by
    obtain ⟨ho, hf⟩ := h
    rw [shownInputs_cons, dealsBefore, Circ.plan, Plan.after_show_shown, if_pos ho, dealsBefore_plan k (k' o) _ os hf]
    rfl

end Deals

section Skeleton
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem fed_opened {κ : ℕ} {α : Type} : ∀ c : Circ κ (Fin κ → Fq) α, Fed c (Circ.opened c) ∧ ∃ a, (feed c (Circ.opened c)).1 = .ret a
  | .ret a => ⟨fed_nil _, a, by simp [Circ.opened, Circ.run, feed_nil]⟩
  | .ask v k => by
    have ih := fed_opened (k (v.map Show.value))
    refine ⟨⟨by simp, ih.1⟩, ?_⟩
    obtain ⟨a, ha⟩ := ih.2
    exact ⟨a, by simpa [Circ.opened, Circ.run, feed] using ha⟩

theorem ret_of_shape {κ : ℕ} {S S' α β : Type} {a : α} {c : Circ κ S' β} (h : SameShape (.ret a : Circ κ S α) c) :
    ∃ b, c = .ret b := by
  cases c with
  | ret b => exact ⟨b, rfl⟩
  | ask v k => simp [SameShape, Circ.map] at h

/-- The circuit of the skeleton. -/
abbrev skelCirc (P : Program g.κ) : Circ g.κ PUnit (P.Out PUnit) := P.circ (0 : (Fin g.κ → Fq) →ₗ[Fq] PUnit) 0

theorem skel_fed (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) :
    Fed (skelCirc P) (opensOf g Ch P τ) ∧ ∃ r, (feed (skelCirc P) (opensOf g Ch P τ)).1 = .ret r := by
  have hs := circ_shape P hP (LinearMap.id : (Fin g.κ → Fq) →ₗ[Fq] (Fin g.κ → Fq)) (fun u => toLanes g.κ (polyOf g Ch τ u))
    (0 : (Fin g.κ → Fq) →ₗ[Fq] PUnit) 0
  obtain ⟨hf, a, ha⟩ := fed_opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf g Ch τ u))
  refine ⟨(fed_of_shape hs _).1 hf, ?_⟩
  have h2 := (feed_shape hs (opensOf g Ch P τ)).2
  rw [show (feed (P.circ LinearMap.id fun u => toLanes g.κ (polyOf g Ch τ u)) (opensOf g Ch P τ)).1 = .ret a from ha] at h2
  exact ret_of_shape h2

theorem skel_log_shape (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) :
    (feed (skelCirc P) (opensOf g Ch P τ)).2.map (fun x => (x.1.pairs.length, x.2)) =
      (logOf g Ch P τ).map (fun x => (x.1.pairs.length, x.2)) :=
  (feed_shape (circ_shape P hP _ _ _ _) _).1

theorem dealings_zero (P : Program g.κ) (V : List (Input g.κ)) :
    (dealings (P.skeleton g) V).getD 0 ⟨0, 0⟩ = if 2 ^ 24 < P.n + P.nC then ⟨0, 0⟩ else ⟨P.n, P.nC⟩ := by
  by_cases hc : 2 ^ 24 < P.n + P.nC
  · have hs : P.skeleton g = .stop := by unfold Program.skeleton batch; rw [if_pos hc]
    have : ∀ W : List (Input g.κ), dealings (Plan.stop : Plan g.κ PUnit (P.Out PUnit)) W = [] := by
      intro W; induction W with
      | nil => rfl
      | cons i W ih => simp [dealings, dealAt, Plan.after, ih]
    rw [hs, this, if_pos hc]; rfl
  · have hs : P.skeleton g = .deal P.n P.nC (.take ((skelCirc P).plan
        (fun a log => check g 0 P.n 0 0 log (.pass a)) [])) := by unfold Program.skeleton batch; rw [if_neg hc]
    rw [if_neg hc, hs]
    cases V with
    | nil => rfl
    | cons i V => simp [dealings, dealAt]

end Skeleton

section Skeleton2
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

/-- The pairs of the program's log. -/
def pairsOf (g : Geometry) (Ch : Finset (Fin g.M)) (P : Program g.κ) (τ : Fin g.M → ℕ → Fq) : ℕ :=
  ((logOf g Ch P τ).map (·.1.pairs.length)).sum

theorem dealAt_check {S α : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ) (τ τ' : ℕ → S)
    (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (hc : ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < (log.map (·.1.pairs.length)).sum)) :
    dealAt (check g pub n τ τ' log k) =
      [⟨(checkCounts g.κ (log.map (·.1.pairs.length)).sum).1, (checkCounts g.κ (log.map (·.1.pairs.length)).sum).2⟩] := by
  simp only [check_to]
  unfold checkTo
  simp only
  rw [if_neg hc]
  rfl

theorem dealings_head {κ : ℕ} {S α : Type} (c : Plan κ S α) (W : List (Input κ)) : ∃ L, dealings c W = dealAt c ++ L := by
  cases W with
  | nil => exact ⟨[], by simp [dealings]⟩
  | cons i W => exact ⟨_, rfl⟩

theorem dealings_one (hP : P.Natural) {τ : Fin g.M → ℕ → Fq} (h : Ready g Ch C' P e V τ) :
    (dealings (P.skeleton g) V).getD 1 ⟨0, 0⟩ =
      ⟨(checkCounts g.κ (pairsOf g Ch P τ)).1, (checkCounts g.κ (pairsOf g Ch P τ)).2⟩ := by
  obtain ⟨hfed, r, hr⟩ := skel_fed (Ch := Ch) hP τ
  have hshape := skel_log_shape (Ch := Ch) hP τ
  have hlen : (feed (skelCirc P) (opensOf g Ch P τ)).2.length = (logOf g Ch P τ).length := by
    simpa using congrArg List.length hshape
  have hpairs : ((feed (skelCirc P) (opensOf g Ch P τ)).2.map (·.1.pairs.length)).sum = pairsOf g Ch P τ := by
    have := congrArg (List.map Prod.fst) hshape
    simp only [List.map_map] at this
    exact congrArg List.sum this
  have hV : V = ([.dealt, .taken] ++ shownInputs (opensOf g Ch P τ)) ++ V.drop (2 + (opensOf g Ch P τ).length) := by
    rw [← h.reach.1]; exact (List.take_append_drop _ V).symm
  have hs : P.skeleton g = .deal P.n P.nC (.take ((skelCirc P).plan
      (fun a log => check g 0 P.n 0 0 log (.pass a)) [])) := by unfold Program.skeleton batch; rw [if_neg h.nocap]
  rw [hV, dealings_append, hs]
  have hb : dealsBefore (Plan.deal P.n P.nC (.take ((skelCirc P).plan (fun a log => check g 0 P.n 0 0 log (.pass a)) [])))
      ([.dealt, .taken] ++ shownInputs (opensOf g Ch P τ)) = [⟨P.n, P.nC⟩] := by
    show [⟨P.n, P.nC⟩] ++ ([] ++ dealsBefore ((skelCirc P).plan (fun a log => check g 0 P.n 0 0 log (.pass a)) [])
      (shownInputs (opensOf g Ch P τ))) = _
    rw [dealsBefore_plan _ _ _ _ hfed]; rfl
  have hrun : (Plan.deal P.n P.nC (.take ((skelCirc P).plan (fun a log => check g 0 P.n 0 0 log (.pass a)) []))).run
      ([.dealt, .taken] ++ shownInputs (opensOf g Ch P τ)) =
        check g 0 P.n 0 0 (feed (skelCirc P) (opensOf g Ch P τ)).2 (.pass r) := by
    show ((skelCirc P).plan (fun a log => check g 0 P.n 0 0 log (.pass a)) []).run (shownInputs (opensOf g Ch P τ)) = _
    rw [plan_run_shown _ _ _ _ hfed, hr]; rfl
  rw [hb, hrun]
  obtain ⟨L, hL⟩ := dealings_head (check g 0 P.n 0 0 (feed (skelCirc P) (opensOf g Ch P τ)).2 (.pass r))
    (V.drop (2 + (opensOf g Ch P τ).length))
  rw [hL, dealAt_check _ _ _ _ _ _ (by rw [hlen, hpairs]; exact h.caps), hpairs]
  rfl

end Skeleton2

section Clauses
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem le_mul_dealings (hg : g.Ok) (r : ℕ) : r ≤ (g.M - g.h) * Deal.dealings g r := by
  have hf := Deal.ok_facts hg
  have hn : 0 < g.M - g.h := by omega
  unfold Deal.dealings
  have h1 := Nat.div_add_mod (r + (g.M - g.h) - 1) (g.M - g.h)
  have h2 := Nat.mod_lt (r + (g.M - g.h) - 1) hn
  generalize (g.M - g.h) * ((r + (g.M - g.h) - 1) / (g.M - g.h)) = X at *
  generalize (r + (g.M - g.h) - 1) % (g.M - g.h) = Y at *
  omega

theorem dOf_pairs (hP : P.Natural) (hg : g.Ok) (τ : Fin g.M → ℕ → Fq) :
    ((dOf g Ch C' P e τ).map (·.pairs.length)).sum = pairsOf g Ch P τ := by
  have hM : 0 < g.M := by have := Deal.ok_facts hg; omega
  have h := shapes_dOf (Ch := Ch) (C' := C') (e := e) hP τ ⟨0, hM⟩
  rw [← h]
  simp [logAt, pairsOf, Show.map, Function.comp_def]

theorem checkMap_ready (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) {τ : Fin g.M → ℕ → Fq} (hR : Ready g Ch C' P e V τ) :
    checkMap g Ch C' P e V hH hP hg hC hcard τ = Classical.choose (hH g Ch C' P.n (fun _ => checkView g Ch P V τ)
      (logAt g Ch P τ) (dOf g Ch C' P e τ) (fun u => Deal.lift C' (e u)) τ (α := P.Out Fq) hg hC hcard
      (echoBound_const _ _) (coinBound_const _ _) (dOf_low hP hg (card_Ch g hC hcard) hcard τ) (fun u => lift_low hg hcard (e u))
      (fun j _ => shapes_dOf hP τ j) (lanes_dOf hP hg (card_Ch g hC hcard) hC hcard τ hR.reach.2)) := by
  unfold checkMap; rw [dif_pos hR]

theorem checkMap_not (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) {τ : Fin g.M → ℕ → Fq} (hR : ¬ Ready g Ch C' P e V τ) :
    checkMap g Ch C' P e V hH hP hg hC hcard τ = Equiv.refl _ := by
  unfold checkMap; rw [dif_neg hR]

theorem proj_cover (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (G : Fin g.M → Fq) : CoverMove g Ch (proj g Ch C' G) := by
  have ha := Deal.absorb g Ch C' hg hC hcard (fun j => if j ∈ Ch then 0 else G j) fun j hj => by simp [hj]
  exact ⟨ha.2.2.2.1, ha.2.2.2.2⟩

theorem coverMove_cover (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) (p : ℕ) :
    CoverMove g Ch fun j => coverMove g Ch C' P e τ j p := by
  unfold coverMove gcov
  by_cases hc : 2 ^ 24 < P.n + P.nC
  · simp only [if_pos hc]; exact ⟨fun _ _ => rfl, map_zero _⟩
  · simp only [if_neg hc]
    by_cases hp : p < P.nC
    · simp only [if_pos hp]; exact proj_cover hg hC hcard _
    · simp only [if_neg hp]; exact ⟨fun _ _ => rfl, map_zero _⟩

end Clauses

section Clauses2
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem psi_tape (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (x : Tapes g.M) :
    ∃ ΔT' : ℕ → Fq[X], (∀ u, LowMove g C' (ΔT' u)) ∧
      (∀ u, (g.M - g.h) * Deal.dealings g ((dealings (P.skeleton g) V).getD 1 ⟨0, 0⟩).random ≤ u → ΔT' u = 0) ∧
      (psi g Ch C' P e V hH hP hg hC hcard x).2.1 = x.2.1 + fun j u => (ΔT' u).eval (helperPt j) := by
  by_cases hR : Ready g Ch C' P e V x.1
  · have hs := Classical.choose_spec (hH g Ch C' P.n (fun _ => checkView g Ch P V x.1) (logAt g Ch P x.1)
      (dOf g Ch C' P e x.1) (fun u => Deal.lift C' (e u)) x.1 (α := P.Out Fq) hg hC hcard (echoBound_const _ _)
      (coinBound_const _ _) (dOf_low hP hg (card_Ch g hC hcard) hcard x.1) (fun u => lift_low hg hcard (e u))
      (fun j _ => shapes_dOf hP x.1 j) (lanes_dOf hP hg (card_Ch g hC hcard) hC hcard x.1 hR.reach.2))
    rw [← checkMap_ready hH hP hg hC hcard hR] at hs
    obtain ⟨ΔT', hlow, heq⟩ := hs.1 (checkPart x)
    have hsupp := hs.2.2.1 (checkPart x)
    rw [dOf_pairs hP hg] at hsupp
    refine ⟨fun u => if u < (checkCounts g.κ (pairsOf g Ch P x.1)).1 then ΔT' u else 0, fun u => ?_, fun u hu => ?_, ?_⟩
    · show LowMove g C' (if u < (checkCounts g.κ (pairsOf g Ch P x.1)).1 then ΔT' u else 0)
      split_ifs
      · exact hlow u
      · exact ⟨by simp, fun j _ => by simp⟩
    · show (if u < (checkCounts g.κ (pairsOf g Ch P x.1)).1 then ΔT' u else 0) = 0
      have h1 := dealings_one hP hR
      rw [h1] at hu
      have := le_mul_dealings hg (checkCounts g.κ (pairsOf g Ch P x.1)).1
      simp only at hu
      rw [if_neg (by omega)]
    · unfold psi
      rw [tri_tape]
      funext j u
      simp only [Pi.add_apply]
      split_ifs with hu
      · rw [heq]; rfl
      · rw [hsupp j u (by omega), eval_zero, add_zero]; rfl
  · refine ⟨0, fun u => ⟨by simp, fun j _ => by simp⟩, fun _ _ => rfl, ?_⟩
    unfold psi
    rw [tri_tape, checkMap_not hH hP hg hC hcard hR]
    funext j u; simp [checkPart]

theorem psi_cover (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (x : Tapes g.M)
    (k p : ℕ) : CoverMove g Ch fun j => (psi g Ch C' P e V hH hP hg hC hcard x).2.2 j k p - x.2.2 j k p := by
  by_cases h0 : k = 0
  · subst h0
    have := coverMove_cover (e := e) (P := P) hg hC hcard x.1 p
    simpa [psi, tri_cover0] using this
  by_cases h1 : k = 1
  · subst h1
    by_cases hR : Ready g Ch C' P e V x.1
    · have hs := Classical.choose_spec (hH g Ch C' P.n (fun _ => checkView g Ch P V x.1) (logAt g Ch P x.1)
        (dOf g Ch C' P e x.1) (fun u => Deal.lift C' (e u)) x.1 (α := P.Out Fq) hg hC hcard (echoBound_const _ _)
        (coinBound_const _ _) (dOf_low hP hg (card_Ch g hC hcard) hcard x.1) (fun u => lift_low hg hcard (e u))
        (fun j _ => shapes_dOf hP x.1 j) (lanes_dOf hP hg (card_Ch g hC hcard) hC hcard x.1 hR.reach.2))
      rw [← checkMap_ready hH hP hg hC hcard hR] at hs
      have := hs.2.1 (checkPart x) p
      simpa [psi, tri_cover1, checkPart] using this
    · simp only [psi, tri_cover1, checkMap_not hH hP hg hC hcard hR]
      refine ⟨fun j _ => by simp [checkPart], ?_⟩
      simp only [checkPart, Equiv.refl_apply, sub_self]
      exact map_zero _
  · simp only [psi, tri_cover _ _ _ x _ h0 h1, sub_self]
    exact ⟨fun _ _ => rfl, map_zero _⟩

theorem psi_cover_support (hH : CheckHalf) (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (x : Tapes g.M)
    (k p : ℕ) (hp : (g.M - g.h) * Deal.dealings g ((dealings (P.skeleton g) V).getD k ⟨0, 0⟩).cover ≤ p) (j : Fin g.M) :
    (psi g Ch C' P e V hH hP hg hC hcard x).2.2 j k p = x.2.2 j k p := by
  by_cases h0 : k = 0
  · subst h0
    rw [psi, tri_cover0]
    rw [dealings_zero] at hp
    unfold coverMove gcov
    by_cases hc : 2 ^ 24 < P.n + P.nC
    · rw [if_pos hc, add_zero]
    · rw [if_neg hc] at hp ⊢
      have := le_mul_dealings hg P.nC
      simp only at hp
      rw [if_neg (by omega), add_zero]
  by_cases h1 : k = 1
  · subst h1
    rw [psi, tri_cover1]
    by_cases hR : Ready g Ch C' P e V x.1
    · have hs := Classical.choose_spec (hH g Ch C' P.n (fun _ => checkView g Ch P V x.1) (logAt g Ch P x.1)
        (dOf g Ch C' P e x.1) (fun u => Deal.lift C' (e u)) x.1 (α := P.Out Fq) hg hC hcard (echoBound_const _ _)
        (coinBound_const _ _) (dOf_low hP hg (card_Ch g hC hcard) hcard x.1) (fun u => lift_low hg hcard (e u))
        (fun j _ => shapes_dOf hP x.1 j) (lanes_dOf hP hg (card_Ch g hC hcard) hC hcard x.1 hR.reach.2))
      rw [← checkMap_ready hH hP hg hC hcard hR] at hs
      have h2 := hs.2.2.2.1 (checkPart x) j p
      rw [dOf_pairs hP hg] at h2
      rw [dealings_one hP hR] at hp
      have := le_mul_dealings hg (checkCounts g.κ (pairsOf g Ch P x.1)).2
      simp only at hp
      exact h2 (by omega)
    · rw [checkMap_not hH hP hg hC hcard hR]; rfl
  · rw [psi, tri_cover _ _ _ x _ h0 h1]

end Clauses2

end GyreHelped.Engine.Hide
