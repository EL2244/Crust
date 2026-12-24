import GyreHelped.Engine.Proof.Hide.Main
import GyreHelped.Engine.Proof.Hide.Takes
import GyreHelped.Engine.Proof.Shape
/-! # Hides: what honest helpers send stays

Along the common view, a helper's plan of the batch is first at its dealing and its take, then at the rounds of the program,
and then at the check. At a round, each show's value moves by the change that its cover takes. At the check, the check's half
applies, on the helper's log, which is the point of the program's log on polynomials. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial
open scoped BigOperators

section Lists
variable {κ : ℕ} {S S' α β : Type}

theorem feed_append : ∀ (c : Circ κ S α) (A B : List (List (Fin κ → Fq))),
    feed c (A ++ B) = ((feed (feed c A).1 B).1, (feed c A).2 ++ (feed (feed c A).1 B).2)
  | c, [], B => by simp [feed_nil]
  | .ret a, _ :: A, B => by cases B <;> simp [feed, feed_nil]
  | .ask v k, o :: A, B => by simp [feed, feed_append (k o) A B, List.append_assoc]

theorem fed_append : ∀ (c : Circ κ S α) (A B : List (List (Fin κ → Fq))), Fed c (A ++ B) → Fed c A
  | c, [], B, _ => fed_nil c
  | .ret a, _ :: A, B, h => absurd h id
  | .ask v k, o :: A, B, h => ⟨h.1, fed_append (k o) A B h.2⟩

theorem fed_length : ∀ (c : Circ κ S α) (os : List (List (Fin κ → Fq))), Fed c os →
    (feed c os).2.length = (os.map List.length).sum
  | c, [], _ => by simp [feed_nil]
  | .ret a, _ :: _, h => absurd h id
  | .ask v k, o :: os, h => by
    simp only [feed, List.length_append, List.length_zip, fed_length (k o) os h.2, List.map_cons, List.sum_cons, h.1, min_self]

/-- The shows fed and those of the round at which the circuit stands number at most what it asks. -/
theorem asks_bound : ∀ (c : Circ κ S α) (n : ℕ) (os : List (List (Fin κ → Fq))), c.Asks n → Fed c os →
    ∀ v k, (feed c os).1 = .ask v k → (feed c os).2.length + v.length ≤ n
  | .ret a, n, [], _, _, v, k, h => by simp [feed_nil] at h
  | .ask v' k', n, [], ha, _, v, k, h => by
    simp only [feed_nil, Circ.ask.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [feed_nil]
    simpa using ha.1
  | .ret a, n, _ :: _, _, hf, _, _, _ => absurd hf id
  | .ask v' k', n, o :: os, ha, hf, v, k, h => by
    have ih := asks_bound (k' o) (n - v'.length) os (ha.2 o hf.1) hf.2 v k (by simpa [feed] using h)
    simp only [feed, List.length_append, List.length_zip, hf.1, min_self]
    have := ha.1
    omega

theorem shape_ask {c : Circ κ S α} {c₁ : Circ κ S' β} (h : SameShape c c₁) {v : List (Show S)}
    {k : List (Fin κ → Fq) → Circ κ S α} (hc : c = .ask v k) : ∃ v₁ k₁, c₁ = .ask v₁ k₁ ∧ v₁.length = v.length := by
  subst hc
  cases c₁ with
  | ret b => simp [SameShape, Circ.map] at h
  | ask v₁ k₁ =>
    simp only [SameShape, Circ.map, Circ.ask.injEq] at h
    exact ⟨v₁, k₁, rfl, by simpa using (congrArg List.length h.1).symm⟩

/-- Fed a prefix of its own openings, the clear circuit either still asks, and its openings go on with this round's, or has
ended, at the whole of them. -/
theorem opened_cases : ∀ (c : Circ κ (Fin κ → Fq) α) (os : List (List (Fin κ → Fq))), os <+: Circ.opened c →
    (∀ a, (feed c os).1 = .ret a → os = Circ.opened c) ∧
    ∀ v k, (feed c os).1 = .ask v k → ∃ rest, Circ.opened c = os ++ (v.map Show.value) :: rest
  | .ret a, [], _ => ⟨fun _ _ => by simp [Circ.opened, Circ.run], fun v k h => by simp [feed_nil] at h⟩
  | .ask v' k', [], _ => ⟨fun a h => by simp [feed_nil] at h, fun v k h => by
      simp only [feed_nil, Circ.ask.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨((k' (v'.map Show.value)).run.1).map (·.map Show.value), rfl⟩⟩
  | .ret a, o :: os, h => by simp [Circ.opened, Circ.run] at h
  | .ask v' k', o :: os, h => by
    have ho : o = v'.map Show.value ∧ os <+: Circ.opened (k' (v'.map Show.value)) := by
      simpa [Circ.opened, Circ.run, List.cons_prefix_cons] using h
    obtain ⟨rfl, hos⟩ := ho
    have ih := opened_cases (k' (v'.map Show.value)) os hos
    refine ⟨fun a ha => ?_, fun v k hk => ?_⟩
    · have := ih.1 a (by simpa [feed] using ha)
      simp [Circ.opened, Circ.run, this]
    · obtain ⟨rest, hr⟩ := ih.2 v k (by simpa [feed] using hk)
      exact ⟨rest, by simp [Circ.opened, Circ.run] at hr ⊢; exact hr⟩

end Lists

section Views
variable {κ : ℕ} {S α : Type}

theorem takeWhile_prefix {A : Type} (p : A → Bool) : ∀ (W R : List A), W.takeWhile p <+: (W ++ R).takeWhile p
  | [], R => List.nil_prefix
  | a :: W, R => by
    cases ha : p a with
    | false => simp [List.takeWhile_cons, ha]
    | true => simpa [List.takeWhile_cons, ha] using takeWhile_prefix p W R

theorem programShown_mono {W V : List (Input κ)} (h : W <+: V) : programShown W <+: programShown V := by
  obtain ⟨R, rfl⟩ := h
  exact (takeWhile_prefix _ W R).filterMap _

theorem programShown_pre (os : List (List (Fin κ → Fq))) (W₃ : List (Input κ)) :
    os <+: programShown (.dealt :: .taken :: (shownInputs os ++ W₃)) := by
  unfold programShown
  rw [show (Input.dealt :: Input.taken :: (shownInputs os ++ W₃) : List (Input κ)) =
      (Input.dealt :: Input.taken :: shownInputs os) ++ W₃ from rfl, List.takeWhile_append_of_pos, List.filterMap_append]
  · simp only [shownInputs, List.filterMap_cons, List.filterMap_map, Function.comp_def]
    simp
  · intro a ha
    simp only [List.mem_cons, shownInputs, List.mem_map] at ha
    rcases ha with rfl | rfl | ⟨o, -, rfl⟩ <;> rfl

theorem coversUsed_shown (os : List (List (Fin κ → Fq))) :
    coversUsed (.dealt :: .taken :: shownInputs os : List (Input κ)) = (os.map List.length).sum := by
  unfold coversUsed
  rw [show (Input.dealt :: Input.taken :: shownInputs os : List (Input κ)) = [Input.dealt, Input.taken] ++ shownInputs os
    from rfl, List.reverse_append, List.takeWhile_append_of_pos]
  · simp [shownInputs, List.map_reverse, List.sum_reverse, Function.comp_def]
  · intro a ha
    simp only [List.mem_reverse, shownInputs, List.mem_map] at ha
    obtain ⟨o, -, rfl⟩ := ha
    rfl

theorem takesIn_shown (os : List (List (Fin κ → Fq))) : takesIn (.dealt :: .taken :: shownInputs os : List (Input κ)) = 1 := by
  simp [takesIn, shownInputs]

end Views

section Graw
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

theorem getD_default_eq {A : Type} {l l₁ : List A} (h : l.length = l₁.length) {t : ℕ} (ht : ¬ t < l.length) (d : A) :
    l.getD t d = d ∧ l₁.getD t d = d :=
  ⟨List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)⟩

theorem graw_C' (hP : P.Natural) (hg : g.Ok) (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) (p : ℕ) {c : Fin g.M}
    (hc : c ∈ C') : graw g Ch C' P e τ p c = 0 := by
  unfold graw
  by_cases hp : p < (logOf g Ch P τ).length
  · have := congrArg Show.value (congrArg Prod.fst (getD_of_map_eq (logs_at_C' (Ch := Ch) (e := e) hP hg hcard τ hc) p
      (⟨[], 0⟩, 0) hp))
    simp only [Prod.map_fst, Show.value_evalAt] at this
    rw [eval_sub, this, sub_self]
  · obtain ⟨h1, h2⟩ := getD_default_eq (length_logs (Ch := Ch) (C' := C') (e := e) hP τ) hp (⟨[], 0⟩, 0)
    rw [h1, h2]; simp [Show.value]

theorem graw_toHelpers (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq) (p : ℕ) :
    (fun j => if j ∈ Ch then 0 else graw g Ch C' P e τ p j) = toHelpers g.M
      (((logOf₁ g Ch C' P e τ).getD p (⟨[], 0⟩, 0)).1.value - ((logOf g Ch P τ).getD p (⟨[], 0⟩, 0)).1.value) := by
  funext j
  rw [toHelpers_apply]
  split_ifs with hj
  · exact (graw_C' hP hg hcard τ p (hC hj)).symm
  · rfl

theorem graw_lanes (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq)
    (hR : Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u)) = opensOf g Ch P τ) (p : ℕ) :
    throughLanes g.κ univ (fun j => if j ∈ Ch then 0 else graw g Ch C' P e τ p j) = 0 := by
  rw [graw_toHelpers hP hg hC hcard τ p]
  by_cases hp : p < (logOf g Ch P τ).length
  · have hp1 : p < (logOf₁ g Ch C' P e τ).length := by rwa [← length_logs hP]
    have hlow := logs_low (e := e) (C' := C') hP hg hCh hcard τ
    have d0 := hlow.1 _ (getD_mem (d := (⟨[], 0⟩, 0)) hp)
    have d1 := hlow.2 _ (getD_mem (d := (⟨[], 0⟩, 0)) hp1)
    rw [Deal.throughLanes_toHelpers (Deal.hM hg) g.κ univ _ (Deal.degree_lt_of_natDegree_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_value_le _ d1.1 d1.2) (natDegree_value_le _ d0.1 d0.2)))
      (by rw [card_univ, Fintype.card_fin]; obtain ⟨h1, h2, h3, h4⟩ := hg; omega))]
    rw [map_sub, logs_clear hP hg τ _ (getD_mem hp), logs₁_clear hP hg τ hR _ (getD_mem hp1)]
    have := getD_of_map_eq (shape_logs (Ch := Ch) (C' := C') (e := e) hP τ) p (⟨[], 0⟩, 0) hp
    rw [congrArg Prod.snd this, sub_self]
  · obtain ⟨h1, h2⟩ := getD_default_eq (length_logs (Ch := Ch) (C' := C') (e := e) hP τ) hp (⟨[], 0⟩, 0)
    rw [h1, h2]; simp [Show.value]

theorem lift_zero {M k : ℕ} (C' : Finset (Fin M)) : Deal.lift C' (0 : Fin k → Fq) = 0 := by
  unfold Deal.lift
  rw [show (Sum.elim 0 0 : Fin M ⊕ Fin k → Fq) = 0 from funext fun x => by cases x <;> rfl, map_zero]

theorem proj_graw (hP : P.Natural) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (τ : Fin g.M → ℕ → Fq)
    (hR : Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e τ u)) = opensOf g Ch P τ) (p : ℕ)
    {j : Fin g.M} (hj : j ∉ Ch) : proj g Ch C' (graw g Ch C' P e τ p) j = graw g Ch C' P e τ p j := by
  unfold proj
  rw [graw_lanes hP hg (card_Ch g hC hcard) hC hcard τ hR p, lift_zero, map_zero, sub_zero, if_neg hj]

/-- The helper's log after the move is the log moved by the changes `dOf`. -/
theorem logAt_moved (hP : P.Natural) (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) :
    List.zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) (logAt g Ch P τ j) (dOf g Ch C' P e τ) =
      (logOf₁ g Ch C' P e τ).map (Prod.map (Show.map (evalAt (helperPt j))) id) := by
  apply List.ext_getElem
  · simp [logAt, length_dOf hP, length_logs (Ch := Ch) (C' := C') (e := e) hP τ]
  · intro t h1 h2
    have ht : t < (logOf g Ch P τ).length := by simp [logAt] at h1; omega
    have htd : t < (dOf g Ch C' P e τ).length := by rwa [length_dOf hP]
    have ht1 : t < (logOf₁ g Ch C' P e τ).length := by rwa [← length_logs hP]
    simp only [List.getElem_zipWith, List.getElem_map, Prod.map]
    have e1 := logAt_getD (Ch := Ch) (P := P) τ j ht
    have e2 := dOf_getD (Ch := Ch) (C' := C') (P := P) (e := e) τ htd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [logAt] using ht), Option.getD_some] at e1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htd, Option.getD_some] at e2
    rw [e1, e2]
    have hpl := pairs_length_logs (Ch := Ch) (C' := C') (e := e) hP τ t
    have hsh := getD_of_map_eq (shape_logs (Ch := Ch) (C' := C') (e := e) hP τ) t (⟨[], 0⟩, 0) ht
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht1, Option.getD_some]
      at hpl hsh ⊢
    rw [moveShow_diff _ _ _ hpl, congrArg Prod.snd hsh]
    rfl

end Graw

section Premise
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq}

/-- The premises on a state under which Hides claims that the sends stay. -/
structure Fits (g : Geometry) (Ch C' : Finset (Fin g.M)) (P : Program g.κ) (e : ℕ → Fin g.κ → Fq) (V : List (Input g.κ))
    (x : Tapes g.M) (T : ℕ → Fq[X]) : Prop where
  deg : ∀ u, (T u).natDegree ≤ g.D₀
  fit : ∀ j ∉ Ch, ∀ u < P.n, x.1 j u = (T u).eval (helperPt j)
  pre : programShown V <+: Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u))
  keep : Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u) + e u) =
    Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u))

variable {V : List (Input g.κ)} {x : Tapes g.M} {T : ℕ → Fq[X]}

theorem polyOf_T (hg : g.Ok) (hCh : #Ch ≤ g.h) (hF : Fits g Ch C' P e V x T) {u : ℕ} (hu : u < P.n) :
    polyOf g Ch x.1 u = T u :=
  polyOf_eq hg hCh (hF.deg u) fun j hj => hF.fit j hj u hu

theorem opensOf_T (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hF : Fits g Ch C' P e V x T) :
    opensOf g Ch P x.1 = Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u)) := by
  unfold opensOf
  rw [hP.2 LinearMap.id _ _ fun u hu => by rw [polyOf_T hg hCh hF hu]]

theorem reaches_T (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hF : Fits g Ch C' P e V x T) :
    Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (polyOf₁ g Ch C' e x.1 u)) = opensOf g Ch P x.1 := by
  rw [opensOf_T hP hg hCh hF, ← hF.keep]
  congr 1
  refine hP.2 LinearMap.id _ _ fun u hu => ?_
  funext s
  simp only [polyOf₁, map_add, Pi.add_apply, Maps.toLanes_apply, polyOf_T hg hCh hF hu]
  rw [eval_add, Deal.lift_eval_lane (Deal.hM hg) (Deal.hκ hg)]

theorem circ_at_before (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hF : Fits g Ch C' P e V x T) {j : Fin g.M} (hj : j ∉ Ch) :
    P.circ (At g.κ (helperPt j)) (x.1 j) =
      (P.circ (lanePoly g.κ) (polyOf g Ch x.1)).map (evalAt (helperPt j)) (P.mapOut (evalAt (helperPt j))) :=
  circ_at P hP _ _ _ fun u hu => by rw [hF.fit j hj u hu, polyOf_T hg hCh hF hu]

theorem circ_at_after (hP : P.Natural) (hg : g.Ok) (hCh : #Ch ≤ g.h) (hF : Fits g Ch C' P e V x T) {j : Fin g.M} (hj : j ∉ Ch) :
    P.circ (At g.κ (helperPt j)) (fun u => x.1 j u + (Deal.lift C' (e u)).eval (helperPt j)) =
      (P.circ (lanePoly g.κ) (polyOf₁ g Ch C' e x.1)).map (evalAt (helperPt j)) (P.mapOut (evalAt (helperPt j))) :=
  circ_at P hP _ _ _ fun u hu => by rw [hF.fit j hj u hu, polyOf₁, eval_add, polyOf_T hg hCh hF hu]

end Premise

section Assembly
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem at_map_skeleton (hN : Check.Natural) (hP : P.Natural) (j : Fin g.M) (τ τ' : ℕ → Fq) :
    (P.at g j τ τ').map (0 : Fq →ₗ[Fq] PUnit) (P.mapOut (0 : Fq →ₗ[Fq] PUnit)) = P.skeleton g := by
  unfold Program.at Program.skeleton
  rw [hN g (At g.κ (helperPt j)) (0 : Fq →ₗ[Fq] PUnit) (P.mapOut ((0 : Fq →ₗ[Fq] PUnit) : Fq → PUnit)) P.n P.nC τ τ' _,
    hP.1 (0 : Fq →ₗ[Fq] PUnit) (At g.κ (helperPt j)) τ]
  have h1 : (0 : Fq →ₗ[Fq] PUnit) ∘ₗ At g.κ (helperPt j) = 0 := Subsingleton.elim _ _
  have h2 : ((0 : Fq →ₗ[Fq] PUnit) : Fq → PUnit) ∘ τ = 0 := Subsingleton.elim _ _
  have h3 : ((0 : Fq →ₗ[Fq] PUnit) : Fq → PUnit) ∘ τ' = 0 := Subsingleton.elim _ _
  rw [h1, h2, h3]

theorem same_at (hN : Check.Natural) (hP : P.Natural) (j : Fin g.M) (τ τ' τ₁ τ₁' : ℕ → Fq) (W : List (Input g.κ)) :
    Same ((P.at g j τ τ').run W) ((P.at g j τ₁ τ₁').run W) :=
  same_of_map (0 : Fq →ₗ[Fq] PUnit) (0 : Fq →ₗ[Fq] PUnit) (P.mapOut (0 : Fq →ₗ[Fq] PUnit)) (P.mapOut (0 : Fq →ₗ[Fq] PUnit))
    (by rw [← Plan.run_map, ← Plan.run_map, at_map_skeleton hN hP, at_map_skeleton hN hP])

/-- The node is a round of shows or a list. -/
def IsOpen {κ : ℕ} {S α : Type} : Plan κ S α → Prop
  | .show .. => True
  | .list .. => True
  | _ => False

theorem sends_closed {κ : ℕ} {α : Type} {c : Plan κ Fq α} {cv : ℕ → ℕ → Fq} {W : List (Input κ)}
    (h : ¬ IsOpen (c.run W)) (hs : ∀ v k, c.run W ≠ .sealed v k) : sends c cv W = [] := by
  unfold sends
  split
  · next v k hv => rw [hv] at h; exact absurd trivial h
  · next v k hv => rw [hv] at h; exact absurd trivial h
  · next v k hv => exact absurd hv (hs v k)
  · rfl

theorem batch_open {S α : Type} [AddCommGroup S] [Module Fq S] {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ} {τ τ' : ℕ → S}
    {c : Circ g.κ S α} {W : List (Input g.κ)} (h : IsOpen ((batch g pub n nC τ τ' c).run W)) :
    ¬ 2 ^ 24 < n + nC ∧ ∃ W'', W = .dealt :: .taken :: W'' ∧
      (batch g pub n nC τ τ' c).run W = (c.plan (fun a log => check g pub n τ τ' log (.pass a)) []).run W'' := by
  unfold batch at h ⊢
  by_cases hc : 2 ^ 24 < n + nC
  · rw [if_pos hc, Plan.run_stop] at h; exact h.elim
  rw [if_neg hc] at h ⊢
  refine ⟨hc, ?_⟩
  match W, h with
  | [], h => exact h.elim
  | [i], h => cases i <;> simp [Plan.run, Plan.after, IsOpen] at h
  | i₁ :: i₂ :: W'', h =>
    cases i₁ <;> (try simp [Plan.run_cons, Plan.after, Plan.run_stop, IsOpen] at h)
    cases i₂ <;> (try simp [Plan.run_cons, Plan.after, Plan.run_stop, IsOpen] at h)
    exact ⟨W'', rfl, rfl⟩

end Assembly

section Final
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem isOpen_of_same {κ : ℕ} {S S' α β : Type} {a : Plan κ S α} {b : Plan κ S' β} (h : Same a b) (ha : IsOpen a) :
    IsOpen b := by
  cases a <;> cases b <;> simp_all [Same, IsOpen]

theorem not_open_check {S α : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ) (τ τ' : ℕ → S)
    (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) : ¬ IsOpen (check g pub n τ τ' log k) := by
  unfold check; simp only; split_ifs <;> simp [IsOpen]

theorem check_open_caps {S α : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ) (τ τ' : ℕ → S)
    (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) {W : List (Input g.κ)}
    (h : IsOpen ((check g pub n τ τ' log k).run W)) :
    ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < (log.map (·.1.pairs.length)).sum) := by
  intro hc
  unfold check at h
  simp only at h
  rw [if_pos hc, Plan.run_stop] at h
  exact h

/-- At the check, the batch sends what the check alone sends with the covers of the second take. -/
theorem sends_check {α : Type} {c : Plan g.κ Fq α} {pre W₃ : List (Input g.κ)} (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (n : ℕ)
    (τ τ' : ℕ → Fq) (log : List (Show Fq × (Fin g.κ → Fq))) (a : α) (cv : ℕ → ℕ → Fq) (hpre : takesIn pre = 1)
    (hc : c.run (pre ++ W₃) = (check g pub n τ τ' log (.pass a)).run W₃) :
    sends c cv (pre ++ W₃) = sends (check g pub n τ τ' log (.pass a)) (fun _ p => cv 1 p) W₃ := by
  unfold sends
  rw [hc]
  split
  · next v k hv =>
    obtain ⟨h1, h2⟩ := check_show_takes g pub n τ τ' log a hv
    rw [takesIn_append, hpre, h1, coversUsed_append_of_taken _ _ h2]
  · rfl
  · rfl
  · rfl

theorem take_of_prefix {A : Type} {W V : List A} (h : W <+: V) {m : ℕ} (hm : m ≤ W.length) : V.take m = W.take m := by
  obtain ⟨R, rfl⟩ := h
  rw [List.take_append_of_le_length hm]

end Final

section Main
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {P : Program g.κ} {e : ℕ → Fin g.κ → Fq} {V : List (Input g.κ)}

theorem feed_map_ask {κ : ℕ} {S S' α β : Type} {f : S → S'} {gα : α → β} {c : Circ κ S α} {os : List (List (Fin κ → Fq))}
    {v : List (Show S')} {k : List (Fin κ → Fq) → Circ κ S' β} (h : (feed (c.map f gα) os).1 = .ask v k) :
    ∃ v₀ k₀, (feed c os).1 = .ask v₀ k₀ ∧ v = v₀.map (Show.map f) := by
  rw [feed_map] at h
  generalize (feed c os).1 = c₀ at h
  cases c₀ with
  | ret a => simp [Circ.map] at h
  | ask v₀ k₀ =>
    simp only [Circ.map, Circ.ask.injEq] at h
    exact ⟨v₀, k₀, rfl, h.1.symm⟩

/-- The log of a circuit along its clear openings, at the round after `os`: entry `m + i` is show `i` of that round. -/
theorem log_at_round {κ : ℕ} {α : Type} {c : Circ κ Fq[X] α} {os rest : List (List (Fin κ → Fq))} {o : List (Fin κ → Fq)}
    (hf : Fed c os) {v : List (Show Fq[X])} {k : List (Fin κ → Fq) → Circ κ Fq[X] α} (hc : (feed c os).1 = .ask v k)
    {i : ℕ} (hi : i < v.length) (ho : o.length = v.length) :
    ((feed c (os ++ o :: rest)).2.getD ((os.map List.length).sum + i) (⟨[], 0⟩, 0)).1 = v[i] := by
  rw [feed_append, hc]
  simp only [feed]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [fed_length c os hf]; omega),
    fed_length c os hf, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [ho]; omega)]
  rw [List.getElem?_eq_getElem (by simp [ho]; omega), Option.getD_some, List.getElem_zip]

theorem psi_sends (hN : Check.Natural) (hH : CheckHalf) (hP : P.Natural) (hPc : P.Counted) (hg : g.Ok) (hC : Ch ⊆ C')
    (hcard : #C' = g.h) {x : Tapes g.M} {T : ℕ → Fq[X]} (hF : Fits g Ch C' P e V x T) {j : Fin g.M} (hj : j ∉ Ch)
    {W : List (Input g.κ)} (hW : W <+: V) :
    sends (P.at g j (x.1 j) (x.2.1 j)) (x.2.2 j) W =
      sends (P.at g j ((psi g Ch C' P e V hH hP hg hC hcard x).1 j) ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j))
        ((psi g Ch C' P e V hH hP hg hC hcard x).2.2 j) W := by
  have hCh := card_Ch g hC hcard
  have hsame := same_at hN hP j (x.1 j) (x.2.1 j) ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
    ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j) W
  by_cases hopen : IsOpen ((P.at g j (x.1 j) (x.2.1 j)).run W)
  swap
  · have hopen₁ : ¬ IsOpen ((P.at g j ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
        ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j)).run W) := fun h =>
      hopen (isOpen_of_same (by
        have := hsame
        cases h₁ : (P.at g j (x.1 j) (x.2.1 j)).run W <;>
          cases h₂ : (P.at g j ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
            ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j)).run W <;> simp_all [Same]) h)
    rw [sends_closed hopen fun v k => Shape.batch_not_sealed _ _ _ _ _ _ _,
      sends_closed hopen₁ fun v k => Shape.batch_not_sealed _ _ _ _ _ _ _]
  -- the open case
  have hopen₁ := isOpen_of_same hsame hopen
  unfold Program.at at hopen hopen₁ ⊢
  obtain ⟨hcap, W'', rfl, hrun⟩ := batch_open hopen
  obtain ⟨-, W''', hWW, hrun₁⟩ := batch_open hopen₁
  have hW3 : W''' = W'' := by simpa using hWW.symm
  rw [hW3] at hrun₁
  have hc0 := circ_at_before hP hg hCh hF hj
  have hc1 := circ_at_after (C' := C') hP hg hCh hF hj
  have hshape := circ_shape P hP (At g.κ (helperPt j)) (x.1 j) (At g.κ (helperPt j))
    ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
  have hshape0 := circ_shape P hP (At g.κ (helperPt j)) (x.1 j) (LinearMap.id : (Fin g.κ → Fq) →ₗ[Fq] (Fin g.κ → Fq))
    (fun u => toLanes g.κ (polyOf g Ch x.1 u))
  rcases plan_run_cases (fun a log => check g (At g.κ (helperPt j)) P.n (x.1 j) (x.2.1 j) log (.pass a))
      (P.circ (At g.κ (helperPt j)) (x.1 j)) [] W'' with ⟨os, rfl, hfed, hr⟩ | ⟨os, W₃, a, rfl, hfed, hret, hr⟩ | hstop
  · -- a round of the program
    have hos : os <+: opensOf g Ch P x.1 := by
      have h1 := programShown_pre (κ := g.κ) os []
      rw [List.append_nil] at h1
      rw [opensOf_T hP hg hCh hF]
      exact (h1.trans (programShown_mono hW)).trans hF.pre
    cases hfc : (feed (P.circ (At g.κ (helperPt j)) (x.1 j)) os).1 with
    | ret a =>
      rw [hrun, hr, hfc] at hopen
      exact absurd hopen (not_open_check _ _ _ _ _ _)
    | ask v k =>
      have hfed₁ := (fed_of_shape hshape os).1 hfed
      obtain ⟨v₁, k₁, hfc₁, hlen⟩ := shape_ask (feed_shape hshape os).2 hfc
      have hr₁ := plan_run_shown (fun a log => check g (At g.κ (helperPt j)) P.n ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
        ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j) log (.pass a)) _ [] os hfed₁
      unfold sends
      rw [hrun, hr, hfc, hrun₁, hr₁, hfc₁]
      simp only [Circ.plan, takesIn_shown, coversUsed_shown]
      -- the polynomial circuits
      obtain ⟨v₀, k₀, hf0, hv⟩ := feed_map_ask (by rw [← hc0]; exact hfc)
      obtain ⟨v₁₀, k₁₀, hf1, hv₁⟩ := feed_map_ask (by rw [← hc1]; exact hfc₁)
      have hfed0 : Fed (P.circ (lanePoly g.κ) (polyOf g Ch x.1)) os := (fed_map _ _ _ _).1 (by rw [← hc0]; exact hfed)
      have hfed1 : Fed (P.circ (lanePoly g.κ) (polyOf₁ g Ch C' e x.1)) os := (fed_map _ _ _ _).1 (by rw [← hc1]; exact hfed₁)
      have hfedc := (fed_of_shape hshape0 os).1 hfed
      obtain ⟨vc, kc, hfcc, hlenc⟩ := shape_ask (feed_shape hshape0 os).2 hfc
      obtain ⟨rest, hrest⟩ := (opened_cases _ os hos).2 vc kc hfcc
      have hb := asks_bound _ P.nC os (hPc (At g.κ (helperPt j)) (x.1 j)) hfed v k hfc
      rw [fed_length _ _ hfed] at hb
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp only [List.getElem_mapIdx]
      have hi : i < v.length := by simpa using h1
      have key : coverMove g Ch C' P e x.1 j ((os.map List.length).sum + i) =
          (v₁[i]'(by omega)).value - v[i].value := by
        unfold coverMove gcov
        rw [if_neg hcap, if_pos (by omega), proj_graw hP hg hC hcard x.1 (reaches_T hP hg hCh hF) _ hj]
        unfold graw logOf logOf₁
        have hv0 : i < v₀.length := by rw [hv] at hi; simpa using hi
        have hv1 : i < v₁₀.length := by rw [hv₁] at hlen; simp at hlen; omega
        have hoc : (vc.map Show.value).length = v₀.length := by
          rw [List.length_map, hlenc, hv]; simp
        have hoc1 : (vc.map Show.value).length = v₁₀.length := by
          rw [List.length_map, hlenc, ← hlen, hv₁]; simp
        rw [show opensOf g Ch P x.1 = os ++ vc.map Show.value :: rest from hrest,
          log_at_round hfed0 hf0 hv0 hoc, log_at_round hfed1 hf1 hv1 hoc1]
        simp only [hv, hv₁, List.getElem_map, Show.value_evalAt, eval_sub]
      show _ - x.2.2 j 0 _ = _ - (x.2.2 j 0 _ + coverMove g Ch C' P e x.1 j _)
      rw [key]
      ring
  · -- the check
    have hos : os <+: opensOf g Ch P x.1 := by
      rw [opensOf_T hP hg hCh hF]
      exact ((programShown_pre os W₃).trans (programShown_mono hW)).trans hF.pre
    obtain ⟨b, hb⟩ := ret_of_shape (by have := (feed_shape hshape0 os).2; rw [hret] at this; exact this)
    have hos' : os = opensOf g Ch P x.1 := (opened_cases _ os hos).1 b hb
    subst hos'
    have hfed₁ := (fed_of_shape hshape _).1 hfed
    obtain ⟨a₁, hret₁⟩ := ret_of_shape (by have := (feed_shape hshape (opensOf g Ch P x.1)).2; rw [hret] at this; exact this)
    have hlog : (feed (P.circ (At g.κ (helperPt j)) (x.1 j)) (opensOf g Ch P x.1)).2 = logAt g Ch P x.1 j := by
      rw [hc0, feed_map]; rfl
    have hlog₁ : (feed (P.circ (At g.κ (helperPt j)) ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)) (opensOf g Ch P x.1)).2 =
        List.zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) (logAt g Ch P x.1 j) (dOf g Ch C' P e x.1) := by
      rw [logAt_moved hP]
      show (feed (P.circ (At g.κ (helperPt j)) fun u => x.1 j u + (Deal.lift C' (e u)).eval (helperPt j))
        (opensOf g Ch P x.1)).2 = _
      rw [hc1, feed_map]; rfl
    have hr' : (batch g (At g.κ (helperPt j)) P.n P.nC (x.1 j) (x.2.1 j) (P.circ (At g.κ (helperPt j)) (x.1 j))).run
        (.dealt :: .taken :: (shownInputs (opensOf g Ch P x.1) ++ W₃)) =
        (check g (At g.κ (helperPt j)) P.n (x.1 j) (x.2.1 j) (logAt g Ch P x.1 j) (.pass a)).run W₃ := by
      rw [hrun, hr, List.nil_append, hlog]
    have hr₁' : (batch g (At g.κ (helperPt j)) P.n P.nC ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
        ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j)
        (P.circ (At g.κ (helperPt j)) ((psi g Ch C' P e V hH hP hg hC hcard x).1 j))).run
        (.dealt :: .taken :: (shownInputs (opensOf g Ch P x.1) ++ W₃)) =
        (check g (At g.κ (helperPt j)) P.n ((psi g Ch C' P e V hH hP hg hC hcard x).1 j)
          ((psi g Ch C' P e V hH hP hg hC hcard x).2.1 j)
          (List.zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) (logAt g Ch P x.1 j) (dOf g Ch C' P e x.1))
          (.pass a₁)).run W₃ := by
      rw [hrun₁, Plan.run_append, plan_run_shown _ _ _ _ hfed₁, hret₁]
      simp only [Circ.plan, List.nil_append]
      rw [hlog₁]
    have hcaps := check_open_caps _ _ _ _ _ _ (by rw [← hr']; exact hopen)
    have hR : Ready g Ch C' P e V x.1 := by
      refine ⟨hcap, ⟨?_, reaches_T hP hg hCh hF⟩, ?_⟩
      · rw [take_of_prefix hW (by simp [shownInputs]; omega)]
        have hl : 2 + (opensOf g Ch P x.1).length = ([Input.dealt, Input.taken] ++ shownInputs (opensOf g Ch P x.1)).length := by
          simp [shownInputs]; omega
        rw [hl, show (Input.dealt :: Input.taken :: (shownInputs (opensOf g Ch P x.1) ++ W₃) : List (Input g.κ)) =
          ([Input.dealt, Input.taken] ++ shownInputs (opensOf g Ch P x.1)) ++ W₃ from rfl, List.take_left]
      · simpa [logAt, Show.map, Function.comp_def] using hcaps
    have hs := Classical.choose_spec (hH g Ch C' P.n (fun _ => checkView g Ch P V x.1) (logAt g Ch P x.1)
      (dOf g Ch C' P e x.1) (fun u => Deal.lift C' (e u)) x.1 (α := P.Out Fq) hg hC hcard (echoBound_const _ _)
      (coinBound_const _ _) (dOf_low hP hg hCh hcard x.1) (fun u => lift_low hg hcard (e u))
      (fun j _ => shapes_dOf hP x.1 j) (lanes_dOf hP hg hCh hC hcard x.1 hR.reach.2))
    rw [← checkMap_ready hH hP hg hC hcard hR] at hs
    have hW₃ : W₃ <+: checkView g Ch P V x.1 := by
      unfold checkView
      obtain ⟨R, hR'⟩ := hW
      rw [← hR']
      have hl : 2 + (opensOf g Ch P x.1).length = ([Input.dealt, Input.taken] ++ shownInputs (opensOf g Ch P x.1)).length := by
        simp [shownInputs]; omega
      rw [hl, show (Input.dealt :: Input.taken :: (shownInputs (opensOf g Ch P x.1) ++ W₃) ++ R : List (Input g.κ)) =
        ([Input.dealt, Input.taken] ++ shownInputs (opensOf g Ch P x.1)) ++ (W₃ ++ R) by simp, List.drop_left]
      exact List.prefix_append _ _
    have key := (hs.2.2.2.2 (checkPart x) (fun _ => a) (fun _ => a₁) j hj W₃ hW₃).2
    rw [show (Input.dealt :: Input.taken :: (shownInputs (opensOf g Ch P x.1) ++ W₃) : List (Input g.κ)) =
      (Input.dealt :: Input.taken :: shownInputs (opensOf g Ch P x.1)) ++ W₃ from rfl]
    rw [sends_check _ _ _ _ _ _ _ (takesIn_shown _) hr', sends_check _ _ _ _ _ _ _ (takesIn_shown _) hr₁']
    exact key
  · rw [hrun, hstop] at hopen; exact hopen.elim

end Main

/-- **Hides**, from the naturality of the check's plan and the check's half. -/
theorem hides (hN : Check.Natural) (hH : CheckHalf) : Hides := by
  intro g Ch C' P V e hg hC hcard hP hPc _
  exact ⟨psi g Ch C' P e V hH hP hg hC hcard, fun x => rfl, fun x => psi_tape hH hP hg hC hcard x,
    fun x k p => psi_cover hH hP hg hC hcard x k p, fun x k p hp j => psi_cover_support hH hP hg hC hcard x k p hp j,
    fun x T hT hfit hpre hkeep j hj W hW => ⟨same_at hN hP j _ _ _ _ W,
      psi_sends hN hH hP hPc hg hC hcard ⟨hT, hfit, hpre, hkeep⟩ hj hW⟩⟩

end GyreHelped.Engine.Hide
