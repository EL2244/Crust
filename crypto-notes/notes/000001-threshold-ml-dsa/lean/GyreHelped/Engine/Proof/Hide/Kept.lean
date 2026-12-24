import GyreHelped.Engine.Proof.Hide.Sends
/-! # Batch 2 hides its inputs

Each show of the round is a kept show: the helper sends its value less its mask less its cover. A change of the inputs changes
each honest helper's value by some amount; the mask takes the polynomial of degree `D₀` that is zero on `C'` with the lanes of
that change (`Deal.Absorb`), and the cover the rest, which is zero at the corrupt helpers and has zero lanes. The log of the
round then moves by low polynomials with changes of zero lanes, and the check's half applies on each helper's own log and view. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial
open scoped BigOperators

section Defs
variable (g : Geometry) (Ch C' : Finset (Fin g.M)) (v : Fin g.M → List (Show Fq)) (d : List (Show Fq[X]))

/-- The change at each honest helper of the value of show `t` (zero at the corrupt helpers). -/
def kG (t : ℕ) (j : Fin g.M) : Fq :=
  if j ∈ Ch then 0 else (moveShow (helperPt j) ((v j).getD t ⟨[], 0⟩) (d.getD t ⟨[], 0⟩)).value - ((v j).getD t ⟨[], 0⟩).value
/-- The move of the mask of show `t`: the lift on `C'` of the lanes of the change. -/
def kMask (t : ℕ) : Fq[X] := if t < d.length then Deal.lift C' (throughLanes g.κ univ (kG g Ch v d t)) else 0
/-- The move of the cover of show `t`: the rest of the change. -/
def kCover (j : Fin g.M) (p : ℕ) : Fq := if p < d.length then kG g Ch v d p j - (kMask g Ch C' v d p).eval (helperPt j) else 0
/-- The changes of the logged shows of the round: the pairs as `d`, and the low part less the mask's move. -/
def kD : List (Show Fq[X]) := d.mapIdx fun t s => ⟨s.pairs, s.lin - kMask g Ch C' v d t⟩
/-- The opened lanes of the round in a view, of the round's length, or zeros. -/
def roundOf {κ : ℕ} (W : List (Input κ)) (m : ℕ) : List (Fin κ → Fq) :=
  match W with
  | .dealt :: .taken :: .shown o :: _ => if o.length = m then o else List.replicate m 0
  | _ => List.replicate m 0
/-- The round's shows at helper `j` with masks `τ`. -/
def kShows {S : Type} [AddCommGroup S] (τ : ℕ → S) (w : List (Show S)) : List (Show S) :=
  w.mapIdx fun u x => ⟨x.pairs, x.lin - τ u⟩
/-- Helper `j`'s log of the round along its view. -/
def kLog (V : Fin g.M → List (Input g.κ)) (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) : List (Show Fq × (Fin g.κ → Fq)) :=
  (kShows (τ j) (v j)).zip (roundOf (V j) (v j).length)
end Defs

section Facts
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {v : Fin g.M → List (Show Fq)} {d : List (Show Fq[X])}

theorem kG_Ch (t : ℕ) {j : Fin g.M} (hj : j ∈ Ch) : kG g Ch v d t j = 0 := by simp [kG, hj]

theorem kMask_low (hg : g.Ok) (hcard : #C' = g.h) (t : ℕ) : LowMove g C' (kMask g Ch C' v d t) := by
  unfold kMask; split_ifs
  · exact lift_low hg hcard _
  · exact ⟨by simp, fun _ _ => by simp⟩

theorem kMask_zero {t : ℕ} (ht : d.length ≤ t) : kMask g Ch C' v d t = 0 := by
  simp [kMask, show ¬ t < d.length by omega]

theorem kCover_cover (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h) (p : ℕ) :
    CoverMove g Ch fun j => kCover g Ch C' v d j p := by
  unfold kCover
  by_cases hp : p < d.length
  · simp only [if_pos hp]
    have ha := Deal.absorb g Ch C' hg hC hcard (kG g Ch v d p) fun j hj => kG_Ch p hj
    have e : (fun j => kG g Ch v d p j - (kMask g Ch C' v d p).eval (helperPt j)) =
        kG g Ch v d p - toHelpers g.M (Deal.lift C' (throughLanes g.κ univ (kG g Ch v d p))) := by
      funext j; simp [kMask, hp, toHelpers_apply]
    rw [e]; exact ⟨ha.2.2.2.1, ha.2.2.2.2⟩
  · simp only [if_neg hp]; exact ⟨fun _ _ => rfl, map_zero _⟩

theorem kD_low (hg : g.Ok) (hcard : #C' = g.h)
    (hd : ∀ s ∈ d, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2) :
    ∀ s ∈ kD g Ch C' v d, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hs
  simp only [kD, List.getElem_mapIdx]
  have ht' : t < d.length := by simpa [kD] using ht
  have h0 := hd _ (List.getElem_mem ht')
  have hm := kMask_low (Ch := Ch) (v := v) (d := d) hg hcard t
  refine ⟨⟨(natDegree_sub_le _ _).trans (max_le h0.1.1 hm.1), fun c hc => ?_⟩, h0.2⟩
  rw [eval_sub, h0.1.2 c hc, hm.2 c hc, sub_zero]

theorem length_kD : (kD g Ch C' v d).length = d.length := by simp [kD]

theorem roundOf_length {κ : ℕ} (W : List (Input κ)) (m : ℕ) : (roundOf W m).length = m := by
  unfold roundOf
  split
  · split_ifs with h
    · exact h
    · simp
  · simp

theorem map_pairs_mapIdx {w : List (Show Fq)} (f : ℕ → Show Fq → Fq) :
    (w.mapIdx fun u x => (⟨x.pairs, f u x⟩ : Show Fq)).map (·.pairs.length) = w.map (·.pairs.length) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_map, List.getElem_mapIdx]

theorem map_pairs_mapIdx' {w : List (Show Fq[X])} (f : ℕ → Show Fq[X] → Fq[X]) :
    (w.mapIdx fun u x => (⟨x.pairs, f u x⟩ : Show Fq[X])).map (·.pairs.length) = w.map (·.pairs.length) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_map, List.getElem_mapIdx]

theorem shapes_kD (hv : ∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) (V : Fin g.M → List (Input g.κ))
    (τ : Fin g.M → ℕ → Fq) : ∀ j ∉ Ch, (kLog g v V τ j).map (·.1.pairs.length) = (kD g Ch C' v d).map (·.pairs.length) := by
  intro j hj
  unfold kLog kD kShows
  rw [show (fun x : Show Fq × (Fin g.κ → Fq) => x.1.pairs.length) = (fun x : Show Fq => x.pairs.length) ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by simp [roundOf_length]), map_pairs_mapIdx, map_pairs_mapIdx', hv j hj]

end Facts

section Facts2
variable {g : Geometry} {Ch C' : Finset (Fin g.M)} {v : Fin g.M → List (Show Fq)} {d : List (Show Fq[X])}

theorem moveShow_masked (x : Fq) (P : List (Fq × Fq)) (l a : Fq) (dP : List (Fq[X] × Fq[X])) (dl m : Fq[X]) :
    (moveShow x ⟨P, l - a⟩ ⟨dP, dl - m⟩).value - (⟨P, l - a⟩ : Show Fq).value =
      (moveShow x ⟨P, l⟩ ⟨dP, dl⟩).value - (⟨P, l⟩ : Show Fq).value - m.eval x := by
  simp only [moveShow, Show.value, eval_sub]
  ring

theorem length_v (hv : ∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) {j : Fin g.M} (hj : j ∉ Ch) :
    (v j).length = d.length := by
  simpa using congrArg List.length (hv j hj)

theorem kLog_getD (V : Fin g.M → List (Input g.κ)) (τ : Fin g.M → ℕ → Fq) (j : Fin g.M) {t : ℕ} (ht : t < (v j).length) :
    ((kLog g v V τ j).getD t (⟨[], 0⟩, 0)).1 = ⟨((v j).getD t ⟨[], 0⟩).pairs, ((v j).getD t ⟨[], 0⟩).lin - τ j t⟩ := by
  have hl : t < (kLog g v V τ j).length := by simp [kLog, kShows, roundOf_length, ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht, Option.getD_some]
  simp [kLog, kShows, List.getElem_zip, List.getElem_mapIdx]

theorem kD_getD {t : ℕ} (ht : t < d.length) :
    (kD g Ch C' v d).getD t ⟨[], 0⟩ = ⟨(d.getD t ⟨[], 0⟩).pairs, (d.getD t ⟨[], 0⟩).lin - kMask g Ch C' v d t⟩ := by
  simp [kD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem ht]

theorem lanes_kD (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h)
    (hv : ∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) (V : Fin g.M → List (Input g.κ))
    (τ : Fin g.M → ℕ → Fq) : ∀ t < (kD g Ch C' v d).length, throughLanes g.κ univ (fun j => if j ∈ Ch then 0 else
      (moveShow (helperPt j) ((kLog g v V τ j).getD t (⟨[], 0⟩, 0)).1 ((kD g Ch C' v d).getD t ⟨[], 0⟩)).value -
        ((kLog g v V τ j).getD t (⟨[], 0⟩, 0)).1.value) = 0 := by
  intro t ht
  rw [length_kD] at ht
  have ha := Deal.absorb g Ch C' hg hC hcard (kG g Ch v d t) fun j hj => kG_Ch t hj
  have e : (fun j => if j ∈ Ch then (0 : Fq) else
      (moveShow (helperPt j) ((kLog g v V τ j).getD t (⟨[], 0⟩, 0)).1 ((kD g Ch C' v d).getD t ⟨[], 0⟩)).value -
        ((kLog g v V τ j).getD t (⟨[], 0⟩, 0)).1.value) =
      kG g Ch v d t - toHelpers g.M (Deal.lift C' (throughLanes g.κ univ (kG g Ch v d t))) := by
    funext j
    simp only [Pi.sub_apply, toHelpers_apply]
    split_ifs with hj
    · rw [kG_Ch t hj, (lift_low hg hcard _).2 j (hC hj), sub_zero]
    · rw [kLog_getD V τ j (by rw [length_v hv hj]; exact ht), kD_getD ht, moveShow_masked]
      simp [kG, hj, kMask, ht]
  rw [e]
  exact ha.2.2.2.2

theorem kLog_moved (hv : ∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) (V : Fin g.M → List (Input g.κ))
    (τ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ Ch) :
    (kShows (fun u => τ j u + (kMask g Ch C' v d u).eval (helperPt j)) (List.zipWith (moveShow (helperPt j)) (v j) d)).zip
        (roundOf (V j) (List.zipWith (moveShow (helperPt j)) (v j) d).length) =
      List.zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) (kLog g v V τ j) (kD g Ch C' v d) := by
  have hl := length_v hv hj
  have hzl : (List.zipWith (moveShow (helperPt j)) (v j) d).length = (v j).length := by simp [hl]
  apply List.ext_getElem
  · simp [kLog, kShows, kD, roundOf_length, hl]
  · intro t h1 h2
    have ht : t < (v j).length := by simp [kShows, roundOf_length, hl] at h1; omega
    have htd : t < d.length := by omega
    simp only [List.getElem_zip, List.getElem_zipWith, kShows, List.getElem_mapIdx, kLog, kD, hzl]
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    simp only [moveShow, Show.mk.injEq, true_and]
    rw [eval_sub]
    ring

end Facts2

section Views
variable {κ M : ℕ}

/-- The view passed the check's first echo: after the round, the check's dealing and its echo. -/
def PassedFirst (W : List (Input κ)) : Prop := (W.drop 3).take 2 = [.dealt, .echoed]
/-- The start of the views of an honest helper that passed the check's first echo, if any. -/
def basePre (Ch : Finset (Fin M)) (V : Fin M → List (Input κ)) : List (Input κ) :=
  if h : ∃ j, j ∉ Ch ∧ PassedFirst (V j) then (V (Classical.choose h)).take 3 else []
/-- The views that the check's half reads: the rest after the round of those that start as a helper's that passed the
check's first echo, and none for the others. -/
def checkViews (Ch : Finset (Fin M)) (V : Fin M → List (Input κ)) (j : Fin M) : List (Input κ) :=
  if (V j).take 3 = basePre Ch V ∧ basePre Ch V ≠ [] then (V j).drop 3 else []

theorem basePre_length {Ch : Finset (Fin M)} {V : Fin M → List (Input κ)} (h : basePre Ch V ≠ []) :
    (basePre Ch V).length = 3 := by
  unfold basePre at h ⊢
  by_cases hp : ∃ j, j ∉ Ch ∧ PassedFirst (V j)
  · rw [dif_pos hp] at h ⊢
    have h5 := (Classical.choose_spec hp).2
    generalize V (Classical.choose hp) = w at h5 ⊢
    unfold PassedFirst at h5
    have hl : 5 ≤ w.length := by
      have := congrArg List.length h5; simp at this; omega
    rw [List.length_take]; omega
  · rw [dif_neg hp] at h; exact absurd rfl h

theorem prefix_of_take {W V : List (Input κ)} (h : V.take 3 = W) (hW : W.length = 3) : V = W ++ V.drop 3 := by
  rw [← h, List.take_append_drop]

theorem checkViews_nonempty {Ch : Finset (Fin M)} {V : Fin M → List (Input κ)} {j : Fin M} (h : checkViews Ch V j ≠ []) :
    (V j).take 3 = basePre Ch V ∧ basePre Ch V ≠ [] := by
  unfold checkViews at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem take_of_prefix3 {P W V : List (Input κ)} (hP : P.length = 3) (h : P ++ W <+: V) : V.take 3 = P := by
  obtain ⟨R, rfl⟩ := h
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem echoBound_checkViews {Ch : Finset (Fin M)} {V : Fin M → List (Input κ)} (hE : EchoBound Ch V) :
    EchoBound Ch (checkViews Ch V) := by
  intro j hj j' hj' W h
  have hne : checkViews Ch V j ≠ [] := fun h0 => by rw [h0] at h; simpa using h.length_le
  obtain ⟨h1, h2⟩ := checkViews_nonempty hne
  have hl := basePre_length h2
  have hV : V j = basePre Ch V ++ (V j).drop 3 := prefix_of_take h1 hl
  unfold checkViews at h
  rw [if_pos ⟨h1, h2⟩] at h
  have h3 : (basePre Ch V ++ W) ++ [.echoed] <+: V j := by
    rw [hV, List.append_assoc]; exact (List.prefix_append_right_inj _).2 h
  have h4 := hE j hj j' hj' _ h3
  have h5 := take_of_prefix3 hl h4
  unfold checkViews
  rw [if_pos ⟨h5, h2⟩]
  have hV' : V j' = basePre Ch V ++ (V j').drop 3 := prefix_of_take h5 hl
  rw [hV'] at h4
  exact (List.prefix_append_right_inj _).1 h4

theorem coinBound_checkViews {Ch : Finset (Fin M)} {V : Fin M → List (Input κ)} (hK : CoinBound Ch V) :
    CoinBound Ch (checkViews Ch V) := by
  intro j hj j' hj' W r r' h h'
  have hne : checkViews Ch V j ≠ [] := fun h0 => by rw [h0] at h; simpa using h.length_le
  have hne' : checkViews Ch V j' ≠ [] := fun h0 => by rw [h0] at h'; simpa using h'.length_le
  obtain ⟨h1, h2⟩ := checkViews_nonempty hne
  obtain ⟨h1', -⟩ := checkViews_nonempty hne'
  have hl := basePre_length h2
  unfold checkViews at h h'
  rw [if_pos ⟨h1, h2⟩] at h
  rw [if_pos ⟨h1', h2⟩] at h'
  refine hK j hj j' hj' (basePre Ch V ++ W) r r' ?_ ?_
  · rw [prefix_of_take h1 hl, List.append_assoc]; exact (List.prefix_append_right_inj _).2 h
  · rw [prefix_of_take h1' hl, List.append_assoc]; exact (List.prefix_append_right_inj _).2 h'

end Views

section Runs
variable {g : Geometry} {S β : Type} [AddCommGroup S] [Module Fq S] {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ}
  {τ τ' : ℕ → S} {w : List (Show S)} {res : List S → β}

theorem keptRound_bind (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (w : List (Show S)) (τ : ℕ → S) (res : List S → β) :
    ((keptRound pub w τ).bind fun l => .ret (res l)) =
      .ask (kShows τ w) fun o => .ret (res (o.mapIdx fun u ou => kept pub (τ u) ou)) := rfl

theorem kept_plan (K : β → List (Show S × (Fin g.κ → Fq)) → Plan g.κ S β) :
    ((keptRound pub w τ).bind fun l => .ret (res l)).plan K [] =
      .show (kShows τ w) fun o => K (res (o.mapIdx fun u ou => kept pub (τ u) ou)) ([] ++ (kShows τ w).zip o) := rfl

theorem kept_open {W : List (Input g.κ)}
    (h : IsOpen ((batch g pub n nC τ τ' ((keptRound pub w τ).bind fun l => .ret (res l))).run W)) :
    ¬ 2 ^ 24 < n + nC ∧ (W = [.dealt, .taken] ∨ ∃ o W₃, W = [.dealt, .taken, .shown o] ++ W₃ ∧ o.length = w.length ∧
      (batch g pub n nC τ τ' ((keptRound pub w τ).bind fun l => .ret (res l))).run W =
        (check g pub n τ τ' ((kShows τ w).zip o) (.pass (res (o.mapIdx fun u ou => kept pub (τ u) ou)))).run W₃) := by
  obtain ⟨hc, W'', rfl, hr⟩ := batch_open h
  refine ⟨hc, ?_⟩
  rw [hr, kept_plan] at h
  rw [hr, kept_plan]
  match W'', h with
  | [], _ => exact Or.inl rfl
  | i :: W₃, h =>
    cases i with
    | shown o =>
      by_cases ho : o.length = (kShows τ w).length
      · refine Or.inr ⟨o, W₃, rfl, by simpa [kShows] using ho, ?_⟩
        rw [Plan.run_cons, Plan.after_show_shown, if_pos ho]
        simp
      · rw [Plan.run_cons, Plan.after_show_shown, if_neg ho, Plan.run_stop] at h; exact h.elim
    | _ => simp [Plan.run_cons, Plan.after, Plan.run_stop, IsOpen] at h

theorem kept_show (hc : ¬ 2 ^ 24 < n + nC) :
    (batch g pub n nC τ τ' ((keptRound pub w τ).bind fun l => .ret (res l))).run [.dealt, .taken] =
      .show (kShows τ w) fun o => check g pub n τ τ' ([] ++ (kShows τ w).zip o)
        (.pass (res (o.mapIdx fun u ou => kept pub (τ u) ou))) := by
  unfold batch; rw [if_neg hc]; rfl

theorem kept_map (hN : Check.Natural) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (τ τ' : ℕ → Fq) (w : List (Show Fq))
    (res : List Fq → β) :
    (batch g pub n nC τ τ' ((keptRound pub w τ).bind fun l => .ret (res l))).map (0 : Fq →ₗ[Fq] PUnit)
        (fun _ => PUnit.unit) =
      batch g 0 n nC 0 0 (.ask ((kShows τ w).map (Show.map (0 : Fq →ₗ[Fq] PUnit))) fun _ => .ret PUnit.unit) := by
  rw [hN g pub (0 : Fq →ₗ[Fq] PUnit) (fun _ => PUnit.unit) n nC τ τ' _]
  have h1 : (0 : Fq →ₗ[Fq] PUnit) ∘ₗ pub = 0 := Subsingleton.elim _ _
  have h2 : ((0 : Fq →ₗ[Fq] PUnit) : Fq → PUnit) ∘ τ = 0 := Subsingleton.elim _ _
  have h3 : ((0 : Fq →ₗ[Fq] PUnit) : Fq → PUnit) ∘ τ' = 0 := Subsingleton.elim _ _
  rw [h1, h2, h3, keptRound_bind]
  rfl

theorem kShows_skel {w w' : List (Show Fq)} (τ τ₁ : ℕ → Fq) (h : w.map (·.pairs.length) = w'.map (·.pairs.length)) :
    (kShows τ w).map (Show.map (0 : Fq →ₗ[Fq] PUnit)) = (kShows τ₁ w').map (Show.map (0 : Fq →ₗ[Fq] PUnit)) := by
  have hl : w.length = w'.length := by simpa using congrArg List.length h
  apply List.ext_getElem (by simp [kShows, hl])
  intro i h1 h2
  have hi : i < w.length := by simpa [kShows] using h1
  have hp : w[i].pairs.length = (w'[i]'(hl ▸ hi)).pairs.length := by
    have := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] using this
  simp only [List.getElem_map, kShows, List.getElem_mapIdx, Show.map, Show.mk.injEq, and_true]
  apply List.ext_getElem (by simp [hp])
  intro k _ _
  exact Subsingleton.elim _ _

end Runs

section Final
variable {g : Geometry} {Ch C' : Finset (Fin g.M)}

theorem moveShow_shape (x : Fq) : ∀ (w : List (Show Fq)) (d : List (Show Fq[X])),
    w.map (·.pairs.length) = d.map (·.pairs.length) →
    (List.zipWith (moveShow x) w d).map (·.pairs.length) = w.map (·.pairs.length)
  | [], [], _ => rfl
  | a :: w, b :: d, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, List.map_cons, moveShow, List.length_map, List.length_zip, h.1, min_self,
      moveShow_shape x w d h.2]

theorem value_sub_lin (P : List (Fq × Fq)) (l a : Fq) : (⟨P, l - a⟩ : Show Fq).value = (⟨P, l⟩ : Show Fq).value - a := by
  simp only [Show.value]; ring

theorem check_open_start {S α : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ) (τ τ' : ℕ → S)
    (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) {W : List (Input g.κ)}
    (h : IsOpen ((check g pub n τ τ' log k).run W)) : ∃ R, W = .dealt :: .echoed :: R := by
  simp only [check_to] at h
  unfold checkTo at h
  simp only at h
  split_ifs at h
  · rw [Plan.run_stop] at h; exact h.elim
  match W, h with
  | [], h => exact h.elim
  | [i], h => cases i <;> simp [Plan.run, Plan.after, IsOpen] at h
  | i₁ :: i₂ :: R, h =>
    cases i₁ <;> (try simp [Plan.run_cons, Plan.after, Plan.run_stop, IsOpen] at h)
    cases i₂ <;> (try simp [Plan.run_cons, Plan.after, Plan.run_stop, IsOpen] at h)
    exact ⟨R, rfl⟩

theorem checkViews_of_passed {κ : ℕ} {V : Fin g.M → List (Input κ)} (hE : EchoBound Ch V) {j : Fin g.M} (hj : j ∉ Ch)
    (hp : PassedFirst (V j)) : checkViews Ch V j = (V j).drop 3 := by
  have hex : ∃ j, j ∉ Ch ∧ PassedFirst (V j) := ⟨j, hj, hp⟩
  have hl5 : 5 ≤ (V j).length := by
    unfold PassedFirst at hp
    have := congrArg List.length hp; simp at this; omega
  have hecho : (V j).take 4 ++ [.echoed] <+: V j := by
    have h5 : (V j).take 5 = (V j).take 4 ++ [.echoed] := by
      unfold PassedFirst at hp
      have := congrArg (fun l => l.getD 1 Input.dealt) hp
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] at this
      rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using this
    rw [← h5]; exact List.take_prefix _ _
  have hb : basePre Ch V = (V j).take 3 := by
    unfold basePre
    rw [dif_pos hex]
    have hj₀ := (Classical.choose_spec hex).1
    have h4 := hE j hj _ hj₀ _ hecho
    have hlen4 : ((V j).take 4).length = 4 := by simp; omega
    have e4 : (V (Classical.choose hex)).take 4 = (V j).take 4 := by
      have := List.prefix_iff_eq_take.1 h4
      rw [hlen4] at this; exact this.symm
    calc (V (Classical.choose hex)).take 3 = ((V (Classical.choose hex)).take 4).take 3 := by simp [List.take_take]
      _ = ((V j).take 4).take 3 := by rw [e4]
      _ = (V j).take 3 := by simp [List.take_take]
  unfold checkViews
  refine if_pos ⟨hb.symm, ?_⟩
  rw [hb]
  intro h0
  rw [List.take_eq_nil_iff] at h0
  rcases h0 with h0 | h0
  · omega
  · rw [h0] at hl5; simp at hl5

end Final

section Theorem

theorem same_symm {κ : ℕ} {S S' α β : Type} {a : Plan κ S α} {b : Plan κ S' β} (h : Same a b) : Same b a := by
  cases a <;> cases b <;> simp_all [Same]


theorem roundOf_of_prefix {κ : ℕ} {o : List (Fin κ → Fq)} {W₃ V : List (Input κ)} {m : ℕ}
    (h : [.dealt, .taken, .shown o] ++ W₃ <+: V) (ho : o.length = m) : roundOf V m = o := by
  obtain ⟨R, rfl⟩ := h
  simp [roundOf, ho]

/-- The check's map of batch 2 for the program's tape `τ`. -/
def kMap (hH : CheckHalf) (g : Geometry) (Ch C' : Finset (Fin g.M)) (n : ℕ) (v : Fin g.M → List (Show Fq))
    (d : List (Show Fq[X])) (V : Fin g.M → List (Input g.κ)) (β : Type) (hg : g.Ok) (hC : Ch ⊆ C') (hcard : #C' = g.h)
    (hE : EchoBound Ch V) (hK : CoinBound Ch V)
    (hd : ∀ s ∈ d, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2)
    (hv : ∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) (τ : Fin g.M → ℕ → Fq) :
    ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) ≃ ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) :=
  Classical.choose (hH g Ch C' n (checkViews Ch V) (kLog g v V τ) (kD g Ch C' v d) (kMask g Ch C' v d) τ (α := β) hg hC hcard
    (echoBound_checkViews hE) (coinBound_checkViews hK) (kD_low hg hcard hd) (fun u => kMask_low hg hcard u)
    (shapes_kD hv V τ) (lanes_kD hg hC hcard hv V τ))

/-- **HidesKept**, from the naturality of the check's plan and the check's half. -/
theorem hidesKept (hN : Check.Natural) (hH : CheckHalf) : HidesKept := by
  intro g Ch C' n nC v d V β res hg hC hcard hE hK hd hv hn hnC
  have hs : ∀ τ, _ := fun τ => Classical.choose_spec (hH g Ch C' n (checkViews Ch V) (kLog g v V τ) (kD g Ch C' v d)
    (kMask g Ch C' v d) τ (α := β) hg hC hcard (echoBound_checkViews hE) (coinBound_checkViews hK) (kD_low hg hcard hd)
    (fun u => kMask_low hg hcard u) (shapes_kD hv V τ) (lanes_kD hg hC hcard hv V τ))
  have hpairs : ((kD g Ch C' v d).map (·.pairs.length)).sum = (d.map (·.pairs.length)).sum := by
    unfold kD; rw [map_pairs_mapIdx']
  refine ⟨tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j)) (fun _ j p => kCover g Ch C' v d j p)
    (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv), kMask g Ch C' v d, fun u => kMask_low hg hcard u,
    fun u hu => kMask_zero hu, fun x => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨ΔT', hlow, heq⟩ := (hs x.1).1 (checkPart x)
    have hsupp := (hs x.1).2.2.1 (checkPart x)
    refine ⟨fun u => if u < (checkCounts g.κ (d.map (·.pairs.length)).sum).1 then ΔT' u else 0, fun u => ?_,
      fun u hu => ?_, ?_⟩
    · show LowMove g C' (if u < (checkCounts g.κ (d.map (·.pairs.length)).sum).1 then ΔT' u else 0)
      split_ifs
      · exact hlow u
      · exact ⟨by simp, fun j _ => by simp⟩
    · show (if u < (checkCounts g.κ (d.map (·.pairs.length)).sum).1 then ΔT' u else 0) = 0
      rw [if_neg (by omega)]
    · rw [tri_tape]
      funext j u
      simp only [Pi.add_apply]
      split_ifs with hu
      · show (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv x.1 (checkPart x)).1 j u = _
        unfold kMap; rw [heq]; rfl
      · show (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv x.1 (checkPart x)).1 j u = _
        unfold kMap; rw [hsupp j u (by rw [hpairs]; omega), eval_zero, add_zero]; rfl
  · intro x k p
    by_cases h0 : k = 0
    · subst h0
      simpa [tri_cover0] using kCover_cover (v := v) (d := d) hg hC hcard p
    by_cases h1 : k = 1
    · subst h1
      have := (hs x.1).2.1 (checkPart x) p
      simpa [tri_cover1, checkPart, kMap] using this
    · simp only [tri_cover _ _ _ x _ h0 h1, sub_self]
      exact ⟨fun _ _ => rfl, map_zero _⟩
  · intro x j p hp
    rw [tri_cover0]
    simp [kCover, show ¬ p < d.length by omega]
  · intro x j p hp
    rw [tri_cover1]
    have := (hs x.1).2.2.2.1 (checkPart x) j p (by rw [hpairs]; exact hp)
    simpa [kMap, checkPart] using this
  · intro x j k p hk
    rw [tri_cover _ _ _ x _ (by omega) (by omega)]
  · intro x j hj W hW
    have hl := length_v hv hj
    have hsh : (v j).map (·.pairs.length) = (List.zipWith (moveShow (helperPt j)) (v j) d).map (·.pairs.length) :=
      (moveShow_shape _ _ _ (hv j hj)).symm
    have hsame : Same ((batch g (At g.κ (helperPt j)) n nC (x.1 j) (x.2.1 j)
        ((keptRound (At g.κ (helperPt j)) (v j) (x.1 j)).bind fun l => .ret (res l))).run W)
        ((batch g (At g.κ (helperPt j)) n nC ((tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j))
          (fun _ j p => kCover g Ch C' v d j p) (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).1 j)
          ((tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j))
          (fun _ j p => kCover g Ch C' v d j p) (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).2.1 j)
          ((keptRound (At g.κ (helperPt j)) (List.zipWith (moveShow (helperPt j)) (v j) d)
            ((tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j))
          (fun _ j p => kCover g Ch C' v d j p) (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).1 j)).bind
            fun l => .ret (res l))).run W) := by
      refine same_of_map (0 : Fq →ₗ[Fq] PUnit) (0 : Fq →ₗ[Fq] PUnit) (fun _ => PUnit.unit) (fun _ => PUnit.unit) ?_
      rw [← Plan.run_map, ← Plan.run_map, kept_map hN, kept_map hN, kShows_skel _ _ hsh]
    refine ⟨hsame, ?_⟩
    have hsame' := same_symm hsame
    by_cases hopen : IsOpen ((batch g (At g.κ (helperPt j)) n nC (x.1 j) (x.2.1 j)
        ((keptRound (At g.κ (helperPt j)) (v j) (x.1 j)).bind fun l => .ret (res l))).run W)
    swap
    · have hopen₁ := fun h => hopen (isOpen_of_same hsame' h)
      rw [sends_closed hopen fun v k => Shape.batch_not_sealed _ _ _ _ _ _ _,
        sends_closed hopen₁ fun v k => Shape.batch_not_sealed _ _ _ _ _ _ _]
    have hopen₁ := isOpen_of_same hsame hopen
    obtain ⟨hc, hW' | ⟨o, W₃, hWo, ho, hr⟩⟩ := kept_open hopen
    · -- the round
      subst hW'
      unfold sends
      rw [kept_show hc, kept_show hc]
      simp only [show ([.dealt, .taken] : List (Input g.κ)) = .dealt :: .taken :: shownInputs [] from rfl, takesIn_shown,
        coversUsed_shown, List.map_nil, List.sum_nil, Nat.sub_self, zero_add]
      have hτ1 : (tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j)) (fun _ j p => kCover g Ch C' v d j p)
          (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).1 j = fun u => x.1 j u + (kMask g Ch C' v d u).eval (helperPt j) :=
        rfl
      have hcv : ∀ p, (tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j)) (fun _ j p => kCover g Ch C' v d j p)
          (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).2.2 j 0 p = x.2.2 j 0 p + kCover g Ch C' v d j p :=
        fun p => rfl
      rw [hτ1]
      simp only [hcv]
      apply List.ext_getElem (by simp [kShows, hl])
      intro i h1 h2
      have hi : i < (v j).length := by simpa [kShows] using h1
      have hid : i < d.length := by omega
      simp only [List.getElem_mapIdx, kShows, List.getElem_zipWith]
      rw [value_sub_lin, value_sub_lin]
      simp only [kCover, if_pos hid, kG, if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hid, Option.getD_some]
      ring
    · -- the check
      have hopen₁' := hopen₁
      obtain ⟨-, hW1 | ⟨o', W₃', hWo', ho', hr₁⟩⟩ := kept_open hopen₁'
      · rw [hWo] at hW1; simp at hW1
      have heq : o = o' ∧ W₃ = W₃' := by
        rw [hWo] at hWo'
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Input.shown.injEq, true_and] at hWo'
        exact ⟨hWo'.1, hWo'.2⟩
      obtain ⟨rfl, rfl⟩ := heq
      subst hWo
      have hro : roundOf (V j) (v j).length = o := roundOf_of_prefix hW ho
      have hlog : (kShows (x.1 j) (v j)).zip o = kLog g v V x.1 j := by unfold kLog; rw [hro]
      have hlen' : (List.zipWith (moveShow (helperPt j)) (v j) d).length = (v j).length := by simp [hl]
      have hlog₁ : (kShows ((tri (fun j u => (kMask g Ch C' v d u).eval (helperPt j)) (fun _ j p => kCover g Ch C' v d j p)
          (kMap hH g Ch C' n v d V β hg hC hcard hE hK hd hv) x).1 j)
          (List.zipWith (moveShow (helperPt j)) (v j) d)).zip o =
          List.zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) (kLog g v V x.1 j) (kD g Ch C' v d) := by
        rw [← kLog_moved hv V x.1 hj, hlen', hro]
        rfl
      rw [hr] at hopen
      obtain ⟨R, hR⟩ := check_open_start _ _ _ _ _ _ hopen
      have hp : PassedFirst (V j) := by
        obtain ⟨T, hT⟩ := hW
        unfold PassedFirst
        rw [← hT, hR]
        rfl
      have hW₃ : W₃ <+: checkViews Ch V j := by
        rw [checkViews_of_passed hE hj hp]
        obtain ⟨T, hT⟩ := hW
        rw [← hT]
        simp
      have key := ((hs x.1).2.2.2.2 (checkPart x) (fun _ => res (o.mapIdx fun u ou => kept (At g.κ (helperPt j)) (x.1 j u) ou))
        (fun _ => res (o.mapIdx fun u ou => kept (At g.κ (helperPt j)) (x.1 j u + (kMask g Ch C' v d u).eval (helperPt j)) ou))
        j hj W₃ hW₃).2
      rw [show ([.dealt, .taken, .shown o] ++ W₃ : List (Input g.κ)) = [.dealt, .taken, .shown o] ++ W₃ from rfl,
        sends_check _ _ _ _ _ _ _ (by simp [takesIn]) (by rw [hr, hlog]),
        sends_check _ _ _ _ _ _ _ (by simp [takesIn]) (by rw [hr₁, hlog₁])]
      exact key

end Theorem

end GyreHelped.Engine.Hide
