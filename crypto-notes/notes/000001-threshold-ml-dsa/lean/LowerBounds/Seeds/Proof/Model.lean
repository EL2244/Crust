import LowerBounds.Seeds.Proof.Tree
/-! # The atoms of a scheme

An atom fixes the set-up's data, the coalition's past and its reads in the round. Redrawing the other points of the
round changes none of these. -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Function LowerBounds.Entropy
open scoped Classical

variable {M P Y R S0 W Pb Z Ms : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] [Fintype Y] [Inhabited Y]
  [Fintype R] {m : ℕ}

namespace Scheme
variable (E : Scheme M P Y R S0 W Pb Z Ms m)

abbrev ST := (M → S0) × (Fin m × P → Option Y)
abbrev VT := (Finset M × (M → Option S0)) × List ((P → Option Y) × Z × Pb × Ms)

def histOf (v : VT (M := M) (P := P) (Y := Y) (S0 := S0) (Pb := Pb) (Z := Z) (Ms := Ms)) : List Pb :=
  v.2.map fun x => x.2.2.1

theorem histOf_Vc (ω : E.Run) : ∀ j, histOf (E.past j ω) = E.log ω j
  | 0 => rfl
  | j + 1 => by
    have := histOf_Vc ω j
    simp only [histOf, past, List.map_cons, log] at this ⊢
    rw [this]; rfl

/-- The points fixed by (σ, L_j): read by F in round j or by the setup. -/
def tauK (j : ℕ) (s : ST (M := M) (P := P) (Y := Y) (S0 := S0) (m := m)) (l : P → Option Y) : P → Option Y :=
  fun p => match l p with
    | some y => some y
    | none => if h : j < m then s.2 (⟨j, h⟩, p) else none

/-- The tree that computes the seed from the parties that are not late. -/
noncomputable def Tz (j : ℕ) (s : M → S0) (hs : List Pb) : Tr P Y Z :=
  bind (allT (fun i => E.reader j i (s i) hs) (univ \ E.late).toList fun _ => none) fun v => .leaf (E.value j hs E.late v)

theorem Tz_spec (j : ℕ) (s : M → S0) (hs : List Pb) (h : P → Y) :
    (E.Tz j s hs).eval h = E.value j hs E.late (mask E.late (E.views s hs j h)) ∧
      ∀ p ∈ (E.Tz j s hs).reads h, ∃ i, p ∈ (E.reader j i (s i) hs).reads h := by
  have a := allT_spec (fun i => E.reader j i (s i) hs) h (univ \ E.late).toList fun _ => none
  simp only [Tz, eval_bind, reads_bind, Tree.eval, Tree.reads, union_empty]
  refine ⟨?_, fun p hp => let ⟨i, _, hi⟩ := a.2 p hp; ⟨i, hi⟩⟩
  rw [a.1]; congr 1; funext i; by_cases hi : i ∈ E.late <;> simp [mask, views, hi]

/-- The atom of a value (σ, V_{<j}, L_j). -/
noncomputable def atom (j : ℕ) (s : ST (M := M) (P := P) (Y := Y) (S0 := S0) (m := m))
    (vl : VT (M := M) (P := P) (Y := Y) (S0 := S0) (Pb := Pb) (Z := Z) (Ms := Ms) × (P → Option Y)) :
    Atom P (fun _ => Y) M Z where
  μ := E.μ
  hμ := E.hμ
  f := E.f
  reads := fun i ϖ => ((E.reader j i (s.1 i) (histOf vl.1)).reads (ov (tauK j s vl.2) ϖ)).filter
    fun p => tauK j s vl.2 p = none
  out := fun A ϖ => E.value j (histOf vl.1) A (mask A (E.views s.1 (histOf vl.1) j (ov (tauK j s vl.2) ϖ)))
  hO := fun A ϖ ϖ' h => by
    congr 1; funext i
    by_cases hi : i ∈ A
    · simp [mask, hi]
    · simp only [mask, hi, if_false, views]
      congr 1
      refine (congr_tree _ _ _ fun p hp => ?_).1
      cases hp' : tauK j s vl.2 p with
      | none => simp only [ov, hp', Option.getD_none]; exact h i hi p (mem_filter.2 ⟨hp, hp'⟩)
      | some y => simp [ov, hp']
  late := E.late
  card_late := E.card_late
  hf := E.hf
  T := skip (tauK j s vl.2) (E.Tz j s.1 (histOf vl.1))
  hT := fun ϖ => by rw [(skip_spec _ _ _).1, (E.Tz_spec _ _ _ _).1]
  Tr := univ.sup fun ϖ => ((skip (tauK j s vl.2) (E.Tz j s.1 (histOf vl.1))).reads ϖ).card
  hTr := fun ϖ => le_sup (f := fun ϖ => ((skip (tauK j s vl.2) (E.Tz j s.1 (histOf vl.1))).reads ϖ).card) (mem_univ ϖ)

noncomputable def τ (j : Fin m) (ω : E.Run) : P → Option Y := tauK j (E.σ ω) (E.probe j ω)

theorem Hn_fin (ω : E.Run) (j : Fin m) : E.table ω j = ω.2 j := by simp [table]

theorem τ_val (j : Fin m) (ω : E.Run) (p : P) (y : Y) (h : E.τ j ω p = some y) : ω.2 j p = y := by
  simp only [τ, tauK, probe, σ, Hn_fin, j.2, dite_true, Fin.eta, oracle] at h
  split_ifs at h with h1 h2 <;> simp_all

theorem τ_none (j : Fin m) (ω : E.Run) (p : P) (h : E.τ j ω p = none) :
    (∀ i ∈ ω.1.2.1, p ∉ E.points ω j i) ∧ (j, p) ∉ (E.setup ω.1.1).reads (E.oracle ω) := by
  simp only [τ, tauK, probe, σ, j.2, dite_true, Fin.eta] at h
  by_cases h1 : ∃ i ∈ ω.1.2.1, p ∈ E.points ω j i
  · simp [h1] at h
  · refine ⟨fun i hi hp => h1 ⟨i, hi, hp⟩, fun h2 => ?_⟩
    simp [h1, h2] at h

theorem ov_eq (j : Fin m) (ω : E.Run) (ϖ : P → Y) (p : P) (h : E.τ j ω p ≠ none) : ov (E.τ j ω) ϖ p = ω.2 j p := by
  cases hp : E.τ j ω p with
  | none => exact absurd hp h
  | some y => simp [ov, hp, E.τ_val j ω p y hp]

section res
variable (j : Fin m) (ω : E.Run) (ϖ : P → Y)

theorem U_res (x : Fin m × P) (hx : x ∈ (E.setup ω.1.1).reads (E.oracle ω)) : E.oracle ω x = E.oracle (res j (E.τ j) ω ϖ) x := by
  obtain ⟨i, p⟩ := x
  simp only [oracle, res]
  by_cases hi : i = j
  · subst hi; rw [update_self, E.ov_eq i ω ϖ p fun h => (E.τ_none i ω p h).2 hx]
  · rw [update_of_ne hi]

theorem st_res : E.state (res j (E.τ j) ω ϖ) = E.state ω :=
  (congr_tree _ _ (E.setup ω.1.1) (E.U_res j ω ϖ)).1.symm

theorem sigma_res : E.σ (res j (E.τ j) ω ϖ) = E.σ ω := by
  have h := congr_tree _ _ (E.setup ω.1.1) (E.U_res j ω ϖ)
  refine Prod.ext (E.st_res j ω ϖ) (funext fun x => ?_)
  change (if x ∈ (E.setup ω.1.1).reads (E.oracle (res j (E.τ j) ω ϖ)) then _ else _) = _
  simp only [σ]
  rw [← h.2]
  split_ifs with hx
  · rw [E.U_res j ω ϖ x hx]
  · rfl

theorem Hn_res (i : ℕ) (hi : i ≠ j) : E.table (res j (E.τ j) ω ϖ) i = E.table ω i := by
  simp only [table, res]
  split_ifs with h
  · rw [update_of_ne (fun e => hi (congrArg Fin.val e))]
  · rfl

theorem Hn_res_self : E.table (res j (E.τ j) ω ϖ) j = ov (E.τ j ω) ϖ := by rw [Hn_fin]; simp [res]

theorem hist_res : ∀ i ≤ (j : ℕ), E.log (res j (E.τ j) ω ϖ) i = E.log ω i
  | 0, _ => rfl
  | i + 1, h => by simp only [log, hist_res i (by omega), E.st_res, E.Hn_res j ω ϖ i (by omega)]

theorem Vc_res : ∀ i ≤ (j : ℕ), E.past i (res j (E.τ j) ω ϖ) = E.past i ω
  | 0, _ => by simp only [past, E.st_res]; rfl
  | i + 1, h => by
    have hL : E.probe i (res j (E.τ j) ω ϖ) = E.probe i ω := by
      funext p; simp only [probe, points, E.hist_res j ω ϖ i (by omega), E.st_res, E.Hn_res j ω ϖ i (by omega)]; rfl
    simp only [past, Vc_res i (by omega), hL, seed, out, view, E.hist_res j ω ϖ i (by omega), E.st_res,
      E.Hn_res j ω ϖ i (by omega)]; rfl

theorem L_res : E.probe j (res j (E.τ j) ω ϖ) = E.probe j ω := by
  have hrd : ∀ i ∈ ω.1.2.1, E.points (res j (E.τ j) ω ϖ) j i = E.points ω j i := fun i hi => by
    simp only [points, E.hist_res j ω ϖ j le_rfl, E.st_res, E.Hn_res_self]
    refine (congr_tree _ _ _ fun p hp => ?_).2.symm
    rw [E.ov_eq j ω ϖ p fun h => (E.τ_none j ω p h).1 i hi hp, Hn_fin]
  funext p
  have hiff : (∃ i ∈ (res j (E.τ j) ω ϖ).1.2.1, p ∈ E.points (res j (E.τ j) ω ϖ) j i) ↔ ∃ i ∈ ω.1.2.1, p ∈ E.points ω j i :=
    ⟨fun ⟨i, hi, hp⟩ => ⟨i, hi, hrd i hi ▸ hp⟩, fun ⟨i, hi, hp⟩ => ⟨i, hi, (hrd i hi).symm ▸ hp⟩⟩
  simp only [probe, hiff]
  split_ifs with h
  · obtain ⟨i, hi, hp⟩ := h
    rw [E.Hn_res_self, E.ov_eq j ω ϖ p fun h => (E.τ_none j ω p h).1 i hi hp, Hn_fin]
  · rfl

theorem τ_res : E.τ j (res j (E.τ j) ω ϖ) = E.τ j ω := by simp only [τ, E.sigma_res, E.L_res]
end res

end Scheme

end LowerBounds.Seeds.Stock
