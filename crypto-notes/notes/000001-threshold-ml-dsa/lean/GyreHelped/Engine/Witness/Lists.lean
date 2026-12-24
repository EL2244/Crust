import GyreHelped.Engine.Witness.Paths
import GyreHelped.Engine.Witness.Forms
import GyreHelped.Engine.Proof.Deal.Points
/-! # Controls for lists: the fit, the count, the echoes that follow a list, and the count of honest helpers

A helper accepts a list on `M` entries, its own as it sent it, and the fit of each column (`Opens`), and the next echo compares the
views. `GyreHelped.Engine.Witness.OwnPoint` removes the test of the own entry. This file removes others, on the same small batch,
which shows one product `x y + l`. In the first three controls the batch passes with any lanes for that show, at all coins off the
fold's three nodes, since every opened polynomial can be made zero at every lane.

* **No fit** (`no_fit`). With `κ` corrupt helpers, their entries set the lanes of the polynomial through all `M` entries, and every honest
  entry stays true. All honest helpers pass on one view.
* **Helpers left out of a list** (`short_count`). Let a list hold the entries of the corrupt helpers and of `h` honest ones, more than `D₀`
  in all, and let a helper that is left out go on with no entry to test. All honest helpers pass on one view. If each helper must find
  its own entry, the count adds nothing on one view (`own_listed_true`).
* **No echo after the last opening** (`last_echo`). With `h ≥ 1`, the views agree up to the last list, and each helper is given a last list
  of its own that passes all three tests there.
* **Lists alone do not bind the test of form** (`form_split`). Each helper can be given combinations of its own that pass its tests and
  the lane test, whatever was dealt, so some echo must follow.
* **No fit in the test of form** (`misfit_passes_lanes`). A dealing that fits no polynomial of degree `h` passes the lane test.
* **Too few honest helpers** (`few_honest`). With at most `d` honest helpers, a list at degree `d` opens at any value at 0, with all honest
  entries true. At `M = 2h` this holds for the sealed lists (`small_committee`).

The twins are `OwnPoint.lists_true` and `OwnPoint.with_own_point` (one view, and all three tests, give true lists and a true result),
`Luck.echoBound_sign` (an echo passes on one view alone), `Key.formSound` and `sealed_unique`. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Lists
open Classical Finset Function Common Polynomial OwnPoint Paths

variable {p : Setup} {M : ℕ}

/-! ## Polynomials through some helpers' points that are zero at the lanes -/

/-- The polynomial through the values `y` at the helpers `J` that is zero at the first `m` lanes. -/
def zeroAt (J : Finset (Fin M)) (m : ℕ) (y : Fin M → Fq) : Fq[X] :=
  Lagrange.interpolate (J.disjSum (univ : Finset (Fin m))) (Sum.elim helperPt lanePt) (Sum.elim y 0)
section ZeroAt
variable (hM : M ≤ 1024) {m : ℕ} (hm : m ≤ 1024) (J : Finset (Fin M)) (y : Fin M → Fq)
include hM hm
theorem nodes_inj : Injective (Sum.elim helperPt lanePt : Fin M ⊕ Fin m → Fq) :=
  (Deal.helper_inj hM).sumElim (Deal.lane_inj hm) (Deal.helper_ne_lane hM hm)
theorem zeroAt_natDegree {d : ℕ} (hd : #J + m ≤ d + 1) : (zeroAt J m y).natDegree ≤ d :=
  Deal.natDegree_interpolate_le _ _ (nodes_inj hM hm).injOn _ (by simpa using hd)
theorem zeroAt_helper {a : Fin M} (ha : a ∈ J) : (zeroAt J m y).eval (helperPt a) = y a :=
  Lagrange.eval_interpolate_at_node (s := J.disjSum univ) (i := .inl a) (Sum.elim y 0) (nodes_inj hM hm).injOn (by simpa using ha)
theorem zeroAt_lane (s : Fin m) : (zeroAt J m y).eval (lanePt s) = 0 :=
  Lagrange.eval_interpolate_at_node (s := J.disjSum univ) (i := .inr s) (Sum.elim y 0) (nodes_inj hM hm).injOn (by simp)
end ZeroAt

/-- The lists of all helpers' points of the polynomials `ps`. -/
def pointsOf (M : ℕ) (ps : List Fq[X]) : Fin M → List Fq := fun a => ps.map (·.eval (helperPt a))
theorem getD_pointsOf (ps : List Fq[X]) (a : Fin M) (i : ℕ) : (pointsOf M ps a).getD i 0 = (ps.getD i 0).eval (helperPt a) := by
  simp only [pointsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ps[i]? <;> simp
theorem polysOf_pointsOf (hM : M ≤ 1024) {ps : List Fq[X]} (h : ∀ P ∈ ps, P.natDegree < M) :
    polysOf M ps.length (pointsOf M ps) = ps := by
  refine List.ext_getElem (by simp [polysOf]) fun i _ hi => ?_
  have hd := h _ (List.getElem_mem hi)
  simp only [polysOf, List.getElem_map, List.getElem_range, getD_pointsOf, List.getD_eq_getElem _ _ hi]
  exact Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Deal.helper_inj hM) (fun c => Luck.pts_eval (Deal.helper_inj hM) _ c)
    (by rw [Fintype.card_fin]; exact max_lt (Luck.pts_natDegree_lt (by omega) _) hd)
/-- A helper accepts the points of polynomials that fit the listed degrees and take its own values. -/
theorem reads_map (hM : p.M ≤ 1024) (j : Fin p.M) {β : Type} (l : List β) (P : β → Fq[X]) (y : β → Fq) (d : β → ℕ)
    (h : ∀ b ∈ l, (P b).natDegree ≤ d b ∧ d b < p.M ∧ (P b).eval (helperPt j) = y b) :
    Reads (Opens j) (l.map fun b => (y b, d b)) (l.map P) := by
  refine ⟨pointsOf p.M (l.map P), ⟨fun a => by simp [pointsOf], ?_, fun i hi => ⟨(l.map P).getD i 0, ?_, fun a _ => ?_⟩⟩, ?_⟩
  · simp only [pointsOf, List.map_map]
    exact List.map_congr_left fun b hb => (h b hb).2.2
  · have hi' : i < l.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_map]
    exact (h _ (List.getElem_mem hi')).1
  · exact (getD_pointsOf _ a i).symm
  · rw [show (l.map fun b => (y b, d b)).length = (l.map P).length by simp, polysOf_pointsOf hM]
    intro Q hQ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hQ
    exact (h b hb).1.trans_lt (h b hb).2.1

theorem Ok.sizes (hp : p.Ok) : p.M ≤ 1024 ∧ p.κ ≤ 1024 ∧ 1 ≤ p.κ ∧ p.D₀ + 1 = p.h + p.κ ∧ 2 * p.D₀ < p.M := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hp
  unfold Geometry.D₀ at *
  omega

/-- All helpers at once run the small batch, and each helper's plan is its coordinate. If every honest helper's test accepts the
polynomials through the values of the helpers `J₀` that are zero at the lanes, all of them pass on one view. -/
theorem common_view (hp : p.Ok) (J₀ : Finset (Fin p.M)) (test : Fin p.M → List (Fq × ℕ) → List Fq[X] → Prop)
    (htest : ∀ j, j ∉ p.Ch → ∀ w : List ((Fin p.M → Fq) × ℕ), (∀ x ∈ w, x.2 = p.D₀) →
      test j (w.map fun x => (x.1 j, x.2)) (w.map fun x => zeroAt J₀ p.κ x.1))
    (τ τ' : Fin p.M → ℕ → Fq) : ∃ ps₀ ps₁, ∀ (o : Fin p.κ → Fq) (γ ρ δ : Ext Fq), ¬ IsNode 0 3 ρ → ∃ qs, ∀ j, j ∉ p.Ch →
      Goes (test j) (atHelper p j (τ j) (τ' j)) (toLast [o] ps₀ γ (List.replicate 32 0) ps₁ ρ δ ++ [.listed qs, .echoed]) [o] := by
  obtain ⟨hM, hκ, -⟩ := Ok.sizes hp
  let ps (i : ℕ) : List Fq[X] := (coinList p.toGeometry (fun i j => τ' j i) i).map fun x => zeroAt J₀ p.κ x.1
  refine ⟨ps 0, ps (coinShares p.κ + 32 + 32), fun o γ ρ δ hρ => ?_⟩
  obtain ⟨qs, h⟩ := small_passes (g := p.toGeometry) (pub := atHelpers p.M p.κ)
    (ok := fun w ps => (∀ x ∈ w, x.2 = p.D₀) ∧ ps = w.map fun x => zeroAt J₀ p.κ x.1) (fun i j => τ j i) (fun i j => τ' j i)
    ps (fun i => by simp [ps, coinList])
    (fun i => ⟨by simp [coinList], rfl⟩) (fun v hv => ⟨_, by simp, ⟨hv, rfl⟩, fun P hP s => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hP
      exact zeroAt_lane hM hκ _ _ s⟩) o γ δ hρ
  have e : ∀ j, atHelper p j (τ j) (τ' j) = (small p.toGeometry (atHelpers p.M p.κ) (fun i j => τ j i) fun i j => τ' j i).map
      (LinearMap.proj j : (Fin p.M → Fq) →ₗ[Fq] Fq) id := fun j => by
    rw [OwnPoint.small_map, show LinearMap.proj j ∘ₗ atHelpers p.M p.κ = pubAt j from LinearMap.ext fun _ => rfl]
    exact congrArg₂ (small p.toGeometry (pubAt j)) rfl rfl
  refine ⟨qs, fun j hj => ?_⟩
  rw [e j]
  exact goes_map _ (fun v ps hv => by rw [hv.2]; exact htest j hj v hv.1) h

/-! ## No fit -/

/-- The test of a list without the fit: `M` lists of the right length, the helper's own as it sent it. -/
def OpensNoFit (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : Prop :=
  (∀ a, (Ls a).length = v.length) ∧ Ls j = v.map (·.1)
theorem opens_iff_fit (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : Opens j v Ls ↔
    OpensNoFit j v Ls ∧ ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (Ls a).getD i 0 := and_assoc.symm

/-- **No fit.** With at least `κ` corrupt helpers, whatever the helpers hold, every honest helper accepts each list of one view and
passes with any lanes `o`. -/
theorem no_fit (hp : p.Ok) (hc : p.κ ≤ #p.Ch) (τ τ' : Fin p.M → ℕ → Fq) : ∃ ps₀ ps₁, ∀ (o : Fin p.κ → Fq) (γ ρ δ : Ext Fq),
    ¬ IsNode 0 3 ρ → ∃ qs, ∀ j, j ∉ p.Ch → Goes (Reads (OpensNoFit j)) (atHelper p j (τ j) (τ' j))
      (toLast [o] ps₀ γ (List.replicate 32 0) ps₁ ρ δ ++ [.listed qs, .echoed]) [o] := by
  obtain ⟨hM, hκ, h1, -, h2⟩ := Ok.sizes hp
  have hh : #p.honest + p.κ ≤ p.M - 1 + 1 := by
    have := card_sdiff_add_card_eq_card (subset_univ p.Ch)
    rw [card_univ, Fintype.card_fin] at this
    unfold Setup.honest; omega
  refine common_view hp p.honest _ (fun j hj w _ => ⟨pointsOf p.M (w.map fun x => zeroAt p.honest p.κ x.1),
    ⟨fun a => by simp [pointsOf], ?_⟩, ?_⟩) τ τ'
  · simp only [pointsOf, List.map_map]
    exact List.map_congr_left fun x _ => zeroAt_helper hM hκ _ _ (Setup.mem_honest.2 hj)
  · rw [show (w.map fun x => (x.1 j, x.2)).length = (w.map fun x => zeroAt p.honest p.κ x.1).length by simp, polysOf_pointsOf hM]
    intro P hP
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hP
    exact (zeroAt_natDegree hM hκ _ _ hh).trans_lt (by omega)

/-! ## No count -/

/-- The test of a list that holds the entries of the helpers `J` alone: their lengths, the helper's own if it is listed, and the fit
on `J`. -/
def OpensOn (J : Finset (Fin p.M)) (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : Prop :=
  (∀ a ∈ J, (Ls a).length = v.length) ∧ (j ∈ J → Ls j = v.map (·.1)) ∧
    ∀ i < v.length, FitsOn J (v.getD i (0, 0)).2 fun a => (Ls a).getD i 0
/-- On all `M` helpers it is the game's test. -/
theorem opensOn_univ (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : OpensOn univ j v Ls ↔ Opens j v Ls := by
  simp [OpensOn, Opens]
/-- The polynomials that a helper reads through the listed entries. -/
def ReadsOn (J : Finset (Fin p.M)) (j : Fin p.M) (v : List (Fq × ℕ)) (ps : List Fq[X]) : Prop :=
  ∃ Ls, OpensOn J j v Ls ∧ ps = (List.range v.length).map fun i => Lagrange.interpolate J helperPt fun a => (Ls a).getD i 0

/-- **Helpers left out.** With at least `κ` corrupt helpers, let the lists hold the entries of these and of `h` honest helpers, more
than `D₀` in all. Every honest helper, listed or not, accepts each list of one view and passes with any lanes `o`. -/
theorem short_count (hp : p.Ok) (hc : p.κ ≤ #p.Ch) : ∃ J : Finset (Fin p.M), p.Ch ⊆ J ∧ #(J \ p.Ch) = p.h ∧ p.D₀ < #J ∧
    ∀ (τ τ' : Fin p.M → ℕ → Fq), ∃ ps₀ ps₁, ∀ (o : Fin p.κ → Fq) (γ ρ δ : Ext Fq), ¬ IsNode 0 3 ρ → ∃ qs, ∀ j, j ∉ p.Ch →
      Goes (ReadsOn J j) (atHelper p j (τ j) (τ' j))
        (toLast [o] ps₀ γ (List.replicate 32 0) ps₁ ρ δ ++ [.listed qs, .echoed]) [o] := by
  obtain ⟨hM, hκ, h1, h3, h2⟩ := Ok.sizes hp
  obtain ⟨J₀, hJ, hcard⟩ := exists_subset_card_eq hp.h_lt_honest.le
  have hd : Disjoint p.Ch J₀ := disjoint_left.2 fun a ha hb => Setup.mem_honest.1 (hJ hb) ha
  have hlt : p.D₀ < #(p.Ch ∪ J₀) := by rw [card_union_of_disjoint hd]; omega
  have hdeg : ∀ y, (zeroAt J₀ p.κ y).natDegree ≤ p.D₀ := fun y => zeroAt_natDegree hM hκ _ _ (by omega)
  refine ⟨p.Ch ∪ J₀, subset_union_left, by rw [union_sdiff_cancel_left hd, hcard], hlt, fun τ τ' => common_view hp J₀ _
    (fun j hj w hw => ⟨pointsOf p.M (w.map fun x => zeroAt J₀ p.κ x.1),
      ⟨fun a _ => by simp [pointsOf], fun hj' => ?_, fun i hi => ?_⟩, ?_⟩) τ τ'⟩
  · simp only [pointsOf, List.map_map]
    exact List.map_congr_left fun x _ => zeroAt_helper hM hκ _ _ ((mem_union.1 hj').resolve_left hj)
  · have hi' : i < w.length := by simpa using hi
    refine ⟨_, ?_, fun a _ => (getD_pointsOf _ a i).symm⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_map]
    exact (hw _ (List.getElem_mem hi')).symm ▸ hdeg _
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < w.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, getD_pointsOf, List.getD_eq_getElem _ _ hi]
    exact (Deal.interpolate_eval_self _ _ (Deal.helper_inj hM).injOn _ (Deal.degree_lt_of_natDegree_le (hdeg _) hlt)).symm

/-- **With its own entry, a helper needs no count.** If each honest helper finds its own entry among more than `D₀` entries that fit,
and all read the same polynomials, these are the true ones, even if each helper was shown the entries of other helpers. -/
theorem own_listed_true (hp : p.Ok) (J : Fin p.M → Finset (Fin p.M)) (hJ : ∀ b, b ∉ p.Ch → b ∈ J b ∧ p.D₀ < #(J b))
    {w : List (Fq[X] × ℕ)} (hw : ∀ e ∈ w, e.1.natDegree ≤ p.D₀ ∧ e.2 = p.D₀) {ps : List Fq[X]}
    (h : ∀ b, b ∉ p.Ch → ReadsOn (J b) b (w.map (Prod.map (evalAt (helperPt b)) id)) ps) : ps = w.map (·.1) := by
  have hM : p.M ≤ 1024 := hp.1.2.2.2
  obtain ⟨b₀, hb₀⟩ := Luck.honest_exists hp
  have hlen : ps.length = w.length := by
    obtain ⟨Ls, -, e⟩ := h b₀ hb₀
    simp [e]
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < w.length := by omega
  have key : ∀ b, b ∉ p.Ch → (ps[i]).natDegree ≤ p.D₀ ∧ (ps[i]).eval (helperPt b) = (w[i]).1.eval (helperPt b) := by
    intro b hb
    obtain ⟨Ls, ⟨-, hown, hfit⟩, e⟩ := h b hb
    obtain ⟨P, hP, hPv⟩ := hfit i (by simpa using hi)
    have hd : P.natDegree ≤ p.D₀ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at hP
      exact (hw _ (List.getElem_mem hi)).2 ▸ hP
    have e1 : ps[i] = P := by
      subst e
      simp only [List.getElem_map, List.getElem_range]
      exact Deal.interpolate_eq_of_agree _ _ (Deal.helper_inj hM).injOn P (Deal.degree_lt_of_natDegree_le hd (hJ b hb).2)
        fun a ha => (hPv a ha).symm
    refine ⟨e1 ▸ hd, ?_⟩
    rw [e1, hPv b (hJ b hb).1]
    dsimp only
    rw [hown (hJ b hb).1]
    simp [List.getD_eq_getElem?_getD, hi, evalAt]
  simp only [List.getElem_map]
  exact sealed_unique hM p.honest hp.D₀_lt_honest (hw _ (List.getElem_mem hi)).1 (key b₀ hb₀).1
    fun b hb => (key b (Setup.mem_honest.1 hb)).2

/-! ## No echo after the last opening -/

/-- **No echo after the last opening.** Let `h ≥ 1`, and let the check's sharings fit degree `D₀`. There is one view up to the last
list, after which each helper accepts a last list of its own by the game's test and stands before the last echo with any lanes `o`.
So a helper that took that echo untested, the last input here, would pass. No corrupt helper is needed. -/
theorem last_echo (hp : p.Ok) (hh : 1 ≤ p.h) (τ : Fin p.M → ℕ → Fq) {τ' : ℕ → Fq[X]} (h' : ∀ i, (τ' i).natDegree ≤ p.D₀) :
    ∃ ps₀ ps₁, ∀ (o : Fin p.κ → Fq) (γ ρ δ : Ext Fq), ¬ IsNode 0 3 ρ → ∀ j, ∃ qs,
      Goes (Reads (Opens j)) (atHelper p j (τ j) fun i => (τ' i).eval (helperPt j))
        (toLast [o] ps₀ γ (List.replicate 32 0) ps₁ ρ δ ++ [.listed qs, .echoed]) [o] := by
  obtain ⟨hM, hκ, h1, h3, h2⟩ := Ok.sizes hp
  refine ⟨_, _, fun o γ ρ δ hρ j => small_passes (g := p.toGeometry) _ _ (fun i => (List.range (coinShares p.κ)).map fun k => τ' (i + k))
    (fun i => by simp) (fun i => reads_map hM j _ _ _ _ fun k _ => ⟨h' _, by omega, rfl⟩) (fun v hv => ?_) o γ δ hρ⟩
  refine ⟨v.map fun x => zeroAt {j} p.κ fun _ => x.1, by simp, ?_, fun P hP s => ?_⟩
  · have := reads_map hM j v (fun x => zeroAt {j} p.κ fun _ => x.1) (·.1) (·.2) fun x hx =>
      ⟨(hv x hx).symm ▸ zeroAt_natDegree hM hκ _ _ (by simp; omega), (hv x hx).symm ▸ (by omega : p.D₀ < p.M),
        zeroAt_helper hM hκ _ _ (mem_singleton_self j)⟩
    simpa using this
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hP
    exact zeroAt_lane hM hκ _ _ s

/-! ## The test of form -/

/-- **No fit in the test of form.** A share and a level with the same points pass the lane test of a level of one lane, read
through all `M` points, although the points fit no polynomial of degree `h`. -/
theorem misfit_passes_lanes (hM : M ≤ 1024) {h : ℕ} (hh : h + 2 ≤ M) : ∃ x : Fin M → Fq,
    Key.LaneTest [1] (List.replicate 32 (throughPts x)) ∧ ¬ Key.Formed h [1] univ (x, fun _ => x) := by
  refine ⟨Pi.single ⟨M - 1, by omega⟩ 1, fun e he i hi s hs => ?_, fun ⟨P, h1, h2, _⟩ => malformed hM h [] hh ⟨P, h1, h2, by simp⟩⟩
  obtain rfl : i = 0 := by simpa using hi
  obtain rfl : s = 0 := by simpa using hs
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate,
    List.getElem_replicate, Nat.cast_zero, neg_zero]

/-- **Lists alone do not bind the test of form.** Let `h ≥ 1`. Whatever a helper holds of the dealings, after the coin and its echo it accepts a
list of combinations of its own, which passes the game's test of lists and the lane test, and goes on. -/
theorem form_split (hp : p.Ok) (hh : 1 ≤ p.h) (j : Fin p.M) {N ℓ d : ℕ} (F : Key.Forms Fq N p.M ℓ d) (coins : Fin 16 → Fq)
    {α : Type} (k : Plan 1 Fq α) (ps : List Fq[X]) (hps : ps.length = 16) (δ : Ext Fq) :
    ∃ v k' qs, (Key.formPlan p.h p.levels F coins k).run [.listed ps, .coin δ, .echoed] = .list v k' ∧ Reads (Opens j) v qs ∧
      (Plan.list v k').after (.listed qs) = k := by
  obtain ⟨hM, hκ, h1, h3, h2⟩ := Ok.sizes hp
  have hl : ∀ l ∈ p.levels, p.κ ≤ l ∧ l + 2 * p.h ≤ p.M := hp.2.2.2.2.2.2.1
  let P (x : Fq × ℕ) : Fq[X] := zeroAt {j} (x.2 + 1 - p.h) fun _ => x.1
  let G (l : ℕ) (e : Fin 16) : Fq × ℕ := (F.levelComb l δ e, l + p.h - 1)
  let v : List (Fq × ℕ) := (List.ofFn (F.shareComb δ)).map (·, p.h) ++ p.levels.flatMap fun l => List.ofFn (G l)
  have hv : ∀ x ∈ v, p.h ≤ x.2 ∧ x.2 < p.M := fun x hx => by
    simp only [v, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_ofFn] at hx
    rcases hx with ⟨_, -, rfl⟩ | ⟨l, hl', e, rfl⟩
    · exact ⟨le_rfl, by dsimp only; omega⟩
    · have := hl l hl'; dsimp only [G]; omega
  have hz : ∀ x ∈ v, ∀ s < x.2 + 1 - p.h, (P x).eval (-(s : Fq)) = 0 := fun x hx s hs =>
    zeroAt_lane hM (by have := hv x hx; omega) _ _ (⟨s, hs⟩ : Fin (x.2 + 1 - p.h))
  have hget : ∀ i < v.length, (v.map P).getD i 0 = P (v.getD i (0, 0)) ∧ v.getD i (0, 0) ∈ v := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
    exact ⟨rfl, List.getElem_mem hi⟩
  have hlen : v.length = 16 + 16 * p.levels.length := by simp only [v, List.length_append, length_flatMap_ofFn]; simp
  refine ⟨v, fun qs => if Key.LaneTest p.levels qs then k else .stop, v.map P, ?_, ?_, ?_⟩
  · simp only [Key.formPlan, Plan.run_cons, Plan.after_list_listed, List.length_ofFn, hps, if_true,
      Plan.after_coin_coin, Plan.after_echo_echoed, Plan.run_nil, v, G, List.map_ofFn]
    rfl
  · have := reads_map hM j v P (·.1) (·.2) fun x hx => by
      have := hv x hx
      exact ⟨zeroAt_natDegree hM (by omega) _ _ (by simp; omega), this.2, zeroAt_helper hM (by omega) _ _ (mem_singleton_self j)⟩
    simpa using this
  · rw [Plan.after_list_listed, if_pos (by simp), if_pos]
    intro e he i hi s hs
    obtain ⟨e1, m1⟩ := hget (16 + 16 * i + e) (by omega)
    obtain ⟨e2, m2⟩ := hget e (by omega)
    have d1 : (v.getD (16 + 16 * i + e) (0, 0)).2 = p.levels.getD i 0 + p.h - 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD]
      have := getD_flatMap_ofFn G (0, 0) ⟨e, he⟩ p.levels i hi
      simp only [List.length_map, List.length_ofFn, show 16 + 16 * i + e - 16 = 16 * i + e by omega]
      rw [this, List.getD_eq_getElem _ _ hi]
    rw [e1, e2, hz _ m1 s (by omega)]
    have := hz _ m2 0 (by have := hv _ m2; omega)
    simpa using this.symm

/-! ## Too few honest helpers -/

/-- **Too few honest helpers.** If at most `d` of the `M > d` helpers are honest, a list at degree `d` opens at any value `y` at 0, with
each honest entry true and each honest helper's test passed. -/
theorem few_honest (hM : p.M ≤ 1024) {d : ℕ} (hh : d < p.M) (hfew : #p.honest ≤ d) (v : Fin p.M → Fq) (y : Fq) :
    ∃ Ls : Fin p.M → List Fq, (∀ a, a ∉ p.Ch → Ls a = [v a] ∧ Opens a [(v a, d)] Ls) ∧
      Key.atZero 1 (polysOf p.M 1 Ls) 0 = y := by
  let Q : Fq[X] := zeroAt p.honest 1 (fun a => v a - y) + C y
  have hQ : Q.natDegree ≤ d := (natDegree_add_le _ _).trans (max_le (zeroAt_natDegree hM (by omega) _ _ (by omega)) (by simp))
  have hv : ∀ a, a ∉ p.Ch → Q.eval (helperPt a) = v a := fun a ha => by
    simp [Q, zeroAt_helper hM (show 1 ≤ 1024 by omega) _ _ (Setup.mem_honest.2 ha)]
  refine ⟨pointsOf p.M [Q], fun a ha => ⟨by simp [pointsOf, hv a ha], fun _ => rfl, by simp [pointsOf, hv a ha], fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by simpa using hi
    exact ⟨Q, hQ, fun _ _ => rfl⟩
  · have e := polysOf_pointsOf (ps := [Q]) hM (by simp; omega)
    have z := zeroAt_lane hM (show 1 ≤ 1024 by omega) p.honest (fun a => v a - y) 0
    rw [List.length_singleton] at e
    simp only [lanePt, Fin.val_zero, Nat.cast_zero, neg_zero] at z
    simp [Key.atZero, e, Q, z]
/-- **A committee of `2h` helpers.** With `h` of them corrupt, a list at degree `h` opens at any value, with all honest entries true. -/
theorem small_committee (hM : p.M ≤ 1024) (h1 : 1 ≤ p.h) (h2 : p.M = 2 * p.h) (hc : #p.Ch = p.h) (v : Fin p.M → Fq) (y : Fq) :
    ∃ Ls : Fin p.M → List Fq, (∀ a, a ∉ p.Ch → Ls a = [v a] ∧ Opens a [(v a, p.h)] Ls) ∧
      Key.atZero 1 (polysOf p.M 1 Ls) 0 = y := by
  have := card_sdiff_add_card_eq_card (subset_univ p.Ch)
  rw [card_univ, Fintype.card_fin] at this
  exact few_honest hM (by omega) (by unfold Setup.honest; omega) v y
end GyreHelped.Engine.Witness.Lists
