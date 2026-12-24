import ExactSeeds.Robust.Witness.PointsWeightsFolds
import ExactSeeds.Robust.Witness.PointsUnrevealedMet
/-! # The controls on weights, for audits that fold, at the sizes of the design -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Shares (Rg Seat Place Product Wire)
open Proof.Checks (Same)
open SeedEngine (Meets)
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

section Replies
variable (l l' : (c : Rg) → Fin G.deep → Fin 14 → G.K c) (o o' : (c : Rg) → G.Sl → G.K c)
/-- What a party holds on an attempt, with the replies `l` at the levels and `o` at Open. -/
def refold (s : G.Seen) : G.Seen :=
  { s with got := fun | .plain c y => s.got (.plain c y) | .level _ c i m => l c i m | .opened _ c n => o c n }
/-- The test with these replies. -/
def refolded (x : G.Test) : G.Test := { x with seen := fun i => refold l o (x.seen i) }
theorem row_refold (A : Mat) (s : G.Seen) (h c y n) : (refold l o s).row A h c y n = s.row A h c y n := by
  cases c <;> cases y <;> rfl
variable {l l'} in
theorem refolded_same (x : G.Test) {m : ℕ} (h : ∀ i : Fin G.deep, i.val < m → l c i = l' c i) : Same c m m (refolded l o x) (refolded l' o' x) :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl, fun i j k => congrFun (h i k) j⟩
/-- True replies at the levels and at Open occur on each test, with the same rows. -/
theorem answers_exist (A : Mat) (d : Dealt G) (t : G.Streams) (x : G.Test) : ∃ l o, ∀ c ≠ .long, Answers c A d t (refolded l o x) := by
  let F (l : (c : Rg) → Fin G.deep → Fin 14 → G.K c) (c i m) : G.K c := levelValue c A d t (refolded l 0 x) i m
  have step (l l' o c) (n : c ≠ .long) (i : Fin G.deep) (h : ∀ j : Fin G.deep, j.val < i → l c j = l' c j) (m) :
      F l c i m = levelValue c A d t (refolded l' o x) i m := by
    simp only [F, levelValue, (refolded_same 0 o x h).folded A _ n le_rfl le_rfl]
    rfl
  have fix (k : ℕ) (c) (n : c ≠ .long) (i : Fin G.deep) (h : i.val < k) : F^[k] 0 c i = F^[k + 1] 0 c i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply' F (k + 1)]
      exact funext (step _ _ 0 c n i fun j hj => ih j (by omega))
  refine ⟨F^[G.deep] 0, fun c n => ((refolded (F^[G.deep] 0) 0 x).folded A (d.flat t) c (x.blocks c).length).X n 0, fun c n =>
    ⟨fun i m => ?_, fun s => ?_⟩⟩
  · refine (congrFun (fix _ c n i i.2) m).trans ?_
    rw [iterate_succ_apply']
    exact step _ _ _ c n i (fun _ _ => rfl) m
  · exact congrArg (·.X s 0) ((refolded_same 0 _ x fun _ _ => rfl).folded A _ n le_rfl le_rfl)
end Replies

variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (y : Closed G) (ys : List (Closed G)) (g : G.Dg × G.Coins)
  (w : (c : Rg) → G.Wt c)
/-- A view of the audit in the round of its commit, with the weights `w` and the replies `l` and `o` at its levels and at Open. -/
def atCommit (l : (c : Rg) → Fin G.deep → Fin 14 → G.K c) (o : (c : Rg) → G.Sl → G.K c) : G.Sight :=
  { auditing t₀ y ys g with view := [.tick], seen := fun a => refold l o { (auditing t₀ y ys g).seen a with wt := w } }
/-- There are true replies at the levels and at Open after which the audit, which folds on bits, sends the commit of its tally, and in each ring the
tested wires are zero and the entries add up to zero. -/
def FoldedPasses : Prop := ∃ l o, let u := atCommit t₀ y ys g w l o
  u.check t₀ = some (u.test .first 0) ∧ (u.test .first 0).Folds .two ∧ (∀ c ≠ .long, Answers c A d t (u.test .first 0)) ∧
    ∀ c, Passes A d t u (u.test .first 0) c
variable {A d t y ys w}
theorem folded_passes (F : Folding G) (lo : 2 * Γ.f < #y.1.req.O) (hi : #y.1.req.O ≤ 3 * Γ.f) {x} (m : y.1.Left .two x) {e : Errors Γ .two}
    (h : Erred A d t (y :: ys) (inRing e)) (z : weighed .two (w .two) e = 0) : FoldedPasses A t₀ d t y ys g w := by
  let x₀ : G.Test := { firstTest t₀ y ys g with seen := fun i => { (firstTest t₀ y ys g).seen i with wt := w } }
  obtain ⟨l, o, a⟩ := answers_exist A d t x₀
  have r (c) : Rows A d t (refolded l o x₀) c (inRing e c) := ⟨fun i p q =>
    (sum_congr rfl fun _ _ => (row_refold ..).trans (row_weights ..)).trans ((h.rows g c).under i p q), (h.rows (t₀ := t₀) g c).off⟩
  have fo : (refolded l o x₀).folds := (Bool.not_eq_true' _).mpr (decide_eq_false (Nat.not_le.2 (Nat.lt_succ_of_le hi)))
  refine ⟨l, o, rfl, ⟨fo, nofun, 0, x, _, rfl, m⟩, a, fun c => ?_⟩
  by_cases f : (refolded l o x₀).Folds c
  · exact cancel_folds F (shaped_test (atCommit t₀ y ys g w l o) .first 0) f lo (r c) (inRing_cancels z c) (a c f.2.1)
  have low : c = .long ∨ ¬ (refolded l o x₀).Uses c := by
    by_contra! k
    exact f ⟨fo, k⟩
  refine passes_of_zero (x := refolded l o x₀) (k := Γ.f) (two_mul Γ.f ▸ lo) (fun i s => (d.spread t).tested_low A _ _ (.inr low) i s) ?_
  rintro (_ | i)
  · have zero : inRing e c = 0 := by
      obtain rfl | k := low
      exacts [Pi.single_eq_of_ne (by decide) _, funext₂ fun i p => (r c).off i p fun q => k ⟨i, p, q⟩]
    rw [(r c).tested f, zero, weighed_zero]
  · simp [Test.tested, f]

/-- The list with the coins `y` at all levels. -/
def coined (y : (c : Rg) → G.K c) (z : Fin 5 → Closed G) (i : Fin 5) : Closed G := ((z i).1, (z i).2.1, { (z i).2.2 with z := fun c _ => y c })

variable {f : ℕ} (one : 1 ≤ f) (few : f ≤ 12)
include one few
/-- **False marks pass an audit that folds, under known weights.** Among `3f + 1` holders with `1 ≤ f ≤ 12` there are an engine at the sizes of the
design that meets all premises, and five attempts of one run among `2f + 1` that closed at marks, whose list a party may accept and whose coins meet no node. For all weights
there are errors on marks, not all zero, and for all values and streams there are replies with these errors and a view under these weights
on which the audit passes. -/
theorem known_weights_fold_met : ∃ (G : Engine (holders f)) (z : Fin 5 → Closed G), AtSize G ∧ #(z 0).1.req.O = 2 * f + 1 ∧
    (∀ i, Refused (z i).1 ∧ (z i).2.2.name = (z i).1.name) ∧ (∀ i c m, ¬ Meets (G.node c) ((z i).2.2.z c m)) ∧
    (let l := [0, 1, 2, 3, 4].map fun i => (z i).1; (waiting l).MayAudit l) ∧
    ∀ w : (c : Rg) → G.Wt c, ∃ e : Errors (holders f) .two, e ≠ 0 ∧ (∀ i k b, e i (.top k b) = 0) ∧ ∀ g A t₀ (d : Dealt G) t, ∃ got,
      let l := replied got z
      Erred A d t [l 0, l 1, l 2, l 3, l 4] (inRing e) ∧ FoldedPasses A t₀ d t (l 0) [l 1, l 2, l 3, l 4] g w := by
  obtain ⟨G, e⟩ := atSize few
  obtain ⟨O, -, hO⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := 2 * f + 1) (by simp; omega)
  choose y hy using coin_far e.sized
  refine ⟨G, coined y (atNonce e.admits O), e, hO, fun i => ⟨atNonce_refused e.admits O i, by fin_cases i <;> rfl⟩, fun _ c _ => hy c,
    (atNonce_list e.admits O).1, fun w => ?_⟩
  obtain ⟨δ, ne, top, zero, h⟩ := erred_marks (coined y (atNonce e.admits O)) (fun _ _ => trivial) e.many (w .two)
  refine ⟨δ, ne, top, fun g A t₀ d t => ?_⟩
  obtain ⟨got, er⟩ := h A d t
  exact ⟨got, er, folded_passes t₀ g (folding e.fits.engine) (show 2 * f < #O by omega) (show #O ≤ 3 * f by omega) (x := .top 0 0) trivial er zero⟩
/-- **False marks pass an audit that folds, under one weight.** Take an engine at these sizes that meets all premises, and let all attempts take
the weights of the first. There are two attempts of one run among `2f + 1` that closed at marks, whose list a party may accept and whose coins meet no node. For all weights,
each test slot and all values and streams there are replies with a false mark at this test slot on both attempts, and a view on which the
audit passes. -/
theorem one_weight_fold_met : ∃ (G : Engine (holders f)) (z : Fin 5 → Closed (oneWeight G)), AtSize G ∧ ¬ (oneWeight G).Valid ∧
    Folding (oneWeight G) ∧ #(z 0).1.req.O = 2 * f + 1 ∧ (∀ i, Refused (z i).1 ∧ (z i).2.2.name = (z i).1.name) ∧
    (∀ i c m, ¬ Meets (G.node c) ((z i).2.2.z c m)) ∧
    (let l := [0, 1, 2, 3, 4].map fun i => (z i).1; (waiting l).MayAudit [(z 0).1, (z 1).1]) ∧
    ∀ w g x A t₀ (d : Dealt (oneWeight G)) t, ∃ got, let l := replied got z
      Erred A d t [l 0, l 1] (inRing (twin (c := .two) 0 1 (.mark x) 1)) ∧ rowAt A d t (l 0).2.2 .two (.mark x) = 1 ∧
        rowAt A d t (l 1).2.2 .two (.mark x) = 1 ∧ FoldedPasses A t₀ d t (l 0) [l 1] g w := by
  obtain ⟨G, e⟩ := atSize few
  obtain ⟨O, -, hO⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3 * f + 1)))) (n := 2 * f + 1) (by simp; omega)
  choose y hy using coin_far e.sized
  refine ⟨G, coined (G := oneWeight G) y (atNonce (G := oneWeight G) e.admits O), e, e.oneWeight_invalid, oneWeight_folding e.fits.engine, hO,
    fun i => ⟨atNonce_refused (G := oneWeight G) e.admits O i, by fin_cases i <;> rfl⟩, fun _ c _ => hy c,
    (atNonce_list (G := oneWeight G) e.admits O).2, fun w g x A t₀ d t => ?_⟩
  obtain ⟨got, er, a, b⟩ := erred_twin A d t (coined (G := oneWeight G) y (atNonce (G := oneWeight G) e.admits O)) (x := x) trivial trivial
  exact ⟨got, er, a, b, folded_passes t₀ g (oneWeight_folding e.fits.engine) (show 2 * f < #O by omega) (show #O ≤ 3 * f by omega)
    (x := .top 0 0) trivial er (twin_cancels (G := oneWeight G) (c := .two) (w := w .two) (i := 0) (i' := 1) (x := .mark x) rfl 1)⟩
end ExactSeeds.Robust.Witness.Controls
