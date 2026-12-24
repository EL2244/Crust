import Glaze.Falls.Proof.Blind
import Glaze.Falls.Witness.Rows

/-! # A call of Check meets the premise on claims, and a false claim fails

One group has five lanes. One row holds `Y + ζ` and `ζ'` at ten places, the prover sends `ω = Y + ζ + β ζ' - lin` under the mixed
label, and it opens under a cover of sum zero with the weights `ξ` and `ξ β`. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Witness

open Finset Polynomial Adaptive Falls.Joined Matrix
open scoped Classical

variable {N : ℕ} {F Pair Digit : Type} [Field F] [Fintype Digit] (s : Rows.Setting N F Pair Digit)

/-- The row with the values `x` at the places `e`, and zero at the other places. -/
def placed (h : Function.Injective s.pt) {ι : Type} (e : ι → Fin s.k) (x : ι → F) : degreeLT F s.k :=
  ⟨Lagrange.interpolate univ s.pt (Function.extend e x 0), mem_degreeLT.2 (by
    simpa using Lagrange.degree_interpolate_lt (Function.extend e x 0) (s := univ) h.injOn)⟩

theorem total_placed (h : Function.Injective s.pt) {ι : Type} [Fintype ι] {e : ι → Fin s.k} (he : Function.Injective e)
    (w x : ι → F) : s.total ((placed s h e w).1 * (placed s h e x).1) = ∑ i, w i * x i := by
  simp only [Rows.Setting.total, placed, eval_mul, Lagrange.eval_interpolate_at_node _ h.injOn (mem_univ _)]
  refine (Fintype.sum_of_injective e he _ _ (fun p hp => ?_) fun i => by rw [he.extend_apply, he.extend_apply]).symm
  rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply, zero_mul]

/-- The acts of one call of Check by the prover of `p` (newest first). -/
def check (h : Function.Injective s.pt) (e : Fin 5 ⊕ Fin 5 → Fin s.k) (p : Pair) (Y lin ξ : Fin 5 → F)
    (β : Matrix (Fin 5) (Fin 5) F) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F) :
    List (Act s Unit Unit Unit Unit (Fin 5 → F)) :=
  [.opens p () (fun _ => placed s h e (Sum.elim ξ (ξ ᵥ* β))) L T fun m => ξ ⬝ᵥ (m (.inr ())).getD 0,
    .cover p () 0,
    .pad (.pad (.send (s.prover p) (.inr ()) (Y - lin))),
    .pad (.opens () ((mulVecLin β).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ => Fin 5 → F) ()))),
    .row p () fun π => placed s h e (Sum.elim (Y + π (.inr ())) (π (.inl ())))]

/-- An honest call of Check has a true claim, for each matrix `β`, all weights `ξ` and masks `Y`, if the lasting rows add `-⟨ξ, lin⟩`.
Its send and its opening are taken. -/
theorem check_true (h : Function.Injective s.pt) (e : Fin 5 ⊕ Fin 5 → Fin s.k) (he : Function.Injective e) (p : Pair)
    (Y lin ξ : Fin 5 → F) (β : Matrix (Fin 5) (Fin 5) F) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F) (S : Finset (Fin N))
    (hS : s.prover p ∈ S) (hL : s.total L = -(ξ ⬝ᵥ lin)) :
    TrueClaims (fun _ => S) (check s h e p Y lin ξ β L T) ∧ ∀ t, ∃ a b c d R sums m x y z,
      (replay (real fun _ => S) t (check s h e p Y lin ξ β L T)).map Prod.snd =
        [(a, .opened R sums), (b, x), (.message m, y), (c, z), d] ∧ (s.Fits → s.total R = ξ ⬝ᵥ m) := by
  have key : ∀ u v : Fin 5 → F, s.total ((placed s h e (Sum.elim ξ (ξ ᵥ* β))).1 * (placed s h e (Sum.elim (Y + u) v)).1 + L.1) =
      ξ ⬝ᵥ (Y - lin + β *ᵥ v + u) := fun u v => by
    rw [s.total_add, total_placed s h he, hL, Fintype.sum_sum_type, dotProduct_add, dotProduct_add, dotProduct_sub,
      dotProduct_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, sum_add_distrib, dotProduct]
    ring
  refine ⟨⟨⟨⟨⟨⟨trivial, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun t => ?_⟩, fun t => ?_⟩
  · simp only [rowLeak, List.filterMap_cons, List.filterMap_nil, Act.toRow, Act.toPad]
    simp [Rows.leak, Rows.book, Rows.Book.Takes, claimed, Rows.Book.weights, Rows.Book.weighted,
      replay, sent, Pads.real, Pads.taken, Pads.opening, Pads.padActs, Pads.mix, ZeroSum.real, ZeroSum.book,
      ZeroSum.Book.MaySend, hS, key]
  · simp only [check, replay, real, List.filterMap_cons, List.filterMap_nil, Act.toRow, Act.toPad]
    simp [Rows.real, Rows.book, Rows.Book.Takes, Rows.Book.weights, Rows.Book.weighted,
      Pads.real, Pads.taken, Pads.opening, Pads.padActs, Pads.mix, ZeroSum.real, ZeroSum.book, ZeroSum.Book.MaySend, hS]
    intro hs
    rw [s.total_add, s.cover_total hs, zero_add, key]
    simp

/-- A call of Check and then the fall of its prover meet both premises of the joined claim, if the set has another member. -/
theorem check_falls (h : Function.Injective s.pt) (e : Fin 5 ⊕ Fin 5 → Fin s.k) (he : Function.Injective e) (p : Pair)
    (Y lin ξ : Fin 5 → F) (β : Matrix (Fin 5) (Fin 5) F) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F) (S : Finset (Fin N))
    (hS : s.prover p ∈ S) (hL : s.total L = -(ξ ⬝ᵥ lin)) {i : Fin N} (hi : i ∈ S) (ne : i ≠ s.prover p) :
    let as := .pad (.pad (.corrupt (s.prover p))) :: check s h e p Y lin ξ β L T
    TrueClaims (fun _ => S) as ∧ ∀ _ : Unit ⊕ Unit, ∃ j ∈ S, j ∉ Pads.fallen (as.filterMap Act.toPad) :=
  ⟨⟨(check_true s h e he p Y lin ξ β L T S hS hL).1, fun _ => rfl⟩, fun _ => ⟨i, hi, by
    simp only [check, List.filterMap_cons, List.filterMap_nil, Act.toPad, Pads.fallen]
    simpa using ne⟩⟩

/-- In the ideal system the leaves that this fall shows, with the differences, give the row on the pads that it shows. -/
theorem check_explained [Fintype F] [Fintype Pair] (hs : s.Fits) (h : Function.Injective s.pt) (e : Fin 5 ⊕ Fin 5 → Fin s.k)
    (he : Function.Injective e) (p : Pair) (Y lin ξ : Fin 5 → F) (β : Matrix (Fin 5) (Fin 5) F) (L : degreeLT F (2 * s.k - 1))
    (T : s.Col → F) (S : Finset (Fin N)) (hS : s.prover p ∈ S) (hL : s.total L = -(ξ ⬝ᵥ lin)) {i : Fin N} (hi : i ∈ S)
    (ne : i ≠ s.prover p) (u : Tape s Unit Unit Unit Unit (Fin 5 → F)) :
    ∃ edges leaves a b c d x diff,
      (replay (ideal fun _ => S) u (.pad (.pad (.corrupt (s.prover p))) :: check s h e p Y lin ξ β L T)).map Prod.snd =
        [(.masks edges, .leaves leaves), a, b, c, d, (x, .sent diff)] ∧
      let pad := fun ℓ => ∑ j ∈ S, ((edges ℓ j).1 - (edges ℓ j).2)
      ∀ c, diff c + ∑ y, leaves p (.inl ()) c y =
        (placed s h e (Sum.elim (Y + pad (.inr ())) (pad (.inl ())))).1.eval (s.col c) := by
  obtain ⟨h1, h2⟩ := check_falls s h e he p Y lin ξ β L T S hS hL hi ne
  obtain ⟨φ, hφ⟩ := shift (fun _ => S) hs _ h1 h2
  rw [← φ.apply_symm_apply u, ← hφ]
  simp only [check, replay, real, List.filterMap_cons, List.filterMap_nil, Act.toRow, Act.toPad]
  simp [Rows.real, Rows.book, Rows.Book.Takes, Rows.own, Pads.real, Pads.taken, Pads.opening, Pads.padActs, ZeroSum.real,
    ZeroSum.book, ZeroSum.Book.step, ZeroSum.Book.MaySend, hS, ZeroSum.masksOf, ZeroSum.pad]

/-- While another member has not sent, a call of Check hides the masks: two calls with any masks `Y` and `Y'` give real outputs
with the same distribution. -/
theorem check_hides [Fintype F] [Fintype Pair] (hs : s.Fits) (h : Function.Injective s.pt) (e : Fin 5 ⊕ Fin 5 → Fin s.k)
    (he : Function.Injective e) (p : Pair) (Y Y' lin ξ : Fin 5 → F) (β : Matrix (Fin 5) (Fin 5) F) (L : degreeLT F (2 * s.k - 1))
    (T : s.Col → F) (S : Finset (Fin N)) (hS : s.prover p ∈ S) (hL : s.total L = -(ξ ⬝ᵥ lin)) {i : Fin N} (hi : i ∈ S)
    (ne : i ≠ s.prover p) :
    ∃ φ : Tape s Unit Unit Unit Unit (Fin 5 → F) ≃ Tape s Unit Unit Unit Unit (Fin 5 → F), ∀ t,
      (replay (real fun _ => S) t (check s h e p Y lin ξ β L T)).map Prod.snd =
        (replay (real fun _ => S) (φ t) (check s h e p Y' lin ξ β L T)).map Prod.snd := by
  obtain ⟨φ, hφ⟩ := shift (fun _ => S) hs _ (check_true s h e he p Y lin ξ β L T S hS hL).1 fun _ => ⟨i, hi, notMem_empty _⟩
  obtain ⟨ψ, hψ⟩ := shift (fun _ => S) hs _ (check_true s h e he p Y' lin ξ β L T S hS hL).1 fun _ => ⟨i, hi, notMem_empty _⟩
  refine ⟨φ.trans ψ.symm, fun t => ?_⟩
  rw [hφ, hψ, Equiv.trans_apply, Equiv.apply_symm_apply]
  refine (blind _ ∅ _ _ _ (Subset.refl _) (by simp [check, Act.blank]) ?_).2
  have open' : ¬ ∀ j ∈ S, j = s.prover p := fun hj => ne (hj i hi)
  simp only [check, List.filterMap_cons, List.filterMap_nil, Act.toPad]
  simp [Pads.padActs, Pads.taken, Pads.opening, ZeroSum.leaks, ZeroSum.leak, ZeroSum.book, ZeroSum.Book.step,
    ZeroSum.Book.MaySend, ZeroSum.Book.Closed, hS, open']

/-- At 12 values, `d = 8` and the modulus `2^132 - 10239` the premises of these plays are met: the points fit and differ, ten places
lie in one row, and some lasting part has each sum. -/
theorem check_met (prover : Pair → Fin N) (Δ : Pair → Fin (2 * 12 - 2) ⊕ Fin (8 + 1) → Fin (2 ^ 11)) :
    let s := late 12 8 prover Δ
    s.Fits ∧ Function.Injective s.pt ∧ (∃ e : Fin 5 ⊕ Fin 5 → Fin s.k, Function.Injective e) ∧
      ∀ σ, ∃ L : degreeLT (ZMod Q) (2 * s.k - 1), s.total L = σ := by
  intro s
  obtain ⟨h1, h2, -⟩ := fits_real prover (12, 8) (mem_insert_self _ _) Δ
  exact ⟨h1, fun a b h => Sum.inl_injective (h2 h), ⟨fun x => Fin.castLE (show 5 + 5 ≤ 12 by norm_num) (finSumFinEquiv x),
    (Fin.castLE_injective (show 5 + 5 ≤ 12 by norm_num)).comp finSumFinEquiv.injective⟩,
    fun σ => ⟨⟨s.cover 0 σ, mem_degreeLT.2 (s.cover_degree h1 _ _)⟩, s.cover_total h1 _ _⟩⟩

/-- Control: a claim may hold a value. A party sends `v` under a plain label, commits to its pad and opens it with the claim
"message less `v`". The claim is true, and the sum of the handed polynomial and the message give `v`. -/
theorem claim_shows (hs : s.Fits) (h : Function.Injective s.pt) (e : Unit → Fin s.k) (p : Pair) (v : F) (S : Finset (Fin N))
    (hS : s.prover p ∈ S) :
    let as : List (Act s Unit Unit Unit Unit F) :=
      [.opens p () (fun _ => placed s h e 1) 0 0 fun m => (m (.inl ())).getD 0 - v, .cover p () 0,
        .pad (.pad (.send (s.prover p) (.inl ()) v)), .row p () fun π => placed s h e fun _ => π (.inl ())]
    TrueClaims (fun _ => S) as ∧ ∀ t, ∃ a b c R sums m x,
      (replay (ideal fun _ => S) t as).map Prod.snd = [(a, .opened R sums), b, (.message m, x), c] ∧ m - s.total R = v := by
  intro as
  have key : ∀ u : F, s.total ((placed s h e 1).1 * (placed s h e fun _ => u).1) = u := fun u => by
    rw [total_placed s h (Function.injective_of_subsingleton e)]
    simp
  refine ⟨⟨⟨⟨⟨trivial, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun t => ?_⟩, fun t => ?_⟩
  · simp only [rowLeak, List.filterMap_cons, List.filterMap_nil, Act.toRow, Act.toPad]
    simp [Rows.leak, Rows.book, Rows.Book.Takes, claimed, Rows.Book.weights, Rows.Book.weighted, replay, sent, Pads.real,
      Pads.taken, Pads.padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.MaySend, hS, key]
  · simp only [as, replay, ideal, idealLeak, rowLeak, List.filterMap_cons, List.filterMap_nil, Act.toRow, Act.toPad]
    simp [Rows.leak, Rows.book, Rows.Book.Takes, claimed, Rows.simulator, Rows.drawn, s.cover_total hs, sent, Pads.ideal,
      Pads.read, Pads.taken, Pads.padActs, ZeroSum.ideal, ZeroSum.leak, ZeroSum.simulator, ZeroSum.book, ZeroSum.Book.MaySend, hS]

/-- Control: a false claim. A cover of sum zero opens with no rows and the claim 1. The real polynomial has the sum 0 and the
simulated one the sum 1, on all coins. -/
theorem false_claim {A B Γ : Type} [AddCommGroup Γ] (hs : s.Fits) (S : A ⊕ B → Finset (Fin N)) (p : Pair)
    (t : Tape s Unit Unit A B Γ) :
    let a : Act s Unit Unit A B Γ := .opens p () 0 0 0 fun _ => 1
    (∃ R sums, (real S [.cover p () 0] a t).2 = .opened R sums ∧ s.total R = 0) ∧
      ∃ R sums, (ideal S [.cover p () 0] a t).2 = .opened R sums ∧ s.total R = 1 := by
  intro a
  constructor
  · simp [a, real, Act.toRow, Rows.real, Rows.book, Rows.Book.Takes, Rows.Book.weights, Rows.Book.weighted, s.cover_total hs]
  · simp [a, ideal, idealLeak, rowLeak, claimed, Act.toRow, Rows.leak, Rows.book, Rows.Book.Takes, Rows.simulator, Rows.drawn,
      s.cover_total hs]

end Glaze.Falls.Witness

end
