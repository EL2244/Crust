import Balance
import Hiding
/-! Balance of committed pads (Proposition 6), in the listed, one-digest, tree and star forms. -/
namespace MaskedSum
open Finset

variable {A X Dig Tag : Type*} [Fintype A] [DecidableEq A] {m f : ℕ}

/-- An integer vector modulo 2^64, asset by asset. One asset is the case A = Unit. -/
def wrap (v : A →₀ ℤ) : A → ZMod (2 ^ 64) := fun a => v a

/-- The public data of a transaction with m + 1 parts: the entries of p, the counts, and all masked values but the
last. -/
structure PadTx (A : Type*) (m : ℕ) where
  p : List (A × ℤ)
  N : Fin (m + 1) → ℕ
  z : Fin m → A → ZMod (2 ^ 64)

/-- The masked values, with the last set by validators. -/
noncomputable def PadTx.masked (tx : PadTx A m) : Fin (m + 1) → A → ZMod (2 ^ 64) :=
  Fin.snoc (α := fun _ => A → ZMod (2 ^ 64)) tx.z (wrap (total tx.p) - ∑ i, tx.z i)

structure PadTx.Checks (tx : PadTx A m) (N vmax : ℕ) : Prop where
  range : ∀ e ∈ tx.p, |e.2| ≤ vmax
  count : ∑ i, tx.N i + tx.p.length ≤ N

/-- The witness of a part: its terms, and for each other part j an input (pair, θ, r) of H. -/
structure PadWitness (A X : Type*) (m : ℕ) where
  terms : List (Term A)
  pad : Fin (m + 1) → X

noncomputable def PadWitness.net (w : PadWitness A X m) : A →₀ ℤ := total (w.terms.map Term.entry)

/-- The checks that the relation of part i makes in every form. The function r reads the pad from an input. -/
structure PadRel (r : X → A → ZMod (2 ^ 64)) (vmax : ℕ) (tx : PadTx A m) (i : Fin (m + 1)) (w : PadWitness A X m) :
    Prop where
  count : w.terms.length = tx.N i
  range : ∀ t ∈ w.terms, t.amount ≤ vmax
  masked : tx.masked i = wrap w.net + (∑ j with i < j, r (w.pad j) - ∑ j with j < i, r (w.pad j))

variable {r : X → A → ZMod (2 ^ 64)} {N vmax : ℕ} {tx : PadTx A m} {w : Fin (m + 1) → PadWitness A X m}

theorem pads_cancel (hN : N * vmax < 2 ^ 64) (hc : tx.Checks N vmax) (hr : ∀ i, PadRel r vmax tx i (w i))
    (same : ∀ i j, i ≠ j → (w i).pad j = (w j).pad i) : ∑ i, (w i).net = total tx.p := by
  have h0 : ∑ i, maskOf (fun _ => ()) (fun i j => r ((w i).pad j)) i = 0 := by
    have := (range_maskHom (M := A → ZMod (2 ^ 64)) (fun _ => ()) ⊤).le
      ⟨⟨fun i j => r ((w i).pad j), fun i j h => congrArg r (same i j h)⟩, rfl⟩
    simpa [maskHom] using this () fun _ _ _ _ h => h
  have h1 : ∑ i, tx.masked i = wrap (total tx.p) := by simp [PadTx.masked, Fin.sum_univ_castSucc]
  simp only [(hr _).masked, sum_add_distrib] at h1
  simp only [maskOf, true_and] at h0
  rw [h0, add_zero] at h1
  let l := (List.ofFn fun i => (w i).terms.map Term.entry).flatten ++ tx.p.map fun e => (e.1, -e.2)
  have e : total l = ∑ i, (w i).net - total tx.p := by
    rw [Scheme.total_append, Scheme.total_neg, sub_eq_add_neg]
    simp [total, PadWitness.net, List.map_flatten, List.sum_flatten, List.sum_ofFn, Function.comp_def, -List.ofFn_succ]
  ext a
  have b := abs_sum_lt hN l (by simpa [l, List.sum_ofFn, (hr _).count, -List.ofFn_succ] using hc.count) (fun e he => by
    rcases List.mem_append.1 he with he | he
    · simp only [List.mem_flatten, List.mem_ofFn] at he
      obtain ⟨_, ⟨i, rfl⟩, he⟩ := he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      have := (hr i).range u hu
      simp only [Term.entry]; split_ifs <;> simpa using this
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      simpa using hc.range u hu) a
  change |total l a| < _ at b
  rw [e] at b
  by_contra n
  refine cast_ne_zero (sub_ne_zero.2 n) b ?_
  have := congrFun h1 a
  simp only [wrap, Finset.sum_apply] at this
  simp [Finsupp.finset_sum_apply, this]

/-- The value that the relation adds to the pads is the one that the hiding game masks. -/
theorem wrap_eq (v : A →₀ ℤ) : wrap v = (padCode A).phi () v := by
  ext a
  simp [wrap, Code.phi, padCode, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply, Pi.single_apply]

/-- Completeness: honest parties hold one input x for each pair and publish the masked values of the hiding game. If
their values balance, the checks and all the relations hold. -/
theorem pads_complete (r : X → A → ZMod (2 ^ 64)) {N vmax : ℕ} (x : Sym2 (Fin (m + 1)) → X)
    (terms : Fin (m + 1) → List (Term A)) (p : List (A × ℤ)) (ht : ∀ i, ∀ t ∈ terms i, t.amount ≤ vmax)
    (hp : ∀ e ∈ p, |e.2| ≤ vmax) (hN : ∑ i, (terms i).length + p.length ≤ N) :
    let w : Fin (m + 1) → PadWitness A X m := fun i => ⟨terms i, fun j => x s(i, j)⟩
    let z := fun i => real (fun _ => ()) (padCode A) id (fun i j => r (x s(i, j))) (fun _ => none) (⟨i, (), 0⟩, (w i).net)
    let tx : PadTx A m := ⟨p, fun i => (terms i).length, fun i => z i.castSucc⟩
    ∑ i, (w i).net = total p → tx.Checks N vmax ∧ ∀ i, PadRel r vmax tx i (w i) := by
  intro w z tx hb
  have e : ∀ i, z i = wrap (w i).net + maskOf (fun _ => ()) (fun i j => r (x s(i, j))) i := fun i => by
    rw [wrap_eq, add_comm]; exact congrArg (· + _) (add_zero _)
  have h0 : ∑ i, maskOf (fun _ => ()) (fun i j => r (x s(i, j))) i = 0 := by
    have := (range_maskHom (M := A → ZMod (2 ^ 64)) (fun _ => ()) ⊤).le
      ⟨⟨fun i j => r (x s(i, j)), fun i j _ => by simp only [Sym2.eq_swap]⟩, rfl⟩
    simpa [maskHom] using this () fun _ _ _ _ h => h
  have h1 : ∑ i, z i = wrap (total p) := by simp only [e, sum_add_distrib, h0, add_zero, wrap_eq, ← map_sum, hb]
  refine ⟨⟨hp, hN⟩, fun i => ⟨rfl, ht i, Eq.trans ?_ ((e i).trans (by simp [maskOf, w]))⟩⟩
  rw [Fin.sum_univ_castSucc] at h1
  refine i.lastCases ?_ (fun i => ?_) <;> simp [PadTx.masked, tx, ← h1]

/-- 4097 terms of 51 bits do not wrap. -/
theorem pads_fit : 4097 * (2 ^ 51 - 1) < 2 ^ 64 := by norm_num

variable (H : X → Dig) (P : Parse X Dig Tag f)

/-- The listed form: one digest U for each pair. The values balance over the integers, or two parts open a digest
differently. -/
theorem listed_balance (hN : N * vmax < 2 ^ 64) (hc : tx.Checks N vmax) (hr : ∀ i, PadRel r vmax tx i (w i))
    (U : Sym2 (Fin (m + 1)) → Dig) (hU : ∀ i j, i ≠ j → H ((w i).pad j) = U s(i, j)) :
    ∑ i, (w i).net = total tx.p ∨ ∃ i j, (w i).pad j ≠ (w j).pad i ∧ H ((w i).pad j) = H ((w j).pad i) := by
  refine or_iff_not_imp_right.2 fun n => pads_cancel hN hc hr fun i j h => by_contra fun e => n ⟨i, j, e, ?_⟩
  rw [hU i j h, hU j i h.symm, Sym2.eq_swap]

/-- The one-digest form: part i opens U to L i, and entry reads the digest of a pair from an opening. -/
theorem oneDigest_balance (hN : N * vmax < 2 ^ 64) (hc : tx.Checks N vmax) (hr : ∀ i, PadRel r vmax tx i (w i))
    (U : Dig × Tag) (L : Fin (m + 1) → Forest X) (hL : ∀ i, P.Opens (fun x => some (H x)) (L i) [U])
    (entry : Forest X → Sym2 (Fin (m + 1)) → Dig) (hU : ∀ i j, i ≠ j → H ((w i).pad j) = entry (L i) s(i, j)) :
    ∑ i, (w i).net = total tx.p ∨ (∃ i j, (w i).pad j ≠ (w j).pad i ∧ H ((w i).pad j) = H ((w j).pad i)) ∨
      ∃ i j, Collide (fun x => some (H x)) (L i).inputs (L j).inputs := by
  by_cases e : ∀ i, L i = L 0
  · exact (listed_balance H hN hc hr (entry (L 0)) fun i j h => e i ▸ hU i j h).imp_right .inl
  · obtain ⟨i, n⟩ := not_forall.1 e
    exact .inr (.inr ⟨i, 0, unique_openings P _ _ _ _ _ rfl (hL i) (hL 0) n⟩)

/-- The tree form: each pair has a fixed path from the root U, and both its parts open the nodes on that path. -/
theorem tree_balance (hN : N * vmax < 2 ^ 64) (hc : tx.Checks N vmax) (hr : ∀ i, PadRel r vmax tx i (w i))
    (U : Dig) (path : Sym2 (Fin (m + 1)) → List ℕ) (nodes : Fin (m + 1) → Fin (m + 1) → List X)
    (hU : ∀ i j, i ≠ j → P.Walk (fun x => some (H x)) (path s(i, j)) U (nodes i j) ((w i).pad j)) :
    ∑ i, (w i).net = total tx.p ∨
      ∃ i j, Collide (fun x => some (H x)) ((w i).pad j :: nodes i j) ((w j).pad i :: nodes j i) :=
  or_iff_not_imp_right.2 fun n => pads_cancel hN hc hr fun i j h => by_contra fun e =>
    n ⟨i, j, unique_walks P _ _ U _ _ _ _ (hU i j h) (Sym2.eq_swap ▸ hU j i h.symm) e⟩

omit [Fintype A] [DecidableEq A] in
/-- The star form: part i opens U i to its net value v i, and prover 1 opens every U i and checks the exact sum. -/
theorem star_balance (val : X → A →₀ ℤ) (p v₁ : A →₀ ℤ) (v : Fin m → A →₀ ℤ) (U : Fin m → Dig) (x x' : Fin m → X)
    (hx : ∀ i, H (x i) = U i ∧ val (x i) = v i) (hx' : ∀ i, H (x' i) = U i) (hs : v₁ + ∑ i, val (x' i) = p) :
    v₁ + ∑ i, v i = p ∨ ∃ i, x i ≠ x' i ∧ H (x i) = H (x' i) :=
  or_iff_not_imp_right.2 fun n => hs ▸ congrArg _ (sum_congr rfl fun i _ => by
    rw [← (hx i).2, by_contra fun e : x i ≠ x' i => n ⟨i, e, (hx i).1.trans (hx' i).symm⟩])

#print axioms pads_complete
#print axioms pads_fit
#print axioms listed_balance
#print axioms oneDigest_balance
#print axioms tree_balance
#print axioms star_balance
end MaskedSum
