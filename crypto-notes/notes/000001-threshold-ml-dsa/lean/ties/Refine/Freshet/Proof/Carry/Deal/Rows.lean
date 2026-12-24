import Refine.Freshet.Proof.Carry.Deal.Lots
import Refine.Freshet.Proof.Carry.Rel
import Refine.Freshet.Proof.Carry.Model.Fit
/-! # The rows of a dealing on the model's coins -/
noncomputable section
namespace Refine.Freshet.Whole.Deal
open Common Rust Spec Prepare Prepare.Sharing Classical Function
open Refine.Nilas (label first bodyBytes padBytes drawnVec used)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok lagrange_eval)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Oracle Polynomial Finset

/-- Scores at the first parties carry over to the base. -/
theorem scores_carried {base : Vals} {n len rep N : ℕ} (hn : base.length = n + 1) (hN : n + 1 ≤ N ∧ N ≤ 128) {rows : List Vals}
    (hl : rows.length = n + 1) (hr : ∀ j < n + 1, rows[j]!.length = len + rep) {P : ℕ → Fq[X]} (hP : ∀ k, (P k).natDegree ≤ n)
    (h : ∀ j < n + 1, ∀ k, (rows[j]!)[k]! = (P k).eval base[j]!) {pts : Fin N → Vals} (lp : ∀ m, (pts m).length = len + rep)
    (hp : ∀ m k, (P k).eval ((m.val + 1 : ℕ) : Fq) = (pts m)[k]!) (width : ℕ) (w : Vals) :
    rows.flatMap (maskedScores · width rep w) = base.flatMap fun x =>
      blend ((List.ofFn fun m => maskedScores (pts m) width rep w).take base.length) (lagrange (points (List.range' 1 base.length)) x) 0 rep := by
  have get : ∀ j (hj : j < n + 1), ((List.ofFn pts).take (n + 1))[j]! = pts ⟨j, by omega⟩ := fun j hj => by
    rw [take_get! _ _ _ hj, ofFn_get _ ⟨j, by omega⟩]
  have len' : (points (List.range' 1 (n + 1))).length = n + 1 := by simp [points]
  rw [← Refine.RangeKeys.flatMap_range_get rows, ← Refine.RangeKeys.flatMap_range_get base, hl, hn]
  refine List.flatMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [show (List.ofFn fun m => maskedScores (pts m) width rep w) = (List.ofFn pts).map (maskedScores · width rep w) by rw [List.map_ofFn]; rfl,
    ← List.map_take, ← maskedScores_blend (len := len) (by rw [lagrange_length, len']; simp; omega)
      fun i hi => by rw [lagrange_length, len'] at hi; rw [get i hi, lp]]
  refine congrArg (maskedScores · width rep w) (list_ext! (by rw [blend_length, hr j hj]) fun k hk => ?_)
  rw [h j hj, blend_eval (Refine.RangeKeys.Bridge.small_nodup (List.nodup_range' ..) fun x hx => by
    have := List.mem_range'_1.1 hx; omega) len' (hP k) (hr j hj ▸ hk) fun i hi => ?_]
  rw [get i hi, Nat.zero_add, ← hp, points_get, getElem!_pos _ i (by simpa using hi), List.getElem_range', Nat.one_mul, add_comm]

variable [Lock] {Y : Setting} (T : Y.Table) (κ : Fin Y.U) (l : Party Y)
/-- The rows of d at both bases lie on the polynomials of the model's dealing. -/
structure Rows (g : Group) (d : Dealing) : Prop where
  (lowLen : d.low.length = Y.s.f + 1) (highLen : d.high.length = Y.s.degree + 1)
  (lowRow : ∀ j < Y.s.f + 1, d.low[j]!.length = Y.shape.low g) (highRow : ∀ j < Y.s.degree + 1, d.high[j]!.length = Y.shape.high g)
  (low : ∀ j < Y.s.f + 1, ∀ k, (d.low[j]!)[k]! = (lowPoly T κ l k).eval (g.lowBase (l + 1))[j]!)
  (high : ∀ j < Y.s.degree + 1, ∀ k, (d.high[j]!)[k]! = (highPoly T κ l k).eval (g.highBase (l + 1))[j]!)
variable {T κ l} {g : Group} {d : Dealing}
theorem party_mem (hg : g.s = Y.s) (m : Party Y) : m.val + 1 ∈ g.s.parties := mem_parties.2 ⟨by omega, by rw [hg]; exact m.isLt⟩

theorem rows_streams (ok : Y.Ok) (hg : g.s = Y.s) {v : ℕ → Vals} (hv : ∀ m : Party Y, g.Streams (l + 1) (m + 1) → v (m + 1) = pointsOf T κ l m)
    (D B : Bytes) : let d := (g.followers (l + 1)).foldl (fun d j => d.addStream (v j)) ⟨[lowCoef T κ l 0], .ofFn fun u => highGiven T κ l (.inl u), D, B⟩
    Rows T κ l g d ∧ d.digests = D ∧ d.back = B := by
  have hs : g.s.Ok := hg ▸ ok.size
  obtain ⟨fl, -, -⟩ := followers_facts hs (l + 1)
  obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := ok.size.sizes
  have ll := lowOf_length (g := g) ok hg
  have l0 : (lowCoef T κ l 0).length = Y.shape.low g := ll ..
  have fol : ∀ j < Y.s.f, ∃ m : Party Y, (g.followers (l + 1))[j]! = m.val + 1 ∧ (v (m + 1)).take (Y.shape.low g) = lowTrue T κ m l ∧
      (v (m + 1)).drop (Y.shape.low g) = highTrue T κ m l := fun j hj => by
    have hj : j < g.s.f := hg ▸ hj
    let m : Party Y := ⟨(l + 1 + j) % g.s.n, by rw [hg]; exact Nat.mod_lt _ l.pos⟩
    refine ⟨m, by rw [Group.followers, range_map_get _ hj], ?_⟩
    rw [hv m ((streams_iff hs (party_mem hg l) (party_mem hg m)).2 ⟨j, hj, rfl⟩), pointsOf]
    exact ⟨List.take_left' (ll ..), List.drop_left' (ll ..)⟩
  have later : ∀ (A : List Vals) (f : ℕ → Vals) (j : ℕ), j < Y.s.f → (A ++ (g.followers (l + 1)).map f)[A.length + j]! = f (g.followers (l + 1))[j]! :=
    fun A f j h => by rw [append_get!, if_neg (by omega), Nat.add_sub_cancel_left]; simp [fl, hg, h]
  have lo : ∀ j < Y.s.f + 1, ([lowCoef T κ l 0] ++ (g.followers (l + 1)).map fun j => (v j).take (Y.shape.low g))[j]! = lowCoef T κ l 0 ∧
      (g.lowBase (l + 1))[j]! = 0 ∨ ∃ m : Party Y, ([lowCoef T κ l 0] ++ (g.followers (l + 1)).map fun j => (v j).take (Y.shape.low g))[j]! =
        lowTrue T κ m l ∧ (g.lowBase (l + 1))[j]! = ((m.val + 1 : ℕ) : Fq) := fun j hj => by
    rcases j with _ | j
    · exact .inl ⟨rfl, rfl⟩
    · obtain ⟨m, e, e1, -⟩ := fol j (by omega)
      refine .inr ⟨m, ?_, by rw [Group.lowBase, List.getElem!_cons_succ, points_get, e]⟩
      rw [add_comm j 1, ← e1, ← e]; exact later [_] _ j (by omega)
  have hi : ∀ j < Y.s.degree + 1, let A := (List.ofFn fun u => highGiven T κ l (.inl u)) ++ (g.followers (l + 1)).map fun j => (v j).drop (Y.shape.low g)
      (∃ u : Fin Y.s.slots, A[j]! = highGiven T κ l (.inl u) ∧ (g.highBase (l + 1))[j]! = slot u) ∨
        ∃ m : Party Y, A[j]! = highTrue T κ m l ∧ (g.highBase (l + 1))[j]! = ((m.val + 1 : ℕ) : Fq) := fun j hj => by
    by_cases c : j < Y.s.slots
    · exact .inl ⟨⟨j, c⟩, by rw [append_get!, if_pos (by simpa using c), ofFn_get _ ⟨j, c⟩],
        by rw [Group.highBase, append_get!, slotPoints_length, hg, if_pos c, slotPoints, range_map_get _ c]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      obtain ⟨m, e, -, e2⟩ := fol j (by omega)
      refine .inr ⟨m, ?_, by rw [Group.highBase, append_get!, slotPoints_length, hg, if_neg c, Nat.add_sub_cancel_left, points_get, e]⟩
      rw [← e2, ← e, ← later (List.ofFn fun u => highGiven T κ l (.inl u)) (fun j => (v j).drop (Y.shape.low g)) j (by omega), List.length_ofFn]
  intro d
  have e : d = _ := foldl_addStream _ _ _ Nat.one_pos
  rw [List.getElem!_cons_zero, l0] at e
  rw [e]
  refine ⟨⟨by simp [fl, hg, add_comm], by simp [fl, hg]; omega, fun j hj => ?_, fun j hj => ?_, fun j hj k => ?_, fun j hj k => ?_⟩, rfl, rfl⟩
  · rcases lo j hj with ⟨e, -⟩ | ⟨m, e, -⟩ <;> rw [e] <;> exact ll ..
  · rcases hi j hj with ⟨u, e, -⟩ | ⟨m, e, -⟩ <;> rw [e]
    · exact ((high_sums T κ l l).1 _).trans (highOf_length ok hg ..)
    · exact highOf_length ok hg ..
  · rcases lo j hj with ⟨e, e'⟩ | ⟨m, e, e'⟩ <;> rw [e, e']
    · exact (lowPoly_facts T κ l k).2.2.1.symm
    · exact ((lowPoly_facts T κ l k).2.2.2 m).symm
  · rcases hi j hj with ⟨u, e, e'⟩ | ⟨m, e, e'⟩ <;> rw [e, e']
    · exact ((highPoly_facts T κ l (fit ok).1 k).2.1 u).symm
    · exact ((highPoly_facts T κ l (fit ok).1 k).2.2 m).symm

variable (h : Rows T κ l g d) (ok : Y.Ok) (hg : g.s = Y.s)
include h ok hg
/-- The points of each party are the model's. -/
theorem Rows.points (m : Party Y) : d.lowAt g (l + 1) (m + 1) = lowTrue T κ m l ∧ d.highAt g (l + 1) (m + 1) = highTrue T κ m l := by
  have hs : g.s.Ok := hg ▸ ok.size
  refine ⟨list_ext! (by rw [Dealing.lowAt, blend_length, h.lowRow 0 (by omega), lowTrue, lowOf_length ok hg]) fun k hk => ?_,
    list_ext! (by rw [Dealing.highAt, blend_length, h.highRow 0 (by omega), highTrue, highOf_length ok hg]) fun k hk => ?_⟩
  · rw [Dealing.lowAt, blend_length] at hk
    rw [Dealing.lowAt, blend_eval (lowBase_facts hs _).1 ((lowBase_facts hs _).2.trans (by rw [hg])) (lowPoly_facts T κ l k).1 hk
      fun j hj => by rw [Nat.zero_add, h.low j hj]]
    exact (lowPoly_facts T κ l k).2.2.2 m
  · rw [Dealing.highAt, blend_length] at hk
    rw [Dealing.highAt, blend_eval (highBase_facts hs _).1 ((highBase_facts hs _).2.trans (by rw [hg])) (highPoly_facts T κ l (fit ok).1 k).1 hk
      fun j hj => by rw [Nat.zero_add, h.high j hj]]
    exact (highPoly_facts T κ l (fit ok).1 k).2.2 m
/-- The coefficients that the dealer keeps are its rows. -/
theorem Rows.coefs : coefficients d.low (g.lowBase (l + 1)) (17 * Y.lots + 17 * Y.shape.keyLots + 17) (36 * Y.G.V) =
    .ofFn fun e : Fin (Y.s.f + 1) => rowVals fun v c => (coinsOf T κ l).rows v c e := by
  obtain ⟨nd, len⟩ := lowBase_facts (hg ▸ ok.size : g.s.Ok) (l + 1)
  rw [hg] at len
  have l1 : (toCoefficients (g.lowBase (l + 1))).length = Y.s.f + 1 := by simp [toCoefficients, len]
  refine List.ext_getElem (by simp [coefficients, l1]) fun e h1 h2 => ?_
  have he : e < Y.s.f + 1 := by simpa using h2
  simp only [coefficients, List.getElem_map, List.getElem_ofFn]
  refine list_ext! (by rw [blend_length, rowVals_length]) fun k hk => ?_
  rw [blend_length] at hk
  have ks : Y.shape.keyLots ≤ Y.lots := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  rw [blend_get _ _ _ hk, ← getElem!_pos _ e (l1 ▸ he), show (toCoefficients (g.lowBase (l + 1)))[e]!.length = (g.lowBase (l + 1)).length by
      rw [toCoefficients, range_map_get _ (len ▸ he), List.length_map, List.length_range],
    sum_congr rfl fun j hj => by rw [h.low j (len ▸ mem_range.1 hj)],
    coeff_eq nd (len ▸ Nat.lt_succ_of_le (lowPoly_facts T κ l _).1) (len ▸ he), (lowPoly_facts T κ l _).2.1 ⟨e, he⟩, lowCoef, lowOf,
    append_get!, if_pos, append_get!, if_neg]
  · congr 1
    simp only [List.length_append, flat_len, List.length_take, List.length_ofFn]
    show _ - (17 * Y.lots + min (17 * Y.shape.keyLots) (17 * Y.lots) + 17) = _
    omega
  · simp only [List.length_append, flat_len, List.length_take, List.length_ofFn]
    show ¬ _ < 17 * Y.lots + min (17 * Y.shape.keyLots) (17 * Y.lots) + 17
    omega
  · simp only [List.length_append, flat_len, List.length_take, List.length_ofFn, rowVals_length]
    show _ < 17 * Y.lots + min (17 * Y.shape.keyLots) (17 * Y.lots) + 17 + 36 * Y.G.V
    omega
/-- The scores at both bases are those that the model's scores give. -/
theorem Rows.scores {w : Dealing.Weights Y.G} {y : Vals × Vals} (hy : ∀ (h : Dealing.Holding Y.G) (m : Masks Y),
      maskedScores (lowOf h m) 128 16 y.1 = .ofFn (h.scores w m).1 ∧ maskedScores (highOf h m) g.s.width 10 y.2 = .ofFn (h.scores w m).2) :
    d.low.flatMap (maskedScores · 128 16 y.1) ++ d.high.flatMap (maskedScores · g.s.width 10 y.2) =
      atBases g (l + 1) fun j => (heldOf T κ l j).scores w ((coinsOf T κ l).maskAt j) := by
  have hs : g.s.Ok := hg ▸ ok.size
  obtain ⟨-, -, n1, -, n2, -, -, -, -, n3, -⟩ := ok.size.sizes
  have e1 : Y.shape.low g = Y.shape.low g - 16 + 16 := by rw [Shape.low]; omega
  have e2 : Y.shape.high g = Y.shape.high g - 10 + 10 := by rw [Shape.high]; omega
  simp only [atBases, ← (hy _ _).1, ← (hy _ _).2]
  exact congrArg₂ _
    (scores_carried ((lowBase_facts hs _).2.trans (by rw [hg])) ⟨by omega, ok.size.2⟩ h.lowLen (e1 ▸ h.lowRow) (fun k => (lowPoly_facts T κ l k).1) h.low
      (fun m => (lowOf_length ok hg ..).trans e1) (fun m k => (lowPoly_facts T κ l k).2.2.2 m) ..)
    (scores_carried ((highBase_facts hs _).2.trans (by rw [hg])) ⟨by omega, ok.size.2⟩ h.highLen (e2 ▸ h.highRow) (fun k => (highPoly_facts T κ l (fit ok).1 k).1) h.high
      (fun m => (highOf_length ok hg ..).trans e2) (fun m k => (highPoly_facts T κ l (fit ok).1 k).2.2 m) ..)

end Refine.Freshet.Whole.Deal
