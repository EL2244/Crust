import Refine.Freshet.Proof.Carry.Vouch.Decode
import Refine.Freshet.Proof.Carry.Rel
import Refine.Freshet.Proof.Carry.Columns
import Refine.Freshet.Proof.Carry.Oracles
import Refine.Freshet.Proof.Carry.Model.Fit
import Freshet.Dealing.Proof.Agree
/-! # What each sender gives in both runs -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Refine.RangeKeys (range_map_get)
open Columns (eq_rowVals blend_rowVals x_eq)
variable {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G}

/-! ## Elements and their words -/

theorem ofVals_add {u v w : Vals} {p : ℕ} (h : ∀ k < 9, u[p + k]! = v[p + k]! + w[p + k]!) : ofVals u p = ofVals v p + ofVals w p := by
  simp only [Sharing.ofVals_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk), map_add, add_mul]
theorem fieldsOf_rowVals (ok : Y.Ok) (r : Fin Y.G.V → Fin 4 → F) : fieldsOf (rowVals r) = r := funext₂ (ofVals_rowVals ok r)
theorem fieldsOf_add {u v w : Vals} (h : ∀ k < 36 * Y.G.V, u[k]! = v[k]! + w[k]!) : fieldsOf (Y := Y) u = fieldsOf v + fieldsOf w :=
  funext₂ fun p c => ofVals_add fun k hk => h _ (by have := p.isLt; have := c.isLt; omega)
theorem rowVals_zero (ok : Y.Ok) (k : ℕ) : (rowVals (Y := Y) 0)[k]! = 0 := by
  rw [← eq_rowVals ok (u := []  ++ .replicate (36 * Y.G.V) 0) (by simp) fun v c => ?_]
  · by_cases h : k < 36 * Y.G.V <;> simp [h]; rfl
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi; have := v.isLt; have := c.isLt
    rw [List.nil_append, getElem!_pos _ _ (by simp only [List.length_replicate]; omega)]; simp
omit [Lock] in
theorem sub_get {u v : Vals} {k : ℕ} (h : k < u.length) (h' : k < v.length) : (subVals u v)[k]! = u[k]! - v[k]! := by
  simp [subVals, h, h']
omit [Lock] in
theorem add_get {u v : Vals} {k : ℕ} (h : k < u.length) (h' : k < v.length) : (addVals u v)[k]! = u[k]! + v[k]! := by
  simp [addVals, h, h']

/-- The decoder on values that differ by the values of the rows H. -/
theorem rows_shift (ok : Y.Ok) (hg : g.s = Y.s) {O O' : Oracles} {x z : Prepare.Opened} {columns : List Bytes} {seed : Bytes}
    (hx : x.session.shape.views = Y.G.V) (hz : z.session = x.session) (hw : coins O = coins O')
    (H : Fin Y.G.V → Fin 4 → Fin (Y.s.f + 1) → F) (A : Finset (Party Y))
    (h : ∀ j : Party Y, sent O x columns (j + 1) = [] ∧ sent O' z columns (j + 1) = [] ∨ j ∈ A ∧ (sent O x columns (j + 1)).length = 36 * Y.G.V ∧
      (sent O' z columns (j + 1)).length = 36 * Y.G.V ∧
      fieldsOf (sent O x columns (j + 1)) = fieldsOf (sent O' z columns (j + 1)) + fun v c => Locks.evalRow (H v c) (Y.G.x j)) :
    (∃ e, x.decodeRows O g columns seed = .error e ∧ z.decodeRows O' g columns seed = .error e) ∨
    ∃ X Z, x.decodeRows O g columns seed = .ok X ∧ z.decodeRows O' g columns seed = .ok Z ∧ X.length = Y.s.f + 1 ∧ Z.length = Y.s.f + 1 ∧
      2 * Y.s.f < A.card ∧ ∀ (v : Fin Y.G.V) (c : Fin 4) (e : Fin (Y.s.f + 1)),
        ofVals X[e.val]! (36 * v.val + 9 * c.val) = ofVals Z[e.val]! (36 * v.val + 9 * c.val) + H v c e := by
  let W (e : ℕ) : Vals := rowVals (Y := Y) fun v c => if he : e < Y.s.f + 1 then H v c ⟨e, he⟩ else 0
  let p (k : ℕ) := Refine.RangeKeys.polyOf (fun e => (W e)[k]!) (Y.s.f + 1)
  have party : ∀ i ∈ g.s.parties, ∃ j : Party Y, i = j.val + 1 := fun i hi => by
    have := mem_parties.1 hi
    exact ⟨⟨i - 1, by rw [← hg]; omega⟩, by dsimp only; omega⟩
  have pos : 0 < Y.G.V := Nat.mul_pos ok.keys.1 ok.keys.2
  have shift : ∀ i ∈ g.s.parties, sent O x columns i = [] ∧ sent O' z columns i = [] ∨ (sent O' z columns i).length = 36 * Y.G.V ∧
      sent O x columns i = (List.range (36 * Y.G.V)).map fun k => (sent O' z columns i)[k]! + (p k).eval (i : Fq) := fun i hi => by
    obtain ⟨j, rfl⟩ := party i hi
    refine (h j).imp id fun ⟨_, h1, h2, h3⟩ => ⟨h2, ?_⟩
    refine (eq_rowVals ok h1 fun v c => congrFun₂ h3 v c).trans (eq_rowVals ok (by simp) fun v c => ?_).symm
    have hv := v.isLt; have hc := c.isLt
    rw [ofVals_add (v := sent O' z columns (j + 1)) (w := (List.range (36 * Y.G.V)).map fun k => (p k).eval ((j.val + 1 : ℕ) : Fq))
      fun k hk => by rw [range_map_get _ (by omega), range_map_get _ (by omega)]]
    refine congrArg _ ?_
    rw [Sharing.ofVals_sum (n := Y.s.f + 1) (w := fun e => ((j.val + 1 : ℕ) : Fq) ^ e) (u := W) (b := 36 * v.val + 9 * c.val) fun k hk => by
      rw [range_map_get _ (by omega), Refine.RangeKeys.polyOf_eval]; exact Finset.sum_congr rfl fun _ _ => mul_comm .., Finset.sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ofVals_rowVals ok, dif_pos e.isLt, map_pow, map_natCast, x_eq, mul_comm]
  refine (decode_shift (seed := seed) (hg ▸ ok.size) (by rw [hx]) (by rw [hz, hx]) (by rw [hw])
    (fun k => hg ▸ Refine.RangeKeys.polyOf_degree ..) (by omega) shift).imp id fun ⟨X, Z, e1, e2, l1, l2, many, e⟩ => ?_
  rw [hg] at l1 l2 e
  refine ⟨X, Z, e1, e2, l1, l2, ?_, fun v c e' => ?_⟩
  · rw [← hg]
    refine many.trans_le ?_
    rw [← List.toFinset_card_of_nodup (Prepare.Laying.parties_nodup.filter _)]
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_image_le (f := fun j : Party Y => j.val + 1))
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hi)
    obtain ⟨j, rfl⟩ := party i h1
    exact Finset.mem_image_of_mem _ ((h j).resolve_left fun c => by simpa [c.2] using h2).1
  · have hv := v.isLt; have hc := c.isLt
    rw [ofVals_add (v := Z[e'.val]!) (w := W e') fun k hk => by rw [e _ e'.isLt _ (by omega), Refine.RangeKeys.polyOf_coeff _ e'.isLt],
      ofVals_rowVals ok, dif_pos e'.isLt]

/-! ## The part of the honest dealers -/

/-- The part of the honest dealers of the base B in the rows of party l. -/
def honestRow (T : Y.Table) (κ : Fin Y.U) (l : Party Y) (B : Finset (Party Y)) (v : Fin Y.G.V) (c : Fin 4) (e : Fin (Y.s.f + 1)) : F :=
  ∑ b ∈ B, Locks.lag Y.G.x B b (Y.G.x l) * if b ∈ Y.C then 0 else (coinsOf T κ b).rows v c e
theorem honestRow_at (B : Finset (Party Y)) (v c) (j : Party Y) : Locks.evalRow (honestRow T κ l B v c) (Y.G.x j) =
    ∑ b ∈ B, Locks.lag Y.G.x B b (Y.G.x l) * if b ∈ Y.C then 0 else (heldOf T κ b j).rows v c := by
  simp only [Locks.evalRow, honestRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · simp
  · simp only [heldOf, Locks.evalRow, Finset.mul_sum, mul_assoc]; rfl
/-- A column is the part of the corrupt dealers plus that of the honest ones. -/
theorem column_split {p : Dealing.Process Y.G} {d : Dealing.Deal Y.G} {j : Party Y} (h : ∀ b ∈ d.base, b ∉ Y.C → p.pt b = (heldOf T κ b j).rows) (v c) :
    p.column d v c (Y.G.x l) = ∑ b ∈ d.base.filter (· ∈ Y.C), Locks.lag Y.G.x d.base b (Y.G.x l) * p.pt b v c +
      Locks.evalRow (honestRow T κ l d.base v c) (Y.G.x j) := by
  rw [honestRow_at, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  split
  · simp
  · rw [h b hb ‹_›, zero_add]
theorem sorted_base (B : Finset (Party Y)) : ((B.sort (· ≤ ·)).map (·.val + 1)).Nodup ∧
    ∀ i, i ∈ (B.sort (· ≤ ·)).map (·.val + 1) ↔ ∃ b ∈ B, b.val + 1 = i :=
  ⟨(B.sort_nodup _).map fun _ _ e => Fin.ext (Nat.succ.inj e), fun i => by simp only [List.mem_map, Finset.mem_sort]⟩
theorem honestPart_eq (ok : Y.Ok) {B : Finset (Party Y)} (out : ∀ b, OutAt T a κ t b) (some : ∀ b ∈ B, b ∉ Y.C → (t.out κ b).isSome)
    {j : Party Y} (hj : j ∈ Y.C) :
    honestPart κ l t ((B.sort (· ≤ ·)).map (·.val + 1)) j = rowVals fun v c => Locks.evalRow (honestRow T κ l B v c) (Y.G.x j) := by
  obtain ⟨nd, hB⟩ := sorted_base B
  let rows : List Vals := .ofFn fun b : Party Y => ((t.out κ b).bind (·.held j)).elim [] fun h => rowVals h.rows
  have get (b : Party Y) : rows[b.val]! = ((t.out κ b).bind (·.held j)).elim [] fun h => rowVals h.rows := by simp [rows]
  rw [honestPart, List.map_congr_left (g := (rows[· - 1]!)) fun i hi => ?_]
  · refine (blend_rowVals ok nd hB (r := fun b => if b ∈ Y.C then 0 else (heldOf T κ b j).rows) (fun b hb k _ => ?_) l).trans ?_
    · rw [get, Nat.zero_add]
      by_cases c : b ∈ Y.C
      · rw [if_pos c, rowVals_zero ok, Option.eq_none_iff_forall_not_mem.2 fun o ho => (out b o ho).1 c]; rfl
      · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (some b hb c)
        rw [if_neg c, ho, (out b o ho).2]
        simp only [outOf, Option.bind_some, if_pos hj, Option.elim_some]
    · simp only [honestRow_at, ite_apply, Pi.zero_apply]
  · obtain ⟨b, -, rfl⟩ := (hB i).1 hi
    rw [Nat.add_sub_cancel, get, partyAt, dif_pos ⟨by omega, b.isLt⟩]; rfl

/-! ## Links and pads -/

/-- The key of a link that was heard is the key of no other place. -/
theorem back_inj (ok : Y.Ok) {k : Links} {sid : Bytes} (h : ∀ i : Party Y, if k.heard[i.val]! = true then i ≠ l ∧ pair sid (i + 1) (l + 1) <+: k.back[i.val]!
    else k.back[i.val]! = zeros 98) {j j' : Party Y} (hj : k.heard[j.val]! = true) (e : k.back[j'.val]! = k.back[j.val]!) : j' = j := by
  have h1 := h j; have h2 := h j'
  rw [if_pos hj] at h1
  obtain ⟨-, u, h1⟩ := h1
  split at h2
  · obtain ⟨-, u', h2⟩ := h2
    exact (Oracle.pair_inj ok rfl (h2.trans (e.trans h1.symm))).2.1
  · have : Fin.ofNat 256 (j.val + 1) ∈ zeros 98 := by rw [← h2, e, ← h1]; simp [pair, le]
    have := congrArg Fin.val (List.eq_of_mem_replicate this)
    have := j.isLt; have := ok.size.2
    simp only [Fin.ofNat, Fin.val_zero] at *
    omega
omit [Lock] in
theorem uncover_cases {O O' : Oracles} (hs : stamp O = stamp O') {x z : Prepare.Opened} (hl : z.links = x.links) (hz : z.session = x.session)
    (j : ℕ) (c : Bytes) : let k := x.links.back[j - 1]!; let n := 36 * x.session.shape.views
    x.uncover O j c = [] ∧ z.uncover O' j c = [] ∨ ∃ v, c.drop (c.length - 32) = stamp O k (c.take (c.length - 32)) ∧
      unpack (c.take (c.length - 32)) n = .ok v ∧ v.length = n ∧ x.uncover O j c = subVals v (columnPad O k n) ∧
      z.uncover O' j c = subVals v (columnPad O' k n) := by
  intro k n
  simp only [Opened.uncover, hl, hz, ← hs, readVals]
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i e
    cases hv : unpack (c.take (c.length - 32)) n with
    | error _ => exact .inl ⟨rfl, rfl⟩
    | ok v =>
      have : v.length = n := by
        unfold unpack at hv
        split at hv <;> cases hv
        simp
      exact .inr ⟨v, not_not.1 e, rfl, this, this ▸ rfl, this ▸ rfl⟩

end Refine.Freshet.Whole.Vouch
