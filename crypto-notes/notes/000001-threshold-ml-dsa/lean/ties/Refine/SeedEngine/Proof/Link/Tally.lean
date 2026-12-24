import Refine.SeedEngine.Proof.Link.Alike
import Refine.SeedEngine.Proof.Link.Lasts
import Refine.SeedEngine.Proof.Link.Bases
/-! # The terms of the last row, and how they add up -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {pt : ℕ → Vec} {u : ℕ → List K}

/-- The part in slot j of the leaves of word w of a wire, which stand at word place of the tree. -/
def term (P : Plan) (pt : ℕ → Vec) (u : List K) (wire place w : ℕ) (η : ℕ → Expo) (j : ℕ) : K :=
  if (node P wire).slot.val = j then
    ∑ a ∈ range 64, eqAt u (64 * place + a) * (gen ^ (η (64 * w + a)).val + 1) * (pt wire).ks.getD (64 * w + a) 0 else 0
/-- The same for wire i of the vector at place l of dealer p, and for the whole vector. -/
def wterm (P : Plan) (y : Linked) (χ : ℕ → Expo) (pt : ℕ → Vec) (u : List K) (d : Dealer) (l i w j : ℕ) : K :=
  term P pt u (wireN P (numAt d l) i) (startAt P d l + i * wordsN P (numAt d l) + w) w
    (fun a => weightN P (numAt d l) i * etaBase P y χ (numAt d l) a) j
def block (P : Plan) (y : Linked) (χ : ℕ → Expo) (pt : ℕ → Vec) (u : List K) (d : Dealer) (l j : ℕ) : K :=
  ∑ i ∈ range (bitsN P (numAt d l)), ∑ w ∈ range (wordsN P (numAt d l)), wterm P y χ pt u d l i w j

theorem ite_sum_zero_aux (c : Prop) [Decidable c] (f : ℕ → K) (s : Finset ℕ) :
    ∑ a ∈ s, (if c then f a else 0) = if c then ∑ a ∈ s, f a else 0 := by split <;> simp
theorem sum_mul_range (f : ℕ → K) (a b : ℕ) : ∑ n ∈ range (a * b), f n = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem sum_starts (f : ℕ → K) {n : ℕ} (hn : n ≤ d.numbers.val.length) : ∑ w ∈ range (startAt P d n), f w =
    ∑ l ∈ range n, ∑ i ∈ range (bitsN P (numAt d l)), ∑ w ∈ range (wordsN P (numAt d l)),
      f (startAt P d l + i * wordsN P (numAt d l) + w) := by
  induction n with
  | zero => simp [startAt_zero]
  | succ n ih =>
    rw [startAt_succ hn, sum_range_add, ih (by omega), sum_range_succ, Nat.mul_comm, sum_mul_range]
    simp only [Nat.add_assoc]
theorem sum_mapIdx {α : Type} (l : List α) (f : ℕ → α → K) : (l.mapIdx f).sum = ∑ n ∈ range l.length, (l[n]?.map (f n)).getD 0 := by
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]
  simp
theorem sum_more (f : ℕ → K) (n : ℕ) : ∑ w ∈ range (moreAt P d n), f w = ∑ w ∈ range (endN P d), f w +
    ∑ j ∈ range n, ∑ w ∈ range ((moreCount d j + 63) / 64), f (moreAt P d j + w) := by
  induction n with
  | zero => simp [moreAt_zero]
  | succ n ih => rw [moreAt_succ, sum_range_add, ih, sum_range_succ, add_assoc]
/-- The part of the added wires up to number n. -/
def extra (P : Plan) (χ : ℕ → Expo) (pt : ℕ → Vec) (u : List K) (d : Dealer) (n i : ℕ) : K :=
  ∑ j ∈ range n, ∑ w ∈ range ((moreCount d j + 63) / 64), term P pt u (moreWire d j) (moreAt P d j + w) w (moreEta χ d j) i
/-- The sum over all leaves, run by run. -/
theorem last_sum (h : LinkOk P) (hd : DealerOk P d) (u : List K) (j : ℕ) :
    ((leafCells P y χ d).mapIdx fun n c => if (node P c.1).slot.val = j then
      eqAt u n * (gen ^ c.2.2.val + 1) * (pt c.1).ks.getD c.2.1 0 else 0).sum =
    ∑ l ∈ range d.numbers.val.length, block P y χ pt u d l j + extra P χ pt u d (2 * d.sums.val.length) j := by
  rw [sum_mapIdx, cells_length h hd, Nat.mul_comm, sum_mul_range, leafWords_eq h hd, sum_more, endN, sum_starts _ le_rfl]
  refine congrArg₂ _ (sum_congr rfl fun l hl => sum_congr rfl fun i hi => sum_congr rfl fun w hw => ?_)
    (sum_congr rfl fun i hi => sum_congr rfl fun w hw => ?_)
  · rw [wterm, term, ← ite_sum_zero_aux]
    refine sum_congr rfl fun a ha => ?_
    rw [Nat.mul_comm _ 64, cell_number h hd (mem_range.1 hl) (mem_range.1 hi) (mem_range.1 hw) (mem_range.1 ha)]
    simp only [Option.map_some, Option.getD_some]
  · rw [term, ← ite_sum_zero_aux]
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.1 hw
    have := mem_range.1 ha
    rw [show (moreAt P d i + w) * 64 + a = 64 * moreAt P d i + (64 * w + a) by ring, cell_more h hd (mem_range.1 hi) (by omega),
      show 64 * (moreAt P d i + w) + a = 64 * moreAt P d i + (64 * w + a) by ring]
    simp only [Option.map_some, Option.getD_some]

/-- What add puts into sum number k. -/
def rootTerm (k m words : ℕ) (u : List K) (planes : List U64) (slot place w : ℕ) (F : ℕ → K) (j : ℕ) : K :=
  if j = slot then ∑ i ∈ range 64, root k (eqAt u (64 * place + i) * lane m words planes (64 * w + i)) * F i else 0
/-- The planes hold the points of a wire of c bits. -/
structure Planar (P : Plan) (pt : ℕ → Vec) (wire c : ℕ) (planes : List U64) : Prop where
  length : planes.length = deg P * ((c + 63) / 64)
  lanes : ∀ i < 64 * ((c + 63) / 64), lane (deg P) ((c + 63) / 64) planes i = (pt wire).ks.getD i 0
  past : ∀ i, c ≤ i → (pt wire).ks.getD i 0 = 0
theorem rootTerm_pow {k wire c place w : ℕ} {planes F η} {u : List K} (hk : k ≤ 256) (h : Planar P pt wire c planes) (hw : w < (c + 63) / 64)
    (hF : ∀ a < 64, 64 * w + a < c → F a ^ 2 ^ k = gen ^ (η (64 * w + a)).val + 1) (j : ℕ) :
    rootTerm k (deg P) ((c + 63) / 64) u planes (node P wire).slot.val place w F j ^ 2 ^ k = term P pt u wire place w η j := by
  rw [rootTerm, term]
  by_cases e : j = (node P wire).slot.val
  · rw [if_pos e, if_pos e.symm, frob_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.1 ha
    rw [mul_pow, root_pow hk, h.lanes _ (by omega)]
    by_cases c' : 64 * w + a < c
    · rw [hF a ha c']; ring
    · rw [h.past _ (by omega)]; ring
  · rw [if_neg e, if_neg (Ne.symm e), zero_pow (by positivity)]

/-- What rows reads. The points of bits are pt, and u p is the last point of the tree of dealer p. -/
structure Setting (P : Plan) (s : store.Store) (x : Mem) (pt : ℕ → Vec) (u : ℕ → List K) : Prop where
  linking : Linking P s x
  same : ∀ a, (node P a).ring = .Bit → x.points a = pt a
  there : ∀ d ∈ dealers P, ∀ a ∈ leafWires P d, (pt a).There
  depth : ∀ p < (dealers P).length, (u p).length = (dealerAt P p).depth.val
theorem Setting.planes (h : Setting P s x pt u) (w : Wire) {c : ℕ} (hw : IsWire P w.val .Bit c) (t : (pt w.val).There) :
    store.Store.point s w ⦃ r => Planar P pt w.val c (wordsOf r) ⦄ := by
  have e := h.same _ hw.2.1
  have v := h.linking.stands.point hw.1
  rw [hw.2.1, hw.2.2] at v
  have l := (v.wordsOf (e ▸ t)).length
  refine spec_mono (point_bits h.linking.stands w hw (e ▸ t)) fun r hr => ⟨hr.1, e ▸ hr.2, fun i hi => ?_⟩
  rw [← e, List.getD_eq_default _ _ (l ▸ hi)]
theorem Setting.place (h : Setting P s x pt u) {p : ℕ} (hp : p < (dealers P).length) :
    6 ≤ (u p).length ∧ (u p).length ≤ 48 ∧ endN P (dealerAt P p) + 11 ≤ 2 ^ ((u p).length - 6) ∧ endN P (dealerAt P p) + 11 ≤ 2 ^ 42 := by
  obtain ⟨a, b, -, -, c, e⟩ := depth_facts h.linking.link (dealerOk h.linking.link hp)
  have := eleven_le h.linking.link (dealerOk h.linking.link hp)
  rw [h.depth p hp]
  exact ⟨by omega, b, by omega, by omega⟩
theorem Setting.words (h : Setting P s x pt u) {p : ℕ} (hp : p < (dealers P).length) :
    leafWords P (dealerAt P p) ≤ 2 ^ ((u p).length - 6) ∧ leafWords P (dealerAt P p) ≤ 2 ^ 42 := by
  obtain ⟨-, -, -, -, c, e⟩ := depth_facts h.linking.link (dealerOk h.linking.link hp)
  exact ⟨h.depth p hp ▸ c, e⟩

/-- The sums v of dealer p have the totals T. -/
def Tal (P : Plan) (u : ℕ → List K) (p : ℕ) (v : List link.Last) (T : ℕ → K) : Prop :=
  ∃ most < 32, Covers P (dealerAt P p) most ∧ Tallies v (deg P) P.terms.slots.val (u p) most T
theorem Tal.ne {p v T} (h : Tal P u p v T) : v ≠ [] := by
  obtain ⟨_, -, -, l, -⟩ := h
  rintro rfl
  simp at l
theorem Tal.set {p v T} (h : Tal P u p v T) {k : ℕ} (hk : k < v.length) : k ≤ 256 ∧
    ∃ S, IsLast v[k] (deg P) P.terms.slots.val (u p) k S ∧ ∀ L (A : ℕ → K),
      IsLast L (deg P) P.terms.slots.val (u p) k (fun j => S j + A j) → Tal P u p (v.set k L) fun j => T j + A j ^ 2 ^ k := by
  obtain ⟨most, h1, h2, h3⟩ := h
  obtain ⟨S, a, b⟩ := h3.set hk
  exact ⟨by have := h3.1; omega, S, a, fun L A c => ⟨most, h1, h2, b L A c⟩⟩
/-- The dealers in A have the totals T, and the sums of the others are those of base. -/
def Active (P : Plan) (u : ℕ → List K) (A : ℕ → Prop) (base : List (alloc.vec.Vec link.Last)) (T : ℕ → ℕ → K)
    (v : List (alloc.vec.Vec link.Last)) : Prop :=
  v.length = (dealers P).length ∧ ∀ p < (dealers P).length, (A p → Tal P u p (v[p]!).val (T p)) ∧ (¬ A p → v[p]! = base[p]!)
theorem Active.set {A base T v p} {δ : ℕ → K} (h : Active P u A base T v) (hp : p < (dealers P).length) (ha : A p)
    {L : alloc.vec.Vec link.Last} (ht : Tal P u p L.val fun j => T p j + δ j) :
    Active P u A base (fun p' j => T p' j + if p' = p then δ j else 0) (v.set p L) := by
  refine ⟨by rw [List.length_set, h.1], fun p' hp' => ?_⟩
  rw [Groups.get_set (h.1 ▸ hp)]
  by_cases c : p' = p
  · subst c
    simp only [if_true]
    exact ⟨fun _ => ht, fun c => absurd ha c⟩
  · simp only [if_neg c, add_zero]
    exact h.2 p' hp'
theorem Active.congr {A base T T' v} (h : Active P u A base T v) (e : ∀ p j, T p j = T' p j) : Active P u A base T' v :=
  (funext₂ e : T = T') ▸ h

end Refine.SeedEngine.Batch.Proof.Link
