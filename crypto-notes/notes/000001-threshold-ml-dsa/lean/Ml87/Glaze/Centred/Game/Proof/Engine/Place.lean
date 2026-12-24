import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
-- A copy of `Glaze.Centred.Game.Proof.Engine.Place` at the constants of ML-DSA-87.
/-! # The pool on the engine: the places of values and of products -/
noncomputable section
namespace Glaze.Game.OnEngine
open Function Classical Sign Fresh
open Moulin (Fp)
open Moulin.Engine (Cell Setup)

theorem Kind.mem_all (κ : Kind) : κ ∈ Kind.all := by cases κ <;> simp [Kind.all]
theorem Kind.nodup_all : Kind.all.Nodup := by simp [Kind.all]
theorem Kind.pairs_lt (κ : Kind) : ∀ q ∈ κ.pairs, q.1 ≤ q.2 ∧ q.2 < κ.width := by cases κ <;> decide
theorem Kind.nodup_pairs (κ : Kind) : κ.pairs.Nodup := by cases κ <;> decide

/-- The value at a kind, unit and offset. -/
def Fresh.back (n : ℕ) : Kind × ℕ × ℕ → Fresh
  | (.row, u, o) => if o < 3 then key (u = 1) o else mask (3 * u + o - 3)
  | (.one, u, o) => if o = 0 then source (if u + 2 < n then bit u else index 3) else twin (if u + 2 < n then bit u else index 3) 0
  | (.pair, _, o) => source (bit (n - 2 + o))
  | (.base, _, o) => if o < 3 then source (index o) else twin (index 2) 0
  | (.five, u, o) => if o = 0 then source (index (u + 4)) else twin (index (u + 4)) (o - 1)
private theorem signs_cases {n : ℕ} {s : Sign} : s ∈ signs n ↔ (∃ i < n, s = bit i) ∨ ∃ i < 7, s = index i := by
  simp only [signs, List.mem_append, List.mem_map, List.mem_range, eq_comm]
/-- A value that an attempt holds has its unit and offset in range, and they name it. -/
theorem Fresh.Used.unit {n : ℕ} (hn : 3 ≤ n) {x : Fresh} (hx : x.Used n) :
    (x.unit n).2.1 < (x.unit n).1.units n ∧ (x.unit n).2.2 < (x.unit n).1.width ∧ Fresh.back n (x.unit n) = x := by
  rcases x with s | ⟨i | i, j⟩ | ⟨b, l⟩ | v
  · obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := signs_cases.1 hx
    · by_cases h : i + 2 < n <;> simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back, h] <;> omega
    · interval_cases i <;> simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back]
      omega
  · obtain ⟨h, rfl⟩ := hx
    simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back, h]; omega
  · obtain ⟨rfl | rfl, rfl⟩ | ⟨h, h', hj⟩ := hx
    · simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back]
    · simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back]; omega
    · interval_cases i <;> simp [Fresh.unit, Sign.unit, Kind.units, Kind.width, Fresh.back] <;> omega
  · have : l < 3 := hx
    cases b <;> simp [Fresh.unit, Kind.units, Kind.width, Fresh.back, this] <;> omega
  · have : v < 5 := hx
    interval_cases v <;> simp [Fresh.unit, Kind.units, Kind.width, Fresh.back]

namespace Request
variable (r : Request)
theorem span_all : r.span Kind.all =
    6 * r.groups .row + 2 * r.groups .one + 2 * r.groups .pair + 4 * r.groups .base + 6 * r.groups .five := by
  simp [span, Kind.all, Kind.width]; omega
theorem first_eq (g : ℕ) : r.first .row g = 6 * g ∧ r.first .one g = 6 * r.groups .row + 2 * g ∧
    r.first .pair g = 6 * r.groups .row + 2 * r.groups .one + 2 * g ∧
    r.first .base g = 6 * r.groups .row + 2 * r.groups .one + 2 * r.groups .pair + 4 * g ∧
    r.first .five g = 6 * r.groups .row + 2 * r.groups .one + 2 * r.groups .pair + 4 * r.groups .base + 6 * g := by
  simp [first, span, Kind.all, Kind.width]; omega
theorem length_pairs : r.pairs.length =
    9 * r.groups .row + 2 * r.groups .one + 3 * r.groups .pair + 7 * r.groups .base + 6 * r.groups .five := by
  simp [pairs, Kind.all, Kind.pairs, List.length_flatMap]; omega
variable {r}
theorem mem_pairs {p : ℕ × ℕ} :
    p ∈ r.pairs ↔ ∃ κ, ∃ g < r.groups κ, ∃ q ∈ κ.pairs, (r.first κ g + q.1, r.first κ g + q.2) = p := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, Kind.mem_all, true_and]
/-- The ciphertexts of a group lie in range. -/
theorem first_lt {κ : Kind} {g o : ℕ} (hg : g < r.groups κ) (ho : o < κ.width) : r.first κ g + o < r.span Kind.all := by
  have := r.first_eq g
  rw [span_all]
  cases κ <;> simp only [Kind.width] at ho <;> omega
/-- Groups lie apart. -/
theorem first_inj {κ κ' : Kind} {g g' o o' : ℕ} (hg : g < r.groups κ) (ho : o < κ.width) (hg' : g' < r.groups κ') (ho' : o' < κ'.width)
    (e : r.first κ g + o = r.first κ' g' + o') : κ = κ' ∧ g = g' ∧ o = o' := by
  have := r.first_eq g
  have := r.first_eq g'
  cases κ <;> cases κ' <;> simp only [Kind.width, reduceCtorEq, true_and, false_and] at ho ho' ⊢ <;> omega
theorem pairs_lt {p : ℕ × ℕ} (hp : p ∈ r.pairs) : p.1 ≤ p.2 ∧ p.2 < r.span Kind.all := by
  obtain ⟨κ, g, hg, q, hq, rfl⟩ := mem_pairs.1 hp
  have := κ.pairs_lt q hq
  exact ⟨Nat.add_le_add_left this.1 _, first_lt hg this.2⟩
theorem group_lt {κ : Kind} {k u : ℕ} (hk : k < r.A) (hu : u < κ.units r.n) : (k * κ.units r.n + u) / 16384 < r.groups κ := by
  have : (k + 1) * κ.units r.n ≤ κ.units r.n * r.A := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
  rw [add_mul, one_mul] at this
  unfold groups; omega
theorem place_lt (hn : 3 ≤ r.n) {k : ℕ} (hk : k < r.A) {x : Fresh} (hx : x.Used r.n) : (r.place k x).1 < r.span Kind.all :=
  first_lt (group_lt hk (hx.unit hn).1) (hx.unit hn).2.1
theorem place_inj (hn : 3 ≤ r.n) {k k' : ℕ} (hk : k < r.A) (hk' : k' < r.A) {x y : Fresh} (hx : x.Used r.n) (hy : y.Used r.n)
    (e : r.place k x = r.place k' y) : k = k' ∧ x = y := by
  obtain ⟨a, b, c⟩ := hx.unit hn
  obtain ⟨a', b', c'⟩ := hy.unit hn
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  obtain ⟨f, g, o⟩ := first_inj (group_lt hk a) b (group_lt hk' a') b' e₁
  have i : k * (x.unit r.n).1.units r.n + (x.unit r.n).2.1 = k' * (y.unit r.n).1.units r.n + (y.unit r.n).2.1 := by
    have m : (k * (x.unit r.n).1.units r.n + (x.unit r.n).2.1) % 16384 = (k' * (y.unit r.n).1.units r.n + (y.unit r.n).2.1) % 16384 := e₂
    omega
  rw [← f] at i a'
  have u : (x.unit r.n).2.1 = (y.unit r.n).2.1 := by
    simpa only [Nat.mul_add_mod', Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt a'] using congrArg (· % (x.unit r.n).1.units r.n) i
  rw [u] at i
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt a) (Nat.add_right_cancel i), by rw [← c, ← c', Prod.ext f (Prod.ext u o)]⟩
theorem place_pair (hn : 3 ≤ r.n) {k : ℕ} (hk : k < r.A) {x y : Fresh} (h : Paired r.n x y) :
    ((r.place k x).1, (r.place k y).1) ∈ r.pairs ∧ (r.place k x).2 = (r.place k y).2 := by
  obtain ⟨hx, -, f, u, m⟩ := h
  have e : r.place k y = (r.first (x.unit r.n).1 ((k * (x.unit r.n).1.units r.n + (x.unit r.n).2.1) / 16384) + (y.unit r.n).2.2,
      (k * (x.unit r.n).1.units r.n + (x.unit r.n).2.1) % 16384) := by rw [f, u]; rfl
  rw [e]
  exact ⟨mem_pairs.2 ⟨_, _, group_lt hk (hx.unit hn).1, _, m, rfl⟩, rfl⟩
end Request

/-- **Places.** -/
theorem placing : Placing := fun r G ⟨_, hn, _, hc, hp⟩ => by
  have val {k} (hk : k < r.A) {x : Fresh} (hx : x.Used r.n) : (r.spot k x).1.val = (r.place k x).1 :=
    Nat.mod_eq_of_lt ((Request.place_lt hn hk hx).trans_le hc)
  refine ⟨fun k hk k' hk' x y hx hy e => Request.place_inj hn hk hk' hx hy (Prod.ext ?_ ?_),
    fun k hk x hx => (val hk hx).trans_lt (Request.place_lt hn hk hx), fun k hk x y h => ?_⟩
  · rw [← val hk hx, e, val hk' hy]
  · have : (r.place k x).2 % 16384 = (r.place k' y).2 % 16384 := congrArg (·.2.val) e
    exact (Nat.mod_mod _ _).symm.trans (this.trans (Nat.mod_mod _ _))
  obtain ⟨m, s⟩ := Request.place_pair hn hk h
  have l := List.idxOf_lt_length_of_mem m
  have v : (r.product k x y).1.val = r.pairs.idxOf ((r.place k x).1, (r.place k y).1) := Nat.mod_eq_of_lt (l.trans_le hp)
  refine ⟨v.trans_lt l, fun val => ?_⟩
  have g : (r.layout True G).pairs.getD (r.product k x y).1 0 = ((r.spot k x).1, (r.spot k y).1) := by
    simp only [Request.layout, if_true]
    rw [v, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem_idxOf]
    rfl
  have s' : (r.spot k x).2 = (r.spot k y).2 := congrArg (Fin.ofNat _) s
  show val (((r.layout True G).pairs.getD (r.product k x y).1 0).1, (r.spot k x).2) *
    val (((r.layout True G).pairs.getD (r.product k x y).1 0).2, (r.spot k x).2) = _
  rw [g]
  exact congrArg (fun c => val (r.spot k x) * val ((r.spot k y).1, c)) s'

end Glaze.Game.OnEngine
