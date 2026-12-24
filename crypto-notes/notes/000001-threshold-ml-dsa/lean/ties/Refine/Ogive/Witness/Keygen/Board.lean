import Refine.Ogive.Witness.Keys
import Refine.Ogive.Statement.Keygen
/-! # The public side of key generation under the toy functions -/
noncomputable section
namespace Refine.Ogive.Witness.Gen
open Classical Rust
open Common hiding fixed part
open Fips204 (part)

theorem split_flatten (v : List Bytes) {lens : List ℕ} (h : v.map List.length = lens) : split lens v.flatten = some v := by
  have e : ∃ w : List Bytes, w.map List.length = lens ∧ w.flatten = v.flatten := ⟨v, h, rfl⟩
  rw [split, dif_pos e]
  exact congrArg some (List.eq_iff_flatten_eq.2 ⟨e.choose_spec.2, e.choose_spec.1.trans h.symm⟩)
theorem blame_ok {l : List ℕ} {p : ℕ → Prop} (h : ∀ j ∈ l, p j) : blame l p = .ok () := by
  rw [blame, List.find?_eq_none.2 (by simpa using h)]
theorem ones_append (a b : ℕ) : ones a ++ ones b = ones (a + b) := by simp [ones]
theorem zeros_append (a b : ℕ) : zeros a ++ zeros b = zeros (a + b) := by simp [zeros]
theorem flat_ones {α : Type} (l : List α) (f : α → ℕ) : (l.flatMap fun x => ones (f x)) = ones (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, ones_append]; simp
theorem flat_same {α : Type} (l : List α) (n : ℕ) {f : α → Bytes} (h : ∀ x ∈ l, f x = ones n) : l.flatMap f = ones (n * l.length) := by
  rw [List.flatMap_congr h, flat_ones l fun _ => n]; simp [Nat.mul_comm]
theorem flat_zeros {α : Type} (l : List α) (n : ℕ) {f : α → Bytes} (h : ∀ x ∈ l, f x = zeros n) : l.flatMap f = zeros (n * l.length) := by
  rw [List.flatMap_congr h]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih fun x hx => h x (by simp [hx]), zeros_append, List.length_cons]; congr 1; ring
theorem take_ones {n m : ℕ} (h : m ≤ n) : (ones n).take m = ones m := by simp [ones, h]
theorem drop_ones (n m : ℕ) : (ones n).drop m = ones (n - m) := by simp [ones]
theorem take_zeros (n m : ℕ) : (zeros n).take m = zeros (min m n) := by simp [zeros]
theorem drop_zeros (n m : ℕ) : (zeros n).drop m = zeros (n - m) := by simp [zeros]
theorem part_zeros {n a m : ℕ} (h : a + m ≤ n) : part (zeros n) a m = zeros m := by simp [part, zeros]; omega

variable (τ : Terms)
def desc : Description := ⟨described τ, τ, keys τ⟩
/-- The entry of party j in round k with its signature, the private message from j to l, and the certification of j. -/
def listed (k j : ℕ) : Bytes := ones (τ.entryLen k j + if k = 2 then 4627 else 0)
def priv (j l : ℕ) : Bytes := ones 1568 ++ zeros (32 * (τ.sent j l).length)
def cert (j : ℕ) : Bytes := zeros (τ.secretLen j) ++ ones 64 ++ ones 4627
/-- The message of party j in round k, and the reply to party i. -/
def msg (k j : ℕ) : Bytes :=
  if k = 5 then cert τ j else (listed τ k j :: if k = 3 then (τ.above j).map (priv τ j) else []).flatten
def rep (k i : ℕ) : Bytes := (τ.parties.map (listed τ k)).flatten ++ if k = 3 then (below i).flatMap (priv τ · i) else []
def board (k : ℕ) : Board := ⟨desc τ, k, List.replicate k (ones 64),
  (List.range' 1 (k - 1)).map fun r => τ.parties.map fun j => ones (τ.entryLen r j), if k ≤ 2 then zeros 32 else ones 32,
  if k ≤ 2 then zeros 64 else ones 64, if k = 5 then published τ else []⟩
def made : Bytes := le 4 (described τ).length ++ described τ ++ ones 64 ++ published τ ++ (τ.parties.map (cert τ)).flatten
variable {τ}
theorem priv_length (j l : ℕ) : (priv τ j l).length = τ.privateLen j l := by simp [priv, Terms.privateLen]
theorem cert_length (j : ℕ) : (cert τ j).length = τ.certLen j := by simp [cert, Terms.certLen]
theorem start_eq : Board.start toy (desc τ) = board τ 1 := by simp [Board.start, board, Description.did, HK_toy "description"]
theorem then_ok {α β : Type} {x : Step α} {a : α} {f : α → Step β} {r : Step β} (h : x = .ok a) (k : f a = r) : x >>= f = r := by
  rw [h]; exact k
theorem board_τ (k : ℕ) : (board τ k).d.τ = τ := rfl
theorem board_round (k : ℕ) : (board τ k).round = k := rfl
theorem entry_at {k r j : ℕ} (hr : 1 ≤ r ∧ r < k) (hj : j ∈ τ.parties) : (board τ k).entry r j = ones (τ.entryLen r j) := by
  have l : r - 1 < (board τ k).entries.length := by simp [board]; omega
  rw [Board.entry, getElem!_pos (board τ k).entries _ l]
  simp only [board, List.getElem_map, List.getElem_range', show 1 + 1 * (r - 1) = r by omega]
  exact party_at hj _
theorem deal_at {i l : ℕ} (hl : l ∈ τ.above i) : τ.listedDeal (ones (τ.entryLen 1 i)) i l = ones 64 := by
  rw [Terms.above, List.mem_range'_1] at hl
  exact part_ones (by simp only [Terms.entryLen]; omega)
theorem test_toy (h : Tame τ) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) {e s : ℕ → Bytes} (he : ∀ j ∈ τ.parties, e j = ones (τ.entryLen k j))
    (hs : k = 2 → ∀ j ∈ τ.parties, (s j).length = 4627) : (board τ k).test toy e s = .ok (if k = 4 then published τ else []) := by
  obtain ⟨h1, h4⟩ := hk
  unfold Board.test
  interval_cases k <;> simp only [Board.Passes, board_τ, board_round]
  · exact then_ok (need_pos fun j hj l hl _ => by rw [he j hj]; exact (deal_at hl).trans (H_toy _ "dkg/deal" _ _).symm) rfl
  · refine then_ok (need_pos fun j hj => ⟨hs rfl j hj, rfl⟩) (then_ok (blame_ok fun _ _ => rfl) (then_ok (blame_ok fun j hj => ?_) rfl))
    rw [entry_at (by omega) hj, Board.coinDigest, H_toy _ "dkg/coin", board_τ]
    exact part_ones (by simp only [Terms.entryLen]; omega)
  · exact then_ok (need_pos fun _ _ => trivial) rfl
  · have o (j : ℕ) (hj : j ∈ τ.parties) : (board τ 4).opened toy j (e j) = zeros (τ.hiddenLen j) := by
      simp only [Board.opened, Board.imagePad, H_toy _ "dkg/image", board_τ]
      rw [entry_at (by omega) hj, drop_ones, ones_length, xor_ones]
      congr 1
      simp only [Terms.entryLen]; omega
    refine then_ok (need_pos fun j hj => ⟨?_, fun p _ => ?_⟩) ?_
    · rw [o j hj, take_zeros]
      congr 1
      simp only [Terms.hiddenLen, Terms.deals]; omega
    · rw [o j hj, drop_zeros, unpackQ, field_zeros]; decide
    rw [pure_ok, if_pos trivial, published, List.flatMap_congr (g := fun j => ones (τ.idsLen j)) fun j hj => ?_, flat_ones,
      flat_zeros _ 4416 fun U hU => ?_]
    · simp only [board, Nat.reduceLeDiff, if_false, ones_append]
    · have m : U ∈ τ.dealt (dealer U) := List.mem_filter.2 ⟨hU, by simp⟩
      have := List.idxOf_lt_length_of_mem m
      rw [o _ (h.fit.dealer U hU)]
      exact part_zeros (by simp only [Terms.hiddenLen, Terms.deals]; omega)
    · rw [entry_at (by omega) hj]
      exact part_ones (by simp only [Terms.entryLen]; omega)
theorem close_toy (h : Tame τ) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) :
    (board τ k).close toy (τ.parties.map (listed τ k)) = .ok (board τ (k + 1)) := by
  have e (j : ℕ) (hj : j ∈ τ.parties) : (τ.parties.map (listed τ k))[j - 1]!.take (τ.entryLen k j) = ones (τ.entryLen k j) := by
    rw [party_at hj]; exact take_ones (by omega)
  unfold Board.close
  simp only [board_τ, board_round]
  refine then_ok (test_toy h hk e fun k2 j hj => by rw [party_at hj, listed, drop_ones, ones_length, if_pos k2]; omega) ?_
  rw [pure_ok, List.map_congr_left e, HK_toy "view"]
  obtain ⟨h1, h4⟩ := hk
  interval_cases k <;> simp [board, H_toy _ "dkg/rho", desc, List.range', take_ones, drop_ones, ones_append] <;> simp [ones, zeros]
theorem relay_toy (h : Tame τ) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) :
    (board τ k).relay toy (τ.parties.map (msg τ k)) = .ok (τ.parties.map (rep τ k), board τ (k + 1)) := by
  have p (j : ℕ) (hj : j ∈ τ.parties) : split ((board τ k).listedLen j :: if k = 3 then (τ.above j).map (τ.privateLen j) else [])
      (τ.parties.map (msg τ k))[j - 1]! = some (listed τ k j :: if k = 3 then (τ.above j).map (priv τ j) else []) := by
    have k5 : k ≠ 5 := by omega
    rw [party_at hj, msg, if_neg k5]
    refine split_flatten _ ?_
    rw [List.map_cons, listed, ones_length]
    congr 1
    split
    · rw [List.map_map]; exact List.map_congr_left fun l _ => priv_length j l
    · rfl
  unfold Board.relay
  simp only [Board.parts, board_τ, board_round]
  refine then_ok (need_pos ⟨by simp [Terms.parties], hk.2⟩) (then_ok (need_pos fun j hj => by erw [p j hj]; rfl) ?_)
  rw [List.map_congr_left (g := listed τ k) fun j hj => by erw [p j hj]; rfl]
  refine then_ok (close_toy h hk) ?_
  rw [pure_ok]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [rep]
  congr 1
  by_cases k3 : k = 3
  · erw [if_pos k3, if_pos k3]
    have hi' := Terms.mem_parties.1 hi
    refine List.flatMap_congr fun j hj => ?_
    rw [below, List.mem_range'_1] at hj
    erw [p j (Terms.mem_parties.2 (by omega)), if_pos k3]
    obtain ⟨n, hn⟩ : ∃ n, i - j = n + 1 := ⟨i - j - 1, by omega⟩
    have l : n < ((τ.above j).map (priv τ j)).length := by simp [Terms.above]; omega
    rw [hn, Option.getD_some, List.getElem!_cons_succ, getElem!_pos ((τ.above j).map (priv τ j)) _ l]
    simp only [Terms.above, List.getElem_map, List.getElem_range']
    congr 1; omega
  · erw [if_neg k3, if_neg k3]
theorem finish_toy : (board τ 5).finish toy (τ.parties.map (msg τ 5)) = .ok (made τ) := by
  unfold Board.finish
  simp only [board_τ, board_round]
  refine then_ok (need_pos ⟨by simp [Terms.parties], trivial⟩) (then_ok (need_pos fun j hj => ?_) rfl)
  rw [party_at hj]
  exact ⟨cert_length j, by simp [msg, cert, board_τ], rfl⟩
end Refine.Ogive.Witness.Gen
