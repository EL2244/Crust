import Gyre.Party.Many.Proof.Gifts
import Gyre.Party.Many.Proof.Seats
/-! # The message to a newcomer, read part by part -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Digest)
open Gyre.Party.Bridge (digestOf digestBytes length_digestBytes)
variable {p : Setup} {O : Oracles} {b : Bytes}

theorem take_halves (b : Bytes) : b.take 128 = b.take 64 ++ cut b 64 64 := List.take_add (i := 64) (j := 64)
theorem cut_fits {i n : ℕ} (h : i + n ≤ b.length) : (cut b i n).length = n := by simp [cut]; omega
theorem digest_whole {u : Bytes} (h : u.length = 64) : digestBytes (digestOf u) = u :=
  List.ext_getElem (by simp [h]) fun i _ h' => (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h')
/-- A row of digests is the row of its bytes. -/
theorem cut_digests {i n : ℕ} (h : i + 64 * n ≤ b.length) :
    (((List.range n).map fun l => digestOf (cut b (i + 64 * l) 64)).map digestBytes).flatten = cut b i (64 * n) := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.flatten_append, ih (by omega), Nat.mul_succ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [digest_whole (cut_fits (by omega))]
    simp only [cut, List.take_add, List.drop_drop]
theorem ofFn_getD {v : List Fq} (h : v.length = 1280) : List.ofFn (fun k : Fin (5 * 256) => v.getD k 0) = v :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun i _ h' => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h']
/-- A parcel that unpacks is its ciphertext and its values. -/
theorem parcel_parts {w : Bytes} {v} (len : w.length = kemBytes + packedLen 1280) (h : unpack w kemBytes 1280 = some v) :
    w.take kemBytes ++ pack (List.ofFn fun k : Fin (5 * 256) => v.getD k 0) = w := by
  obtain ⟨a, e, -⟩ := unpack_some h
  rw [ofFn_getD a, e, cut, List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop]; omega), List.take_append_drop]
/-- The bytes of one gift, and the place of the gift of giver i. -/
abbrev giftSize (n : ℕ) : ℕ := 64 * n + sigBytes + kemBytes + packedLen 1280
def giftAt (n : ℕ) (givers : List ℕ) (i : ℕ) : ℕ := 129 + givers.length + givers.idxOf i * giftSize n
theorem giftAt_le {n i} {givers : List ℕ} (len : b.length = 129 + givers.length * (1 + giftSize n)) (hi : i ∈ givers) :
    giftAt n givers i + giftSize n ≤ b.length := by
  have := Nat.mul_le_mul_right (giftSize n) (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem hi))
  rw [len, giftAt, Nat.mul_add givers.length, Nat.mul_one]; rw [Nat.succ_mul] at this; omega
/-- The gifts that open, by giver. -/
def opening (O : Oracles) (x : Task) (n j : ℕ) (link : Bytes) (givers : List ℕ) (b : Bytes) : List (ℕ × List Fq) :=
  givers.filterMap fun i => (unwrap O x n j link i b (giftAt n givers i)).map (i, ·)
theorem opening_eq {x n j link} {givers : List ℕ} (nd : givers.Nodup) : ((givers.mapIdx fun k i =>
    (unwrap O x n j link i b (129 + givers.length + k * giftSize n)).map (i, ·)).filterMap id) = opening O x n j link givers b := by
  have : (givers.mapIdx fun k i => (unwrap O x n j link i b (129 + givers.length + k * giftSize n)).map (i, ·)) =
      givers.map fun i => (unwrap O x n j link i b (giftAt n givers i)).map (i, ·) :=
    List.ext_getElem (by simp) fun k h _ => by simp only [List.getElem_mapIdx, List.getElem_map, giftAt, nd.idxOf_getElem]
  rw [this, List.filterMap_map]; rfl
theorem mem_opening {x n j link givers a} : a ∈ opening O x n j link givers b ↔
    a.1 ∈ givers ∧ unwrap O x n j link a.1 b (giftAt n givers a.1) = some a.2 := by
  simp only [opening, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, h, _, e, q⟩ => q ▸ ⟨h, e⟩, fun ⟨h, e⟩ => ⟨_, h, _, e, rfl⟩⟩
theorem opening_sub {x n j link givers} : ((opening O x n j link givers b).map (·.1)).Sublist givers := by
  have key (f : ℕ → Option (List Fq)) (l : List ℕ) : ((l.filterMap fun i => (f i).map (i, ·)).map (·.1)).Sublist l := by
    induction l with
    | nil => exact .slnil
    | cons i l ih => rw [List.filterMap_cons]; cases f i; exacts [ih.cons _, ih.cons₂ _]
  exact key _ _
theorem unwrap_length {x n j link i k v} (h : unwrap O x n j link i b k = some v) : v.length = 1280 := by
  unfold unwrap at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [List.length_mapIdx, (unpack_some hu).1]
/-- The gifts of a message, case by case. -/
theorem gifts_eq (me : Identity) {x : Task} {next old} (hn : x.target = some next) (ho : x.sharing = some old) (j link held) :
    gifts O me x j link held b = if ¬ (x.Valid O ∧ j ∈ next.all ∧ next.keys.getD (j - 1) [] = me.vk ∧ held = none ∧
      O.kemKey (O.linkKemSeed link) = next.linkKey j) then throw .notApproved else (parties b 128 x.who.all).elim (throw .malformed) fun givers =>
      if b.length ≠ 129 + givers.length * (1 + giftSize next.keys.length) then throw .malformed
      else pure (opening O x next.keys.length j link givers b) := by
  simp only [gifts, hn, ho]
  split
  · rfl
  rcases e : parties b 128 x.who.all with _ | givers
  · rfl
  rw [Option.elim_some, ← opening_eq ((parties_some e).2.2.2.1.imp ne_of_lt)]
  dsimp only
  split <;> rfl
end Gyre.Party.Many
