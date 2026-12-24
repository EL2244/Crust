import Gyre.Records.Statement.Typed
import Gyre.Records.Proof.Seeded
import Gyre.Party.Bridge.Proof.Codec
/-! # Sets, lists and headers are fixed by what is hashed of them, and the digests of headers lie at few places of their bytes -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Reading
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Members)
open Gyre.Reshare (Committee)
open Gyre.Keyed (Digest)
open Gyre.Party.Bridge (digestOf digestBytes length_digestBytes length_rows rows_append digests_inj pack_inj digestBytes_inj)
variable {p : Setup} {π : Primitives} {c : Committee p} {M M' : Members p} {i j l : Party p} {G D : Finset (Party p)}

theorem num_same (ok : c.Ok) (hi : i ∈ c.members) (hj : j ∈ c.members) (e : num c i = num c j) : i = j :=
  ok.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
theorem roll_mem : l ∈ roll c M ↔ (M l).isSome := mem_ranked
theorem roll_same (h : ∀ i, (M i).isSome = (M' i).isSome) : roll c M = roll c M' := by simp only [roll, h]
theorem mem_everyone : i ∈ everyone c ↔ i ∈ c.members := by simp [everyone, roll_mem]
/-- The parties of a set, in the order of their points. -/
def ordered (c : Committee p) (G : Finset (Party p)) : List (Party p) := roll c fun i => if i ∈ G then some 0 else none
theorem mem_ordered : i ∈ ordered c G ↔ i ∈ G := by simp [ordered, roll_mem]
theorem ordered_length (c : Committee p) (G : Finset (Party p)) : (ordered c G).length = #G := by
  rw [← List.toFinset_card_of_nodup (l := ordered c G) (ranked_nodup ..)]; congr 1; ext; simp [mem_ordered]
theorem numbers_eq (c : Committee p) (G) : numbers c G = (ordered c G).map (num c) := rfl
theorem mem_numbers {k} : k ∈ numbers c G ↔ ∃ i ∈ G, num c i = k := by simp [numbers_eq, mem_ordered]
theorem numbers_inj (ok : c.Ok) (hG : G ⊆ c.members) (hD : D ⊆ c.members) (e : numbers c G = numbers c D) : G = D := by
  have one {G D : Finset (Party p)} (hG : G ⊆ c.members) (hD : D ⊆ c.members) (e : numbers c G = numbers c D) : G ⊆ D := fun i hi => by
    obtain ⟨l, hl, z⟩ := mem_numbers.1 (e ▸ mem_numbers.2 ⟨i, hi, rfl⟩ : num c i ∈ numbers c D)
    exact num_same ok (hD hl) (hG hi) z ▸ hl
  exact (one hG hD e).antisymm (one hD hG e.symm)
theorem mem_hellos {M : Hellos p π} {y} : y ∈ hellos c M ↔ ∃ i m, M i = some m ∧ y = (num c i, m) := by
  simp only [hellos, List.mem_filterMap, roll_mem, listed, Option.isSome_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨i, _, m, h, e⟩ => ⟨i, m, h, e.symm⟩, fun ⟨i, m, h, e⟩ => ⟨i, by simp [h], m, h, e.symm⟩⟩
theorem hellos_inj (ok : c.Ok) {M M' : Hellos p π} (hM : ∀ i, (M i).isSome → i ∈ c.members) (hM' : ∀ i, (M' i).isSome → i ∈ c.members)
    (e : hellos c M = hellos c M') : M = M' := by
  have one {M M' : Hellos p π} (hM : ∀ i, (M i).isSome → i ∈ c.members) (hM' : ∀ i, (M' i).isSome → i ∈ c.members)
      (e : hellos c M = hellos c M') (i m) (h : M i = some m) : M' i = some m := by
    obtain ⟨l, m', hl, z⟩ := mem_hellos.1 (e ▸ mem_hellos.2 ⟨i, m, h, rfl⟩ : (num c i, m) ∈ hellos c M')
    obtain ⟨a, rfl⟩ := Prod.mk.inj z
    rwa [num_same ok (hM i (by simp [h])) (hM' l (by simp [hl])) a]
  exact funext fun i => Option.ext fun m => ⟨one hM hM' e i m, one hM' hM e.symm i m⟩
theorem pairs_inj (ok : c.Ok) {o o' : Finset (Party p × Party p)} (ho : ∀ y ∈ o, y.1 ∈ c.members ∧ y.2 ∈ c.members)
    (ho' : ∀ y ∈ o', y.1 ∈ c.members ∧ y.2 ∈ c.members) (e : pairs c o = pairs c o') : o = o' := by
  have one {o o' : Finset (Party p × Party p)} (ho : ∀ y ∈ o, y.1 ∈ c.members ∧ y.2 ∈ c.members) (e : pairs c o = pairs c o') : o ⊆ o' := fun ⟨l, i⟩ h => by
    have : (num c l, num c i) ∈ pairs c o' := e ▸ by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_everyone, decide_eq_true_eq]
      exact ⟨l, (ho _ h).1, i, ⟨(ho _ h).2, h⟩, rfl⟩
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_everyone, decide_eq_true_eq, Prod.mk.injEq] at this
    obtain ⟨l', hl', i', ⟨hi', h'⟩, a, b⟩ := this
    obtain rfl : l' = l := num_same ok hl' (ho _ h).1 a
    obtain rfl : i' = i := num_same ok hi' (ho _ h).2 b
    exact h'
  exact (one ho e).antisymm (one ho' e.symm)

/-! ## Headers -/
theorem sums_length (c : Committee p) (k : Head p) :
    (((List.ofFn k.sums).take (c.f + 1)).map List.ofFn).flatten.length = min (c.f + 1) (p.f + 1) * 16 := by
  rw [length_rows (n := 16) (by simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact List.length_ofFn), List.length_map, List.length_take,
    List.length_ofFn]
theorem head_length (c : Committee p) (k : Head p) :
    (k.lines c).length = k.digests.length * 64 + Party.packedLen (min (c.f + 1) (p.f + 1) * 16) := by
  rw [Head.lines, List.length_append, Party.pack_length, sums_length, length_rows (n := 64) (by simp), List.length_map]
/-- The bytes of a header fix it, if its sums vanish above the bound. -/
theorem head_inj {k k' : Head p} (hk : ∀ e, c.f < e.val → k.sums e = 0) (hk' : ∀ e, c.f < e.val → k'.sums e = 0)
    (e : k.lines c = k'.lines c) : k = k' := by
  obtain ⟨a, b⟩ := List.append_inj' e (by rw [Party.pack_length, Party.pack_length, sums_length, sums_length])
  have all (k : Head p) : ∀ u ∈ ((List.ofFn k.sums).take (c.f + 1)).map List.ofFn, u.length = 16 := by
    simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact List.length_ofFn
  have := List.map_injective_iff.2 List.ofFn_injective (rows_append (u := []) (v := []) (all k) (all k')
    (by simp only [List.length_map, List.length_take, List.length_ofFn]) (by rw [pack_inj.1 b])).1
  obtain ⟨d, s⟩ := k; obtain ⟨d', s'⟩ := k'
  obtain rfl := digests_inj.1 a
  refine congrArg (Head.mk d) (funext fun j => ?_)
  by_cases h : c.f < j.val
  · exact (hk j h).trans (hk' j h).symm
  · have := congrArg (·[j.val]?) this
    simpa only [List.getElem?_take_of_lt (show j.val < c.f + 1 by omega), List.getElem?_ofFn, dif_pos j.isLt, Option.some.injEq] using this
theorem lines_eq {h : Party p → Option (Head p)} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (m) :
    lines c h m = ((ordered c D).map fun i => ((h i).map (Head.lines c)).getD []).flatten ++ m.elim [] digestBytes := by
  rw [lines, show roll c _ = ordered c D from roll_same fun i => by
    by_cases hi : i ∈ D
    · simp [hi, (hD i).2 hi]
    · simp [hi, Option.not_isSome_iff_eq_none.1 (mt (hD i).1 hi)], ← List.filterMap_eq_map]
  refine congrArg (List.flatten · ++ _) (List.filterMap_congr fun i hi => ?_)
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 ((hD i).2 (mem_ordered.1 hi))
  simp [e]
theorem lines_size {h : Party p → Option (Head p)} {n} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (a : ∀ i, ∀ k ∈ h i, k.digests.length = n) :
    ∀ u ∈ (ordered c D).map fun i => ((h i).map (Head.lines c)).getD [], u.length = n * 64 + Party.packedLen (min (c.f + 1) (p.f + 1) * 16) := by
  simp only [List.mem_map]
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 ((hD i).2 (mem_ordered.1 hi))
  rw [e, Option.map_some, Option.getD_some, head_length, a i k e]
/-- The bytes of a first view fix its headers and the digest of its matrix, given the dealers and the sizes. -/
theorem lines_inj {h h' : Party p → Option (Head p)} {m m' : Option Digest} {n} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (hD' : ∀ i, (h' i).isSome ↔ i ∈ D)
    (a : ∀ i, ∀ k ∈ h i, k.digests.length = n ∧ ∀ e, c.f < e.val → k.sums e = 0)
    (a' : ∀ i, ∀ k ∈ h' i, k.digests.length = n ∧ ∀ e, c.f < e.val → k.sums e = 0) (e : lines c h m = lines c h' m') : h = h' ∧ m = m' := by
  rw [lines_eq hD, lines_eq hD'] at e
  obtain ⟨e₁, e₂⟩ := rows_append (lines_size hD fun i k z => (a i k z).1) (lines_size hD' fun i k z => (a' i k z).1) (by simp only [List.length_map]) e
  refine ⟨funext fun i => ?_, ?_⟩
  · by_cases hi : i ∈ D
    · obtain ⟨k, z⟩ := Option.isSome_iff_exists.1 ((hD i).2 hi)
      obtain ⟨k', z'⟩ := Option.isSome_iff_exists.1 ((hD' i).2 hi)
      have := List.map_inj_left.1 e₁ i (mem_ordered.2 hi)
      rw [z, z'] at this ⊢
      rw [head_inj (a i k z).2 (a' i k' z').2 this]
    · rw [Option.not_isSome_iff_eq_none.1 (mt (hD i).1 hi), Option.not_isSome_iff_eq_none.1 (mt (hD' i).1 hi)]
  · rcases m with _ | d <;> rcases m' with _ | d'
    · rfl
    · simpa using congrArg List.length e₂
    · simpa using congrArg List.length e₂
    · rw [digestBytes_inj.1 e₂]

/-! ## The places of digests -/
theorem digestOf_append (d : Digest) (u : Bytes) : digestOf (digestBytes d ++ u) = d := funext fun i => by
  rw [digestOf, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  exact List.getElem_ofFn _
theorem drop_rows {α : Type} {n} {L : List (List α)} (h : ∀ u ∈ L, u.length = n) {k} {u} (e : L[k]? = some u) (v : List α) :
    ∃ w, (L.flatten ++ v).drop (k * n) = u ++ w := by
  induction L generalizing k with
  | nil => simp at e
  | cons a L ih =>
    rcases k with _ | k
    · cases e; exact ⟨L.flatten ++ v, by simp⟩
    · obtain ⟨w, z⟩ := ih (fun u hu => h u (.tail _ hu)) (k := k) (by simpa using e)
      refine ⟨w, ?_⟩
      rw [List.flatten_cons, List.append_assoc, Nat.succ_mul, add_comm, ← List.drop_drop, List.drop_left' (h a (.head _)), z]
/-- The digests at the places where a view of `n` headers can hold one: at its end, and in the first `T` places of each of `T` headers,
with or without a digest behind the headers. -/
def places (T n : ℕ) (b : Bytes) : Finset Digest := insert (digestOf (b.drop (b.length - 64)))
  ((({0, 64} : Finset ℕ) ×ˢ range T ×ˢ range T).image fun y => digestOf (b.drop (y.2.1 * ((b.length - y.1) / n) + y.2.2 * 64)))
theorem places_card (T n b) : #(places T n b) ≤ 2 * T ^ 2 + 1 :=
  (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans (by simp [sq])))
theorem matrix_mem (T n) (h : Party p → Option (Head p)) (d : Digest) : d ∈ places T n (lines c h (some d)) := by
  refine mem_insert.2 (.inl ?_)
  rw [lines, Option.elim_some, List.length_append, length_digestBytes, Nat.add_sub_cancel, List.drop_left]
  simpa using (digestOf_append d []).symm
theorem digest_mem {h : Party p → Option (Head p)} {n T} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (a : ∀ i, ∀ k ∈ h i, k.digests.length = n)
    (hn : n ≤ T) (hT : #D ≤ T) (m) {k} (hk : h i = some k) {d} (hd : d ∈ k.digests) : d ∈ places T (numbers c D).length (lines c h m) := by
  have hi : i ∈ ordered c D := mem_ordered.2 ((hD i).1 (by simp [hk]))
  obtain ⟨x, hx, ex⟩ := List.getElem_of_mem hi
  obtain ⟨y, hy, ey⟩ := List.getElem_of_mem hd
  have sz := lines_size (c := c) hD a
  obtain ⟨w, hw⟩ := drop_rows sz (k := x) (u := k.lines c) (by simp [hx, ex, hk]) (m.elim [] digestBytes)
  obtain ⟨w', hw'⟩ := drop_rows (L := k.digests.map digestBytes) (n := 64) (by simp) (k := y) (u := digestBytes d) (by simp [hy, ey])
    (Party.pack (((List.ofFn k.sums).take (c.f + 1)).map List.ofFn).flatten ++ w)
  refine mem_insert.2 (.inr (mem_image.2 ⟨((m.elim [] digestBytes).length, x, y), ?_, ?_⟩))
  · rw [ordered_length] at hx
    rw [a i k hk] at hy
    simp only [mem_product, mem_range]
    exact ⟨by cases m <;> simp, by omega, by omega⟩
  · dsimp only
    rw [lines_eq hD, List.length_append, Nat.add_sub_cancel, length_rows sz, numbers_eq, List.length_map, List.length_map,
      Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hx), ← List.drop_drop, hw, Head.lines, List.append_assoc, hw', digestOf_append]
end Gyre.Records.Typed.Lifted.Reading
