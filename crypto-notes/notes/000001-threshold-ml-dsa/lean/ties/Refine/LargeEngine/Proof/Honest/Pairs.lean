import Refine.LargeEngine.Proof.Honest.Groups
/-! # An honest run for pair keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Ends
open Classical Rust Refine.SeedEngine
open large_engine.points (Terms)
open Common (Bytes)
open Refine.Mldsa (read)
open Threes (one_round)
open Refine.SeedEngine.Proof.Setup (mapM_range ok_bind getElem!_range flatMap_length part_flatMap flatMap_piece flatMap_const_length total_const
  mem_others digest_length)
variable {t : Terms}

theorem relay_salts (V : Valid t) (W : Whole t) (f : ℕ → Bytes) (L : ∀ j, (f j).length = 64) :
    pairRelayed t 1 ((List.range t.n.val).map f) = .ok ((List.range t.n.val).map fun _ => (List.range t.n.val).flatMap f) := by
  rw [pairRelayed, if_neg (by simp [V, W]), if_pos rfl, if_pos (by simp [L])]
  simp [List.flatMap_def]
theorem relay_parts (V : Valid t) (W : Whole t) {r : ℕ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (f : ℕ → ℕ → Bytes)
    (L : ∀ j < t.n.val, ∀ v ∈ others t.n.val j, (f j v).length = if r = 2 then 1568 else 32) :
    pairRelayed t r ((List.range t.n.val).map fun j => (others t.n.val j).flatMap (f j)) =
      .ok ((List.range t.n.val).map fun v => (others t.n.val v).flatMap fun j => f j v) := by
  rw [pairRelayed, if_neg (by simp [V, W]; omega), if_neg (by omega), if_pos fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [flatMap_length (L j (List.mem_range.1 hj)), total_const, if_pos (List.mem_range.1 hj)]]
  congr 1
  refine List.map_congr_left fun v hv => List.flatMap_congr fun j hj => ?_
  obtain ⟨hj, ne⟩ := mem_others.1 hj
  rw [getElem!_range _ hj, part_flatMap (L j hj) (List.mem_range.1 hv) ne.symm]
/-- The key of a pair, from the secrets e a b that a sent to b. -/
def pairKey (sid : Bytes) (e : ℕ → ℕ → Bytes) (j l : ℕ) : Bytes :=
  read (oracle "large-engine/setup-pair" (sid ++ two (min j l) (max j l) ++ (e (min j l) (max j l) ++ e (max j l) (min j l)))) 0 32
theorem pairKey_comm (sid e j l) : pairKey sid e j l = pairKey sid e l j := by rw [pairKey, pairKey, min_comm, max_comm]

theorem pairsAgree : PairsAgree := by
  intro κ t d s ⟨size1, size2⟩ V W full apart E
  choose! y E using E
  let n := t.n.val
  let kems := (List.range n).map fun l => κ.key (d l)
  let salt (j : ℕ) : Bytes := digest "large-engine/setup-salt" (s j ++ d j)
  let sid := digest "large-engine/setup-name" (termBytes t ++ kems.flatten ++ (List.range n).flatMap salt)
  let coins (j l : ℕ) : Bytes := read (oracle "large-engine/setup-coins" (d j ++ s j ++ sid ++ two j l)) 0 32
  have E : ∀ j < n, ∀ l ∈ others n j, κ.encaps (κ.key (d l)) (coins j l) = some (y j l) ∧ κ.decaps (d l) (y j l).1 = some (y j l).2 := E
  have flip : ∀ {j l}, j < n → l ∈ others n j → j ∈ others n l := fun hj hl => mem_others.2 ⟨hj, (mem_others.1 hl).2.symm⟩
  have L : ∀ j < n, ∀ l ∈ others n j, (y j l).1.length = 1568 := fun j hj l hl => size2 _ _ _ (E j hj l hl).1
  have S : ∀ l, (salt l).length = 64 := fun _ => digest_length ..
  let a (j : ℕ) : Pairing :=
    ⟨⟨t, j, zeros 64, digest "large-engine/holders" kems.flatten, fun _ => zeros 32, []⟩, 1, kems, d j, s j, salt j, fun _ => zeros 32⟩
  let b (j : ℕ) : Pairing := { a j with sid, fresh := zeros 64, round := 2, held := fun l => if l = j then zeros 32 else
    ((κ.encaps kems[l]! (coins j l)).getD default).2 }
  let got (j : ℕ) : Bytes := (others n j).flatMap fun l => (y l j).1
  let last (j l : ℕ) : Bytes := if l = j then zeros 32 else read (oracle "large-engine/setup-pair" (sid ++ two (min j l) (max j l) ++
    if j < l then (b j).held l ++ (κ.decaps (d j) (part j (fun _ => 1568) (got j) l)).getD []
    else (κ.decaps (d j) (part j (fun _ => 1568) (got j) l)).getD [] ++ (b j).held l)) 0 32
  let owed (j l : ℕ) : Bytes := if l = j then (b j).held l else short (last j (l + j - j)) "large-engine/setup-echo" (sid ++ two l j)
  let c (j : ℕ) : Pairing := { b j with own := zeros 64, round := 3, pair := last j, held := owed j }
  have out : ∀ j < n, ∀ l ∈ others n j, κ.encaps kems[l]! (coins j l) = some (y j l) := fun j hj l hl => by
    rw [getElem!_range _ (mem_others.1 hl).1, (E j hj l hl).1]
  have theirs : ∀ j < n, ∀ l ∈ others n j, κ.decaps (d j) (part j (fun _ => 1568) (got j) l) = some (y l j).2 := fun j hj l hl => by
    rw [part_flatMap (fun l hl => L l (mem_others.1 hl).1 j (flip hj hl)) (mem_others.1 hl).1 (mem_others.1 hl).2,
      (E l (mem_others.1 hl).1 j (flip hj hl)).2]
  have key : ∀ j < n, ∀ l ∈ others n j, last j l = pairKey sid (fun a b => (y a b).2) j l := fun j hj l hl => by
    have ne := (mem_others.1 hl).2
    simp only [last, b, if_neg ne, out j hj l hl, theirs j hj l hl, Option.getD_some, pairKey]
    split
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
  let mac (j l : ℕ) : Bytes := short (pairKey sid (fun a b => (y a b).2) j l) "large-engine/setup-echo" (sid ++ two j l)
  have M : ∀ j l, (mac j l).length = 32 := fun _ _ => by simp [mac, short, Mldsa.read]
  have R1 : ∀ j < n, pairStart κ t j kems (d j) (s j) = .ok (a j, salt j) := fun j hj =>
    if_pos ⟨V, W, hj, by simp [kems, n], getElem!_range _ hj, full j hj, apart, by simp [kems, size1]⟩
  have R2 : ∀ j < n, (a j).step κ ((List.range n).flatMap salt) = .ok (b j, (others n j).flatMap fun l => (y j l).1) := fun j hj => by
    rw [Pairing.step, if_pos rfl, Pairing.encapsulate]
    rw [if_neg (by rw [flatMap_const_length _ 64 _ fun l _ => S l]; simp [a, n, Ring3.n]), if_neg]
    · exact congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun l hl => congrArg (fun x => (Option.getD x default).1) (out j hj l hl)))
    · rintro (bad | ⟨l, hl, bad⟩)
      · exact bad (by rw [flatMap_piece _ 64 _ (fun l _ => S l) j (by simpa)]; simp [a])
      · exact nomatch (out j hj l hl).symm.trans bad
  have R3 : ∀ j < n, (b j).step κ (got j) = .ok (c j, (others n j).flatMap (mac j)) := fun j hj => by
    rw [Pairing.step, if_neg (by simp [b]), if_pos rfl, Pairing.confirm]
    rw [if_neg]
    · refine congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun l hl => congrArg (short · _ _) ?_))
      show last j (j + l - j) = _
      rw [Nat.add_sub_cancel_left, key j hj l hl]
    · rintro (bad | ⟨l, hl, bad⟩)
      · exact bad (by rw [flatMap_length (fun l hl => L l (mem_others.1 hl).1 j (flip hj hl)), total_const, if_pos hj]; rfl)
      · exact nomatch (theirs j hj l hl).symm.trans bad
  have R4 : ∀ j < n, (c j).finish ((others n j).flatMap fun l => mac l j) = .ok (c j).toRing3 := fun j hj => by
    rw [Pairing.finish, if_neg (by simp [c]), if_neg, if_pos]
    · refine List.flatMap_congr fun l hl => ?_
      simp only [c, owed, if_neg (mem_others.1 hl).2, Nat.add_sub_cancel, key j hj l hl, mac, pairKey_comm sid _ l j]
    · rw [flatMap_length (len := fun _ => 32) fun l _ => M l j, total_const, if_pos hj]
      exact fun h => h rfl
  refine ⟨fun j => (c j).toRing3, ?_, fun j hj => ⟨rfl, rfl, fun l hl => ⟨rfl, rfl, fun ne => ?_⟩⟩, fun _ _ => rfl⟩
  · have r0 := mapM_range (fun j => pairStart κ t j kems (d j) (s j)) id _ _ R1
    have r1 := one_round (·.step κ) a _ _ _ (relay_salts V W _ S) R2
    have r2 := one_round (·.step κ) b _ _ _ (relay_parts V W le_rfl (by omega) (fun j l => (y j l).1) L) R3
    have r3 := one_round Pairing.finish c _ _ _ (relay_parts V W (by omega) le_rfl mac fun j _ l _ => M j l) R4
    rw [List.map_id] at r0
    rw [honestPairs, r0, ok_bind, r1, ok_bind, r2, ok_bind, r3]
  · show last j l = last l j
    rw [key j hj l (mem_others.2 ⟨hl, ne⟩), key l hl j (mem_others.2 ⟨hj, ne.symm⟩), pairKey_comm]

end Refine.LargeEngine.Proof.Ends
