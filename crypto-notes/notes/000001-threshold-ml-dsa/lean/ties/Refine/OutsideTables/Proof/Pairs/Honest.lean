import Refine.OutsideTables.Statement.Pairs
import Refine.SeedEngine.Proof.Setup
/-! # An honest run for pair keys -/
noncomputable section
namespace Refine.OutsideTables.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.pairs (Pairing)
open Refine.SeedEngine.Proof.Setup
set_option linter.unusedSimpArgs false
variable {κ : Kem} {n : ℕ}

theorem round_ok {β : Type} (f : Party → Bytes → Except Abort β) (r : ℕ) (a : ℕ → Party) (m rep : ℕ → Bytes) (b : ℕ → β)
    (R : relayed n r ((List.range n).map m) = .ok ((List.range n).map rep)) (H : ∀ j < n, f (a j) (rep j) = .ok (b j)) :
    (relayed n r (((List.range n).map fun j => (a j, m j)).map (·.2)) >>= fun replies =>
      (((List.range n).map fun j => (a j, m j)).zip replies).mapM fun x => f x.1.1 x.2) = .ok ((List.range n).map b) := by
  rw [List.map_map]
  erw [R]
  show List.mapM _ (List.zip _ _) = _
  rw [List.zip_map']
  exact mapM_range _ _ _ _ H
theorem relay_salts (f : ℕ → Bytes) (L : ∀ j, (f j).length = 64) :
    relayed n 1 ((List.range n).map f) = .ok ((List.range n).map fun _ => (List.range n).flatMap f) := by
  rw [relayed, if_neg (by simp), if_pos rfl, if_pos (by simp [L])]
  simp [List.flatMap_def]
theorem relay_parts {r : ℕ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (f : ℕ → ℕ → Bytes) (L : ∀ j < n, ∀ v ∈ others n j, (f j v).length = if r = 2 then 1568 else 32) :
    relayed n r ((List.range n).map fun j => (others n j).flatMap (f j)) = .ok ((List.range n).map fun v => (others n v).flatMap fun j => f j v) := by
  rw [relayed, if_neg (by simp; omega), if_neg (by omega), if_pos fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [flatMap_length (L j (List.mem_range.1 hj)), total_const, if_pos (List.mem_range.1 hj)]]
  congr 1
  refine List.map_congr_left fun v hv => List.flatMap_congr fun j hj => ?_
  obtain ⟨hj, ne⟩ := mem_others.1 hj
  rw [getElem!_range _ hj, part_flatMap (L j hj) (List.mem_range.1 hv) ne.symm]
/-- The key of a pair, from the secrets e a b that a sent to b. -/
def trueKey (run : Bytes) (e : ℕ → ℕ → Bytes) (j l : ℕ) : Bytes :=
  read (oracle "frazil-outside/pair" (run ++ ends j l ++ (e (min j l) (max j l) ++ e (max j l) (min j l)))) 0 32
theorem trueKey_comm (run e j l) : trueKey run e j l = trueKey run e l j := by rw [trueKey, trueKey, ends, ends, min_comm, max_comm]

theorem agreed_holds : Agreed := by
  intro κ p setup d s kems lists run ⟨size1, size2⟩ row count long apart E
  choose! y E using E
  let n := parties p
  have flip : ∀ {j l}, j < n → l ∈ others n j → j ∈ others n l := fun hj hl => mem_others.2 ⟨hj, (mem_others.1 hl).2.symm⟩
  have L : ∀ j < n, ∀ l ∈ others n j, (y j l).1.length = 1568 := fun j hj l hl => size2 _ _ _ (E j hj l hl).1
  have S : ∀ l, (pairSalt (s l) lists l).length = 64 := fun _ => by simp [pairSalt, digest, Mldsa.read]
  let a (j : ℕ) : Party := ⟨p, j, holdersOf setup, lists, zeros 64, fun _ => zeros 32, 1, kems, d j, s j, pairSalt (s j) lists j⟩
  let b (j : ℕ) : Party := { a j with run, fresh := zeros 64, round := 2, key := fun l => if l = j then zeros 32 else
    ((κ.encaps kems[l]! (pairCoins (d j) (s j) run j l)).getD default).2 }
  let got (j : ℕ) : Bytes := (others n j).flatMap fun l => (y l j).1
  let last (j l : ℕ) : Bytes := if l = j then (b j).key l else
    read (oracle "frazil-outside/pair" (run ++ ends j l ++ if j < l then (b j).key l ++ (κ.decaps (d j) (part j (fun _ => 1568) (got j) l)).getD []
      else (κ.decaps (d j) (part j (fun _ => 1568) (got j) l)).getD [] ++ (b j).key l)) 0 32
  let c (j : ℕ) : Party := { b j with own := zeros 64, round := 3, key := last j }
  have out : ∀ j < n, ∀ l ∈ others n j, κ.encaps kems[l]! (pairCoins (d j) (s j) run j l) = some (y j l) := fun j hj l hl => by
    rw [getElem!_range _ (mem_others.1 hl).1, (E j hj l hl).1]
  have theirs : ∀ j < n, ∀ l ∈ others n j, κ.decaps (d j) (part j (fun _ => 1568) (got j) l) = some (y l j).2 := fun j hj l hl => by
    rw [part_flatMap (fun l hl => L l (mem_others.1 hl).1 j (flip hj hl)) (mem_others.1 hl).1 (mem_others.1 hl).2, (E l (mem_others.1 hl).1 j (flip hj hl)).2]
  have key : ∀ j < n, ∀ l ∈ others n j, (c j).key l = trueKey run (fun a b => (y a b).2) j l := fun j hj l hl => by
    have ne := (mem_others.1 hl).2
    simp only [c, last, b, if_neg ne, out j hj l hl, theirs j hj l hl, Option.getD_some, trueKey]
    split
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
  let mac (j l : ℕ) : Bytes := short (trueKey run (fun a b => (y a b).2) j l) "frazil-outside/pairs-echo" (run ++ (le 1 j ++ le 1 l))
  have R1 : ∀ j < n, pairing κ p j kems setup (d j) (s j) = .ok (a j, pairSalt (s j) lists j) := fun j hj =>
    if_pos ⟨row, hj, by simp [kems], getElem!_range _ hj, count, List.forall_mem_append.2 ⟨by simp [kems, size1], long⟩, apart⟩
  have R2 : ∀ j < n, (a j).step κ ((List.range n).flatMap fun l => pairSalt (s l) lists l) = .ok (b j, (others n j).flatMap fun l => (y j l).1) := fun j hj => by
    rw [Party.step, if_pos rfl, Party.encapsulate]
    rw [if_neg (by rw [flatMap_const_length _ 64 _ fun l _ => S l]; simp [a, n]), if_neg]
    · exact congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun l hl => congrArg (fun x => (Option.getD x default).1) (out j hj l hl)))
    · rintro (bad | ⟨l, hl, bad⟩)
      · exact bad (by rw [flatMap_piece _ 64 _ (fun l _ => S l) j (by simpa)]; simp [a])
      · exact nomatch (out j hj l hl).symm.trans bad
  have R3 : ∀ j < n, (b j).step κ (got j) = .ok (c j, (others n j).flatMap (mac j)) := fun j hj => by
    rw [Party.step, if_neg (by simp [b]), if_pos rfl, Party.pair]
    rw [if_neg]
    · exact congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun l hl => congrArg (short · _ _) (key j hj l hl)))
    · rintro (bad | ⟨l, hl, bad⟩)
      · exact bad (by rw [flatMap_length (fun l hl => L l (mem_others.1 hl).1 j (flip hj hl)), total_const, if_pos hj, mul_comm])
      · exact nomatch (theirs j hj l hl).symm.trans bad
  have R4 : ∀ j < n, (c j).finish ((others n j).flatMap fun l => mac l j) = .ok (c j) := fun j hj => by
    rw [Party.finish, if_neg (by simp [c]), if_neg, if_pos]
    · exact List.flatMap_congr fun l hl => congrArg (short · _ _) ((trueKey_comm ..).trans (key j hj l hl).symm)
    · rw [flatMap_length (len := fun _ => 32) fun l _ => by simp [mac, short, Mldsa.read], total_const, if_pos hj]; simp [c, b, a, n]
  refine ⟨c, ?_, fun j hj => ⟨rfl, rfl, fun l hl => ⟨rfl, rfl, fun ne => ?_⟩⟩⟩
  · have r0 := mapM_range (fun j => pairing κ p j kems setup (d j) (s j)) id _ _ R1
    have r1 := round_ok (Party.step κ) 1 a _ _ _ (relay_salts _ S) R2
    have r2 := round_ok (Party.step κ) 2 b _ _ _ (relay_parts le_rfl (by omega) (fun j l => (y j l).1) L) R3
    have r3 := round_ok Party.finish 3 c _ _ _ (relay_parts (by omega) le_rfl mac fun j _ l _ => by simp [mac, short, Mldsa.read]) R4
    rw [List.map_id] at r0
    unfold honestPairs
    dsimp only
    rw [r0, ok_bind, r1, ok_bind, r2, ok_bind, r3]
  · rw [key j hj l (mem_others.2 ⟨hl, ne⟩), key l hl j (mem_others.2 ⟨hj, ne.symm⟩), trueKey_comm]

end Refine.OutsideTables.Proof.Pairs
