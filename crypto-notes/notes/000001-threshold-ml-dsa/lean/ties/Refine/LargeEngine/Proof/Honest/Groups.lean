import Refine.LargeEngine.Statement.Honest
import Refine.LargeEngine.Proof.Honest.Order
import Refine.SeedEngine.Proof.Setup.Honest
/-! # An honest run for keys of three -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Classical Rust Refine.SeedEngine Pairs
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof.Setup (mapM_range ok_bind getElem!_range flatMap_length part_flatMap padded_padded flatMap_piece)
variable {t : Terms} {k : ℕ → Ring3} {j : ℕ} {sid : Bytes}

/-! ## The coordinator -/
theorem one_round {σ τ : Type} {n : ℕ} {relay : List Bytes → Except Abort (List Bytes)} (f : σ → Bytes → Except Abort τ) (a : ℕ → σ)
    (m rep : ℕ → Bytes) (b : ℕ → τ) (R : relay ((List.range n).map m) = .ok ((List.range n).map rep))
    (H : ∀ j < n, f (a j) (rep j) = .ok (b j)) : roundOf relay f ((List.range n).map fun j => (a j, m j)) = .ok ((List.range n).map b) := by
  unfold roundOf
  rw [List.map_map]
  erw [R]
  show List.mapM _ (List.zip _ _) = _
  rw [List.zip_map']
  exact mapM_range _ _ _ _ H
theorem relay_salts (V : Valid t) (W : Whole t) (f : ℕ → Bytes) (L : ∀ j, (f j).length = 64) :
    groupRelayed t 1 ((List.range t.n.val).map f) = .ok ((List.range t.n.val).map fun _ => (List.range t.n.val).flatMap f) := by
  rw [groupRelayed, if_neg (by simp [V, W]), if_pos rfl, if_pos (by simp [L])]
  simp [List.flatMap_def]
theorem relay_parts (V : Valid t) (W : Whole t) {r : ℕ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (f : ℕ → ℕ → Bytes)
    (L : ∀ j v, (f j v).length = groupPart t.n.val r j v) :
    groupRelayed t r ((List.range t.n.val).map fun j => (others t.n.val j).flatMap (f j)) =
      .ok ((List.range t.n.val).map fun v => (others t.n.val v).flatMap fun j => f j v) := by
  rw [groupRelayed, if_neg (by simp [V, W]; omega), if_neg (by omega),
    if_pos fun j hj => by rw [getElem!_range _ hj, flatMap_length fun v _ => L j v]]
  congr 1
  refine List.map_congr_left fun v hv => List.flatMap_congr fun j hj => ?_
  obtain ⟨hj, ne⟩ := mem_others.1 hj
  rw [getElem!_range _ hj, part_flatMap (fun v _ => L j v) (List.mem_range.1 hv) ne.symm]

/-! ## The values of the run -/
variable (t k sid)
/-- The key of a group, the keys from j to v under their stream, the digest of the keys that j and l hold, and the MAC from a to c. -/
def trueKey (G : List ℕ) : Bytes := short ((k (role G 0)).pair (role G 1)) "large-engine/group-key" (sid ++ G.flatMap (le 1))
def trueSend (j v : ℕ) : Bytes :=
  padded (prf ((k j).pair v) "large-engine/group-send" (sid ++ two j v)) ((sentBy t.n.val j j v).flatMap (trueKey k sid))
def trueBoth (j l : ℕ) : Bytes := digest "large-engine/group-both" (((others t.n.val j).filter (· ≠ l)).flatMap fun c =>
  let G := triple3 (min l c) (max l c) j
  digest "large-engine/group-hash" (trueKey k sid G ++ sid ++ G.flatMap (le 1)))
def trueMac (a c : ℕ) : Bytes := short ((k a).pair c) "large-engine/group-echo" (sid ++ two a c ++ trueBoth t k sid a c)
/-- The keys of j after step 2. -/
def halfKeys (j : ℕ) : List Bytes := (groupsOf t.n.val j).map fun G => if role G 2 = j then zeros 32 else trueKey k sid G
variable {t k sid}
theorem trueBoth_comm (j l : ℕ) : trueBoth t k sid j l = trueBoth t k sid l j := by
  simp only [trueBoth, thirds_comm t.n.val j l, triple_ends j l]
theorem trueKey_length (G : List ℕ) : (trueKey k sid G).length = 32 := short_length ..
theorem trueSend_length (j v : ℕ) : (trueSend t k sid j v).length = 32 * (carriedBy t.n.val j j v).length := by
  rw [trueSend, padded_length, flat_length fun G _ => trueKey_length G, carried_sent, List.length_map]

/-! ## The steps -/
theorem make_ok (K : Joint t k) (hj : j < t.n.val) (salt : ℕ → Bytes) (L : ∀ l, (salt l).length = 64)
    (S : sid = digest "large-engine/group-name" ((k j).sid ++ (List.range t.n.val).flatMap salt)) :
    Grouping.step ⟨k j, 1, salt j, []⟩ ((List.range t.n.val).flatMap salt) =
      .ok (⟨{ k j with sid := sid, groups := halfKeys t k sid j }, 2, salt j, []⟩, (others t.n.val j).flatMap (trueSend t k sid j)) := by
  obtain ⟨terms, me, -⟩ := K j hj
  have keys : ((groupsOf t.n.val j).map fun G => if role G 2 = j then zeros 32 else
      short ((k j).pair (role G 0 + role G 1 - j)) "large-engine/group-key" (sid ++ G.flatMap (le 1))) = halfKeys t k sid j := by
    refine List.map_congr_left fun G hG => ite_congr rfl (fun _ => rfl) fun c => ?_
    obtain ⟨⟨h0, h1, -⟩, ⟨ne, -⟩, e | e | e⟩ := roles_of hG hj
    · rw [trueKey, e, Nat.add_sub_cancel_left]
    · rw [trueKey, e, Nat.add_sub_cancel, ((K j hj).2.2 _ h0).2.2 (e ▸ ne)]
    · exact absurd e c
  rw [Grouping.step, if_pos rfl, Grouping.make]
  simp only [Grouping.all, Grouping.stream, Ring3.rest, Ring3.n, terms, me, ← S, keys]
  rw [if_neg (by rw [flat_length fun l _ => L l]; simp), if_neg (by rw [flatMap_piece _ 64 _ (fun l _ => L l) j (by simpa)]; simp)]
  refine congrArg Except.ok (Prod.ext rfl (List.flatMap_congr fun v hv => ?_))
  rw [trueSend, Nat.add_sub_cancel_left, carried_sent, List.flatMap_map]
  refine congrArg _ (List.flatMap_congr fun G hG => ?_)
  obtain ⟨hG, e⟩ := List.mem_filter.1 hG
  rw [halfKeys, map_place _ hG, if_neg ((of_decide_eq_true e).2 ▸ (mem_others.1 hv).2)]

theorem echo_ok (K : Joint t k) (hj : j < t.n.val) (salt : Bytes) :
    Grouping.step ⟨{ k j with sid := sid, groups := halfKeys t k sid j }, 2, salt, []⟩ ((others t.n.val j).flatMap fun i => trueSend t k sid i j) =
      .ok (⟨{ k j with sid := sid, groups := (groupsOf t.n.val j).map (trueKey k sid) }, 3, salt,
        (others t.n.val j).flatMap fun i => trueMac t k sid i j⟩, (others t.n.val j).flatMap (trueMac t k sid j)) := by
  obtain ⟨terms, me, pair⟩ := K j hj
  have L : ∀ i ∈ others t.n.val j, (trueSend t k sid i j).length = 32 * (carriedBy t.n.val j i j).length := fun i hi => by
    rw [trueSend_length, carried_sent, carried_sent, List.length_map, List.length_map, sentBy_ends (mem_others.1 hi).1 hj]
  have whole := flatMap_length L
  have piece := fun i (hi : i ∈ others t.n.val j) => part_flatMap L (mem_others.1 hi).1 (mem_others.1 hi).2
  generalize ((others t.n.val j).flatMap fun i => trueSend t k sid i j) = b at whole piece ⊢
  have keys : ((groupsOf t.n.val j).zipIdx.map fun G => if role G.1 2 = j then
      ((padded (prf ((k j).pair (role G.1 0 + j - j)) "large-engine/group-send" (sid ++ two (role G.1 0) j))
        (part j (fun i => 32 * (carriedBy t.n.val j i j).length) b (role G.1 0))).drop
          (32 * (carriedBy t.n.val j (role G.1 0) j).idxOf G.2)).take 32
      else (halfKeys t k sid j)[G.2]!) = (groupsOf t.n.val j).map (trueKey k sid) := by
    rw [zip_groups, List.map_map]
    refine List.map_congr_left fun G hG => ?_
    dsimp only [Function.comp]
    split <;> rename_i c
    · obtain ⟨⟨h0, -⟩, ⟨-, ne, -⟩, -⟩ := roles_of hG hj
      rw [c] at ne
      have mem : G ∈ sentBy t.n.val j (role G 0) j := List.mem_filter.2 ⟨hG, by simp [c]⟩
      rw [Nat.add_sub_cancel, piece _ (mem_others.2 ⟨h0, ne⟩), trueSend, (pair _ h0).2.2 ne, padded_padded, sent_place mem,
        ← sentBy_ends h0 hj, flatMap_piece _ 32 _ (fun G _ => trueKey_length G) _ (List.idxOf_lt_length_of_mem mem), List.getElem_idxOf]
    · rw [halfKeys, map_place _ hG, if_neg c]
  have both : ∀ l ∈ others t.n.val j, digest "large-engine/group-both" (((others t.n.val j).filter (· ≠ l)).flatMap fun c =>
      digest "large-engine/group-hash" (((groupsOf t.n.val j).map (trueKey k sid))[(groupsOf t.n.val j).idxOf (triple3 (min l c) (max l c) j)]! ++
        sid ++ (triple3 (min l c) (max l c) j).flatMap (le 1))) = trueBoth t k sid j l := fun l hl =>
    congrArg _ (List.flatMap_congr fun c hc => by rw [map_place _ (third_member hl hc)])
  rw [Grouping.step, if_neg (by simp), if_pos rfl, Grouping.echo]
  simp only [Grouping.all, Grouping.stream, Ring3.rest, Ring3.n, terms, me, keys]
  rw [if_neg (by simp [whole])]
  refine congrArg Except.ok (Prod.ext (congrArg (Grouping.mk _ 3 salt) (List.flatMap_congr fun l hl => ?_)) (List.flatMap_congr fun l hl => ?_))
  · rw [Nat.add_sub_cancel, both l hl, trueMac, trueBoth_comm l j, (pair l (mem_others.1 hl).1).2.2 (mem_others.1 hl).2]
  · rw [Nat.add_sub_cancel_left, both l hl, trueMac]

theorem groupsAgree : GroupsAgree := by
  intro t k s V W full K none
  let salt (j : ℕ) : Bytes := digest "large-engine/group-salt" (s j ++ (k j).sid ++ le 1 (k j).me)
  have L : ∀ l, (salt l).length = 64 := fun _ => digest_length ..
  let sid := digest "large-engine/group-name" ((k 0).sid ++ (List.range t.n.val).flatMap salt)
  refine ⟨fun j => { k j with sid := sid, groups := (groupsOf t.n.val j).map (trueKey k sid) }, ?_,
    fun j hj => ⟨(K j hj).1, (K j hj).2.1, fun l hl => ⟨rfl, ((K j hj).2.2 l hl).2⟩⟩,
    fun j hj => ⟨rfl, List.length_map _, fun l _ G hG hl => ?_⟩⟩
  · have r0 := mapM_range (fun j => grouping (k j) (s j)) id (fun j => (⟨k j, 1, salt j, []⟩, salt j)) t.n.val fun j hj => if_pos ⟨none j hj, full j hj⟩
    have r1 := one_round Grouping.step _ _ _ _ (relay_salts V W salt L) fun j hj =>
      make_ok (sid := sid) K hj salt L (by rw [((K j hj).2.2 0 (by omega)).1])
    have r2 := one_round Grouping.step _ _ _ _ (relay_parts V W le_rfl (by omega) (trueSend t k sid) trueSend_length) fun j hj =>
      echo_ok K hj (salt j)
    have r3 := one_round Grouping.finish (fun j => ⟨{ k j with sid := sid, groups := (groupsOf t.n.val j).map (trueKey k sid) }, 3, salt j,
        (others t.n.val j).flatMap fun i => trueMac t k sid i j⟩) _ _
      (fun j => { k j with sid := sid, groups := (groupsOf t.n.val j).map (trueKey k sid) })
      (relay_parts V W (by omega) le_rfl (trueMac t k sid) fun _ _ => short_length ..) fun j _ => by simp [Grouping.finish]
    rw [List.map_id] at r0
    rw [honestGroups, r0, ok_bind, r1, ok_bind, r2, ok_bind, r3]
  · dsimp only
    rw [map_place _ hG, map_place _ (group_of_member hG hj hl)]

end Refine.LargeEngine.Proof.Threes
