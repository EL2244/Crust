import Refine.SeedEngine.Proof.PartHash
import Refine.SeedEngine.Proof.Relay.Chain
import Refine.SeedEngine.Statement.UnseenRelay
/-! # Parts of replies: facts on the specification -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable {P : Plan}

theorem enter_at (L : List Step) (same : ∀ s ∈ L, ∀ t ∈ L, s.unseen.val ≠ 0 → t.unseen.val ≠ 0 → t.part = s.part → t.unseen = s.unseen) :
    ∀ s ∈ L, s.unseen.val ≠ 0 → (L.foldl enterPart [])[s.part.val]? = some s.unseen.val := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L t ih =>
    intro s hs d
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, enterPart]
    have old := ih fun a ha b hb => same a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    split
    · rename_i z
      rcases List.mem_append.1 hs with m | m
      · exact old s m d
      · rw [List.mem_singleton.1 m] at d; exact absurd z d
    · rename_i z
      by_cases e : t.part = s.part
      · rw [same s hs t (by simp) d z e, e, List.getElem?_set_self (by simp; omega)]
      · have m : s ∈ L := (List.mem_append.1 hs).resolve_right fun m => e (by rw [List.mem_singleton.1 m])
        have o := old s m d
        rw [List.getElem?_set_ne fun c => e (UScalar.eq_of_val_eq c), List.getElem?_append_left (List.getElem?_eq_some_iff.1 o).1, o]
theorem unseen_at (h : Framed P) (hq : PartsOk P) {r p : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : p ∈ places P r)
    (d : (step P p).unseen.val ≠ 0) : (unseenSets P r)[(step P p).part.val]? = some (step P p).unseen.val := by
  refine enter_at _ (fun s hs t ht a b e => ?_) _ (List.mem_map_of_mem hp) d
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
  obtain ⟨x1, x2⟩ := (h.mem_places h1 h2).1 hx
  obtain ⟨y1, y2⟩ := (h.mem_places h1 h2).1 hy
  exact (hq x x1 a).2.2.2 y y1 b (UScalar.eq_of_val_eq (y2.trans x2.symm)) e
theorem _root_.Refine.SeedEngine.Batch.Plain.partsOk (h : Plain P) : PartsOk P := fun _ hp d => absurd (h.seen hp) d
theorem seenBytes_le (s : Step) (v : ℕ) : seenBytes s v ≤ replied s v := by unfold seenBytes; split <;> omega
theorem seen_lt (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (v : ℕ) {l : List ℕ} (hl : l.Sublist (places P r)) :
    (l.map fun p => seenBytes (step P p) v).sum < 2 ^ 44 :=
  (List.sum_le_sum fun p _ => seenBytes_le (step P p) v).trans_lt (h.replies_lt h1 h2 v hl)
theorem seenTo_append (l l' : List Answer) (v : ℕ) : seenTo P (l ++ l') v = seenTo P l v ++ seenTo P l' v := by simp [seenTo]
theorem lists_none (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} {i : ℕ} (hi : i < (places P r).length) {a : Answer}
    (e : answer P r m i = some a) (hk : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k) : a.lists = [] := (whole_answer h h1 h2 hi e hk).2.1
theorem seen_length (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {a : Answer} (e : answer P r m i = some a) {v : ℕ} (hv : v ∈ ranks P) :
    (seenTo P [a] v).length = seenBytes (step P (places P r)[i]!) (holder P v) := by
  obtain ⟨e1, e2⟩ := answer_length h h1 h2 hf hi e hv
  rw [seenBytes, ← e1]
  split
  · rename_i d
    have := lists_none h h1 h2 hi e fun k c => by rw [← e1] at c; simp [Hides, c] at d
    simp [seenTo, this, d]
  · rename_i d
    rw [e1, ← e2]; simp [seenTo, replyTo, d]
theorem seen_pos (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (v : ℕ) :
    0 < seenBytes (step P p) v ↔ Gets (step P p) v ∧ ¬ Hides (step P p) v := by
  rw [seenBytes, ← replied_pos h hp]; split <;> simp [*]
theorem hashesTo_length (r : ℕ) (g : Bytes) (l : List Answer) (v : ℕ) :
    (hashesTo P r g l v).length = 64 * (unseenSets P r).countP (·.testBit (holder P v)) := by
  rw [hashesTo]
  generalize unseenSets P r = Z
  have (n : ℕ) (hn : n ≤ Z.length) : ((List.range n).flatMap fun i => if Z[i]!.testBit (holder P v) then partHash r g i (partBytes l i) else []).length =
      64 * (Z.take n).countP (·.testBit (holder P v)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), List.take_succ_eq_append_getElem hn, List.countP_append,
        List.flatMap_singleton, getElem!_pos Z n hn]
      split <;> simp [*, partHash, digest, Nat.mul_add]
  simpa using this _ le_rfl
theorem seen_total (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (g : Bytes) {m : List Bytes} (hp : Passes P r m) {v : ℕ} (hv : v ∈ ranks P) :
    (seenTo P (answers P r m) v ++ hashesTo P r g (answers P r m) v).length = seenBy P r (holder P v) := by
  obtain ⟨A, hA, e⟩ := answers_of_passes hp
  have e1 : seenTo P (answers P r m) v = (List.range (places P r).length).flatMap fun i => seenTo P [A i] v := by
    rw [e, seenTo, List.flatMap_map]; simp only [seenTo, List.flatMap_singleton]
  rw [List.length_append, hashesTo_length, seenBy, e1, List.length_flatMap]
  congr 1
  conv_rhs => rw [range_places (places P r), List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i hi => seen_length h h1 h2 hp.1 (List.mem_range.1 hi) (hA i (List.mem_range.1 hi)) hv)
/-- One step of the coordinator, with parts and seals. -/
def coordinateAll (P : Plan) (x : Coordinator) (m : List Bytes) : Except Abort (List Bytes) × Coordinator :=
  match coordinate P x m, x.next with
  | (.ok out, y), some r =>
    if 1 ≤ r ∧ r ≤ rounds P then
      let u := unsealed P r x.g m
      let l := answers P r u
      (.ok ((ranks P).map fun v => seenTo P l v ++ hashesTo P r x.g l v ++ (verdictTo P r u v).getD [] ++ sumTo P r m v),
        { y with g := digest "seed-engine/chain" (le 2 r ++ x.g ++ (chainedApart l ++ (partHashes P r x.g l).flatten)) })
    else (.ok out, y)
  | z, _ => z
theorem all_parts (h : P.seals = none) : coordinateAll P = coordinateParts P := by
  funext x m
  simp only [coordinateAll, coordinateParts, unsealed, sumTo, guards_none h, if_true, ne_eq, not_true_eq_false, false_and, if_false,
    List.append_nil]
  rfl
theorem all_plain (h : Plain P) : coordinateAll P = coordinate P := by
  funext x m
  unfold coordinateAll
  split
  · rename_i out y r e en
    split
    · rename_i d
      have none := unseenSets_plain P h d.1 d.2
      generalize eu : unsealed P r x.g m = u
      by_cases ok : ¬ (m.length ≠ (ranks P).length ∨ rounds P + 1 < r ∨ P.run ∧ (r = 0 ∨ r = rounds P + 1)) ∧ Passes P r u
      swap
      · simp only [coordinate, en, if_pos d, eu] at e
        split at e
        · cases e
        · rw [if_neg fun c => ok ⟨‹_›, c⟩] at e; cases e
      obtain ⟨A, hA, ea⟩ := answers_of_passes ok.2
      have seen : ∀ a ∈ answers P r u, a.place.unseen.val = 0 := fun a ha => by
        rw [ea] at ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        have hi := List.mem_range.1 hi
        have z : 0 ∈ ranks P := by
          have := h.preparers_card
          have e : (members (preparers P)).card ≤ (members (preparers P ||| P.parties.outsiders.val)).card :=
            Finset.card_le_card fun j hj => by simp only [mem_members, Nat.testBit_or] at hj ⊢; simp [hj.1, hj.2]
          rw [ranks, List.mem_range, allTargets, listed_length]; omega
        rw [(answer_length h d.1 d.2 ok.2.1 hi (hA i hi) z).1]
        exact h.seen (place_lt h d.1 d.2 hi)
      have e1 (v : ℕ) : seenTo P (answers P r u) v = replyTo P (answers P r u) v :=
        List.flatMap_congr fun a ha => by simp [Hides, seen a ha]
      have e2 : chainedApart (answers P r u) = chained (answers P r u) := List.flatMap_congr fun a ha => by simp [seen a ha]
      simp only [coordinate, en, if_neg ok.1, if_pos d, eu, if_pos ok.2] at e ⊢
      cases e
      simp [e1, e2, hashesTo, partHashes, none]
    · exact e.symm
  · rfl

end Refine.SeedEngine.Batch.Proof.Relay
