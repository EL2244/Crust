import Refine.SeedEngineFirm.Proof.Desk.Homes
import Refine.SeedEngineFirm.Statement.Relay
/-! # The desk: the replies to the places of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {r : ℕ} {l : Load} {m : List Bytes} {i j p : ℕ}

theorem load_mem (hi : i < (loads P r).length) : (loads P r)[i]! ∈ loads P r := by
  rw [getElem!_pos (loads P r) i hi]; exact List.getElem_mem hi
theorem size_eq {s : Step} (h : ∀ k, s.kind ≠ .Cut k) : size s = ringBytes s.ring s.count.val := by
  unfold size; split
  · exact absurd ‹_› (h _)
  · rfl
theorem no_cut (h : Laid P) (hp : p < P.steps.val.length) : ∀ k, (step P p).kind ≠ .Cut k :=
  h.span.2 _ (step_eq hp ▸ List.getElem_mem hp)
theorem single_bytes (w : ℕ) (n : ¬ InPoints P (single P p w)) : (single P p w).bytes = size (step P p) := by
  unfold InPoints Load.Plain single at n
  unfold single
  dsimp only at n ⊢
  split_ifs at n ⊢ with a b c d
  any_goals rfl
  exact (n (.inr (.inr ⟨⟨_, rfl⟩, c, d⟩))).elim
theorem single_list (w : ℕ) {q : ℕ} : (single P p w).carry = .list q ↔ q = p ∧ IsList (step P p) := by
  unfold single IsList
  dsimp only
  split_ifs with a <;> simp [a, eq_comm]
theorem list_summed (e : l.carry = .list p) : ¬ InPoints P l := by
  rintro (⟨_, c⟩ | ⟨_, c⟩ | ⟨⟨_, c⟩, -⟩) <;> rw [e] at c <;> cases c
theorem unlaid_has {ring : Batch.Ring} (hr : LaneRing ring ∨ ∃ n, ring = .Z n) (d points a count : ℕ) (v : Vec) :
    (unlaid d ring points a count v).Has ring count := by
  rcases hr with (rfl | rfl | rfl) | ⟨n, rfl⟩
  · simp [unlaid, Vec.Has, Vec.ks]
  · simp [unlaid, Vec.Has, Vec.qs]
  · simp [unlaid, Vec.Has, Vec.ss]
  · simp only [unlaid, numbersOf_eq]
    exact two_has _ (by simp)
theorem fold_has {ring : Batch.Ring} {c : ℕ} (L : List Vec) (z : Vec) (hz : z.Has ring c) (all : ∀ x ∈ L, x.Has ring c) :
    (L.foldl Vec.add z).Has ring c := by
  induction L generalizing z with
  | nil => exact hz
  | cons x L ih => exact ih _ (hz.add (all x (by simp))) fun y hy => all y (by simp [hy])
/-- The first byte after vector i. -/
theorem loadAt_succ {all : List Load} (hi : i < all.length) (j : ℕ) :
    loadAt all (i + 1) j = loadAt all i j + if all[i]!.senders.testBit j then all[i]!.bytes else 0 := by
  rw [loadAt, List.take_succ_eq_append_getElem hi, List.filter_append, List.map_append, List.sum_append, getElem!_pos all i hi]
  by_cases c : all[i].senders.testBit j <;> simp [c, loadAt]
theorem loadAt_le {all : List Load} (i j : ℕ) : loadAt all i j ≤ loadAt all all.length j := by
  rw [loadAt, loadAt, List.take_length]
  exact (((List.take_sublist ..).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem mem_sendersAt : j ∈ Desk.sendersAt P r i ↔ j ∈ ranks P ∧ (loads P r)[i]!.senders.testBit (holder P j) := by simp [Desk.sendersAt]

variable (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem place_facts (hl : l ∈ loads P r) : ∀ e ∈ l.places P,
    e.1 < P.steps.val.length ∧ (step P e.1).ring = l.ring ∧ e.2.1 < P.terms.slots.val := by
  obtain ⟨s, _, c⟩ | ⟨q, c⟩ := load_cases (spaced h.laid) h1 h2 hl
  · intro e he
    rw [Load.places, c.carry] at he
    obtain ⟨a, b, -, -, d, -⟩ := c.places e he
    exact ⟨a, b, d.trans_le c.slots⟩
  · rw [c.places]
    simpa using ⟨c.place.1, c.ring.symm, (h.framed.steps q c.place.1).2.2.2.2.2.2.2.1⟩
theorem points_ring (hl : l ∈ loads P r) (hi : InPoints P l) : LaneRing l.ring ∨ ∃ n, l.ring = .Z n := by
  rcases hi with c | ⟨q, c⟩ | ⟨-, -, c⟩
  · obtain ⟨s, _, c⟩ := packed_is (spaced h.laid) h1 h2 hl c
    exact c.ring.imp_right fun ⟨n, e, _⟩ => ⟨n, e⟩
  · exact .inl (.inr (.inl (bare_is h h1 h2 hl c).2.1))
  · exact .inl (.inl c)
/-- A vector that is summed holds one place. -/
theorem summed_single (hl : l ∈ loads P r) (n : ¬ InPoints P l) : IsSingle P l (sole P l) ∧ keys P l = [sole P l] ∧
    l.bytes = ringBytes l.ring (step P (sole P l)).count.val := by
  obtain ⟨s, _, c⟩ | ⟨q, c⟩ := load_cases (spaced h.laid) h1 h2 hl
  · exact (n (.inl ⟨_, c.carry⟩)).elim
  have e : sole P l = q := by rw [sole, c.places]; rfl
  rw [e, keys, c.places, c.ring, ← size_eq (no_cut h.laid c.place.1)]
  obtain ⟨-, -, w, rfl⟩ := id c.place
  exact ⟨c, rfl, single_bytes w n⟩
/-- The senders of a vector, as holders. -/
theorem senders_listed (hi : i < (loads P r).length) : (Desk.sendersAt P r i).map (holder P) = listed (loads P r)[i]!.senders := by
  have sub : ∀ j, (loads P r)[i]!.senders.testBit j → (preparers P).testBit j := by
    obtain ⟨s, _, c⟩ | ⟨q, c⟩ := load_cases (spaced h.laid) h1 h2 (load_mem hi)
    · rw [c.senders]; exact fun _ => id
    · rw [c.senders]; exact fun _ => h.framed.sender_prepares c.place.1
  have e : (Desk.sendersAt P r i).map (holder P) = (allTargets P).filter (loads P r)[i]!.senders.testBit := by
    conv_rhs => rw [← map_holder P, List.filter_map]
    rfl
  rw [e, allTargets, listed, listed, List.filter_filter]
  refine List.filter_congr fun j _ => ?_
  by_cases c : (loads P r)[i]!.senders.testBit j
  · simp only [c, Nat.testBit_or, sub j c, Bool.true_or, Bool.and_self]
  · simp only [c, Bool.false_and]
/-- The replies of vector i name its places, and have their sizes. -/
theorem replies_facts (hi : i < (loads P r).length) : (∀ q, q ∈ (repliesAt P m r i).map (·.1) ↔ q ∈ keys P (loads P r)[i]!) ∧
    ∀ a ∈ repliesAt P m r i, a.1 < P.steps.val.length ∧ a.2.length = size (step P a.1) := by
  have hl := load_mem hi
  have pf := place_facts h h1 h2 hl
  unfold repliesAt
  dsimp only
  split
  · rename_i c
    simp only [openedOf, keys, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨fun q => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨_, ⟨s, -, e, ⟨he, -⟩, rfl⟩, rfl⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, ⟨_, (pf e he).2.2, e, ⟨he, rfl⟩, rfl⟩, rfl⟩
    · rintro _ ⟨s, -, e, ⟨he, -⟩, rfl⟩
      obtain ⟨a, b, -⟩ := pf e he
      exact ⟨a, by rw [size_eq (no_cut h.laid a), b]; exact (unlaid_has (points_ring h h1 h2 hl c) ..).encode_length (b ▸ (h.framed.sized a).ring)⟩
  · rename_i c
    obtain ⟨s, k, -⟩ := summed_single h h1 h2 hl c
    have ok : RingOk (loads P r)[i]!.ring := s.ring ▸ (h.framed.sized s.place.1).ring
    refine ⟨fun q => by rw [k]; rfl, fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨s.place.1, ?_⟩
    rw [size_eq (no_cut h.laid s.place.1), ← s.ring]
    refine (fold_has _ _ (Vec.has_zero ..) fun x hx => ?_).encode_length ok
    obtain ⟨j, -, e⟩ := List.mem_filterMap.1 hx
    exact has_of_decode ok ((if_neg c).symm.trans e)
/-- The reply to place p among the first k vectors. -/
def shownTo (P : Plan) (m : List Bytes) (r k p : ℕ) : Bytes := (((List.range k).flatMap (repliesAt P m r)).find? (·.1 = p)).elim [] (·.2)
theorem shownTo_succ (hi : i < (loads P r).length) :
    shownTo P m r (i + 1) p = ((repliesAt P m r i).find? (·.1 = p)).elim (shownTo P m r i p) (·.2) := by
  rw [shownTo, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.find?_append]
  cases e : (repliesAt P m r i).find? (·.1 = p) with
  | none => rw [Option.or_none]; rfl
  | some a =>
    rw [List.find?_eq_none.2 fun b hb c => ?_]
    · rfl
    obtain ⟨k, hk, hb⟩ := List.mem_flatMap.1 hb
    have hk := List.mem_range.1 hk
    have e1 : a.1 = p := by simpa using List.find?_some e
    have := home_unique h.laid h1 h2 (hk.trans hi) hi (((replies_facts h h1 h2 (hk.trans hi)).1 p).1 (List.mem_map.2 ⟨b, hb, of_decide_eq_true c⟩))
      (((replies_facts h h1 h2 hi).1 p).1 (List.mem_map.2 ⟨a, List.mem_of_find?_eq_some e, e1⟩))
    omega
theorem shown_mem (hi : i < (loads P r).length) (hp : p ∈ keys P (loads P r)[i]!) : (p, shownAt P m r p) ∈ repliesAt P m r i := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (((replies_facts (m := m) h h1 h2 hi).1 p).2 hp)
  unfold shownAt
  cases c : ((List.range (loads P r).length).flatMap (repliesAt P m r)).find? (·.1 = p) with
  | none => exact (List.find?_eq_none.1 c a (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ha⟩) (decide_eq_true e)).elim
  | some b =>
    obtain ⟨k, hk, hb⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some c)
    have hk := List.mem_range.1 hk
    have e1 : b.1 = p := by simpa using List.find?_some c
    obtain rfl := home_unique h.laid h1 h2 hk hi (((replies_facts h h1 h2 hk).1 p).1 (List.mem_map.2 ⟨b, hb, e1⟩)) hp
    exact e1 ▸ hb
theorem shown_length (hp : p ∈ places P r) : (shownAt P m r p).length = size (step P p) := by
  obtain ⟨i, hi, hk⟩ := home_exists h.laid h1 h2 hp
  exact ((replies_facts h h1 h2 hi).2 _ (shown_mem h h1 h2 hi hk)).2
/-- The reply to a list is the part of its one sender. -/
theorem list_shown (hi : i < (loads P r).length) (e : (loads P r)[i]!.carry = .list p) (hj : j ∈ Desk.sendersAt P r i)
    (good : partAt P m r i j ≠ none) : shownAt P m r p = piece m[j]! (loadAt (loads P r) i (holder P j)) (loads P r)[i]!.bytes ∧
      (decode (step P p).ring (step P p).count.val (shownAt P m r p)).isSome := by
  have n := list_summed (P := P) e
  obtain ⟨s, k, -⟩ := summed_single h h1 h2 (load_mem hi) n
  obtain ⟨lt, -, w, ew⟩ := s.place
  obtain ⟨ep, t, kind⟩ := (single_list w).1 (ew ▸ e)
  have ok := (h.framed.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : (loads P r)[i]!.senders = 2 ^ t.val := by
    rw [s.senders]
    rcases kind with c | c <;> simp only [c] at ok <;> exact ok.2.1
  have one : Desk.sendersAt P r i = [j] := by
    have nd : (Desk.sendersAt P r i).Nodup := List.nodup_range.filter _
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nd (List.nodup_singleton j)).2 fun u => ?_)
    obtain ⟨a, b⟩ := mem_sendersAt.1 hj
    rw [mem_sendersAt, List.mem_singleton]
    rw [hs, Nat.testBit_two_pow, decide_eq_true_eq] at b ⊢
    exact ⟨fun c => holder_inj c.1 a (c.2.symm.trans b), fun c => by subst c; exact ⟨a, b⟩⟩
  obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 good
  have := shown_mem (m := m) h h1 h2 hi (p := p) (by rw [k, ← ep]; exact List.mem_singleton_self _)
  rw [repliesAt] at this
  simp only [if_neg n, one, List.filterMap_cons_some ey, List.filterMap_nil, List.mem_singleton, Prod.mk.injEq, List.foldl] at this
  have d := (if_neg n).symm.trans ey
  have ro : RingOk (loads P r)[i]!.ring := s.ring ▸ (h.framed.sized lt).ring
  rw [(has_of_decode ro d).zero_add, (encode_decode' h.framed.degree ro d).1] at this
  subst ep
  exact ⟨this.2, by rw [this.2, ← s.ring, d]; rfl⟩

end Refine.SeedEngineFirm.Proof.Desk
