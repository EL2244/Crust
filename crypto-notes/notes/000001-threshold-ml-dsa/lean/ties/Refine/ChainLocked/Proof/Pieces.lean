import Refine.ChainLocked.Proof.Pieces.Head
import Refine.ChainLocked.Proof.Pieces.Longest
import Refine.ChainLocked.Proof.Pieces.Join
/-! # wire.rs: arrivals, and the claims on pieces -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
open alloc.collections.btree.map (BTreeMap)

theorem join_spec (p : wire.Partial) (h : sizeOf' (partialOf p).pieces ≤ Usize.max) :
    p.join ⦃ r => ownedOf r = (partialOf p).pieces.flatMap (·.2) ⦄ := by
  unfold wire.Partial.join wire.Partial.join_loop
  step as ⟨it, hit⟩
  have e : (partialOf p).pieces.flatMap (·.2) = it.items.flatMap ownedOf := by
    simp [partialOf, listOf, hit, List.flatMap_map]
  rw [← flat_length, e] at h
  rw [e]
  refine yields_loop _ it.items (fun pre (out : alloc.vec.Vec U8) => ownedOf out = pre.flatMap ownedOf) _ ?_ ?_
    (yields_values it) [] _ rfl rfl
  · intro s s' st e hI
    simp [wire.Partial.join_loop.body, e, hI]
  · intro pre x rest s s' st hall e hI
    have l := congrArg List.length hI
    rw [hall, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append, ← l] at h
    simp only [bytes_length] at h
    simp only [wire.Partial.join_loop.body, e, bind_tc_ok]
    have : st.val.length + x.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
    step as ⟨o, ho⟩
    exact .inl ⟨_, rfl, by rw [ownedOf, ho, bytes_append, deref_val, List.flatMap_append, ← hI]; simp⟩

theorem good_partial {y : U64 × wire.Partial} {a : wire.Arrivals} (ha : ArrivalsGood a) (hy : y ∈ a.items) :
    Partial.Good (partialOf y.2) := ⟨(rises_entries _).2 (ha.2 y hy).1, (ha.2 y hy).2.2⟩
theorem arrivals_good {a : wire.Arrivals} (ha : ArrivalsGood a) (k) : ∀ p ∈ arrivalsOf a k, Partial.Good p := by
  intro p hp
  unfold arrivalsOf funOf at hp
  split at hp
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact good_partial ha (List.mem_of_find?_eq_some hx)
  · cases hp
/-- A change at the key of a head is a change at its kind and member. -/
theorem arrivals_update (a b : wire.Arrivals) (h : wire.Head) (v : Option wire.Partial)
    (e : ∀ c, look b.items c = if c = 256 * h.kind.val + h.about.val then v else look a.items c) :
    arrivalsOf b = Function.update (arrivalsOf a) (h.kind.val, h.about.val) (v.map partialOf) := by
  funext k
  have := h.about.hBounds
  have t : h.about.val < 256 := by scalar_tac
  by_cases c : k = (h.kind.val, h.about.val)
  · subst c; simp [arrivalsOf, funOf, e, t]
  · rw [Function.update_of_ne c]
    unfold arrivalsOf funOf
    split
    · rw [e, if_neg fun x => c (Prod.ext (by dsimp only; omega) (by dsimp only; omega))]
    · rfl
theorem partial_spec (a : wire.Arrivals) (k : U64) (h : wire.Head) (total : Usize) (ha : Rises a.items) :
    wire.Arrivals.partial a k h total ⦃ p b => b.items = drop a.items k.val ∧ p.head = h ∧ p.total = total ∧ p.pieces.items =
      (((look a.items k.val).filter fun q => q.head = h ∧ q.total = total).map (·.pieces.items)).getD [] ⦄ := by
  unfold wire.Arrivals.partial
  step as ⟨o, b, ho, hb⟩
  rw [key_scalar] at ho hb
  rw [← ho]
  clear ho
  cases o with
  | none => step as ⟨m, hm⟩; simp [hb, hm]
  | some q =>
    dsimp only
    step with head_eq_spec as ⟨c, hc⟩
    split
    · have := hc.1 ‹_›
      split
      · simp_all [Option.filter_some]
      · have n : ¬ q.total = total := ‹_›
        step as ⟨m, hm⟩; simp [Option.filter_some, hb, hm, n]
    · have : q.head ≠ h := fun e => ‹¬ _› (hc.2 e)
      step as ⟨m, hm⟩; simp_all [Option.filter_some]

theorem take_spec (hw : Wide) (a : wire.Arrivals) (h : wire.Head) (total place : Usize) (d : Slice U8) (ha : ArrivalsGood a)
    (hx : (pieceOf (h, total, place, d)).Whole) (ht : total.val < 2 ^ 32) : wire.Arrivals.take a h total place d ⦃ r b =>
      (r.map ownedOf, arrivalsOf b) = (arrivalsOf a).take (pieceOf (h, total, place, d)) ∧ ArrivalsGood b ⦄ := by
  have w := max_eq hw
  have good := (joined_good (arrivals_good ha) hx).1
  rw [take_eq]
  unfold wire.Arrivals.take
  simp only [lift, bind_tc_ok, piece_eq, to_vec_eq]
  split
  · rw [if_pos (by simp only [pieceOf, bytes_length]; scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, ha⟩
  have ne : (pieceOf (h, total, place, d)).total ≠ (pieceOf (h, total, place, d)).data.length := by
    simp only [pieceOf, bytes_length]; scalar_tac
  rw [if_neg ne]
  obtain ⟨f1, f2, -⟩ := fill _ _ (whole_pos hx ne) _ 0 good.1 fun z hz => ⟨good.2 z hz, by omega⟩
  step as ⟨k1, hk1⟩
  step as ⟨k, hk⟩
  have ek : k.val = 256 * h.kind.val + h.about.val := by scalar_tac
  step with partial_spec a k h total ha.1 as ⟨p, b, hb, p1, p2, p3⟩
  have t : h.about.val < 256 := by scalar_tac
  have e0 : entries ownedOf p.pieces.items = ((((arrivalsOf a) (h.kind.val, h.about.val)).filter fun q =>
      q.head = headOf h ∧ q.total = total.val).map (·.pieces)).getD [] := by
    rw [p3, ek]
    simp only [arrivalsOf, funOf, t, if_true]
    cases look a.items (256 * h.kind.val + h.about.val) with
    | none => rfl
    | some q =>
      have : q.total.val = total.val ↔ q.total = total := by scalar_tac
      by_cases c : q.head = h ∧ q.total = total
      · simp [Option.filter_some, partialOf, c, listOf_eq]
      · simp [Option.filter_some, partialOf, headOf_inj, this, c, entries]
  have rp : Rises p.pieces.items := by
    rw [p3]
    cases e : look a.items k.val with
    | none => exact rises_nil
    | some q =>
      by_cases c : q.head = h ∧ q.total = total <;> simp only [Option.filter_some, c, and_self, decide_true, decide_false, if_true]
      · exact (ha.2 (k, q) (mem_of_look e)).1
      · exact rises_nil
  step as ⟨_, m, _, hm⟩
  have em : entries ownedOf m.items = joined (arrivalsOf a) (pieceOf (h, total, place, d)) := by
    rw [hm, entries_put, e0]; rfl
  have lm : m.items.length = (joined (arrivalsOf a) (pieceOf (h, total, place, d))).length := by rw [← em, entries_length]
  have et : (pieceOf (h, total, place, d)).total = total.val := rfl
  rw [et] at f1 f2 ⊢
  dsimp only at f1 f2
  step as ⟨n, hn⟩
  step as ⟨c, hc⟩
  have rb : Rises b.items := hb ▸ ha.1.drop _
  have gb : ArrivalsGood b := ⟨rb, fun y hy => ha.2 y (mem_drop.1 (hb ▸ hy)).1⟩
  have eq : partialOf { p with pieces := m } = ⟨headOf h, total.val, joined (arrivalsOf a) (pieceOf (h, total, place, d))⟩ := by
    rw [partialOf, listOf_eq, em, p1, p2]
  split
  · rw [if_pos (by rw [← lm]; scalar_tac)]
    step with join_spec { p with pieces := m } (by rw [eq]; dsimp only; omega) as ⟨v, hv⟩
    exact ⟨by rw [Option.map_some, hv, eq], arrivals_update a b h none fun c => by rw [hb, look_drop, ek], gb⟩
  · rw [if_neg (by rw [← lm]; scalar_tac)]
    step as ⟨_, b', _, hb'⟩
    refine ⟨rfl, ?_, hb' ▸ rb.put _ _, fun y hy => ?_⟩
    · rw [arrivals_update a b' h (some { p with pieces := m }) fun c => by
        rw [hb', look_put, hb, look_drop, key_scalar, ek]; split <;> simp_all, Option.map_some, eq]; rfl
    · rcases mem_put.1 (hb' ▸ hy) with rfl | hy
      · refine ⟨hm ▸ rp.put _ _, p2 ▸ ht, ?_⟩
        rw [eq, p1, p2]; exact good.2
      · exact gb.2 y hy.1

theorem pieces : Pieces := fun hw => ⟨max_message, by unfold wire.FRONT; decide, by
  unfold wire.INVITE wire.JOIN wire.DEAL wire.LIST wire.CHECK wire.ECHO wire.SPARES wire.SHOW wire.PLAN wire.OPEN wire.TABLE wire.FETCH
    wire.RELAY wire.REPLY wire.PARCEL wire.COLUMN wire.CARD wire.RETIRE; decide, read_spec hw, fun _ _ _ k h hx => longest_spec hw k h hx, by
  unfold wire.Arrivals.Insts.CoreDefaultDefault.default
  step as ⟨m, hm⟩
  exact ⟨by funext k; simp [arrivalsOf, funOf, hm], by simp [ArrivalsGood, hm]⟩,
  fun a x ha hx ht => take_spec hw a x.1 x.2.1 x.2.2.1 x.2.2.2 ha hx ht⟩
theorem joins : Joins := joins'

end Refine.ChainLocked
