import Refine.FrazilRobust.Statement.Items
import Refine.Frazil.Proof.Stock
/-! The calls of stock.rs. -/
namespace Refine.FrazilRobust.Proof.Stock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Classical
open frazil_robust.stock (Held Ready Mark)
open frazil.view (Name)
open Refine.Frazil (alter ident get_eq count_loop zeros_eq)
open Refine.Frazil.Shelf (index_eq index_mut_eq index_eq' index_mut_eq' remove_eq succ_eq vec_ext alter_val set_eq_alter alter_out findIdx_take)

theorem mark_eq (a b : Mark) : stock.Mark.Insts.CoreCmpPartialEqMark.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [stock.Mark.Insts.CoreCmpPartialEqMark.eq, read_discriminant, stock.Mark.read_discriminant]
theorem mark_ne (a b : Mark) : core.cmp.PartialEq.ne.trait_default stock.Mark.Insts.CoreCmpPartialEqMark a b = ok (!decide (a = b)) :=
  ne_of_eq _ (mark_eq a b)
theorem begins_eq (d : Array U8 64#usize) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.begins d first = ok (decide (bytes first.val <+: bytes d.val)) := by
  refine (spec_imp_exists (m := stock.begins d first) (P := fun r => r = decide (bytes first.val <+: bytes d.val)) ?_).elim fun _ h => h.2 ▸ h.1
  unfold stock.begins
  step as ⟨s, hs⟩
  rw [slice_eq, spec_ok, decide_eq_decide, List.prefix_iff_eq_take, bytes_length, ← bytes_take, bytes_inj, hs, eq_comm]
  simp [List.slice]
theorem batch_lt {m : Shelf} {first b} (h : m.batch first = some b) : b < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
@[step] theorem batch_spec (s : stock.Stock) (first : Slice U8) (h : first.val.length ≤ 64) :
    stock.Stock.batch s first ⦃ r => r.map (·.val) = Shelf.batch s.val (bytes first.val) ⦄ := by
  unfold stock.Stock.batch stock.Stock.batch_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = Shelf.batch (s.val.take k) (bytes first.val)) _ _ _ _ (by simp)
    (by simp [Shelf.batch]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < s.val.length := by simpa using hi
    simp only [stock.Stock.batch_loop.body, e, bind_tc_ok, begins_eq _ _ h, Shelf.batch] at ho ⊢
    rw [findIdx_take _ _ _ hi, ← ho]
    cases o with
    | some x => simp
    | none => by_cases c : bytes first.val <+: bytes s.val[i.val].digest.val <;> simp [c, index_eq' _ _ hi]
  · intro it it' o e ho
    simpa [stock.Stock.batch_loop.body, e] using ho

theorem batch_name (s : stock.Stock) (x : Name) : ∃ o, stock.Stock.batch s x.batch.to_slice = ok o ∧
    o.map (·.val) = Shelf.batch s.val (ident x).1 := by
  simpa [ident] using spec_imp_exists (batch_spec s x.batch.to_slice (by simp))

theorem attempt_eq (s : stock.Stock) (x : Name) : stock.Stock.attempt s x = ok (Shelf.attempt s.val (ident x)) := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.attempt Shelf.attempt Shelf.held
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp only [lift, e, bind_tc_ok, branch_some, index_eq _ _ hb, get_eq, Option.map_some, Option.bind_some, List.getElem?_eq_getElem hb, ident]
    rcases s.val[b.val].attempts.val[x.index.val]? with _ | _ | _ <;> simp
theorem kit_eq (s : stock.Stock) (x : Name) : stock.Stock.kit s x = ok (Shelf.kit s.val (ident x)) := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.kit Shelf.kit Shelf.held
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp only [lift, e, bind_tc_ok, branch_some, index_eq _ _ hb, get_eq, Option.map_some, Option.bind_some, List.getElem?_eq_getElem hb, ident]
    rcases s.val[b.val].kits.val[x.index.val]? with _ | _ | _ <;> simp
theorem kit_mark_eq (s : stock.Stock) (x : Name) : stock.Stock.kit_mark s x = ok (Shelf.kitMark s.val (ident x)) := by
  unfold stock.Stock.kit_mark Shelf.kitMark
  rw [kit_eq]
  rcases Shelf.kit s.val (ident x) with _ | ⟨⟨_, _⟩, _⟩ <;> simp
theorem marked_eq (o : Option Mark) (k : Mark) : stock.marked o k = ok (decide (o = some k)) := by
  cases o <;> simp [stock.marked, mark_eq]
@[step] theorem attempt_spec (s : stock.Stock) (x : Name) : stock.Stock.attempt s x ⦃ r => r = Shelf.attempt s.val (ident x) ⦄ := by
  simp [attempt_eq]
@[step] theorem kit_spec (s : stock.Stock) (x : Name) : stock.Stock.kit s x ⦃ r => r = Shelf.kit s.val (ident x) ⦄ := by simp [kit_eq]
@[step] theorem kit_mark_spec (s : stock.Stock) (x : Name) : stock.Stock.kit_mark s x ⦃ r => r = Shelf.kitMark s.val (ident x) ⦄ := by
  simp [kit_mark_eq]

theorem held_attempt_eq (h : Held) (i : Usize) (k : Option Mark) : stock.Held.mark_attempt h i k = ok (attemptTo k i.val h) := by
  unfold stock.Held.mark_attempt attemptTo
  by_cases c : i.val < h.attempts.val.length
  · have c' : i < alloc.vec.Vec.len h.attempts := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    cases k <;> simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok] <;> cases h.attempts.val[i.val] <;> simp [stock.remark_attempt]
  · have c' : ¬ i < alloc.vec.Vec.len h.attempts := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]
theorem held_kit_eq (h : Held) (i : Usize) (k : Option Mark) : stock.Held.mark_kit h i k = ok (kitTo k i.val h) := by
  unfold stock.Held.mark_kit kitTo
  by_cases c : i.val < h.kits.val.length
  · have c' : i < alloc.vec.Vec.len h.kits := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    cases k <;> simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok] <;> rcases h.kits.val[i.val] with _ | ⟨_, _⟩ <;> simp [stock.remark_kit]
  · have c' : ¬ i < alloc.vec.Vec.len h.kits := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]
theorem held_coin_eq (h : Held) (i : Usize) : stock.Held.spend_coin h i = ok (coinSpent i.val h) := by
  unfold stock.Held.spend_coin coinSpent
  by_cases c : i.val < h.coins.val.length
  · have c' : i < alloc.vec.Vec.len h.coins := by scalar_tac
    rw [← set_eq_alter _ _ _ c]
    simp only [if_pos c', index_mut_eq _ _ c, bind_tc_ok]; rfl
  · have c' : ¬ i < alloc.vec.Vec.len h.coins := by scalar_tac
    simp only [if_neg c', alter_out _ _ _ (not_lt.1 c)]

@[step] theorem mark_attempt_spec (s : stock.Stock) (x : Name) (k : Option Mark) :
    stock.Stock.mark_attempt s x k ⦃ r => r.val = Shelf.markAttempt s.val (ident x) k ⦄ := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.mark_attempt Shelf.markAttempt Shelf.change
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp [lift, e, index_mut_eq' _ _ hb, held_attempt_eq, ident, List.modify_eq_set_get _ hb]
@[step] theorem mark_kit_spec (s : stock.Stock) (x : Name) (k : Option Mark) :
    stock.Stock.mark_kit s x k ⦃ r => r.val = Shelf.markKit s.val (ident x) k ⦄ := by
  obtain ⟨o, e, ho⟩ := batch_name s x
  unfold stock.Stock.mark_kit Shelf.markKit Shelf.change
  rw [← ho]
  cases o with
  | none => simp [lift, e]
  | some b =>
    have hb : b.val < s.val.length := batch_lt ho.symm
    simp [lift, e, index_mut_eq' _ _ hb, held_kit_eq, ident, List.modify_eq_set_get _ hb]
@[step] theorem spend_spec (s : stock.Stock) (b : Usize) (kind : U8) (i : Usize) (hb : b.val < s.val.length) :
    stock.Stock.spend s b kind i ⦃ r => r.val = Shelf.spend s.val b.val kind.val i.val ⦄ := by
  unfold stock.Stock.spend
  obtain ⟨w, e, hw⟩ := remove_eq Global s b hb
  split
  · simp [index_mut_eq' _ _ hb, held_attempt_eq, Shelf.spend, List.modify_eq_set_get _ hb]; rfl
  · simp [index_mut_eq' _ _ hb, held_kit_eq, Shelf.spend, List.modify_eq_set_get _ hb]; rfl
  · simp [index_mut_eq' _ _ hb, held_coin_eq, Shelf.spend, List.modify_eq_set_get _ hb]; rfl
  · rename_i h0 h1 h2
    have : ∃ n, kind.val = n + 3 := ⟨kind.val - 3, by
      have a0 : kind.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (h.trans rfl))
      have a1 : kind.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (h.trans rfl))
      have a2 : kind.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (h.trans rfl))
      omega⟩
    obtain ⟨n, hn⟩ := this
    simp [e, hw, hn, Shelf.spend, core.mem.drop]

@[step] theorem count_spec (s : stock.Stock) (b : Usize) (hb : b.val < s.val.length) :
    stock.Stock.count s b ⦃ r => nats r.val = left s.val[b.val] ⦄ := by
  unfold stock.Stock.count stock.Stock.count_loop0 stock.Stock.count_loop1 stock.Stock.count_loop2
  simp only [index_eq _ _ hb, bind_tc_ok]
  refine spec_bind (count_loop _ (·.isSome) 0#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop0.body]; rfl) _ (by simp [nats])) fun a ha => ?_
  refine spec_bind (count_loop _ (·.isSome) 1#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop1.body]; rfl) _ (by rw [ha]; simp [nats])) fun a' ha' => ?_
  refine spec_mono (count_loop _ id 2#usize (by simp) _ (fun it out => by
    simp only [stock.Stock.count_loop2.body]; rfl) _ (by rw [ha', ha]; simp [nats])) fun r hr => ?_
  rw [hr, ha', ha]
  simp [left, nats, List.count_eq_countP]
  rfl

@[step] theorem sweep_spec (s : stock.Stock) : stock.Stock.sweep s ⦃ r => r.val = Shelf.sweep s.val ⦄ := by
  unfold stock.Stock.sweep stock.Stock.sweep_loop
  refine spec_bind (Pₘ := fun r => r.val = Shelf.sweep s.val) ?_ fun _ h => by simpa using h
  refine loop.spec_decr_nat (fun x => x.1.val.length - x.2.val) (fun x => x.2.val ≤ x.1.val.length ∧
    x.1.val.take x.2.val ++ Shelf.sweep (x.1.val.drop x.2.val) = Shelf.sweep s.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨q, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold stock.Stock.sweep_loop.body
  by_cases c : i.val < q.val.length
  · have c' : i < alloc.vec.Vec.len q := by scalar_tac
    obtain ⟨a, e, ha⟩ := spec_imp_exists (count_spec q i c)
    obtain ⟨w, ew, hw⟩ := remove_eq Global q i c
    obtain ⟨j, ej, hj⟩ := succ_eq i c q.property
    rw [List.drop_eq_getElem_cons c, Shelf.sweep, List.filter_cons] at h2
    simp only [if_pos c', e, bind_tc_ok, zeros_eq, ha, ew, ej, index_eq _ _ c, decide_eq_true_eq, uncurry_apply_pair]
    by_cases z : left q.val[i.val] ≠ [0, 0, 0] ∨ q.val[i.val].waits
    · rw [if_pos (by simp only [decide_eq_true_eq]; exact z)] at h2
      have : (j.val ≤ q.val.length ∧ q.val.take j.val ++ Shelf.sweep (q.val.drop j.val) = Shelf.sweep s.val) ∧
          q.val.length - j.val < q.val.length - i.val := by
        rw [hj]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [List.take_succ_eq_append_getElem c, List.append_assoc]
        exact h2
      split_ifs with u v
      · exact (spec_ok _).2 this
      · exact absurd z (not_or.2 ⟨not_not.2 u, v⟩)
      · exact (spec_ok _).2 this
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact z)] at h2
      rw [not_or, not_not] at z
      rw [if_pos (by exact z.1), if_neg (by exact z.2)]
      refine (spec_ok _).2 ?_
      simp only [hw]
      have hl := List.length_eraseIdx_of_lt c
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
      exact h2
  · have c' : ¬ i < alloc.vec.Vec.len q := by scalar_tac
    simp only [if_neg c', spec_ok]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at h2
    simpa [Shelf.sweep] using h2

theorem sent_eq (o : Option Ready) : stock.sent o = ok (o.any (·.mark = .Sent)) := by cases o <;> simp [stock.sent, mark_eq]
@[step] theorem spend_sent_spec (h : Held) : Held.spend_sent h ⦃ r => r = unsentSpent h ⦄ := by
  unfold Held.spend_sent Held.spend_sent_loop
  let f (o : Option Ready) := o.filter (·.mark ≠ .Sent)
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Option Ready)) => v.val = (h.attempts.val.take k).map f ++ h.attempts.val.drop k)
    (fun v => v.val = h.attempts.val.map f) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    have hi : i.val < h.attempts.val.length := by simpa using hi
    have l : ((h.attempts.val.take i.val).map f).length = i.val := by simp; omega
    have hl : i.val < v.val.length := by rw [hv]; simp; omega
    rw [List.drop_eq_getElem_cons hi] at hv
    have g : v.val[i.val] = h.attempts.val[i.val] := by simp only [hv]; rw [List.getElem_append_right (by omega)]; simp [hi.le]
    simp only [Held.spend_sent_loop.body, e, bind_tc_ok, index_eq _ _ hl, index_mut_eq _ _ hl, sent_eq, uncurry_apply_pair, g]
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.append_assoc]
    split_ifs with c
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [alloc.vec.Vec.set_val_eq, hv, List.set_append_right _ _ (by omega), l, Nat.sub_self]
      revert c
      rcases h.attempts.val[i.val] with _ | x <;> simp +contextual [f, Option.filter]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hv]
      revert c
      rcases h.attempts.val[i.val] with _ | x <;> simp [f, Option.filter]
  · intro it it' v e hv
    simpa [Held.spend_sent_loop.body, e] using hv
  · have := h.attempts.property
    rw [spec_ok, unsentSpent]
    congr 1
    exact vec_ext (by rw [hv]; simp [Frazil.Script.vec, f, this])

theorem stocks : Stocks := by
  refine ⟨by simp [stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default], fun x k => by simp [marked_eq],
    spend_sent_spec, fun h i => by simp [held_coin_eq], fun d first h => by simp [begins_eq d first h], fun s => ⟨batch_spec s,
    fun x => ⟨attempt_spec s x, kit_spec s x, kit_mark_spec s x, fun k => ⟨mark_attempt_spec s x k, mark_kit_spec s x k⟩⟩, ?_, sweep_spec s⟩⟩
  intro b h hh
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  exact ⟨count_spec s b hb, fun kind i => spend_spec s b kind i hb⟩

end Refine.FrazilRobust.Proof.Stock
