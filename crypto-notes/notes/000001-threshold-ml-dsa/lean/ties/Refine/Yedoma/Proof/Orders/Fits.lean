import Refine.Yedoma.Proof.Orders.Base
import Refine.Yedoma.Proof.Profile
/-! # Turns and slots of the parts of an order -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem nth_spec (l : Slice items.New) (i : Usize) : items.nth l i ⦃ r => r.map New.of = (l.val.map New.of)[i.val]? ⦄ := by
  unfold items.nth
  dsimp only
  split <;> rename_i c
  · have c : i.val < l.val.length := by scalar_tac
    step as ⟨n, en⟩
    simp [en, List.getElem?_eq_getElem c]
  · have c : l.val.length ≤ i.val := by scalar_tac
    simp [List.getElem?_eq_none c]
theorem within_spec (l : Slice items.New) (turns slots : Usize) :
    items.within l turns slots ⦃ r => (r = true ↔ ∀ x ∈ l.val.map New.of, x.turn < turns.val ∧ x.slot < slots.val) ⦄ := by
  unfold items.within items.within_loop
  refine spec_mono (all_loop _ (fun j => ∀ x ∈ (l.val.map New.of)[j]?, x.turn < turns.val ∧ x.slot < slots.val) _ _ _ (by simp) ?_ ?_)
    fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [items.within_loop.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    have h : (if n.turn < turns then (do let n1 ← Slice.index_usize l i; ok (decide (n1.slot < slots))) else ok false : Result Bool) ⦃ b =>
        (b = true ↔ n.turn.val < turns.val ∧ n.slot.val < slots.val) ⦄ := by
      split <;> rename_i c
      · step as ⟨m, em⟩
        have : m = n := em.trans en.symm
        subst this
        simp only [decide_eq_true_eq]
        scalar_tac
      · simp only [spec_ok]
        scalar_tac
    refine spec_bind h fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp [hb, List.getElem?_eq_getElem hi, ← en, New.of]
  · intro it it' x e
    simp [items.within_loop.body, e]
  · rw [h]
    simp only [true_and]
    refine ⟨fun u x hx => ?_, fun u j _ _ x hx => u x (List.mem_of_getElem? hx)⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    exact u j (by simp) (by simpa using (List.getElem?_eq_some_iff.1 hj).1) x hj
/-- What the code finds for a named part, where next counts the carried parts before it. -/
def Order.look (o : Order) (cs : List New) (next : ℕ) : Named × profile.Kind → Option New
  | (.new i, k) => (o.news k)[i]?
  | (.carried _, _) => cs[next]?
def isCarried : Named → ℕ | .new _ => 0 | .carried _ => 1
/-- The state of the loop: the parts so far, whether all were there, and the count of carried parts. -/
def Order.walk (o : Order) (c : List New) (s : List New × Bool × ℕ) (x : Named × profile.Kind) : List New × Bool × ℕ :=
  (s.1 ++ [(o.look c s.2.2 x).getD ⟨0, 0⟩], s.2.1 && (o.look c s.2.2 x).isSome, s.2.2 + isCarried x.1)
theorem walk_false (o : Order) (c : List New) (l : List (Named × profile.Kind)) (acc : List New) (n : ℕ) : (l.foldl (o.walk c) (acc, false, n)).2.1 = false := by
  induction l generalizing acc n with
  | nil => rfl
  | cons x l ih => exact ih _ _
theorem walk_known (o : Order) (c : List New) (l : List (Named × profile.Kind)) (acc : List New) (n : ℕ) (hn : n ≤ c.length) :
    (o.known l (c.drop n)).map (acc ++ ·) =
      let s := l.foldl (o.walk c) (acc, true, n)
      if s.2.1 = true ∧ s.2.2 = c.length then some s.1 else none := by
  induction l generalizing acc n with
  | nil =>
    simp only [Order.known, List.drop_eq_nil_iff, List.foldl_nil, true_and]
    by_cases h : n = c.length
    · simp [h]
    · rw [if_neg (by omega), if_neg h]; rfl
  | cons x l ih =>
    obtain ⟨x, k⟩ := x
    cases x with
    | new i =>
      simp only [Order.known, List.foldl_cons, Order.walk, Order.look, isCarried, Nat.add_zero, Bool.true_and]
      cases (o.news k)[i]? with
      | none => simp [walk_false]
      | some y =>
        have := ih (acc ++ [y]) n hn
        simp only [Option.getD_some, Option.isSome_some]
        rw [← this]
        cases o.known l (c.drop n) <;> simp
    | carried y =>
      simp only [Order.known, List.foldl_cons, Order.walk, Order.look, isCarried, Bool.true_and, List.head?_drop, List.tail_drop]
      cases h : (c)[n]? with
      | none => simp [walk_false]
      | some y =>
        have := ih (acc ++ [y]) (n + 1) (List.getElem?_eq_some_iff.1 h).1
        simp only [Option.getD_some, Option.isSome_some]
        rw [← this]
        cases o.known l (c.drop (n + 1)) <;> simp
theorem look_spec (x : items.Order) (n : items.Named) (side : Usize) (c : Slice items.New) (next : Usize) (i : ℕ) (h : side.val = i % 2) :
    items.Order.look x n side c next ⦃ r => r.map New.of = (Order.of x).look (c.val.map New.of) next.val (Named.of n, sideKind i) ⦄ := by
  unfold items.Order.look
  cases n with
  | New j =>
    dsimp only
    split <;> rename_i u
    · have : i % 2 = 0 := by rw [← h, u]; rfl
      exact spec_mono (nth_spec _ j) fun r e => by simpa [Order.look, Named.of, Order.news, sideKind, this, Order.of] using e
    · have : i % 2 ≠ 0 := fun v => u (UScalar.eq_of_val_eq (by rw [h, v]; rfl))
      exact spec_mono (nth_spec _ j) fun r e => by simpa [Order.look, Named.of, Order.news, sideKind, this, Order.of] using e
  | Carried y => exact spec_mono (nth_spec _ next) fun r e => by simpa [Order.look, Named.of] using e
theorem known_spec (x : items.Order) (h : (Order.of x).Small) (c : Slice items.New) :
    items.Order.known x c ⦃ all b => all.val.length = 2 * x.attempts.val.length ∧
      (Order.of x).known (Order.of x).named (c.val.map New.of) = if b = true then some (all.val.map New.of) else none ⦄ := by
  have := small_lengths x h
  have := usize_big
  unfold items.Order.known
  step as ⟨n, en⟩
  have hn : n.val = 2 * x.attempts.val.length := by simpa using en
  have l : items.Order.known_loop ⟨0#usize, n⟩ x.online x.kept x.fresh x.attempts x.gates c (alloc.vec.Vec.new items.New) true 0#usize
      ⦃ r => r.1.val.length = n.val ∧ (r.1.val.map New.of, r.2.1, r.2.2.val) =
        (Order.of x).named.foldl ((Order.of x).walk (c.val.map New.of)) ([], true, 0) ⦄ := by
    unfold items.Order.known_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec items.New × Bool × Usize) => r.1.val.length = k ∧ r.2.2.val ≤ k ∧
      (r.1.val.map New.of, r.2.1, r.2.2.val) = ((Order.of x).named.take k).foldl ((Order.of x).walk (c.val.map New.of)) ([], true, 0))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨out, good, next⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [items.Order.known_loop.body, e, bind_tc_ok]
      refine read_named x i (by omega) (fun _ n => _) _ fun _ m _ hm => ?_
      step as ⟨j, ej⟩
      refine spec_bind (look_spec x m j c next i.val ej) fun f ef => ?_
      rw [List.take_add_one, hm, List.foldl_append, ← h3]
      have z : New.of (core.option.Option.unwrap_or f ⟨0#usize, 0#usize⟩) = (f.map New.of).getD ⟨0, 0⟩ := by cases f <;> rfl
      have b1 : (UScalar.cast_fromBool .Usize true).val = 1 := by simp
      have b0 : (UScalar.cast_fromBool .Usize false).val = 0 := by simp
      cases m
      all_goals
        simp only [lift, bind_tc_ok]
        step as ⟨k, ek⟩
        step as ⟨o, eo⟩
        simp at ek
        simp only [Named.of] at ef
        exact ⟨_, rfl, by simp [eo, h1], by dsimp only; omega, by simp [eo, Order.walk, ← ef, z, ek, isCarried, Named.of]⟩
    · rintro it it' ⟨out, good, next⟩ e ⟨h1, -, h3⟩
      simp only [items.Order.known_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      rw [h3, List.take_of_length_le (by rw [Order.named_length]; simp [Order.of]; omega)]
  refine spec_bind l ?_
  rintro ⟨out, good, next⟩ ⟨h1, h2⟩
  have w := walk_known (Order.of x) (c.val.map New.of) (Order.of x).named [] 0 (by simp)
  rw [← h2] at w
  simp only [List.drop_zero, List.nil_append, Option.map_id', List.length_map] at w
  dsimp only at h1
  cases good <;> simp [w, h1, hn, UScalar.eq_equiv]
theorem leaders_spec {c k} (h : IsCode c k) : profile.Code.leaders c ⦃ r => r.val = k.leadersOf ⦄ := by
  cases c with
  | Leaders f => cases h; simp [profile.Code.leaders, Code.leadersOf]
  | Circulant c => obtain ⟨-, rfl⟩ := h; simp [profile.Code.leaders, Code.leadersOf]
/-- The test on attempt k among count. -/
def Paired (p : Refine.Yedoma.Profile) (all : List New) (count k : ℕ) : Prop := all[2 * k]!.turn = all[2 * k + 1]!.turn ∧
  (0 < p.leaders ∨ all[2 * k]!.slot = p.bitSlot k count ∧ all[2 * k + 1]!.slot = p.bitSlot k count)
theorem pairs_spec (c : profile.Profile) (h : (Refine.Yedoma.Profile.of c).Valid) (all : Slice items.New) (n : Usize)
    (hl : all.val.length = 2 * n.val) :
    items.pairs c all n ⦃ r => (r = true ↔ ∀ k < n.val, Paired (.of c) (all.val.map New.of) n.val k) ⦄ := by
  have hs : 0 < c.slots.val := h.slots.1
  have := all.property
  unfold items.pairs items.pairs_loop
  refine spec_mono (all_loop _ (Paired (.of c) (all.val.map New.of) n.val) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro k it it' x _ hk e
    simp only [items.pairs_loop.body, e, bind_tc_ok]
    have p : items.pair c all k n ⦃ b => (b = true ↔ Paired (.of c) (all.val.map New.of) n.val k.val) ⦄ := by
      unfold items.pair
      step with bit_slot_spec c hs k n (by omega) as ⟨s, es⟩
      step as ⟨i, ei⟩
      step as ⟨a, ea⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨b, eb⟩
      step with code_spec c h as ⟨d, ed⟩
      step with leaders_spec ed as ⟨l, el⟩
      have ha : (all.val.map New.of)[2 * k.val]! = New.of a := by
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, ea]; simp [ei]
      have hb : (all.val.map New.of)[2 * k.val + 1]! = New.of b := by
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, eb]; simp [e2, e1]
      simp [Paired, ha, hb, New.of, UScalar.eq_equiv, es, el, Refine.Yedoma.Profile.leaders, UScalar.lt_equiv]
    refine spec_bind p fun b hb => (spec_ok _).2 ⟨_, rfl, by simp [hb]⟩
  · intro it it' x e
    simp [items.pairs_loop.body, e]
@[step] theorem order_fits_spec (x : items.Order) (h : (Order.of x).Small) (c : profile.Profile) (hc : (Refine.Yedoma.Profile.of c).Valid)
    (l : Slice items.New) : items.Order.fits x c l ⦃ r => r = orOrder ((Order.of x).Fits (.of c) (l.val.map .of)) ⦄ := by
  unfold items.Order.fits
  step with code_spec c hc as ⟨d, ed⟩
  step with leaders_spec ed as ⟨i, ei⟩
  have p : (if i > 0#usize then ok (c.m, 1#usize) else ok (1#usize, c.slots) : Result (Usize × Usize)) ⦃ r => ∀ y : New,
      (y.turn < r.1.val ∧ y.slot < r.2.val) ↔ if 0 < (Refine.Yedoma.Profile.of c).leaders then y.turn < (Refine.Yedoma.Profile.of c).m ∧ y.slot = 0
        else y.turn = 0 ∧ y.slot < (Refine.Yedoma.Profile.of c).slots ⦄ := by
    split <;> rename_i u
    · have : 0 < (Refine.Yedoma.Profile.of c).leaders := by rw [Refine.Yedoma.Profile.leaders, ← ei]; scalar_tac
      simp only [spec_ok, if_pos this]
      intro y; simp [Refine.Yedoma.Profile.of]
    · have : ¬ 0 < (Refine.Yedoma.Profile.of c).leaders := by rw [Refine.Yedoma.Profile.leaders, ← ei]; scalar_tac
      simp only [spec_ok, if_neg this]
      intro y; simp [Refine.Yedoma.Profile.of]
  refine spec_bind p ?_
  rintro ⟨turns, slots⟩ hp
  refine spec_bind (known_spec x h l) ?_
  rintro ⟨all, found⟩ ⟨hl, hk⟩
  refine spec_bind (within_spec _ turns slots) fun b hb => spec_bind (within_spec _ turns slots) fun b1 hb1 => ?_
  refine spec_bind (pairs_spec c hc _ _ (by simpa using hl)) fun b2 hb2 => ?_
  have key : ((found && (b && b1)) && b2) = true ↔ (Order.of x).Fits (.of c) (l.val.map .of) := by
    simp only [Bool.and_eq_true, hb, hb1, hb2, hp, Order.Fits, hk, deref_val, List.forall_mem_append, vec_len_val]
    cases found <;> simp [Order.of, Paired]
  split <;> rename_i u
  · simp [orOrder, key.1 u]
  · simp [orOrder, mt key.2 u]
theorem sets_spec (c : profile.Profile) (U V : U32) : items.sets c U V ⦃ r => (r = true ↔ Order.Sets (.of c) U V) ⦄ := by
  unfold items.sets
  have p : (if c.fixed && (c.t < c.m) then ok c.t else ok 0#usize : Result Usize) ⦃ r =>
      r.val = if c.fixed ∧ c.t.val < c.m.val then c.t.val else 0 ⦄ := by
    split <;> simp_all [UScalar.lt_equiv]
  refine spec_bind p fun s es => ?_
  step with count_ones_spec as ⟨i, ei⟩
  simp only [lift, bind_tc_ok]
  step with count_ones_spec as ⟨j, ej⟩
  have : V &&& ~~~U = 0#u32 ↔ V &&& U = V := by
    rw [UScalar.eq_equiv_bv_eq, UScalar.eq_equiv_bv_eq]
    show V.bv &&& ~~~U.bv = 0#32 ↔ V.bv &&& U.bv = V.bv
    constructor <;> intro h <;> ext k hk <;> have := congrArg (·[k]) h <;> simp at this ⊢ <;> grind
  simp only [Bool.and_eq_true, decide_eq_true_eq, this, Order.Sets, and_assoc]
  simp [UScalar.eq_equiv (ty := .Usize), ei, ej, es, Refine.Yedoma.Profile.of]
  intro _ _
  exact Iff.of_eq (by congr)

end Refine.Yedoma
