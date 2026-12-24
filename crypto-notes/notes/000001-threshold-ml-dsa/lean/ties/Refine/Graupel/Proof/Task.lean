import Refine.Graupel.Proof.Wire
import Refine.Graupel.Proof.Lists
import Refine.Graupel.Proof.Calls
import Refine.Graupel.Proof.Rising
/-! # Tasks, and the joint coin -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
namespace Tasks
theorem group_id_spec (g : key.GroupKey) (hg : C.HoldsGroup g) :
    @key.GroupKey.id C.X g ⦃ d => bytes d.val = List.ofFn C.p.handle ⦄ := by
  unfold key.GroupKey.id
  step with Keys.group_encode_spec as ⟨v, ev⟩
  refine spec_mono (hg.2.2.2 _ (by rw [deref_val, ev])) fun d hd => ?_
  rw [← hd, ofFn_fixed _ _ (by simp)]
theorem card_le (S : Finset Party) : #S ≤ 128 := by simpa using card_le_univ S
theorem signers_length {x : session.Task} {t : Task} (h : C.HoldsTask x t) : x.signers.val.length = #t.signers := by
  rw [← bytes_length, h.2.1, numbers_length]
theorem numbers_val (S : Finset Party) : (numbers S).map Fin.val = (S.sort.map (·.val)).map (· + 1) := by
  simp only [numbers, List.map_map]
  exact List.map_congr_left fun j _ => Nat.mod_eq_of_lt (by omega)
/-- A rising list of numbers from 1 to N names a set of parties. -/
theorem rises_numbers {l : List U8} {N : ℕ} (hN : N ≤ 128) :
    ((nats l).Pairwise (· < ·) ∧ ∀ x ∈ nats l, 1 ≤ x ∧ x ≤ N) ↔ ∃ S : Finset Party, bytes l = numbers S ∧ ∀ j ∈ S, j.val < N := by
  have e : nats l = (bytes l).map Fin.val := by simp [nats, bytes]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨S, hS⟩ := exists_sorted (n := 128) ((nats l).map (· - 1))
      (List.pairwise_map.2 (h1.imp_of_mem fun ha hb h => by have := h2 _ ha; omega))
      fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; have := h2 y hy; omega
    have back : (S.sort.map (·.val)).map (· + 1) = nats l := by
      rw [hS, List.map_map]
      exact (List.map_congr_left fun y hy => by have := h2 y hy; simp; omega).trans (List.map_id _)
    refine ⟨S, List.map_injective_iff.2 Fin.val_injective (by rw [numbers_val, back, e]), fun j hj => ?_⟩
    have := h2 (j.val + 1) (back ▸ List.mem_map.2 ⟨j.val, List.mem_map.2 ⟨j, by simpa using hj, rfl⟩, rfl⟩)
    omega
  · rintro ⟨S, eS, h⟩
    rw [e, eS, numbers_val]
    refine ⟨List.pairwise_map.2 ((sorted_lt S).imp fun h => by omega), fun x hx => ?_⟩
    simp only [List.map_map, List.mem_map, mem_sort, Function.comp] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have := h j hj
    omega
/-- The parts of a task, read from its bytes. -/
theorem taskBytes_parts {x : List U8} {h : Digest} {t : Task} (e : bytes x = taskBytes h t) :
    bytes (x.take 64) = List.ofFn h ∧ (x[64]?.map (·.val)) = some (t.extra.val + 1) ∧ bytes (x.drop 65) = numbers t.signers ∧
    x.length = 65 + #t.signers := by
  have := t.extra.2
  refine ⟨by rw [bytes_take, e, taskBytes, List.append_assoc, List.take_left' (by simp)], ?_,
    by rw [bytes_drop, e, taskBytes, List.drop_left' (by simp)], by rw [← bytes_length, e]; simp [taskBytes, numbers_length]; omega⟩
  have : ((bytes x)[64]?.map (·.val)) = some (t.extra.val + 1) := by
    rw [e, taskBytes, List.append_assoc, List.getElem?_append_right (by simp)]; simp; omega
  simpa [bytes] using this
end Tasks
open Tasks

@[step] theorem task_decode_spec (g : key.GroupKey) (x : Slice U8) (hg : C.HoldsGroup g) :
    @session.Task.decode C.X g x ⦃ out => match out with
      | .Ok y => ∃ t, bytes x.val = taskBytes C.p.handle t ∧ C.HoldsTask y t ∧ (∀ j ∈ t.signers, j.val < C.p.N) ∧
          dig y.id = C.F.hash (.task C.p.handle t)
      | .Err k => k = .BadTask ∧ ∀ t, bytes x.val = taskBytes C.p.handle t →
          ¬ (C.p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < C.p.N) ⦄ := by
  have := usize_big
  obtain ⟨T2, -, N128, -⟩ := C.sizes
  have eT := hg.1
  have eN := hg.2.1
  unfold session.Task.decode session.MAX_BLOCKS
  step as ⟨a, ea⟩
  have ea' : a.val = C.p.T := by scalar_tac
  step as ⟨b, eb⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun t e h => by have := (taskBytes_parts e).2.2.2; scalar_tac⟩
  have long : 65 + C.p.T ≤ x.val.length := by scalar_tac
  step as ⟨s, es, ls⟩
  have es' : s.val = x.val.take 64 := by rw [es]; simp [List.slice]
  step with group_id_spec C g hg as ⟨id, eid⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  rw [ne_of_eq _ (slice_eq _ _), bind_tc_ok]
  split
  · rename_i ne
    refine (spec_ok _).2 ⟨rfl, fun t e _ => ?_⟩
    have := (taskBytes_parts e).1
    rw [← eid, ← es', bytes_inj] at this
    simp [this] at ne
  rename_i same
  have head : bytes (x.val.take 64) = List.ofFn C.p.handle := by rw [← eid, ← es']; simpa using same
  step as ⟨n, en⟩
  step as ⟨blocks, ebl⟩
  have ebl' : blocks.val = n.val := by scalar_tac
  have at64 : x.val[64]? = some n := by rw [en, List.getElem?_eq_getElem]
  step as ⟨signers, esg, lsg⟩
  have count : ∀ t, bytes x.val = taskBytes C.p.handle t → 1 ≤ n.val ∧ n.val ≤ 8 := fun t e => by
    have := (taskBytes_parts e).2.1
    have := t.extra.2
    simp only [at64, Option.map_some, Option.some.injEq] at *
    omega
  split
  · exact (spec_ok _).2 ⟨rfl, fun t e _ => by have := count t e; scalar_tac⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun t e _ => by have := count t e; scalar_tac⟩
  step as ⟨m, em⟩
  have em' : m.val = C.p.N := by scalar_tac
  step with rising_spec as ⟨r, er⟩
  rw [em', rises_numbers N128, esg] at er
  split
  · rename_i yes
    obtain ⟨S, eS, hS⟩ := er.1 yes
    let t : Task := ⟨S, ⟨n.val - 1, by scalar_tac⟩⟩
    have n1 : 1 ≤ n.val := by scalar_tac
    have e : bytes x.val = taskBytes C.p.handle t := by
      rw [taskBytes, ← head, ← eS, show Fin.ofNat 256 (t.extra.val + 1) = byte n from
        Fin.ext (by simp only [t, Fin.val_ofNat, byte_val]; scalar_tac), show [byte n] = bytes [n] from rfl,
        ← bytes_append, ← bytes_append, List.append_assoc, en]
      conv_lhs => rw [← List.take_append_drop 64 x.val, List.drop_eq_getElem_cons (show 64 < x.val.length by omega)]
      rfl
    step with hash_task_spec C x _ t e as ⟨d, ed⟩
    step as ⟨v, ev⟩
    refine ⟨t, e, ⟨by simp only [t]; omega, by rw [ev, esg, eS], ?_⟩, hS, ed⟩
    have := (taskBytes_parts e).2.2.2
    omega
  · rename_i no
    exact (spec_ok _).2 ⟨rfl, fun t e h => no (er.2 ⟨t.signers, (taskBytes_parts e).2.2.1, h.2⟩)⟩

theorem taskBytes_inj {h : Digest} {t t' : Task} (e : taskBytes h t = taskBytes h t') : t = t' := by
  simp only [taskBytes, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨S, b⟩ := t
  obtain ⟨S', b'⟩ := t'
  have := congrArg Fin.val e.1
  simp only [Fin.val_ofNat] at this
  rw [show S = S' from numbers_inj e.2, show b = b' from Fin.ext (by omega)]

@[step] theorem task_encode_spec (g : key.GroupKey) (blocks : U8) (signers : Slice U8) (hg : C.HoldsGroup g)
    (h : signers.length + 65 ≤ Usize.max) : @session.Task.encode C.X g blocks signers ⦃ y =>
      bytes y.val = List.ofFn C.p.handle ++ [byte blocks] ++ bytes signers.val ⦄ := by
  unfold session.Task.encode
  step with group_id_spec C g hg as ⟨a, ea⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b, eb⟩
  have : b.val.length = 64 := by simp [eb]
  step as ⟨c, ec⟩
  have : c.val.length = 65 := by simp [*]
  step as ⟨d, ed⟩
  simp [ed, ec, eb, ea]

@[step] theorem coin_spec (x : session.Task) (commitments openers : Slice U8) (t : Task) (L : ByParty Digest)
    (o : ByParty Opener) (h : C.HoldsTask x t) (hL : On (· ∈ t.signers) L) (ho : On (· ∈ t.signers) o)
    (hc : bytes commitments.val = row (entries L)) (hx : bytes openers.val = row (entries o)) :
    @session.Task.coin C.X x commitments openers ⦃ out =>
      if ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig x.id) j v)).1 then ∃ d, out = .Ok d ∧ dig d =
        C.O (.coin (dig x.id) L (t.signers.sort.map fun j => (C.O (.coinCommit (dig x.id) j ((o j).getD 0))).2))
      else out = .Err .BadOpening ⦄ := by
  have := usize_big
  have n128 := card_le t.signers
  have ls := signers_length C h
  have lc : commitments.val.length = 64 * #t.signers := by rw [← bytes_length, hc, row_length, entries_length hL]
  have lo : openers.val.length = 48 * #t.signers := by rw [← bytes_length, hx, row_length, entries_length ho]
  set piece : Party → Digest := fun j => (C.O (.coinCommit (dig x.id) j ((o j).getD 0))).2 with hpiece
  let good : Party → Prop := fun j => L j = some (C.O (.coinCommit (dig x.id) j ((o j).getD 0))).1
  have main (c : Usize) : @session.Task.coin_loop C.X ⟨0#usize, x.signers.len⟩ x.id x.signers commitments openers true
      (alloc.vec.Vec.with_capacity U8 c) ⦃ r => (r.1 ↔ ∀ j ∈ t.signers.sort, good j) ∧
        bytes r.2.val = row (t.signers.sort.map piece) ⦄ := by
    refine index_loop _ (fun k (s : Bool × alloc.vec.Vec U8) => (s.1 ↔ ∀ j ∈ t.signers.sort.take k, good j) ∧
      bytes s.2.val = row ((t.signers.sort.take k).map piece)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, row]) ?_ ?_
    · rintro k it it' ⟨opened, pieces⟩ hk e ⟨h1, h2⟩
      dsimp only at h1 h2
      have hk' : k.val < #t.signers := by rw [← ls]; simpa using hk
      obtain ⟨j, hj, ej⟩ := exists_place hk'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((ho j).2 hj)
      obtain ⟨c, hcj⟩ := Option.isSome_iff_exists.1 ((hL j).2 hj)
      have hv' : (o j).getD 0 = v := by rw [hv]; rfl
      have next : t.signers.sort.take (k.val + 1) = t.signers.sort.take k.val ++ [j] := by
        rw [List.take_add_one, ← ej, sort_place hj]; rfl
      have lp : pieces.val.length = 64 * k.val := by
        rw [← bytes_length, h2, row_length, List.length_map, List.length_take_of_le (by simp; omega)]
      unfold session.Task.coin_loop.body commit.OPENER commit.COMMITMENT
      simp only [e, bind_tc_ok]
      step as ⟨i, ei⟩
      have hi : Names i j := by
        have := numbers_place hj
        rw [← h.2.1, ej, getElem!_pos _ _ (by simp; omega)] at this
        rw [ei]; simpa [bytes] using this
      step as ⟨s, es⟩
      have hs : Are s.val v := by
        show bytes _ = _
        rw [es, bytes_take, bytes_drop, hx]
        exact row_piece _ _ _ (by rw [← ej, entries_place ho hj, hv])
      refine spec_bind (Pₘ := fun b : Bool => b ↔ opened ∧ good j) ?_ fun b hb => ?_
      · split
        · rename_i yes
          step with hash_commit_coin_spec C _ _ _ j v hi hs as ⟨d, ed⟩
          step as ⟨s', es'⟩
          have hs' : bytes s'.val = List.ofFn c := by
            rw [es', bytes_take, bytes_drop, hc]
            exact row_piece _ _ _ (by rw [← ej, entries_place hL hj, hcj])
          step as ⟨r, er⟩
          have same : d.val = s'.val ↔ good j := by
            simp only [good, hcj, Option.some.injEq]
            rw [hv', ← ed, ← bytes_inj, hs', ← ofFn_fixed 64 d.val (by simp), List.ofFn_inj, eq_comm]
          rw [er]
          by_cases g : good j <;> simp [same, g, yes, core.result.Result.is_ok]
        · rename_i no
          exact (spec_ok _).2 (by simp [no])
      step with hash_coin_piece_spec C _ _ _ j v hi hs as ⟨d, ed⟩
      simp only [lift, bind_tc_ok]
      have : d.to_slice.val.length = 64 := by simp
      step as ⟨p', ep⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [next, hb, h1]; simp [or_imp, forall_and]
      · rw [next, ep, bytes_append, h2, to_slice_val, ← ofFn_fixed 64 d.val (by simp)]
        simp only [List.map_append, row, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hpiece]
        rw [hv', ← ed]
    · rintro it it' ⟨opened, pieces⟩ e hh
      unfold session.Task.coin_loop.body
      simp only [e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [ls])] at hh
      exact (spec_ok _).2 ⟨_, rfl, hh⟩
  have all : (∀ j ∈ t.signers.sort, good j) ↔ ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig x.id) j v)).1 := by
    simp only [mem_sort, good]
    refine ⟨fun g j v hv => ?_, fun g j hj => ?_⟩
    · have := g j ((ho j).1 (by simp [Option.mem_def.1 hv]))
      rwa [Option.mem_def.1 hv] at this
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((ho j).2 hj)
      rw [hv]; exact g j v hv
  unfold session.Task.coin commit.OPENER commit.COMMITMENT
  step as ⟨a, ea⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨b, eb⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨c, ec⟩
  step with main c as ⟨opened, pieces, h1, h2⟩
  rw [all] at h1
  by_cases yes : opened = true
  · simp only [if_pos yes, if_pos (h1.1 yes)]
    step with hash_coin_spec C x.id _ commitments _ L (t.signers.sort.map piece)
      (by rw [deref_val, h.2.1, support_of_on hL]) hc (by rw [deref_val, h2]) (by simpa using n128) as ⟨d, ed⟩
    exact ⟨d, rfl, ed⟩
  · simp only [if_neg yes, if_neg fun g => yes (h1.2 g)]
    exact (spec_ok _).2 rfl
end Refine.Graupel
