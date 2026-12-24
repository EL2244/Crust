import Refine.FrazilRobust.Proof.Party.Base
/-! # The items that a List names, and the tests on them -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parties
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.party (Party Approval)
open Refine.FrazilRobust.Proof.Lists
open frazil.view (Name)

variable {P : Party} {A : Option Approval} {M : Memory}
theorem mapM_succ {β : Type} (f : ℕ → Except Abort β) (k : ℕ) :
    (List.range (k + 1)).mapM f = (List.range k).mapM f >>= fun a => f k >>= fun b => pure (a ++ [b]) := by simp [List.range_succ]
theorem outside_zero {S U a b : U32} (ha : a = ~~~U) (hb : b = S &&& a) : b = 0#u32 ↔ S.val &&& U.val = S.val := by
  subst ha hb
  have : (S &&& ~~~U).val = (S.bv &&& ~~~U.bv).toNat := rfl
  rw [UScalar.eq_equiv, this, show S.val &&& U.val = (S.bv &&& U.bv).toNat from rfl, show S.val = S.bv.toNat from rfl, BitVec.toNat_inj]
  show (S.bv &&& ~~~U.bv).toNat = (0#32).toNat ↔ _
  rw [BitVec.toNat_inj]
  refine ⟨fun h => BitVec.eq_of_getElem_eq fun i hi => ?_, fun h => BitVec.eq_of_getElem_eq fun i hi => ?_⟩ <;>
    have := congrArg (·[i]) h <;> simp at this ⊢ <;> tauto
theorem nodup_snoc {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) : (l.take (k + 1)).Nodup ↔ (l.take k).Nodup ∧ ∀ j (hj : j < k), l[j] ≠ l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.nodup_append]
  simp only [List.nodup_singleton, true_and, List.mem_singleton, forall_eq, List.mem_take_iff_getElem, forall_exists_index]
  exact and_congr_right fun _ => ⟨fun h j hj => h _ j (by omega) rfl, fun h _ j hj e => e ▸ h j (by omega)⟩

variable [X : Ext]
theorem name_spec (h : IsParty P A M) (table item : Slice U8) (ht : 8 ∣ table.val.length) (hi : 3 ≤ item.val.length) :
    Party.name P table item ⦃ r => Matches (ident · = ·) r (M.itemIn (bytes table.val) (bytes item.val)) ⦄ := by
  have := @usize_big
  unfold Party.name Memory.itemIn
  rw [byteIn_at item (by omega), bytes_length, (fields h).2.2.2.1]
  refine ok_step (slice_index_eq item 0#usize (by simp; omega)) (ok_step rfl (spec_bind (Usize.mul_spec (by scalar_tac)) fun a ha => ?_))
  have ha : a.val = 8 * item.val[0].val := by rw [ha, cast_byte]; rfl
  rw [← ha]
  refine ite_spec (fun c => by rw [Lists.need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl) fun c => ?_
  have c : a.val < table.val.length := by scalar_tac
  rw [Lists.need_pos c]
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun b hb => spec_bind (slice_part table a b (by scalar_tac) (by simp at hb; omega)) fun s es =>
    spec_bind ((stocks_holds.2.2.2.2.2 P.stock).1 s (by simp [es, hb])) fun o eo => ?_
  rw [Shelf.held, show ((bytes table.val).drop a.val).take 8 = bytes s.val by rw [es, hb, bytes_take, bytes_drop]; simp, ← eo]
  rcases o with _ | i
  · exact (spec_ok _).2 rfl
  have lt := (List.findIdx?_eq_some_iff_getElem.1 eo.symm).1
  refine ok_step (index_eq _ i lt) (spec_bind (slice_tail item _ (by simp; omega)) fun t et => spec_bind (index_spec t (by simp [et]; omega)) fun k hk =>
    (spec_ok _).2 ?_)
  simp only [Option.map_some, Option.bind_some, List.getElem?_eq_getElem lt]
  exact Prod.ext rfl (by rw [et, bytes_drop] at hk; exact hk)

theorem items_spec (W : Words64) (h : IsParty P A M) (b : Slice U8) :
    Party.names P b ⦃ r => Matches (fun v l => v.val.map ident = l ∧ ∃ c, 1 ≤ c ∧ c ≤ 16 ∧ l.length = 1 + 2 * c) r (M.itemsIn (bytes b.val)) ⦄ := by
  have := umax W
  have stop {y} (c : ¬ y) (f : Unit → Except Abort (List Ident)) : (ok (.Err .Malformed) : Result (core.result.Result (alloc.vec.Vec Name) Abort)) ⦃ r =>
      Matches (fun v l => v.val.map ident = l ∧ ∃ c, 1 ≤ c ∧ c ≤ 16 ∧ l.length = 1 + 2 * c) r (need y .Malformed >>= f) ⦄ := by
    rw [Lists.need_neg c]; exact (spec_ok _).2 rfl
  unfold Party.names Memory.itemsIn
  simp only [bytes_length]
  refine spec_bind (((readers_holds W 0#usize b (by simp)).2.2.1 1#usize).2 (by simp)) fun ⟨r, p⟩ q => ?_
  simp only [uncurry', UScalar.ofNatCore_val_eq, List.drop_zero, bytes_length] at q
  split at q
  swap; · obtain ⟨rfl, -⟩ := q; exact ok_step rfl (by dsimp only; rw [residual_eq]; exact stop (by omega) _)
  obtain ⟨⟨n, rfl, en⟩, ep⟩ := q
  have en : n.val = byteIn (bytes b.val) 0 := by
    rw [en, byteIn_at b (by omega), List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa)]; simp [number, bytes]
  have small : n.val < 256 := en ▸ Fin.isLt _
  rw [← en]
  refine ok_step rfl (spec_bind (Usize.mul_spec (by simp; omega)) fun i hi => spec_bind ((readers_holds W p b (by omega)).2.2.1 i).1 fun ⟨r, p'⟩ q => ?_)
  have hi : i.val = 8 * n.val := hi
  simp only [uncurry', List.length_drop, bytes_length, ep, hi] at q
  split at q
  swap; · obtain ⟨rfl, -⟩ := q; exact ok_step rfl (by dsimp only; rw [residual_eq]; exact stop (by omega) _)
  obtain ⟨⟨table, rfl, et⟩, ep'⟩ := q
  refine ok_step rfl (spec_bind (((readers_holds W p' b (by omega)).2.2.1 1#usize).2 (by simp)) fun ⟨r, p''⟩ q => ?_)
  simp only [uncurry', UScalar.ofNatCore_val_eq, List.length_drop, bytes_length, ep'] at q
  split at q
  swap; · obtain ⟨rfl, -⟩ := q; exact ok_step rfl (by dsimp only; rw [residual_eq]; exact stop (by omega) _)
  obtain ⟨⟨c, rfl, ec⟩, ep''⟩ := q
  have ec : c.val = byteIn (bytes b.val) (1 + 8 * n.val) := by
    rw [ec, byteIn_at b (by omega), List.take_one, List.head?_drop, List.getElem?_eq_getElem (by simp; omega)]; simp [number, bytes]
  rw [← ec]
  refine ok_step rfl (spec_bind (readers_holds W p'' b (by omega)).1 fun items ei => ite_spec (fun q => stop (by scalar_tac) _) fun q1 =>
    ite_spec (fun q => stop (by simp [frazil.profile.MOST_POSITIONS, nums] at q; omega) _) fun q2 => ?_)
  have q2 : 1 ≤ c.val ∧ c.val ≤ 16 := by simp [frazil.profile.MOST_POSITIONS, nums] at q1 q2; omega
  have li : items.val.length = b.val.length - p''.val := by simpa using congrArg List.length ei
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i2 e2 => spec_bind (Usize.add_spec (by simp at e2 ⊢; omega)) fun i3 e3 =>
    spec_bind (Usize.mul_spec (by simp at e2 e3 ⊢; omega)) fun i4 e4 => ?_
  simp only [UScalar.ofNatCore_val_eq] at e2 e3 e4
  refine ite_spec (fun q => stop (by scalar_tac) _) fun q => spec_bind (Usize.mul_spec (by simp; omega)) fun i5 e5 =>
    spec_bind (Usize.add_spec (by simp at e5 ⊢; omega)) fun m em => ?_
  have len : items.val.length = 3 * (1 + 2 * c.val) := by scalar_tac
  have em : m.val = 1 + 2 * c.val := by simp at e5 em; omega
  rw [Lists.need_pos ⟨q2.1, q2.2, by omega⟩]
  generalize hf : (fun i => M.itemIn _ _) = f
  unfold Party.names_loop
  let I (k : ℕ) (s : alloc.vec.Vec Name × Option Abort) : Prop := (List.range k).mapM f = match s.2 with
    | none => .ok (s.1.val.map ident) | some e => .error e
  refine spec_bind (index_loop _ (fun k s => I k s ∧ s.1.val.length ≤ k ∧ (s.2 = none → s.1.val.length = k))
    (fun s => I m.val s ∧ (s.2 = none → s.1.val.length = m.val)) _ _ _ (by simp) ⟨rfl, le_rfl, fun _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨out, fault⟩ hk e ⟨u1, u2, u3⟩
    simp only [Party.names_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rcases fault with _ | z
    · refine ite_spec (fun _ => spec_bind (Usize.mul_spec (by simp; omega)) fun j ej => spec_bind (slice_tail items j (by simp at ej; omega)) fun s es =>
        spec_bind (name_spec h table s (by rw [← bytes_length, et]; simp; omega) (by simp at ej; simp [es]; omega)) fun r hr => ?_) fun c => absurd rfl c
      rw [et, es, bytes_drop, ei, List.drop_drop, show p''.val + j.val = 2 + 8 * n.val + 3 * k.val by simp at ej; omega, congrFun hf k.val] at hr
      simp only [I, mapM_succ, show (List.range k.val).mapM f = _ from u1]
      generalize f k.val = y at hr
      rcases r with x | e <;> rcases y with e' | y <;> first | exact hr.elim | skip
      · exact spec_bind (push_at W _ _ (by dsimp only at u2; omega)) fun v ev => (spec_ok _).2 ⟨_, rfl, by simp [ev, ← show ident x = y from hr]; rfl, by simp [ev]; omega,
          fun _ => by simp [ev, u3 rfl]⟩
      · exact (spec_ok _).2 ⟨_, rfl, hr ▸ rfl, by dsimp only at u2 ⊢; omega, nofun⟩
    · exact ite_spec (fun c => nomatch c) fun _ => (spec_ok _).2 ⟨_, rfl, by simp only [I, mapM_succ, show (List.range k.val).mapM f = _ from u1]; rfl,
        by dsimp only at u2 ⊢; omega, nofun⟩
  · rintro it it' ⟨out, fault⟩ e ⟨u1, -, u3⟩
    simp only [Party.names_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, u1, u3⟩
  · rintro ⟨out, fault⟩ ⟨u1, u2⟩
    show _ ⦃ r => Matches _ r ((List.range (1 + 2 * c.val)).mapM f) ⦄
    rw [← em, show (List.range m.val).mapM f = _ from u1]
    rcases fault with _ | z
    exacts [(spec_ok _).2 ⟨rfl, c.val, q2.1, q2.2, by simpa [em] using u2 rfl⟩, (spec_ok _).2 rfl]

theorem pairs_spec (W : Words64) (names : Slice Name) {c : ℕ} (hc : names.val.length = 1 + 2 * c) (h16 : c ≤ 16) : party.pairs names ⦃ r => r.val.length = c ∧
    Desk.pairs r.val = (List.range ((names.val.map ident).length / 2)).map fun i => ((names.val.map ident)[1 + 2 * i]!, (names.val.map ident)[2 + 2 * i]!) ⦄ := by
  have := umax W
  unfold party.pairs party.pairs_loop
  refine spec_bind (Usize.div_spec _ (by simp)) fun n hn => ?_
  have hn : n.val = c := by simp [hc] at hn; omega
  rw [show (names.val.map ident).length / 2 = c by simp [hc]; omega]
  refine index_loop _ (fun k (v : alloc.vec.Vec (Name × Name)) => v.val.length = k ∧ Desk.pairs v.val =
    (List.range k).map fun i => ((names.val.map ident)[1 + 2 * i]!, (names.val.map ident)[2 + 2 * i]!)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' v hk e ⟨u1, u2⟩
    simp only [party.pairs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun a ha => spec_bind (Usize.add_spec (by simp at ha ⊢; omega)) fun i hi => ?_
    have hi : i.val = 1 + 2 * k.val := by simp at ha hi; omega
    refine ok_step (slice_index_eq names i (by omega)) (spec_bind (Usize.mul_spec (by simp; omega)) fun a' ha' =>
      spec_bind (Usize.add_spec (by simp at ha' ⊢; omega)) fun j hj => ?_)
    have hj : j.val = 2 + 2 * k.val := by simp at ha' hj; omega
    refine ok_step (slice_index_eq names j (by omega)) (spec_bind (push_at W _ _ (by omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, by simp [ew, u1], ?_⟩)
    rw [List.range_succ, List.map_append, ← u2, ew]
    simp [Desk.pairs, ← hi, ← hj, show i.val < names.val.length by omega, show j.val < names.val.length by omega]
  · rintro it it' v e u
    simp only [party.pairs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ u⟩

theorem name_ne (a b : Name) : core.cmp.PartialEq.ne.trait_default Name.Insts.CoreCmpPartialEqName a b = ok (!decide (ident a = ident b)) := by
  refine ne_of_eq _ ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Name.Insts.CoreCmpPartialEqName, Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, ident_inj]
  by_cases c : a1 = b1 <;> simp [c]
theorem distinct_spec (l : Slice (Name × Name)) (i : Usize) (hi : i.val < l.val.length) : party.distinct l i ⦃ r => (r = true ↔
    ∀ j (hj : j < i.val), ident l.val[j].1 ≠ ident l.val[i.val].1 ∧ ident l.val[j].2 ≠ ident l.val[i.val].2) ⦄ := by
  unfold party.distinct party.distinct_loop
  refine spec_mono (all_loop _ (fun j => ∀ hj : j < l.val.length, ident l.val[j].1 ≠ ident l.val[i.val].1 ∧ ident l.val[j].2 ≠ ident l.val[i.val].2) _ _ _
    (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' x _ hk e
    have hk' : k.val < l.val.length := by omega
    obtain ⟨a, b, e0⟩ : ∃ u v, l.val[k.val] = (u, v) := ⟨_, _, rfl⟩
    obtain ⟨c, d, e1⟩ : ∃ u v, l.val[i.val] = (u, v) := ⟨_, _, rfl⟩
    simp only [party.distinct_loop.body, e, slice_index_eq l k hk', slice_index_eq l i hi, e0, e1, name_ne, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simp [hk', e0]⟩
  · intro it it' x e
    simp [party.distinct_loop.body, e]
  · rw [hr]; exact ⟨fun q j hj => q.2 j (by simp) hj _, fun q => ⟨rfl, fun j _ hj _ => q j hj⟩⟩
theorem offered_spec (h : Holder) (a k : stock.Mark) : party.offered h a k ⦃ r => (r = true ↔ a = .Free ∧ k = .Free) ⦄ := by
  obtain ⟨u, e⟩ := shift_ok 22#i32 (by simp)
  obtain ⟨v, e'⟩ := shift_ok 23#i32 (by simp)
  unfold party.offered
  simp only [rule.FREE, rule.KIT_MARK, e, e', holds_eq, bind_tc_ok, Stock.mark_eq]
  by_cases c : a = .Free <;> by_cases d : k = .Free <;> simp [c, d]

/-- The digests of attempts with the names of their kits. -/
def digests (l : List (Digest × Name)) : List (Bytes × Ident) := l.map fun x => (bytes x.1.val, ident x.2)
theorem enter_length (y : Tale) (s) : (y.enter s).2.sources.length ≤ y.sources.length + 1 ∧ (y.enter s).2.seats = y.seats := by
  unfold Tale.enter; dsimp only; split <;> simp
theorem enter_spec (W : Words64) (h : IsParty P A M) (x : Name × Name) (s : story.Story) (d : alloc.vec.Vec (Digest × Name)) {k : ℕ} (hk : k < 16)
    (hs : s.sources.val.length ≤ 1 + 2 * k ∧ s.positions.val.length ≤ k ∧ d.val.length ≤ k) : party.enter (P.holder, P.stock) x s d ⦃ b s' d' =>
      (tale s', digests d'.val) = M.entered (tale s, digests d.val) (ident x.1, ident x.2) ∧
      (b = true ↔ M.shelf.attemptMark (ident x.1) = some .Free ∧ M.shelf.kitMark (ident x.2) = some .Free) ∧
      s'.sources.val.length ≤ 1 + 2 * (k + 1) ∧ s'.positions.val.length ≤ k + 1 ∧ d'.val.length ≤ k + 1 ⦄ := by
  obtain ⟨a, n⟩ := x
  unfold party.enter Memory.entered Shelf.attemptMark Shelf.kitMark
  simp only [uncurry_apply_pair, Lists.attempt_eq, Lists.kit_eq, bind_tc_ok, (fields h).2.2.2.1]
  rcases Shelf.attempt P.stock.val (ident a) with _ | ⟨r, ha⟩
  · exact (spec_ok _).2 ⟨rfl, by simp, by omega⟩
  rcases Shelf.kit P.stock.val (ident n) with _ | ⟨⟨kit, m⟩, hk'⟩
  · exact (spec_ok _).2 ⟨rfl, by simp, by omega⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (((tales_holds W).2.2 s).2.1 _ (by show s.sources.val.length < _; omega)) fun ⟨i, s1⟩ e1 => ?_
  have l1 := enter_length (tale s) ha.source
  rw [← show (i.val, tale s1) = _ from e1] at l1 ⊢
  refine spec_bind (((tales_holds W).2.2 s1).2.1 _ (by change (tale s1).sources.length ≤ s.sources.val.length + 1 ∧ _ at l1; omega)) fun ⟨j, s2⟩ e2 => ?_
  have l2 := enter_length (tale s1) hk'.source
  rw [← show (j.val, tale s2) = _ from e2] at l2 ⊢
  have l3 := congrArg List.length (l2.2.trans l1.2)
  simp only [tale, List.length_map] at l1 l2 l3
  obtain ⟨c, ec, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := r.data.shown.slice) fun _ _ => rfl)
  refine ok_step (a := r.data.shown) (by simp [alloc.vec.CloneVec.clone, ec]) (spec_bind (push_at W _ _ (by omega)) fun v ev =>
    spec_bind (push_at W _ _ (by omega)) fun w ew => spec_bind (offered_spec _ _ _) fun b hb => (spec_ok _).2
      ⟨by simp [tale, digests, ev, ew, pairIn, ident], by simpa using hb, by dsimp only; omega, by simp [ev]; omega, by simp [ew]; omega⟩)
theorem enter_all_spec (W : Words64) (h : IsParty P A M) (l : Slice (Name × Name)) (s : story.Story) (hl : l.val.length ≤ 16)
    (hs : s.sources.val.length ≤ 1 ∧ s.positions.val = []) : party.enter_all (P.holder, P.stock) l s (.new _) ⦃ b s' d =>
      (tale s', digests d.val) = (Desk.pairs l.val).foldl M.entered (tale s, []) ∧ d.val.length ≤ 16 ∧ (b = true ↔ ((Desk.pairs l.val).map (·.1)).Nodup ∧
        ((Desk.pairs l.val).map (·.2)).Nodup ∧ ∀ x ∈ Desk.pairs l.val, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) ⦄ := by
  obtain ⟨u, eu⟩ := shift_ok 25#i32 (by simp)
  unfold party.enter_all party.enter_all_loop
  simp only [uncurry_apply_pair]
  refine index_loop _ (fun k (x : story.Story × alloc.vec.Vec (Digest × Name) × Bool) => (tale x.1, digests x.2.1.val) = ((Desk.pairs l.val).take k).foldl M.entered (tale s, []) ∧
    (x.1.sources.val.length ≤ 1 + 2 * k ∧ x.1.positions.val.length ≤ k ∧ x.2.1.val.length ≤ k) ∧ (x.2.2 = true ↔ (((Desk.pairs l.val).map (·.1)).take k).Nodup ∧
      (((Desk.pairs l.val).map (·.2)).take k).Nodup ∧ ∀ x ∈ (Desk.pairs l.val).take k, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free))
    _ _ _ _ (by simp) ⟨rfl, by simp [hs], by simp⟩ ?_ ?_
  · rintro k it it' ⟨y, d, b⟩ hk e ⟨u1, u2, u3⟩
    have hk : k.val < l.val.length := by simpa using hk
    have hk' : k.val < (Desk.pairs l.val).length := by simpa [Desk.pairs] using hk
    simp only [party.enter_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq l k hk, rule.DISTINCT, eu, holds_eq]
    refine spec_bind (enter_spec W h _ y d (by omega) u2) fun ⟨c, y', d'⟩ ⟨v1, v2, v3⟩ => spec_bind (distinct_spec l k hk) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, ?_, v3, ?_⟩
    · rw [List.take_succ_eq_append_getElem hk', List.foldl_append, ← u1, v1]; simp [Desk.pairs]
    · rw [nodup_snoc (by simpa using hk'), nodup_snoc (by simpa using hk'), List.take_succ_eq_append_getElem hk', List.forall_mem_append]
      simp only [Bool.and_eq_true, Bool.or_eq_true, u3, v2, hz, Desk.pairs, List.getElem_map, List.forall_mem_singleton, forall_and]
      simp; tauto
  · rintro it it' ⟨y, d, b⟩ e ⟨u1, u2, u3⟩
    simp only [party.enter_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [Desk.pairs])] at u1
    rw [List.take_of_length_le (by simp [Desk.pairs]), List.take_of_length_le (by simp [Desk.pairs]), List.take_of_length_le (by simp [Desk.pairs])] at u3
    exact ⟨_, rfl, u1, by simp at u2; omega, u3⟩
theorem among_spec (s : story.Story) : party.among s ⦃ r => (r = true ↔ ∀ x ∈ s.sources.val, s.signers.val &&& crew x = s.signers.val) ⦄ := by
  unfold party.among party.among_loop
  refine spec_mono (all_loop _ (fun j => ∀ x ∈ s.sources.val[j]?, s.signers.val &&& crew x = s.signers.val) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' x _ hk e
    have hk : k.val < s.sources.val.length := by simpa using hk
    simp only [party.among_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ k hk, items.Source.preparers, lift, spec_ok]
    exact ⟨_, rfl, by simp only [Bool.and_eq_true, decide_eq_true_eq, outside_zero rfl rfl]; simp [hk, crew]⟩
  · intro it it' x e
    simp [party.among_loop.body, e]
  · rw [hr]
    refine ⟨fun q x hx => ?_, fun q => ⟨rfl, fun j _ _ x e => q x (List.mem_of_getElem? e)⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact q.2 j (by simp) (by simpa using hj) _ (List.getElem?_eq_getElem hj)

end Refine.FrazilRobust.Proof.Parties
