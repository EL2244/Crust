import Refine.FrazilRobust.Proof.Party.Base
import Refine.FrazilRobust.Proof.Party.Fit
import Refine.Frazil.Proof.Profile.Rows
/-! # The calls of timers, and what a party tells of itself -/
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

variable {P : Party} {A : Option Approval} {M : Memory} [X : Ext]
theorem end_spec (a : ahead.Ahead) (h : Holder) (st : stock.Stock) : ahead.Ahead.end a st ⦃ _ st' => st'.val = (Bench.ended ⟨a, h, st.val⟩).shelf ⦄ := by
  unfold ahead.Ahead.end
  refine ok_step rfl (spec_bind ((stocks_holds.2.2.2.2.2 st).1 _ (by simp)) fun o eo => spec_bind (Pₘ := fun s : stock.Stock =>
    s.val = Shelf.change st.val (bytes a.digest.val) ({ · with waits := false })) ?_ fun s es => ?_)
  · rw [Array.val_to_slice] at eo
    rw [Shelf.change, ← eo]
    rcases o with _ | b
    · exact (spec_ok _).2 rfl
    · have lt := (List.findIdx?_eq_some_iff_getElem.1 eo.symm).1
      simp [index_mut_eq _ b lt, List.modify_eq_set_get _ lt]
  have wipe (k : draw.OfKit) : ∃ b, draw.OfKit.Insts.ZeroizeZeroize.zeroize k = ok b := by
    unfold draw.OfKit.Insts.ZeroizeZeroize.zeroize
    obtain ⟨m, e⟩ := Frazil.Proof.Lists.wipe_each (zeroize.Zeroize.Blanket.zeroize U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) k.scaled.val
    simp [zeroize.Zeroize.Blanket.zeroize, Array.Insts.ZeroizeZeroize.zeroize, e]
  rw [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize]
  simp only [wipe_vec draw.OfKit.Insts.ZeroizeZeroize wipe, bind_tc_ok]
  exact spec_bind (stocks_holds.2.2.2.2.2 s).2.2.2 fun r hr => (spec_ok _).2 (hr.trans (by rw [es]; rfl))
theorem abandon_spec (h : IsParty P A M) (n : U64) :
    Party.abandon P n ⦃ P' => IsParty P' A (if n.val < M.batches then M else M.abandon) ∧ P'.used = P.used ⦄ := by
  obtain ⟨f1, f2, f3, f4, -⟩ := fields h
  have u : P.used.batches.val = M.batches := (List.cons.inj h.used).1
  unfold Party.abandon Party.abandon_loop
  refine ite_spec (fun c => (spec_ok _).2 ⟨by rwa [if_pos (u ▸ c)], rfl⟩) fun c => ?_
  rw [if_neg (u ▸ c)]
  simp only [core.option.Option.take, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun s : stock.Stock => s.val = M.work.elim M.shelf fun a => (Bench.ended ⟨a, M.holder, M.shelf⟩).shelf) ?_ fun s es =>
    spec_bind (index_loop _ (fun k (v : alloc.vec.Vec stock.Held) => v.val = (s.val.take k).map unsentSpent ++ s.val.drop k) (fun v => v.val = s.val.map unsentSpent)
      _ _ _ (by simp) (by simp) ?_ ?_) fun v ev => spec_bind (stocks_holds.2.2.2.2.2 v).2.2.2 fun s' es' => (spec_ok _).2 ⟨?_, rfl⟩
  · rw [f3, f4]
    rcases P.ahead with _ | a
    · exact (spec_ok _).2 rfl
    · exact spec_bind (end_spec a M.holder P.stock) fun ⟨_, s⟩ e => (spec_ok _).2 e
  · intro k it it' v hk e q
    have hk : k.val < s.val.length := by simpa using hk
    have lv : k.val < v.val.length := by simp [q]; omega
    simp only [Party.abandon_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_mut_eq _ k lv]
    refine spec_bind (stocks_holds.2.2.1 _) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : v.val[k.val] = s.val[k.val] := by simp [q, List.getElem_append_right, Nat.min_eq_left hk.le]
    rw [alloc.vec.Vec.set_val_eq, hr, this, q, List.take_succ_eq_append_getElem hk, List.drop_eq_getElem_cons hk,
      List.set_append_right _ _ (by simp), show k.val - ((s.val.take k.val).map unsentSpent).length = 0 by simp; omega]
    simp [-List.take_append_getElem, -List.getElem_cons_drop]
  · intro it it' v e q
    simp only [Party.abandon_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  · have := update h P.holder P.salt none s' h.lists (es ▸ ev ▸ es')
    rwa [← f1, ← f2] at this ⊢
theorem closeUpTo_spec (h : IsParty P A M) (n : U64) : Party.withdraw_loop ⟨0#usize, P.lists.len⟩ P n ⦃ P' =>
    IsParty P' A (M.closeUpTo n.val) ∧ P'.used = P.used ⦄ := by
  unfold Party.withdraw_loop Memory.closeUpTo
  refine closing h _ _ (fun N x => by split; exacts [.inr (close_lists ..), .inl rfl]) ?_ fun it it' Q e => by simp [Party.withdraw_loop.body, e]
  intro j it it' Q N o e q eo
  obtain ⟨hj, hl⟩ := list_lt q eo
  have b := (names_eq hl).2.2
  have d := held_eq hl
  simp only [Party.withdraw_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ j hj]
  refine ite_spec (fun c => ite_spec (fun c' => (spec_ok _).2 ⟨_, rfl, by rwa [if_neg fun z => z.2 (d ▸ c')], rfl⟩) fun c' => ?_)
    fun c => (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (show ¬ (o.born ≤ n.val ∧ ¬ o.held) from fun z => c (b ▸ z.1 : (_ : ℕ) ≤ n.val))], rfl⟩
  obtain ⟨i, a, r, k, el⟩ : ∃ i a r k, Q.last = (i, a, r, k) := ⟨_, _, _, _, rfl⟩
  have q' : IsParty { Q with last := (i, a, .Err .Used, k) } A N.unsaid :=
    ⟨q.same, q.lists, q.used, by have := q.last; rw [el] at this; exact ⟨this.1, this.2.1, rfl, this.2.2.2⟩⟩
  simp only [el, uncurry_apply_pair]
  exact spec_bind (close_spec q' j _ (q.lists.length_eq ▸ hj) keeps_none) fun Q' u => (spec_ok _).2 ⟨_, rfl, by rw [if_pos ⟨b ▸ c, d ▸ c'⟩]; exact u.1, u.2⟩
theorem withdraw_spec (h : IsParty P A M) (n : U64) : Party.withdraw P n ⦃ P' => IsParty P' A (M.withdraw n.val) ∧ P'.used = P.used ⦄ := by
  unfold Party.withdraw Memory.withdraw
  obtain ⟨i, a, r, k, el⟩ : ∃ i a r k, P.last = (i, a, r, k) := ⟨_, _, _, _, rfl⟩
  have l := h.last
  rw [el] at l
  have same : IsParty { P with last := (i, a, r, k) } A M := ⟨h.same, h.lists, h.used, l⟩
  simp only [el, uncurry_apply_pair, ← l.2.2.2]
  rcases k with _ | k
  · rw [if_neg (by simp), bind_tc_ok]; exact closeUpTo_spec same n
  by_cases c : k.val ≤ n.val
  · rw [if_pos (show ∃ j ∈ (some k).map (·.val), j ≤ n.val from ⟨_, rfl, c⟩)]
    simp only [if_pos (show k ≤ n from c), bind_tc_ok]
    exact closeUpTo_spec (P := { P with last := (i, a, .Err .Used, some k) }) (M := M.unsaid) ⟨h.same, h.lists, h.used, l.1, l.2.1, rfl, l.2.2.2⟩ n
  · rw [if_neg (show ¬ ∃ j ∈ (some k).map (·.val), j ≤ n.val by simpa using c)]
    simp only [if_neg (show ¬ k ≤ n from c), bind_tc_ok]
    exact closeUpTo_spec same n
theorem remove_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove Global v i ⦃ _ v' => v'.val = v.val.eraseIdx i.val ⦄ := by
  obtain ⟨w, e, hw⟩ := Frazil.Shelf.remove_eq Global v i h
  rw [e]; exact (spec_ok _).2 hw
theorem forget_spec (h : IsParty P A M) (n : U64) : Party.forget P n ⦃ P' => IsParty P' A (M.forget n.val) ⦄ := by
  unfold Party.forget Memory.forget Party.forget_loop
  refine spec_bind (withdraw_spec h n) fun Q ⟨q, _⟩ => ?_
  generalize M.withdraw n.val = N at q
  refine spec_bind (loop.spec_decr_nat (fun R : Party => R.lists.val.length) (fun R => ∃ L, IsParty R A { N with lists := L } ∧
    L.dropWhile (·.born ≤ n.val) = N.lists.dropWhile (·.born ≤ n.val)) (fun y => IsParty ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2⟩ A
      { N with lists := N.lists.dropWhile (·.born ≤ n.val) }) _ _ ?_ ⟨_, q, rfl⟩) fun ⟨_, _, _, _, _, _, _⟩ u => (spec_ok _).2 u
  rintro R ⟨L, r, e⟩
  unfold Party.forget_loop.body
  refine ok_step rfl (ite_spec (fun c => (spec_ok _).2 ?_) fun c => ?_)
  · obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (r.lists.length_eq.symm.trans (by simpa using c))
    exact e ▸ r
  have pos : (0#usize).val < R.lists.val.length := List.length_pos_iff.2 (by simpa using c)
  obtain ⟨o, eo, hl⟩ := list_at r pos
  obtain ⟨t, rfl⟩ : ∃ t, L = o :: t := by
    rcases L with _ | ⟨a, t⟩ <;> cases eo
    exact ⟨t, rfl⟩
  have b := (names_eq hl).2.2
  refine ok_step (index_eq _ _ pos) (ite_spec (fun c => spec_bind (remove_eq _ _ pos) fun ⟨_, v⟩ ev => (spec_ok _).2
    ⟨⟨t, ⟨r.same, ev ▸ forall₂_erase r.lists 0, r.used, r.last⟩, by rwa [List.dropWhile_cons_of_pos (by simpa [b] using c)] at e⟩, ?_⟩) fun c => (spec_ok _).2 ?_)
  · rw [ev, List.length_eraseIdx_of_lt pos]; simp at pos; omega
  · rw [List.dropWhile_cons_of_neg (by simpa [b] using c)] at e; exact e ▸ r
theorem zeros_eq : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by decide
theorem discard_spec (h : IsParty P A M) : Party.discard P ⦃ P' => IsParty P' A M.discard ⦄ := by
  unfold Party.discard
  refine spec_bind stocks_holds.1 fun s es => ok_step (a := alloc.vec.Vec.new _) rfl ((spec_ok _).2 ⟨?_, .nil, h.used, rfl, zeros_eq, rfl, rfl⟩)
  rw [es, Memory.discard, (fields h).1, (fields h).2.2.2.2]

theorem left_small {g h} (f : FitHeld g h) {i : ℕ} (hi : i < 3) : (left h)[i]! ≤ 512 := by
  have := f.source.body.1
  have := f.attempts.1; have := f.kits.1; have := f.coins
  have := List.countP_le_length (p := (·.isSome)) (l := h.attempts.val)
  have := List.countP_le_length (p := (·.isSome)) (l := h.kits.val)
  have := List.count_le_length (a := true) (l := h.coins.val)
  unfold InBounds at *
  interval_cases i <;> simp [left] <;> omega
theorem held_spec (h : IsParty P A M) (f : FitMemory M) : Party.held P ⦃ r => nats r.val = (List.range 3).map (fun i => (M.shelf.map fun h => (left h)[i]!).sum) ++
    [M.lists.countP (¬ ·.held), M.lists.countP (·.held)] ⦄ := by
  have := @usize_big
  obtain ⟨s1, s2, -⟩ := f.holder.2
  have := f.lists.1
  rw [(fields h).2.2.2.1] at s1 s2 ⊢
  let S (k i : ℕ) := ((P.stock.val.take k).map fun h => (left h)[i]!).sum
  have small (k i) (hi : i < 3) : S k i ≤ 512 * k := (List.sum_le_card_nsmul _ 512 fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact left_small (s2 a (List.mem_of_mem_take ha)) hi).trans (by simp; omega)
  unfold Party.held Party.held_loop0 Party.held_loop1
  refine spec_bind (index_loop _ (fun k (a : Array Usize 5#usize) => nats a.val = [S k 0, S k 1, S k 2, 0, 0])
    (fun a => nats a.val = [S P.stock.val.length 0, S P.stock.val.length 1, S P.stock.val.length 2, 0, 0]) _ _ _ (by simp) rfl ?_ ?_) fun a ea => ?_
  · intro b it it' a hb e q
    have hb : b.val < P.stock.val.length := by simpa using hb
    have step (i) : S (b.val + 1) i = S b.val i + (left P.stock.val[b.val])[i]! := by
      simp only [S, List.take_succ_eq_append_getElem hb, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [Party.held_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    unfold Party.held_loop0_loop0
    refine spec_bind (index_loop _ (fun k (u : Array Usize 5#usize) => nats u.val = (List.range 5).map fun i =>
      if i < 3 then S (if i < k then b.val + 1 else b.val) i else 0) (fun u => nats u.val = [S (b.val + 1) 0, S (b.val + 1) 1, S (b.val + 1) 2, 0, 0])
      _ _ _ (by simp) q ?_ ?_) fun u eu => (spec_ok _).2 ⟨_, rfl, eu⟩
    · intro i it it' u hi e q
      have hi : i.val < 3 := hi
      simp only [Party.held_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, array_at (n := 5#usize) u i (by simp; omega)]
      refine spec_bind ((stocks_holds.2.2.2.2.2 P.stock).2.2.1 b _ (List.getElem?_eq_getElem hb)).1 fun c ec => ?_
      have e1 : (c.val[i.val]'(by simpa using hi)).val = (left P.stock.val[b.val])[i.val]! := by rw [← ec, nats_at]
      have e2 : (u.val[i.val]'(by simp; omega)).val = S b.val i.val := by
        rw [← nats_at, q]; simp [hi, show i.val < 5 by omega]
      have := small (b.val + 1) _ hi
      rw [array_at (n := 3#usize) c i hi, bind_tc_ok]
      refine spec_bind (Usize.add_spec (by rw [e1, e2, ← step]; omega)) fun z ez => spec_bind (Array.update_spec _ _ _ (by simp; omega)) fun w ew =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ew, Array.set_val_eq, nats, List.map_set, ← nats, q, ez, e1, e2, ← step]
      obtain c | c | c : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      all_goals rw [c]; rfl
    · intro it it' u e q
      simp only [Party.held_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, q⟩
  · intro it it' a e q
    simp only [Party.held_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  simp only [S, List.take_length] at ea
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
  generalize (P.stock.val.map fun h => (left h)[0]!).sum = n0, (P.stock.val.map fun h => (left h)[1]!).sum = n1, (P.stock.val.map fun h => (left h)[2]!).sum = n2 at ea ⊢
  refine index_loop _ (fun k (u : Array Usize 5#usize) => nats u.val = [n0, n1, n2, (M.lists.take k).countP (¬ ·.held), (M.lists.take k).countP (·.held)])
    _ _ _ _ (by simp) ea ?_ ?_
  · intro i it it' u hi e q
    have hi : i.val < P.lists.val.length := by simpa using hi
    obtain ⟨o, eo, hl⟩ := list_at h hi
    have := h.lists.length_eq
    have c1 := List.countP_le_length (p := (¬ ·.held)) (l := M.lists.take i.val)
    have c2 := List.countP_le_length (p := (·.held)) (l := M.lists.take i.val)
    simp only [List.length_take] at c1 c2
    simp only [Party.held_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi, lift, ← held_eq hl]
    refine spec_bind (Usize.add_spec (by cases o.held <;> simp <;> omega)) fun j ej => ?_
    have ej : j.val = if o.held then 4 else 3 := by rw [ej]; cases o.held <;> simp
    have lj : j.val < 5 := by split at ej <;> omega
    have e2 : (u.val[j.val]'(by simpa using lj)).val = if o.held then (M.lists.take i.val).countP (·.held) else (M.lists.take i.val).countP (¬ ·.held) := by
      rw [← nats_at, q, ej]; split <;> rfl
    rw [array_at (n := 5#usize) u j lj, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by rw [e2]; show _ + 1 ≤ _; split <;> omega)) fun z ez => spec_bind (Array.update_spec _ _ _ (by simpa using lj)) fun w ew =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ew, Array.set_val_eq, nats, List.map_set, ← nats, q, ez, e2, ej, List.take_add_one, eo]
    cases c : o.held <;> simp [c]
  · intro it it' u e q
    simp only [Party.held_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h.lists.length_eq])] at q⟩

theorem timers : Timers := by
  intro W P A M n h f
  refine ⟨spec_mono (abandon_spec h n) fun _ u => ⟨u.1, by split; exacts [f, Fits.abandon_fit f]⟩, spec_mono (withdraw_spec h n) fun _ u => ⟨u.1, Fits.withdraw_fit f _⟩,
    spec_mono (forget_spec h n) fun _ u => ⟨u, Fits.forget_fit f _⟩, spec_mono (discard_spec h) fun _ u => ⟨u, Fits.discard_fit f⟩,
    (spec_ok _).2 (by rw [(fields h).1]), held_spec h f, (spec_ok _).2 rfl, ?_⟩
  obtain ⟨a, e, ha⟩ := spec_imp_exists (Frazil.Proof.encode_spec P.holder.share.group.profile ((fields h).1 ▸ f.holder.1.sizes.served.toTabled))
  have := (rows_holds.2 _ f.holder.1.holds.share.group.row).2.1
  simp only [(fields h).1] at this ⊢
  simp only [Party.report, Party.group, group_eq, frazil.key.Group.impl.tr, bind_tc_ok, e, lift]
  rw [← this, ← ha, ← Array.val_to_slice, sliceOf_bytes]

end Refine.FrazilRobust.Proof.Parties
