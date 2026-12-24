import Refine.OutsideTables.Proof.Signer.Entry
/-! # A message, and the calls that end lists -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

theorem sent_length (W : Words64) {s o d kind i l x y} (h : Opened.sent s o d kind i l x = some y) (a : l.1 ≤ 54) (b : l.2 ≤ 18) : y.length ≤ 4000 := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [valBytes_length W (by omega) (by omega), valLen]; omega
theorem onList_short (W : Words64) {s : Lasting} (row : Row s.record.profile) {o kind i told y}
    (h : (Memory.onList s o kind i told).run = some (.ok y)) : y.2.length ≤ 4000 := by
  have := sizes row
  simp only [Memory.onList, run_must] at h
  obtain ⟨x, -, h⟩ := elim_ok h
  split at h
  · simp only [run_need, run_map] at h
    obtain ⟨a, -, q⟩ := map_ok (ite_ok h).2
    simp [← q]
  · simp only [Opened.mask, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨v, -, h⟩ := elim_ok h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 (ite_ok h).2
    obtain ⟨_, -, h⟩ := elim_ok h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, e, rfl⟩ := h
    exact sent_length W e (by simp) (by simp)
  · simp only [Opened.opens, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨_, -, h⟩ := elim_ok h
    obtain ⟨_, -, h⟩ := elim_ok h
    replace h := (ite_ok h).2
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, e, rfl⟩ := h
    exact sent_length W e (by simp) (by simp)
  · simp only [Opened.answer, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨_, -, h⟩ := elim_ok h
    replace h := (ite_ok h).2
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, e, rfl⟩ := h
    exact sent_length W e (by dsimp only; omega) (by dsimp only; omega)
  · simp only [Opened.respond, run_map, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨a, h, q⟩ := map_ok h
    obtain ⟨_, -, h⟩ := elim_ok h
    replace h := (ite_ok h).2
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, e⟩ := h
    rw [← q, ← e, pack, le_length, residues, List.length_map, List.length_range]; norm_num
  · simp only [run_map] at h
    obtain ⟨a, -, q⟩ := map_ok h
    simp [← q]
  · simp only [run_need, run_pure] at h
    cases (ite_ok h).2; simp
theorem entry_short (W : Words64) {s : Lasting} (row : Row s.record.profile) {m : Memory} {A b y m'} (h : m.entry s A b = some (.ok y, m')) :
    y.2.length ≤ 4000 := by
  have := sizes row
  simp only [Memory.entry] at h
  split at h
  · obtain ⟨r, er, h⟩ := Option.map_eq_some_iff.1 h
    rcases r with e | r <;> cases h
    simp only [Memory.start, run_need, run_must] at er
    obtain ⟨a, -, h⟩ := elim_ok (ite_ok er).2
    obtain ⟨all, -, h⟩ := bind_ok (ite_ok h).2
    simp only [run_must, run_drawn, run_pure] at h
    obtain ⟨coin, -, h⟩ := elim_ok h
    obtain ⟨sealed, -, h⟩ := elim_ok h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, e, rfl⟩ := h
    exact sent_length W e (by simp) (by dsimp only; omega)
  split at h
  · cases h
  split at h
  · split at h <;> cases h; simp
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    split at h <;> cases h.1; simp
  · obtain ⟨r, er, h⟩ := Option.map_eq_some_iff.1 h
    rcases r with e | r <;> cases h
    exact onList_short W row (ite_ok (run_need .. ▸ er)).2

variable {G : Signer} {m : Memory}
/-- The state of the loop on entries reads as the pass x. -/
def Passing (G G' : Signer) (opened : Option view.Name) (x : Pass) : Prop :=
  Next G G' x.memory ∧ FitMemory G.s.record.profile x.memory ∧ opened.map item = x.opened
theorem entries_spec [X : Ext] {aes} (A : Standard X aes) (h : Is G m) (a) (b : Slice U8) (out : zeroize.Zeroizing (alloc.vec.Vec U8)) (ho : out.val.val = []) {z}
    (e : entries G.s 256 ⟨[], m, a, none⟩ (bytes b.val) = some z) : Signer.sign_loop G a b out 0#usize 0#usize (.Ok 0#usize) none ⦃ G' out' r opened =>
      Passing G G' opened z.2 ∧ match z.1 with | none => (∃ n, r = .Ok n) ∧ bytes out'.val.val = z.2.out | some e => r = .Err e ⦄ := by
  have big := b.property
  have c256 : signer.MOST_ENTRIES.val = 256 := by simp [signer.MOST_ENTRIES]
  have c0 : view.LIST.val = 0 := by simp [view.LIST]
  unfold Signer.sign_loop
  refine loop.spec_decr_nat (fun x => match x.2.2.2.2.2.1 with | .Ok _ => b.val.length - x.2.2.2.1.val + 1 | .Err _ => 0)
    (fun x => x.2.2.2.1.val ≤ b.val.length ∧ ∃ P : Pass, Passing G x.1 x.2.2.2.2.2.2 P ∧ match x.2.2.2.2.2.1 with
      | .Ok _ => x.2.2.2.2.1.val ≤ 256 ∧ x.2.1 = P.approval ∧ bytes x.2.2.1.val.val = P.out ∧ P.out.length ≤ 4000 * x.2.2.2.2.1.val ∧
          entries G.s (256 - x.2.2.2.2.1.val) P ((bytes b.val).drop x.2.2.2.1.val) = some z
      | .Err e => z = (some e, P)) _ _ _ ?_ ⟨by simp, ⟨[], m, a, none⟩, ⟨⟨rfl, h.2.1⟩, h.2.2, rfl⟩, by simp, rfl, by simp [ho], by simp, e⟩
  rintro ⟨G', a', o, i, n, r, op⟩ ⟨li, P, ⟨⟨q, h'⟩, f, eo⟩, rest⟩
  dsimp only at li q h' eo rest
  simp only [Signer.sign_loop.body]
  cases r with
  | Err e =>
    subst rest
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨⟨⟨q, h'⟩, f, eo⟩, rfl⟩
  | Ok v =>
  obtain ⟨n256, rfl, eout, lo, rest⟩ := rest
  simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
  split
  swap
  · rw [List.drop_of_length_le (by simp; scalar_tac), entries] at rest
    cases rest; exact (spec_ok _).2 ⟨⟨⟨q, h'⟩, f, eo⟩, ⟨_, rfl⟩, eout⟩
  have hi : i.val < b.val.length := by scalar_tac
  have ne : (bytes b.val).drop i.val ≠ [] := by simp; omega
  refine spec_bind (add_ok _ _ (by simp; omega)) fun n1 hn => ?_
  replace hn : n1.val = n.val + 1 := hn
  split
  · rw [show 256 - n.val = 0 by scalar_tac] at rest
    obtain rfl : z = (some .Malformed, P) := by
      generalize (bytes b.val).drop i.val = t at rest ne
      cases t; exacts [(ne rfl).elim, (Option.some.inj rest).symm]
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, core.result.Result.unwrap_or]
    exact spec_bind (Usize.add_spec (by simp; omega)) fun j hj => (spec_ok _).2 ⟨⟨by simp at hj ⊢; omega, P, ⟨⟨q, h'⟩, f, eo⟩, rfl⟩, by simp⟩
  rw [show 256 - n.val = (256 - n1.val) + 1 by scalar_tac, entries_cons _ _ ne] at rest
  obtain ⟨⟨y, m'⟩, ey, rest⟩ := Option.bind_eq_some_iff.1 rest
  have n1le : n1.val ≤ 256 := by scalar_tac
  simp only [bind_assoc_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨t, ht, lt⟩
  have et : bytes t.val = (bytes b.val).drop i.val := by rw [ht, bytes_drop]
  obtain ⟨did, f', len⟩ := entry_did f ey
  refine spec_bind (entry_spec A (q ▸ h.1) h' (q ▸ f) _ t o.val (by rw [← bytes_length, eout]; omega) (by rw [ht, List.length_drop]; omega)
    (q ▸ et ▸ ey)) fun ⟨r, G'', a'', o'⟩ ⟨⟨q', h''⟩, ea, an⟩ => ?_
  rw [et] at ea
  rcases y with e | y
  · obtain ⟨rfl, rfl⟩ := an
    cases rest
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, core.result.Result.unwrap_or]
    exact spec_bind (Usize.add_spec (by simp; omega)) fun j hj => (spec_ok _).2 ⟨by simp at hj ⊢; omega, ⟨{ P with memory := m' }, ⟨⟨q'.trans q, h''⟩, f', eo⟩, rfl⟩, by simp⟩
  obtain ⟨⟨k, rfl, ek⟩, eo'⟩ := an
  obtain ⟨l12, lk⟩ := len y rfl
  have short := entry_short A.words h.1.record.row ey
  rw [List.length_drop, bytes_length] at lk
  simp only [bind_tc_ok, uncurry_apply_pair, if_true, core.result.Result.unwrap_or]
  obtain ⟨c, ci, hc⟩ := spec_imp_exists (Slice.index_usize_spec b i hi)
  rw [ci, bind_tc_ok]
  have ec : (((bytes b.val).drop i.val).getD 0 0).val = c.val := by rw [← bytes_drop, bytes_getD (by simp; omega), hc]; simp
  refine spec_bind (Pₘ := fun w => w.1 = G'' ∧ w.2.map item = (P.after ((bytes b.val).drop i.val) y.2 m').opened) ?_ fun ⟨_, op'⟩ ⟨q1, q2⟩ => ?_
  · unfold Pass.after
    split
    · have k0 : ((bytes b.val).drop i.val).getD 0 0 = 0 := Fin.ext (by scalar_tac)
      rw [if_pos k0]
      obtain ⟨x, ex⟩ : ∃ x, m'.lists = P.memory.lists ++ [x] := by
        cases did with
        | listed _ x _ _ st => exact ⟨x, st.lists.1⟩
        | idle _ _ c | step _ _ _ _ _ c => exact (c k0).elim
      have ll := h''.lists.length_eq
      rw [ex, List.length_append, List.length_singleton] at ll
      step as ⟨u, hu⟩
      obtain ⟨_, il⟩ := forall₂_at h''.lists (i := u.val) (y := x) (by rw [ex, show u.val = P.memory.lists.length by scalar_tac]; simp)
      step as ⟨l, hl⟩
      simp [ex, hl, il.coin.1]
    · rw [if_neg fun c => by have := congrArg Fin.val c; scalar_tac]; exact (spec_ok _).2 ⟨rfl, eo⟩
  obtain rfl : _ = G'' := q1
  simp only [uncurry_apply_pair]
  refine spec_bind (Usize.add_spec (by omega)) fun j hj => (spec_ok _).2 ?_
  refine ⟨by dsimp only; omega, ⟨P.after ((bytes b.val).drop i.val) y.2 m', ⟨after_memory .. ▸ ⟨q'.trans q, h''⟩, (after_memory ..).symm ▸ f', q2⟩, n1le, ?_, ?_, ?_, ?_⟩,
    show b.val.length - j.val + 1 < b.val.length - i.val + 1 by omega⟩
  · rw [ea, Pass.after]; split <;> rfl
  · rw [eo', eout, Pass.after]; split <;> rfl
  · rw [show (P.after _ y.2 m').out = P.out ++ y.2 by unfold Pass.after; split <;> rfl, List.length_append]; dsimp only; omega
  · dsimp only at rest ⊢
    rwa [List.drop_drop, ← ek, ← hj] at rest

theorem sign_spec [X : Ext] {aes} (A : Standard X aes) (h : Is G m) (a) (b : Slice U8) {y} (e : m.sign G.s a (bytes b.val) = some y) :
    Signer.sign G a b ⦃ r G' => Matches (fun a b => bytes a.val = b) r y.1 ∧ Then G G' y.2 ⦄ := by
  have W := A.words
  have big := umax W
  have size : Usize.size = 2 ^ 64 := by rw [Usize.size, Usize.numBits, UScalarTy.numBits, W]
  have c256 : signer.MOST_ENTRIES.val = 256 := by simp [signer.MOST_ENTRIES]
  have c64 : signer.MOST_HELD.val = 64 := by simp [signer.MOST_HELD]
  obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold Signer.sign
  refine spec_bind (SeedEngine.Proof.bytes_spec W _ _ (by simp) (by simp)) fun i hi => ?_
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have : i5.val ≤ 256 := by scalar_tac
  refine spec_bind (mul_ok _ _ (lt_of_le_of_lt (Nat.mul_le_mul_left _ this) (by simp at hi; omega))) fun room _ => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (entries_spec A h a b _ rfl ez) fun ⟨G', out, r, op⟩ ⟨⟨⟨q, h'⟩, f, eo⟩, rest⟩ => ?_
  clear e
  obtain ⟨e, x⟩ := z
  have then' {G₁ G₂ m'} (q : G₁.s = G.s) (n : Next G₁ G₂ (Memory.sweep m')) (f : FitMemory G.s.record.profile m') : Then G G₂ (Memory.sweep m') :=
    ⟨n.1.trans q, by rw [n.1, q]; exact h.1, n.2, by rw [n.1, q]; exact fit_sweep f⟩
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  cases e with
  | none =>
    obtain ⟨⟨_, rfl⟩, eout⟩ := rest
    simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (sweep_spec h' (q ▸ f)) fun G₂ n => ?_
    step
    step as ⟨v, hv⟩
    exact ⟨by rw [Matches, hv, deref_val]; exact eout, then' q n f⟩
  | some e =>
    subst rest
    simp only [core.result.Result.is_err, bind_tc_ok, if_true, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    generalize hm : (if x.opened ≠ none ∧ x.memory.lists.getLast?.map (·.coin) = x.opened then x.memory.close (x.memory.lists.length - 1) 16 else x.memory) = m₁
    refine spec_bind (Pₘ := fun G₁ => Next G G₁ m₁ ∧ FitMemory G.s.record.profile m₁) ?_ fun G₁ ⟨⟨q1, h1⟩, f1⟩ =>
      spec_bind (sweep_spec h1 (q1 ▸ f1)) fun G₂ n => (spec_ok _).2 ⟨rfl, then' q1 n f1⟩
    have ll := h'.lists.length_eq
    have cap := f.caps.2.1
    dsimp only at eo h' f ll cap
    subst hm
    split
    swap
    · rw [if_neg fun c => by rw [← eo] at c; simp_all]; exact (spec_ok _).2 ⟨⟨q, h'⟩, f⟩
    rcases List.eq_nil_or_concat x.memory.lists with c | ⟨L, o, c⟩
    · rw [if_neg, if_neg fun d => by rw [c] at d; simp [← d.2] at d]
      · exact (spec_ok _).2 ⟨⟨q, h'⟩, f⟩
      rw [c] at ll
      simp only [UScalar.lt_equiv, c64, core.num.Usize.wrapping_sub_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll]
      simp [size]
    generalize hl : core.num.Usize.wrapping_sub _ _ = last
    have lc : x.memory.lists.length = L.length + 1 := by simp [c]
    replace hl : last.val = L.length := by
      simp only [← hl, core.num.Usize.wrapping_sub_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll, lc]
      simp [size]; omega
    obtain ⟨_, il⟩ := forall₂_at h'.lists (i := last.val) (y := o) (by simp [c, hl])
    rw [if_pos (by scalar_tac)]
    step as ⟨l, el⟩
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ name_eq _ _) fun d hd => ?_
    have same : some l.coin = op ↔ x.memory.lists.getLast?.map (·.coin) = x.opened := by
      rw [c, ← eo, el, List.concat_eq_append, List.getLast?_concat, Option.map_some, ← il.coin.1]
      exact (Option.map_injective (item_inj W)).eq_iff.symm
    split
    · rw [if_pos ⟨by rw [← same.1 (by simp_all), c]; simp, same.1 (by simp_all)⟩, close_all f, lc, Nat.add_sub_cancel, ← hl]
      exact spec_mono (drop_spec h' (q ▸ f) last (by omega)) fun _ n => ⟨⟨n.1.trans q, n.2⟩, fit_lists f (List.eraseIdx_sublist ..)⟩
    · rw [if_neg fun w => by have := same.2 w.2; simp_all]; exact (spec_ok _).2 ⟨⟨q, h'⟩, f⟩

end Refine.OutsideTables.Proof.Sign
