import Refine.Serac.Proof.Coordinator.Close
import Refine.Serac.Proof.Coordinator.Messages
import Refine.Serac.Proof.Coordinator.Digests
/-! # The next message in signing -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem _root_.Refine.Serac.Same.eqs {c c' : Coordinator} (h : Same c c') :
    Board.start c' = Board.start c ∧ Board.closed c' = Board.closed c ∧ Board.look c' = Board.look c ∧ Board.opens c' = Board.opens c ∧
    Board.advance c' = Board.advance c ∧ Board.settle c' = Board.settle c ∧ Board.goOn c' = Board.goOn c ∧
    Board.takeAhead c' = Board.takeAhead c ∧ Board.release c' = Board.release c ∧ Board.round c' = Board.round c := by
  obtain ⟨h1, -, -, -, h5, h6⟩ := h
  have s : Board.start c' = Board.start c := by funext b M m; simp only [Board.start, h1, h5]
  have k : Board.closed c' = Board.closed c := by funext b; simp only [Board.closed, h1]
  have l : Board.look c' = Board.look c := by funext b M m; simp only [Board.look, s, h6]
  have o : Board.opens c' = Board.opens c := by funext b M; simp only [Board.opens, s, k]
  have a : Board.advance c' = Board.advance c := by funext b M x; simp only [Board.advance, k, l, h1]
  have e : Board.settle c' = Board.settle c := by funext b; simp only [Board.settle, h1]
  have r : Board.goOn c' = Board.goOn c := by funext b; simp only [Board.goOn, a, o, e]
  have t : Board.takeAhead c' = Board.takeAhead c := by funext b x; simp only [Board.takeAhead, h1, h5]
  have u : Board.release c' = Board.release c := by funext b x y; simp only [Board.release, Board.finish, h1, h5, r]
  exact ⟨s, k, l, o, a, e, r, t, u, by funext b x; simp only [Board.round, Board.heard, h1, h5, r, t, u]⟩

abbrev Message := Array U8 64#usize × Array U8 64#usize
abbrev said (M : Message) : Bytes × Bytes := (bytes M.1.val, bytes M.2.val)

theorem start_spec (W : Words64) (c : Coordinator) (M : Message) (m : Messages) (n : ℕ) (hc : FitCoordinator c)
    (hs : Shorter m.val n) (hn : n < 2 ^ 29) (hk : c.counts.started.val < 2 ^ 63) :
    Coordinator.start c M m ⦃ x c' m' => (x.map live, board c', strings m'.val) = (board c).start c (said M) (strings m.val) ∧
      Same c c' ∧ FitCoordinator c' ∧ c'.counts.tried = c.counts.tried ∧
      ∀ y ∈ x, FitLive c.group.profile c.signers.val y ∧ y.sent.val = 0 ⦄ := by
  unfold Coordinator.start Board.start
  step as ⟨o, v, ho, hv⟩
  have last : (board c).ready.getLast? = o.map due := by simp only [board, List.getLast?_map, ho]
  rw [last]
  rcases o with _ | a
  · have : c.ready.val = [] := by simpa using ho.symm
    have ev : v = c.ready := alloc.vec.Vec.ext _ _ (by simp [hv, this])
    simp [ev, same_refl, hc]
  have fit : FitDue c.group.profile (due a) := hc.ready _ (List.mem_map_of_mem (List.mem_of_getLast? ho.symm))
  simp only [branch_some, bind_tc_ok]
  step with heads_spec m _ _ _ _ hs (by omega) as ⟨m1, e1, s1⟩
  step as ⟨i, hi⟩
  obtain ⟨h, mu⟩ := M
  step with newView_spec W a.difference.deref mu c.signers hc.group.row hc.limits hc.signers (by simpa [due] using fit.2) as ⟨w, fw, ew⟩
  step with view_spec c.limits a.batch a.k h as ⟨d, ed⟩
  step as ⟨k1, e2, r2⟩
  step as ⟨k2, e3, r3⟩
  refine ⟨?_, same_refl c, { hc with ready := fun x hx => hc.ready x ?_ }, ?_⟩
  · simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq]
    refine ⟨by simp [live, ew, ed, e2, e3, due, strings]; rfl, by simp [board, counts, hv, hi, List.map_dropLast], ?_⟩
    rw [e1]; simp [due, party.START]
  · simp only [board, hv, List.mem_map] at hx ⊢
    obtain ⟨y, hy, e⟩ := hx
    exact ⟨y, List.mem_of_mem_dropLast hy, e⟩
  · rintro x ⟨⟩
    exact ⟨⟨fit, fw, by simp, .inl rfl, r2, r3⟩, rfl⟩

theorem closed_spec (c : Coordinator) (hc : FitCoordinator c) :
    Coordinator.closed c ⦃ m c' => (strings m.val, board c') = (board c).closed c ∧ Shorter m.val 2521 ∧
      m.val.length = T c.group.profile ∧ c' = { c with ahead_due := false, waits := true, closing := c'.closing, told := c'.told } ⦄ := by
  unfold Coordinator.closed Board.closed
  have ht := hc.group.row.sizes
  step with empties_spec c.group.profile.t as ⟨v, hv⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with closes_spec v.slice c.closing (T c.group.profile) (by omega) (by
    show strings v.val = _
    simp [strings, hv]) as ⟨m, l, w, e, s, hl, hw⟩
  exact ⟨e, by simp [board, hl, hw, List.map_take], s, by simpa [strings] using congrArg List.length e⟩

theorem look_spec (W : Words64) (c : Coordinator) (M : Message) (m : Messages) (n : ℕ) (hc : FitCoordinator c)
    (hs : Shorter m.val n) (hn : n < 2 ^ 29) (hk : c.counts.started.val < 2 ^ 63) :
    Coordinator.look c M m ⦃ c' m' => (board c', strings m'.val) = (board c).look c (said M) (strings m.val) ∧
      Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.look Board.look
  split
  · rename_i hl
    rcases e : c.ahead with _ | a
    · have : (board c).ahead = none := by simp [board, e]
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, hl, this, and_self]
      step with start_spec W c M m n hc hs hn hk as ⟨x, d, m', e1, sm, fit, _, hf⟩
      rw [← e1]
      refine ⟨?_, rfl, sm, { fit with ahead := fun y hy => sm.1 ▸ sm.2.2.2.2.1 ▸ hf y hy }⟩
      simp [board]
    · have : (board c).ahead ≠ none := by simp [board, e]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, this, and_false]
      exact (spec_ok _).mpr ⟨rfl, same_refl c, hc⟩
  · rename_i hl
    simp only [hl, false_and, if_false, Bool.false_eq_true]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc⟩

theorem names_ne {p : Profile} {S : ℕ} {x : coordinator.Live} (h : FitLive p S x) : x.of.names.val.length = 1 + stages p := by
  simpa [due] using h.of.1

theorem draw_kit_spec (b : Board) (l : Slice coordinator.Known) (s : Slice coordinator.Kits) (x : coordinator.Live) (h : x.of.names.val ≠ [])
    (e1 : b.items = l.val.map known) (e2 : b.pools = s.val.map stock) :
    coordinator.draw_kit l s x ⦃ o s' => b.source (live x) = none ∧ o = none ∧ s' = s ∨ ∃ i k j sums v, b.source (live x) = some i ∧
      s.val[i]? = some k ∧ k.free.val = v.val ++ [(j, sums)] ∧ o = some (⟨k.«name», j⟩, sums) ∧ s'.val = s.val.set i { k with free := v } ⦄ := by
  unfold coordinator.draw_kit
  step with source_spec l s x h as ⟨o, h1, h2⟩
  have h1 := (h1 b e1 e2).symm
  rcases o with _ | i
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 (.inl ⟨h1, rfl, rfl⟩)
  have hi : i.val < s.val.length := h2 i rfl
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨y, ey, ne, -⟩ := lastOf_some e
  simp only [branch_some, bind_tc_ok]
  step as ⟨k, back, ek, eb⟩
  obtain rfl : y = stock k := by simpa [e2, hi, ek] using ey.symm
  step as ⟨o1, v, ho, hv⟩
  rcases List.eq_nil_or_concat k.free.val with e | ⟨L, ⟨j, sums⟩, e⟩
  · simp [stock, e] at ne
  obtain rfl : o1 = some (j, sums) := by simp [ho, e]
  simp only [branch_some, bind_tc_ok]
  have lb : (back { k with free := v }).val = s.val.set i.val { k with free := v } := by rw [eb, Slice.set_val_eq]
  have : i.val < (back { k with free := v }).val.length := by rw [lb]; simpa using hi
  step as ⟨k1, ek1⟩
  exact .inr ⟨i.val, k, j, sums, v, h1, by simp [hi, ek], by simp [hv, e], by simp [ek1, lb], lb⟩

theorem name_kit_spec (c : Coordinator) (x : coordinator.Live) (m : Messages) (n : ℕ) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hs : Shorter m.val n) (hn : n < 2 ^ 29) (hk : c.counts.kits.val < 2 ^ 63) :
    Coordinator.name_kit c x m ⦃ c' x' m' => (board c', live x', strings m'.val) = (board c).nameKit (live x) (strings m.val) ∧
      Shorter m'.val (n + 10) ∧ FitLive c.group.profile c.signers.val x' ∧ x'.sent = x.sent ∧ FitCoordinator c' ∧
      c' = { c with pools := c'.pools, named := c'.named, counts := { c.counts with kits := c'.counts.kits } } ⦄ := by
  unfold Coordinator.name_kit Board.nameKit
  have nl := names_ne hx
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with draw_kit_spec (board c) c.items.deref c.pools.slice x (List.ne_nil_of_length_pos (by omega)) (by simp [board]) rfl as ⟨o, s, h⟩
  rcases h with ⟨h, rfl, rfl⟩ | ⟨i, k, j, sums, v, h, ek, e, rfl, lb⟩ <;> rw [h]
  · exact (spec_ok _).2 ⟨rfl, fun y hy => (hs y hy).trans_le (by omega), hx, rfl, hc, rfl⟩
  change c.pools.val[i]? = _ at ek
  change s.val = c.pools.val.set _ _ at lb
  obtain ⟨r1, r2, r3⟩ := hc.pools k (List.mem_of_getElem? ek)
  simp only
  step as ⟨b, eb1, lb1⟩
  step with append_spec m b.deref n hs (by omega) (by simp [lb1]) as ⟨m', em, sm⟩
  step with kit_spec c.limits x.d ⟨k.«name», j⟩ as ⟨d, ed⟩
  step as ⟨i1, hi1⟩
  refine ⟨?_, sm, { hx with red := ⟨r3 (j, sums) (by simp [e]), hx.red.2⟩ }, { hc with pools := fun y hy => ?_ }⟩
  · simp [board, counts, live, hi1, lb, List.map_set, stock, ek, e, ed, em, eb1, nameId]
  · rcases List.mem_or_eq_of_mem_set (lb ▸ hy : y ∈ c.pools.val.set i { k with free := v }) with h | rfl
    · exact hc.pools y h
    · exact ⟨r1, by simp [e] at r2 ⊢; omega, fun z hz => r3 z (by simp [e, hz])⟩

theorem spend_spec (c : Coordinator) (x : coordinator.Live) (hc : FitCoordinator c) (hx : FitLive c.group.profile c.signers.val x)
    (h : c.spent.val.length < Usize.max) :
    coordinator.spend c.items c.spent x c.group.profile.cores.stages ⦃ l spent x' =>
      (board { c with items := l, spent }, live x') = (board c).spend (live x).of.names[x.sent.val % (stages c.group.profile + 1)]! (live x) ∧
      FitLive c.group.profile c.signers.val x' ∧ x'.sent = x.sent ∧ FitCoordinator { c with items := l, spent } ⦄ := by
  unfold coordinator.spend Board.spend
  have nl := names_ne hx
  have := hc.group.row.stages
  have big := usize_big
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have lt : j.val < x.of.names.val.length := by
    rw [hj, nl, hi, Nat.add_comm 1]; exact Nat.mod_lt _ (by omega)
  step as ⟨n, hn⟩
  have ex : (live x).of.names[x.sent.val % (stages c.group.profile + 1)]! = nameId n := by
    rw [← hi, ← hj]; simp [live, due, lt, hn]
  step as ⟨o, h1, h2⟩
  simp only [deref_val] at h1 h2
  rw [ex, show (board c).items = c.items.val.map known from rfl, ← h1]
  rcases o with _ | k
  · exact (spec_ok _).2 ⟨rfl, hx, rfl, hc⟩
  have hk := h2 k rfl
  simp only
  step with cswap_spec as ⟨y, l, hy, hl⟩
  have red : RedSix y.sums.p.val := hc.items y (hy ▸ List.getElem_mem hk)
  have rest : ∀ h ∈ l.val, RedSix h.sums.p.val := fun h m => hc.items h (cout_mem (hl ▸ m))
  split <;> rename_i g
  · have g : 0 < y.part.val := by scalar_tac
    step as ⟨sp, hsp⟩
    refine ⟨?_, { hx with red := ⟨hx.red.1, red⟩ }, { hc with items := rest, asked := ⟨?_, hc.asked.2⟩ }⟩
    · simp [board, live, hk, hl, hsp, cout_map, known, ← hy, g]
    · have := hc.asked.1; simp [hsp]; omega
  · have g : ¬ 0 < y.part.val := by scalar_tac
    refine (spec_ok _).2 ⟨?_, { hx with red := ⟨hx.red.1, red⟩ }, rfl, { hc with items := rest }⟩
    simp [board, live, hk, hl, cout_map, known, ← hy, g]

/-- What go_on needs of a board. -/
def Spare (b : Board) : Prop := b.spent.length < 2 ^ 31 ∧ b.closing.length < 2 ^ 31 ∧ b.counts.started < 2 ^ 63 - 9 ∧
  b.counts.tried < 2 ^ 63 - 9 ∧ b.counts.kits < 2 ^ 63 - 9

theorem advance_of {c : Coordinator} {b b1 b2 b3 b4 : Board} {M} {x x1 x2 x3 : Live} {m m1 m2 m4 : List Bytes} (e0 : (m, b1) = b.closed c)
    (em : m1 = m.mapIdx fun i y => y ++ head 1 x.of.key ++ x.common ++ x.sums.getD i [] ++ head 2 x.of.key)
    (e1 : x1 = { x with sums := [], sent := x.sent + 1 })
    (e2 : (b2, x2, m2) = if x1.sent = stages c.group.profile then b1.nameKit x1 m1 else (b1, x1, m1))
    (e3 : (b3, x3) = if x2.sent ≤ stages c.group.profile + 1 then b2.spend x2.of.names[x2.sent % (stages c.group.profile + 1)]! x2 else (b2, x2))
    (e4 : (b4, m4) = if x3.sent ≤ stages c.group.profile then b3.look c M m2 else (b3, m2)) :
    (Next.send m4, { b4 with current := some x3 }) = b.advance c M x := by
  subst em e1
  simp only [Board.advance, ← e0, ← e2, ← e3, ← e4]

theorem advance_spec (W : Words64) (c : Coordinator) (M : Message) (x : coordinator.Live) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (s1 : c.spent.val.length < 2 ^ 31) (s2 : c.counts.started.val < 2 ^ 63)
    (s3 : c.counts.kits.val < 2 ^ 63) (hn : x.sent.val < 2 ^ 31) :
    Coordinator.advance c M x ⦃ m c' => (.send (strings m.val), board c') = (board c).advance c (said M) (live x) ∧
      Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.advance
  have hb := hc.group.row.stages
  have big := usize_big
  step with closed_spec c hc as ⟨m, d, e1, sh, ml, ed⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with replies_spec m.slice x 2521 sh (by omega) hx.common (by
    show _ ∨ Sizes _ m.val.length _
    rw [ml]; exact hx.sums) as ⟨m1, e3, sh1⟩
  have fd : FitCoordinator d := by rw [ed]; exact { hc with }
  have sd : Same c d ∧ d.spent = c.spent ∧ d.counts = c.counts := by rw [ed]; exact ⟨same_refl c, rfl, rfl⟩
  clear ed
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step as ⟨i, hi⟩
  set x0 : coordinator.Live := { x with sent := i, «private» := alloc.vec.Vec.new _ } with ex0
  have l0 : live x0 = { live x with sums := [], sent := (live x).sent + 1 } := by simp [ex0, live, hi, strings]
  have f0 : FitLive c.group.profile c.signers.val x0 := { hx with sums := .inl rfl }
  refine spec_bind (Pₘ := fun r : Coordinator × coordinator.Live × alloc.vec.Vec (alloc.vec.Vec U8) =>
    (board r.1, live r.2.1, strings r.2.2.val) = (if (live x0).sent = stages c.group.profile then (board d).nameKit (live x0) (strings m1.val)
      else (board d, live x0, strings m1.val)) ∧ Shorter r.2.2.val (2 ^ 15) ∧ FitLive c.group.profile c.signers.val r.2.1 ∧ r.2.1.sent = i ∧
      FitCoordinator r.1 ∧ Same c r.1 ∧ r.1.spent = c.spent ∧ r.1.counts.started = c.counts.started) ?_ ?_
  · split <;> rename_i g
    · step with name_kit_spec d x0 m1 _ fd (sd.1.1 ▸ sd.1.2.2.2.2.1 ▸ f0) sh1 (by omega) (sd.2.2 ▸ s3) as ⟨d2, x2, m2, a1, a2, a3, a4, a5, a6⟩
      refine ⟨by rw [if_pos (show (live x0).sent = _ from congrArg UScalar.val g)]; exact a1, fun y hy => (a2 y hy).trans (by omega), sd.1.1 ▸ sd.1.2.2.2.2.1 ▸ a3, a4, a5, ?_⟩
      rw [a6]; exact ⟨sd.1, sd.2.1, by rw [← sd.2.2]⟩
    · exact (spec_ok _).2 ⟨(if_neg (fun e => g (UScalar.eq_of_val_eq e))).symm, fun y hy => (sh1 y hy).trans (by omega), f0, rfl, fd, sd.1, sd.2.1, by rw [sd.2.2]⟩
  rintro ⟨d2, x2, m2⟩ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 ⊢
  step as ⟨i1, hi1⟩
  refine spec_bind (Pₘ := fun r : Coordinator × coordinator.Live =>
    (board r.1, live r.2) = (if (live x2).sent ≤ stages c.group.profile + 1 then
      (board d2).spend (live x2).of.names[(live x2).sent % (stages c.group.profile + 1)]! (live x2) else (board d2, live x2)) ∧
      FitLive c.group.profile c.signers.val r.2 ∧ FitCoordinator r.1 ∧ Same c r.1 ∧ r.1.counts.started = c.counts.started) ?_ ?_
  · split <;> rename_i g
    · unfold rule.SPEND
      refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
      simp only [view.Limits.holds, bind_tc_ok, if_true]
      rw [← a6.1]
      step with spend_spec d2 x2 a5 (a6.1 ▸ a6.2.2.2.2.1 ▸ a3) (by rw [a7]; omega) as ⟨l, sp, x3, b1, b2, b3, b4⟩
      exact ⟨by rw [if_pos (by rw [a6.1]; simp only [live]; scalar_tac)]; exact b1, a6.2.2.2.2.1 ▸ b2, b4, a6, a8⟩
    · exact (spec_ok _).2 ⟨by rw [if_neg (by simp only [live]; scalar_tac)], a3, a5, a6, a8⟩
  rintro ⟨d3, x3⟩ ⟨b1, b2, b3, b4, b5⟩
  dsimp only at b1 b2 b3 b4 b5
  show (if x3.sent ≤ c.group.profile.cores.stages then _ else _ : Result _) ⦃ _ ⦄
  split <;> rename_i g
  · step with look_spec W d3 M m2.slice _ b3 a2 (by omega) (b5 ▸ s2) as ⟨d4, m4, k1, k2, k3⟩
    have sm := b4.trans k2
    rw [b4.eqs.2.2.1] at k1
    have := advance_of e1 e3 l0 a1 b1 (k1.trans (if_pos (by simp only [live]; scalar_tac)).symm)
    exact ⟨this, sm, { k3 with current := by rintro _ ⟨⟩; exact sm.1 ▸ sm.2.2.2.2.1 ▸ b2 }⟩
  · exact (spec_ok _).2 ⟨advance_of e1 e3 l0 a1 b1 (if_neg (by simp only [live]; scalar_tac)).symm, b4,
      { b3 with current := by rintro _ ⟨⟩; exact b4.1 ▸ b4.2.2.2.2.1 ▸ b2 }⟩

theorem open_spec (W : Words64) (c : Coordinator) (M : Message) (hc : FitCoordinator c) (s2 : c.counts.started.val < 2 ^ 63)
    (s3 : c.counts.tried.val < 2 ^ 63) :
    Coordinator.open c M ⦃ t c' => (turn t, board c') = (board c).opens c (said M) ∧ Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.open Board.opens
  step as ⟨b, hb⟩
  split <;> rename_i hb'
  · have : (board c).ready = [] := by simpa [hb', board] using hb
    have pile : coordinator.PILE.val = 8 := by simp [coordinator.PILE]
    rw [if_pos this]
    split <;> rename_i few
    · rw [if_pos (show (board c).closing.length < 8 by simp only [board, List.length_map]; scalar_tac)]
      exact (spec_ok _).mpr ⟨rfl, same_refl c, hc⟩
    rw [if_neg (show ¬ (board c).closing.length < 8 by simp only [board, List.length_map]; scalar_tac)]
    step with closed_spec c hc as ⟨m, d, e1, sh, ml, ed⟩
    exact ⟨by rw [← e1]; rfl, by rw [← e1], by rw [ed]; exact same_refl c, by rw [ed]; exact { hc with }⟩
  have ne : (board c).ready ≠ [] := by simpa [hb', board] using hb
  rw [if_neg ne]
  step with closed_spec c hc as ⟨m, d, e1, sh, ml, ed⟩
  have fd : FitCoordinator d := by rw [ed]; exact { hc with }
  have sd : Same c d ∧ d.counts = c.counts := by rw [ed]; exact ⟨same_refl c, rfl⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with start_spec W d M m.slice 2521 fd sh (by omega) (sd.2 ▸ s2) as ⟨x, d', m', e3, sm, fit, tr, hf⟩
  have : d'.counts.tried.val < 2 ^ 63 := by rw [tr, sd.2]; exact s3
  step as ⟨i, hi⟩
  rw [sd.1.eqs.1] at e3
  change _ = Board.start c _ _ (strings m.val) at e3
  simp only [← e1, ← e3]
  exact ⟨rfl, by simp [board, Board.tried, counts, hi], sd.1.trans sm, { fit with current := fun y hy => sm.1 ▸ sm.2.2.2.2.1 ▸ (hf y hy).1 }⟩

/-- settle adds at most one to the list of attempts to close and to the count of attempts that were tried. -/
theorem settle_spec (c : Coordinator) (hc : FitCoordinator c) (s1 : c.closing.val.length < 2 ^ 31 + 1) (s3 : c.counts.tried.val < 2 ^ 63)
    (hn : ∀ x ∈ c.current, x.sent.val < 2 ^ 31) :
    Coordinator.settle c ⦃ r c' => (r, board c') = (board c).settle c ∧ Same c c' ∧ FitCoordinator c' ∧
      c'.closing.val.length ≤ c.closing.val.length + 1 ∧ c'.counts.tried.val ≤ c.counts.tried.val + 1 ∧ c'.spent = c.spent ∧
      c'.counts.started = c.counts.started ∧ c'.counts.kits = c.counts.kits ∧ ∀ x ∈ c'.current, x.sent.val < 2 ^ 31 ⦄ := by
  unfold Coordinator.settle Board.settle
  have big := usize_big
  refine spec_bind (Pₘ := fun r : Option coordinator.Live × Option coordinator.Live × coordinator.Counts =>
    let d := { c with current := r.1, ahead := r.2.1, counts := r.2.2 }
    board d = (board c).promote ∧ FitCoordinator d ∧ r.2.2.tried.val ≤ c.counts.tried.val + 1 ∧ r.2.2.started = c.counts.started ∧
      r.2.2.kits = c.counts.kits ∧ ∀ x ∈ r.1, x.sent.val < 2 ^ 31) ?_ ?_
  · unfold Board.promote
    rcases e1 : c.current with _ | x <;> rcases e2 : c.ahead with _ | y
    case none.some =>
      simp only [core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none, Option.isSome_some, if_true,
        core.option.Option.take]
      step as ⟨i, hi⟩
      have := hc.ahead y (by simp [e2])
      exact ⟨by simp [board, Board.tried, counts, e1, e2, hi], { hc with current := by rintro _ ⟨⟩; exact this.1, ahead := by simp }, by omega,
        by rintro _ ⟨⟩; omega⟩
    all_goals
      simp only [core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none, Option.isSome_none, Option.isNone_some, if_true,
        Bool.false_eq_true, if_false]
      refine (spec_ok _).2 ⟨by simp [board, e1, e2], ?_, by simp, rfl, rfl, e1 ▸ hn⟩
      exact { hc with current := e1 ▸ hc.current, ahead := e2 ▸ hc.ahead }
  rintro ⟨o, o1, k⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  dsimp only at a1 a2 a3 a4 a5 a6 ⊢
  rw [← a1]
  rcases o with _ | x
  · exact (spec_ok _).2 ⟨rfl, same_refl c, a2, by simp, a3, rfl, a4, a5, by simp⟩
  have fx := a2.current x rfl
  have nl := names_ne fx
  have := a6 x rfl
  simp only [core.option.Option.take]
  step as ⟨i, hi⟩
  set b := board { c with current := some x, ahead := o1, counts := k } with eb
  refine spec_bind (Pₘ := fun r : Bool => r = true ↔ (live x).sent + 1 = stages c.group.profile ∧ b.source (live x) = none) ?_ fun lacks hl => ?_
  · split <;> rename_i g
    · step with source_spec c.items.deref c.pools.deref x (List.ne_nil_of_length_pos (by omega)) as ⟨o4, h1, _⟩
      rw [← h1 b (by simp [eb, board]) (by simp [eb, board])]
      have : (live x).sent + 1 = stages c.group.profile := by simp only [live]; scalar_tac
      cases o4 <;> simp [this]
    · have : ¬ (live x).sent + 1 = stages c.group.profile := by simp only [live]; scalar_tac
      simp [this]
  have cur : b.current = some (live x) := rfl
  rw [cur]
  split <;> rename_i g
  · simp only [Option.filter, hl.1 g, and_self, decide_true, if_true]
    step as ⟨b1, h1⟩
    split <;> rename_i g1
    · step with close_spec _ x a2.noCurrent (by simp; omega) as ⟨d, hd, ld, ed⟩
      refine ⟨by rw [if_pos (h1.1 g1), hd.2.2]; rfl, hd.1, hd.2.1, by simpa using ld.le, ?_⟩
      rw [ed]; exact ⟨a3, rfl, a4, a5, by simp⟩
    · exact (spec_ok _).2 ⟨by rw [if_neg (mt h1.2 g1)], same_refl c, a2, by simp, a3, rfl, a4, a5, a6⟩
  · simp only [Option.filter, mt hl.2 g, decide_false, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨rfl, same_refl c, a2, by simp, a3, rfl, a4, a5, a6⟩

theorem settle_message (c : Coordinator) (b : Board) : (b.settle c).2.message = b.message := by
  have : b.promote.message = b.message := by unfold Board.promote; split <;> rfl
  unfold Board.settle
  dsimp only
  split
  · exact this
  · split <;> exact this

theorem go_on_spec (W : Words64) (c : Coordinator) (hc : FitCoordinator c) (hs : Spare (board c))
    (hn : ∀ x ∈ (board c).current, x.sent < 2 ^ 31) : Coordinator.go_on c ⦃ r c' => Turns c ((board c).goOn c) r c' ⦄ := by
  unfold Coordinator.go_on Board.goOn
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  simp only [board, counts, List.length_map] at s1 s2 s3 s4 s5
  rcases e : c.message with _ | M
  · rw [show (board c).message = none by simp [board, e]]
    exact (spec_ok _).mpr ⟨rfl, same_refl _, hc, rfl⟩
  rw [show (board c).message = some (said M) by simp [board, e]]
  dsimp only
  step with settle_spec { c with message := some M, told := alloc.vec.Vec.new _, named := none } { hc with } (by simp only; omega) (by simp only; omega)
    (fun x hx => hn (live x) (by simp [board, show c.current = some x from hx])) as ⟨r, d, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  replace a1 : (r, board d) = Board.settle c { board c with message := some (said M), told := [], lastKit := none } := a1
  replace a2 : Same c d := a2
  rw [← a1]
  rcases r with _ | _
  swap
  · exact (spec_ok _).mpr ⟨rfl, a2, a3, rfl⟩
  simp only [Bool.false_eq_true, if_false]
  step with settle_spec d a3 (by omega) (by omega) a9 as ⟨r, d2, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  rw [← a2.eqs.2.2.2.2.2.1, ← b1]
  have sm := a2.trans b2
  rcases r with _ | _
  swap
  · exact (spec_ok _).mpr ⟨rfl, sm, b3, rfl⟩
  simp only [Bool.false_eq_true, if_false]
  rcases e2 : d2.current with _ | x
  · step with open_spec W _ M b3.noCurrent (by simp only [b7, a7]; omega) (by simp only; omega) as ⟨t, d3, k1, k2, k3⟩
    have eb : board { d2 with current := none } = board d2 := by simp [board, e2]
    rw [eb, (Same.eqs (c := c) (c' := { d2 with current := none }) sm).2.2.2.1] at k1
    rw [show (board d2).current = none by simp [board, e2]]
    exact ⟨congrArg Prod.fst k1, sm.trans k2, k3, congrArg Prod.snd k1⟩
  · step with advance_spec W _ M x b3.noCurrent (b3.current x e2) (by simp only [b6, a6]; omega) (by simp only [b7, a7]; omega)
      (by simp only [b8, a8]; omega) (b9 x e2) as ⟨m, d3, k1, k2, k3⟩
    rw [(Same.eqs (c := c) (c' := { d2 with current := none }) sm).2.2.2.2.1] at k1
    rw [show (board d2).current = some (live x) by simp [board, e2]]
    exact ⟨congrArg Prod.fst k1, sm.trans k2, k3, congrArg Prod.snd k1⟩

end Refine.Serac.Proof.Coord
