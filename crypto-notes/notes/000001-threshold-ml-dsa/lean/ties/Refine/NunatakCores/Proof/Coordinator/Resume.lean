import Refine.NunatakCores.Proof.Coordinator.Close
import Refine.NunatakCores.Proof.Coordinator.Messages
import Refine.NunatakCores.Proof.View
import Refine.NunatakCores.Proof.Profile
/-! # The next message in signing -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

theorem _root_.Refine.NunatakCores.Same.eqs {c c' : Coordinator} (h : Same c c') :
    Board.unapproved c' = Board.unapproved c ∧ Board.start c' = Board.start c ∧ Board.closed c' = Board.closed c ∧
    Board.look c' = Board.look c ∧ Board.opens c' = Board.opens c ∧ Board.advance c' = Board.advance c ∧ Board.goOn c' = Board.goOn c ∧
    Board.takeAhead c' = Board.takeAhead c := by
  obtain ⟨h1, -, -, -, -, h6, h7, h8⟩ := h
  have u : Board.unapproved c' = Board.unapproved c := by funext b; simp only [Board.unapproved, h7]
  have s : Board.start c' = Board.start c := by funext b mu m; simp only [Board.start, u, h1]
  have k : Board.closed c' = Board.closed c := by funext b; simp only [Board.closed, h1]
  have l : Board.look c' = Board.look c := by funext b mu m; simp only [Board.look, s, h8]
  have o : Board.opens c' = Board.opens c := by funext b mu; simp only [Board.opens, s, k, u, h6]
  have a : Board.advance c' = Board.advance c := by funext b mu f; simp only [Board.advance, k, l, h1]
  have r : Board.goOn c' = Board.goOn c := by funext b; simp only [Board.goOn, a, o]
  have t : Board.takeAhead c' = Board.takeAhead c := by funext b mu f; simp only [Board.takeAhead, h1]
  exact ⟨u, s, k, l, o, a, r, t⟩

theorem array_iff {α : Type} {n : Usize} {a b : Array α n} : a.val = b.val ↔ a = b := ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
theorem empties_spec (t : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) t
    ⦃ v => v.val = List.replicate t.val (alloc.vec.Vec.new U8) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun _ h => h.1
theorem T_bounds {p : profile.Profile} (h : Row p) : 0 < T p ∧ T p ≤ 9 := by have := h.f_le; unfold T; omega

@[step] theorem unapproved_spec (c : Coordinator) :
    Coordinator.unapproved c ⦃ r => r.map (bytes ·.val) = (board c).unapproved c ⦄ := by
  unfold Coordinator.unapproved Board.unapproved
  split
  · rename_i h
    have : c.approvers.val = 0 := by rw [h]; rfl
    refine (spec_ok _).mpr ?_
    rcases (board c).ready.getLast? with _ | a <;> simp [this]
  · rename_i h
    have h0 : c.approvers.val ≠ 0 := fun e => h (by scalar_tac)
    step as ⟨b, hb⟩
    split
    · rename_i hb'
      have : c.ready.val = [] := by simpa [hb'] using hb
      refine (spec_ok _).mpr ?_
      simp [board, this]
    · rename_i hb'
      have ne : c.ready.val ≠ [] := by simpa [hb'] using hb
      have pos := List.length_pos_iff.mpr ne
      step as ⟨i, hi⟩
      step as ⟨r, hr⟩
      have last : (board c).ready.getLast? = some (due r) := by
        simp only [board, List.getLast?_map, List.getLast?_eq_getElem?, hr]
        have : i.val = c.ready.val.length - 1 := by scalar_tac
        simp [← this, List.getElem?_eq_getElem (show i.val < c.ready.val.length by omega)]
      have eq : core.option.Option.Insts.CoreCmpPartialEqOption.eq (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          c.approved (some r.batch) = ok (decide (c.approved = some r.batch)) := by
        rcases c.approved with _ | a <;>
          simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Array.Insts.CoreCmpPartialEqArray, array_eq, Subtype.ext_iff]
      rw [eq, last]
      simp only [bind_tc_ok]
      have iff : (board c).approved = some (bytes r.batch.val) ↔ c.approved = some r.batch := by
        rcases e : c.approved with _ | a <;> simp [board, e, array_iff]
      split <;> rename_i h1 <;> refine (spec_ok _).mpr ?_ <;> simp [due, h0, iff] at h1 ⊢ <;> simp [h1, Option.filter, iff]

@[step] theorem start_spec (W : Words64) (c : Coordinator) (mu : Array U8 64#usize) (m : Messages) (n : ℕ) (hc : FitCoordinator c)
    (hm : m.val.length = T c.group.profile) (hs : Shorter m.val n) (hn : n < 2 ^ 29) (hk : c.counts.started.val < 2 ^ 63) :
    Coordinator.start c mu m ⦃ f c' m' => (f.map live, board c', strings m'.val) = (board c).start c (bytes mu.val) (strings m.val) ∧
      Same c c' ∧ FitCoordinator c' ∧ ∀ x ∈ f, FitLive c.group.profile x ∧ x.sent.val = 0 ⦄ := by
  unfold Coordinator.start Board.start
  step as ⟨o, ho⟩
  rcases o with _ | g
  swap
  · have : (board c).unapproved c ≠ none := by rw [← ho]; simp
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    refine (spec_ok _).mpr ⟨?_, same_refl c, hc, by simp⟩
    rcases (board c).ready.getLast? with _ | a <;> simp [this, Option.filter]
  have ho' : (board c).unapproved c = none := by rw [← ho]; rfl
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  step as ⟨o1, v, ho1, hv⟩
  have last : (board c).ready.getLast? = o1.map due := by simp only [board, List.getLast?_map, ho1]
  rw [last, ho']
  rcases o1 with _ | a
  · have : c.ready.val = [] := by simpa using ho1.symm
    have ev : v = c.ready := alloc.vec.Vec.ext _ _ (by simp [hv, this])
    simp [ev, same_refl, hc]
  have mem : a ∈ c.ready.val := List.mem_of_getLast? ho1.symm
  have fit : FitDue c.group.profile (due a) := hc.ready _ (List.mem_map_of_mem mem)
  simp only [branch_some, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  have hl : c.macs.val.length ≤ m.val.length ∧ Shorter c.macs.val 1025 := by
    rcases hc.macs with e | ⟨e, k⟩
    · have : c.macs.val = [] := by simpa [board, strings] using e
      simp [this, Shorter]
    · refine ⟨by simpa [board, strings, hm] using e.le, fun x hx => ?_⟩
      have := k (bytes x.val) (List.mem_map_of_mem hx)
      simp at this; omega
  step with approvals_spec m c.macs.deref _ _ n hs (by omega) (by simpa using hl.1) (by simpa using hl.2) as ⟨m1, e1, s1⟩
  step with heads_spec m1 _ _ _ _ s1 (by omega) as ⟨m2, e2, s2⟩
  step as ⟨i, hi⟩
  step with newView_spec W a.difference.deref mu hc.group.row hc.limits (by simpa [due] using fit.2) as ⟨w, fw, ew⟩
  refine ⟨?_, same_refl c, ?_, ?_⟩
  · simp only [Option.map_some, Option.filter, decide_true, if_true, Prod.mk.injEq, Option.some.injEq]
    refine ⟨by simp [live, ew, due, strings], ?_, ?_⟩
    · simp [board, hv, hi, strings, List.map_dropLast]
    · rw [e2, e1]
      apply List.ext_getElem <;> simp [board, due, party.START]
  · refine ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, fun x hx => hc.ready x ?_, hc.current, hc.ahead,
      .inl (by simp [board, strings]), hc.work, hc.ended⟩
    simp only [board, hv, List.mem_map] at hx ⊢
    obtain ⟨y, hy, e⟩ := hx
    exact ⟨y, List.mem_of_mem_dropLast hy, e⟩
  · intro x hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact ⟨⟨fit, fw, by simp, .inl rfl⟩, rfl⟩

@[step] theorem closed_spec (c : Coordinator) (hc : FitCoordinator c) :
    Coordinator.closed c ⦃ m c' => (strings m.val, board c') = (board c).closed c ∧ Shorter m.val 2521 ∧
      c' = { c with ahead_due := false, closing := c'.closing } ⦄ := by
  unfold Coordinator.closed Board.closed
  have ht := T_bounds hc.group.row
  step with t_spec hc.group.row as ⟨t, et⟩
  step with empties_spec t as ⟨v, hv⟩
  step with most_closed as ⟨n, en⟩
  step as ⟨told, kept, e1, e2⟩
  rw [en] at e1 e2
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with closes_spec v.slice told.deref (T c.group.profile) (by
    show strings v.val = _
    simp [strings, hv, et]) (by simp [e1]) as ⟨m, e, s⟩
  have back : kept.val ++ told.val.reverse = c.closing.val := by rw [e1, e2, List.reverse_take]; simp
  step with pour_spec told kept (by
    have := congrArg List.length back
    have : c.closing.val.length ≤ Usize.max := by scalar_tac
    simp only [List.length_append, List.length_reverse] at *; omega) as ⟨_, l, _, hl⟩
  exact ⟨e.trans (by rw [deref_val, e1]; simp [board, List.map_take]), by simp [board, hl, back], s⟩

theorem _root_.Refine.NunatakCores.FitCoordinator.noClosing {c : Coordinator} (h : FitCoordinator c) (b l) :
    FitCoordinator { c with ahead_due := b, closing := l } :=
  ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, h.parts, h.ready, h.current, h.ahead, h.macs, h.work, h.ended⟩

@[step] theorem look_spec (W : Words64) (c : Coordinator) (mu : Array U8 64#usize) (m : Messages) (n : ℕ) (hc : FitCoordinator c)
    (hm : m.val.length = T c.group.profile) (hs : Shorter m.val n) (hn : n < 2 ^ 29) (hk : c.counts.started.val < 2 ^ 63) :
    Coordinator.look c mu m ⦃ c' m' => (strings m'.val, board c') = (board c).look c (bytes mu.val) (strings m.val) ∧
      Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.look Board.look
  split
  · rename_i hl
    rcases e : c.ahead with _ | a
    · have : (board c).ahead = none := by simp [board, e]
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, hl, this, and_self]
      step with start_spec W c mu m n hc hm hs hn hk as ⟨f, d, m', e1, sm, fit, hf⟩
      rw [← e1]
      refine ⟨rfl, ?_, sm, ⟨fit.group, fit.key, fit.limits, fit.roles, fit.approvers, fit.asked, fit.parts, fit.ready, fit.current,
        fun x hx => sm.1 ▸ hf x hx, fit.macs, fit.work, fit.ended⟩⟩
      simp [board]
    · have : (board c).ahead ≠ none := by simp [board, e]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, this, and_false]
      exact (spec_ok _).mpr ⟨rfl, same_refl c, hc⟩
  · rename_i hl
    simp only [hl, false_and, if_false, Bool.false_eq_true]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc⟩

/-- What resume needs of a board. -/
def Spare (b : Board) : Prop := b.spent.length < 2 ^ 31 ∧ b.counts.started < 2 ^ 63 ∧ b.counts.tried < 2 ^ 63

theorem sends {x y : List Bytes × Board} (e : x = y) (f : Option Live) :
    (Next.send x.1, { x.2 with current := f }) = (Next.send y.1, { y.2 with current := f }) := e ▸ rfl

theorem advance_spec (W : Words64) (c : Coordinator) (mu : Array U8 64#usize) (f : coordinator.Live) (hc : FitCoordinator c)
    (hf : FitLive c.group.profile f) (hs : Spare (board c)) (hn : f.sent.val < 2 ^ 31) :
    Coordinator.advance c mu f ⦃ m c' => (.send (strings m.val), board c') = (board c).advance c (bytes mu.val) (live f) ∧
      Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.advance Board.advance
  have hb := hc.group.row.block_eq
  have big := usize_big
  obtain ⟨s1, s2, s3⟩ := hs
  simp only [board, List.length_map] at s1 s2 s3
  step with closed_spec c hc as ⟨m, d, e1, sh, ed⟩
  have ml : m.val.length = T c.group.profile := by
      rw [← strings_length, show strings m.val = _ from congrArg Prod.fst e1]; simp [Board.closed]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with replies_spec m.slice f 2521 sh (by omega) hf.2.2.1 (by
    show _ ∨ Sizes _ m.val.length _
    rw [ml]; exact hf.2.2.2) as ⟨m1, e3, sh1⟩
  have m1l : m1.val.length = T c.group.profile := by
    rw [← strings_length, e3, List.length_mapIdx, strings_length]; exact ml
  have dt : d.counts = c.counts := by rw [ed]
  have ds : d.spent = c.spent := by rw [ed]
  have fd : FitCoordinator d := ed ▸ hc.noClosing _ _
  have sd : Same c d := by rw [ed]; exact same_refl c
  clear ed
  step as ⟨i, hi⟩
  have one : (UScalar.cast_fromBool .U64 (decide (i = 1#usize))).val = if (live f).sent = 0 then 1 else 0 := by
    by_cases z : f.sent.val = 0
    · have : i = 1#usize := UScalar.eq_of_val_eq (by rw [hi, z]; rfl)
      rw [this, if_pos (show (live f).sent = 0 from z)]; rfl
    · have : i ≠ 1#usize := fun e => z (by have := congrArg UScalar.val e; rw [hi] at this; exact Nat.succ_injective this)
      rw [if_neg (show ¬ (live f).sent = 0 from z), decide_eq_false this]; rfl
  step as ⟨i2, hi2⟩
  · rw [one, dt]; split <;> scalar_tac
  step as ⟨i3, hi3⟩
  rw [one] at hi2
  rw [← e1]
  split
  · rename_i le
    have lt : (live f).sent < c.group.profile.stages.val + 1 := by simp only [live]; scalar_tac
    step with spend_spec' d.items d.spent { f with sent := i, common := alloc.vec.Vec.new _ } c.group.profile.stages (by rw [ds]; omega) (by omega)
      (by simpa [due] using hf.1.1) as ⟨l, sp, f', e45, ef, eg⟩
    have e4 := congrArg Prod.fst e45
    have e5 := congrArg Prod.snd e45
    dsimp only at e4 e5
    have tl := taken_length (d.items.val.map known) (d.spent.val.map nameId)
      (live { f with sent := i, common := alloc.vec.Vec.new _ }).of.names[i.val % (c.group.profile.stages.val + 1)]!
    have fe : FitCoordinator { d with items := l, spent := sp, counts := { d.counts with tried := i2 } } := by
      refine ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, ⟨?_, fd.asked.2⟩, fun x hx => fd.parts x (taken_mem (e4 ▸ (show x ∈ l.val.map known from hx))), fd.ready,
        fd.current, fd.ahead, fd.macs, fd.work, fd.ended⟩
      have := fd.asked.1
      rw [← e5] at tl
      simp only [List.length_map] at tl ⊢
      omega
    step with look_spec W _ mu m1 _ fe (by rw [m1l, sd.1]) sh1 (by omega) (by simpa [dt] using s2) as ⟨d', m2, e6, sm, fit⟩
    have sm' : Same c d' := sd.trans sm
    refine ⟨?_, sm', ⟨fit.group, fit.key, fit.limits, fit.roles, fit.approvers, fit.asked, fit.parts, fit.ready, ?_, fit.ahead, fit.macs,
      fit.work, fit.ended⟩⟩
    · simp only [lt, if_true, spend_eq]
      have lk : Board.look { d with items := l, spent := sp, counts := { d.counts with tried := i2 } } = Board.look c :=
        (Same.eqs (c := c) sd).2.2.2.1
      rw [lk, e3] at e6
      have eb : board { d with items := l, spent := sp, counts := { d.counts with tried := i2 } } =
          { board d with
            items := l.val.map known, spent := sp.val.map nameId,
            counts := { (board d).counts with tried := (board d).counts.tried + if (live f).sent = 0 then 1 else 0 } } := by
        simp [board, hi2]
      rw [eb, e4, e5] at e6
      have ef' : live f' = { live f with sent := (live f).sent + 1, common := [], g := bytes f'.g.val } := by rw [ef]; simp [live, hi]
      have : board { d' with current := some f' } = { board d' with current := some (live f') } := rfl
      rw [this, ef', eg]
      simp only [live, hi] at e6 ⊢
      exact sends e6 _
    · intro x hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      rw [← hx, ef, sm'.1]
      exact ⟨hf.1, hf.2.1, by simp, hf.2.2.2⟩
  · rename_i le
    have lt : ¬ (live f).sent < c.group.profile.stages.val + 1 := by simp only [live]; scalar_tac
    refine (spec_ok _).mpr ⟨?_, sd, ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, fd.asked, fd.parts, fd.ready, ?_, fd.ahead, fd.macs,
      fd.work, fd.ended⟩⟩
    · simp only [lt, if_false, Prod.mk.injEq, Next.send.injEq]
      exact ⟨e3, by simp [board, hi2, live, hi]⟩
    · intro x hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      rw [← hx, sd.1]
      exact ⟨hf.1, hf.2.1, by simp, hf.2.2.2⟩

theorem open_spec (W : Words64) (c : Coordinator) (mu : Array U8 64#usize) (hc : FitCoordinator c) (hs : Spare (board c)) :
    Coordinator.open c mu ⦃ t c' => (turn t, board c') = (board c).opens c (bytes mu.val) ∧ Same c c' ∧ FitCoordinator c' ⦄ := by
  unfold Coordinator.open Board.opens
  step as ⟨b, hb⟩
  split
  · rename_i hb'
    have : (board c).ready = [] := by simpa [hb', board] using hb
    exact (spec_ok _).mpr ⟨by simp [this, turn], same_refl c, hc⟩
  rename_i hb'
  have ne : (board c).ready ≠ [] := by simpa [hb', board] using hb
  step as ⟨o, ho⟩
  rw [if_neg ne, ← ho]
  rcases o with _ | g
  · step with closed_spec c hc as ⟨m, d, e1, sh, ed⟩
    have ml : m.val.length = T c.group.profile := by
      rw [← strings_length, show strings m.val = _ from congrArg Prod.fst e1]; simp [Board.closed]
    have fd : FitCoordinator d := ed ▸ hc.noClosing _ _
    have sd : Same c d := by rw [ed]; exact same_refl c
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with start_spec W d mu m.slice 2521 fd (by rw [sd.1]; exact ml) sh (by omega) (by rw [ed]; exact hs.2.1) as
      ⟨f, d', m', e3, sm, fit, hf⟩
    refine ⟨?_, sd.trans sm, ⟨fit.group, fit.key, fit.limits, fit.roles, fit.approvers, fit.asked, fit.parts, fit.ready,
      fun x hx => sm.1 ▸ (hf x hx).1, fit.ahead, fit.macs, fit.work, fit.ended⟩⟩
    rw [sd.eqs.2.1] at e3
    have : strings m.slice.val = strings m.val := rfl
    rw [this] at e3
    simp only [Option.map_none, ← e1, ← e3]
    rfl
  · simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    refine ⟨?_, same_refl c, hc⟩
    simp [turn, hw, hv, u32_to_le]

theorem go_on_spec (W : Words64) (c : Coordinator) (hc : FitCoordinator c) (hs : Spare (board c)) (hn : ∀ f ∈ (board c).current, f.sent < 2 ^ 31) :
    Coordinator.go_on c ⦃ r c' => Turns c ((board c).goOn c) r c' ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mu, current, ahead, _, _, _, _, _, _, _⟩ := c
  unfold Coordinator.go_on
  rcases mu with _ | mu
  · exact (spec_ok _).mpr ⟨rfl, same_refl _, hc, rfl⟩
  rcases current with _ | f
  · rcases ahead with _ | f
    · refine spec_bind (open_spec W _ mu hc hs) fun ⟨t, d⟩ ⟨e1, sm, fit⟩ => (spec_ok _).mpr ?_
      exact ⟨congrArg Prod.fst e1, sm, fit, congrArg Prod.snd e1⟩
    · have ha := hc.ahead f rfl
      refine spec_bind (advance_spec W _ mu f hc.noAhead ha.1 hs (by omega)) fun ⟨t, d⟩ ⟨e1, sm, fit⟩ => (spec_ok _).mpr ?_
      exact ⟨congrArg Prod.fst e1, sm, fit, congrArg Prod.snd e1⟩
  · refine spec_bind (advance_spec W _ mu f hc.noCurrent (hc.current f rfl) hs (hn _ rfl)) fun ⟨t, d⟩ ⟨e1, sm, fit⟩ => (spec_ok _).mpr ?_
    exact ⟨congrArg Prod.fst e1, sm, fit, congrArg Prod.snd e1⟩

theorem turns_of {c d : Coordinator} {b : Board} {r c'} (sd : Same c d) (e : board d = b) (h : Turns d ((board d).goOn d) r c') :
    Turns c (b.goOn c) r c' := by
  rw [sd.eqs.2.2.2.2.2.2.1, e] at h
  exact ⟨h.1, sd.trans h.2.1, h.2.2⟩

theorem closeFlights_same (b : Board) : b.closeFlights.spent = b.spent ∧ b.closeFlights.counts = b.counts ∧ b.closeFlights.current = none := by
  unfold Board.closeFlights Board.closeIf; cases b.current <;> cases b.ahead <;> exact ⟨rfl, rfl, rfl⟩

theorem waits_eq (o : Option coordinator.Live) : coordinator.waits o = ok (decide (∃ f ∈ o.map live, f.common = [])) := by
  rcases o with _ | f <;> simp [coordinator.waits, live, alloc.vec.Vec.is_empty, bytes]
  cases f.common.val <;> simp

theorem resume_spec (W : Words64) (c : Coordinator) (hc : FitCoordinator c) (hs : Spare (board c)) (hn : ∀ f ∈ (board c).current, f.sent < 2 ^ 31)
    (hl : c.closing.val.length < 2 ^ 31) (hd : c.dropped.val.length < 2 ^ 31) :
    Coordinator.resume c ⦃ r c' => Turns c ((board c).resume c) r c' ⦄ := by
  have big := @usize_big
  unfold Coordinator.resume Board.resume
  simp only [waits_eq, bind_tc_ok, decide_eq_true_eq]
  rw [show c.current.map live = (board c).current from rfl]
  by_cases w : ∃ f ∈ (board c).current, f.common = []
  swap
  · rw [if_neg w, if_neg w, bind_tc_ok]
    exact go_on_spec W c hc hs hn
  rw [if_pos w, if_pos w, bind_assoc]
  refine spec_bind (close_flights_spec c hc (by omega) hd) fun d ⟨⟨sd, fd, ed⟩, _⟩ => spec_bind (unapprove_spec d) fun d' ed' => ?_
  obtain ⟨s', f', e'⟩ := unapproved_becomes fd
  rw [← ed'] at s' f' e'
  rw [ed] at e'
  obtain ⟨k1, k2, k3⟩ := closeFlights_same (board c)
  refine spec_mono (go_on_spec W d' f' ?_ ?_) fun x h => turns_of (sd.trans s') e' h
  · rw [e']; exact ⟨k1 ▸ hs.1, k2 ▸ hs.2.1, k2 ▸ hs.2.2⟩
  · rw [e']; simp [Board.unapprove, k3]

end Refine.NunatakCores.Proof.Coord
