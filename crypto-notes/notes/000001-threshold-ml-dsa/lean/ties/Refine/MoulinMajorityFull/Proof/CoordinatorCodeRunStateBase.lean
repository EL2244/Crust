import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateSlim
import Refine.MoulinMajorityFull.Proof.CoordinatorPlain
import Refine.MoulinMajorityFull.Proof.CoordinatorRef
import Refine.MoulinMajorityFull.Proof.LandedCommon
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open Refine.MoulinMajorityFull.Coordinator.Lifted _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.coordinator moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : Relay} {D : RunState G} {b : Board G} {X : Tables}
open MoulinMajority.ByteBlame.Road (Fitted WordFits)

structure RunStateIn (tt : MoulinMajority.Task G) (d : Relay) (D : RunState G) : Prop extends RunStateIs d D where
  (under : D.l.task = if D.kept then tt.afterCommit else tt) (late : D.kept = true → D.l.attempts = 0 ∧ 17 ≤ D.l.n ∧ D.l.start = 0 ∧ tt.slots ≠ 0)
structure LandedAt (t : MoulinMajority.Task G) (y : Received) (fields : alloc.vec.Vec wire.Field) (b : Board G) (c : Cargo) : Prop where
  (fields : y.fields = fields) (is : LandedIs y t b.n b.summed b.fields c.common []) (held : y.held.val.map (owned ·.val) = c.held)
  (place : y.place.val = 0) (brings : b.Brings t c) (fits : CommonFits t b.fields c.common)
structure LandedRaw (tt t : MoulinMajority.Task G) (y : Received) (fields : alloc.vec.Vec wire.Field) (b : Board G) (c : Cargo) (r : Inbound) : Prop where
  (fields : y.fields = fields) (is : MoulinMajorityFull.LandedAt y t b.n b.summed (codeFields b.fields) c.common []) (held : y.held = r.held)
  (cargo : cargoAt tt b.n r = c) (place : y.place.val = 0) (brings : b.Brings t c) (fits : CommonFits t b.fields c.common)
  (fitsAt : CommonFitsAt t (codeFields b.fields) c.common)
def Flat (tt : MoulinMajority.Task G) (b : Board G) : Prop := (tt.slots = 0 ∨ b.n < 2 ∨ 10 < b.n) ∧ (∀ e, Field.clear e ∉ b.fields) ∧ Field.packed 11 ∉ b.fields
theorem cargoAt_flat {tt : MoulinMajority.Task G} {n} (h : tt.slots = 0 ∨ n < 2 ∨ 10 < n) (r) : cargoAt tt n r = cargoOf r := by
  unfold cargoAt; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
theorem cargoAt_common (tt : MoulinMajority.Task G) (n r) : (cargoAt tt n r).common = bytes r.common.val.val := by
  unfold cargoAt; dsimp only; split_ifs <;> rfl
theorem LandedRaw.plain {tt y fields c r} (h : LandedRaw tt t y fields b c r) (f : Flat tt b) : LandedAt t y fields b c :=
  ⟨h.fields, ⟨AtRunState'.code_plain f.2.1 ▸ h.is, f.2.2⟩, by rw [h.held, ← h.cargo, cargoAt_flat f.1]; rfl, h.place, h.brings, h.fits⟩
def Boards (X : Tables) (tt : MoulinMajority.Task G) (d : Relay) (fields : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8)) (last logged : Bool)
    (D : RunState G) (step : MoulinMajority.Step) (b : Board G) : Prop :=
  Computes X (D.lively step).boarding b ∧ b.Sound D.l.task ∧ BoardIs tt d.channel.taken ⟨fields, data, last, logged, d.kept⟩ b ∧
    D.l.start ≤ D.l.n ∧ (∀ c ∈ fields.val, c.other_entry.val.length ≤ 4) ∧ ∀ c ∈ fields.val, c.entry.val.length ≤ 5
def Flew (X : Tables) (tt : MoulinMajority.Task G) (D : RunState G) (spread : Bool) (step : MoulinMajority.Step) (fields : alloc.vec.Vec wire.Field) (b : Board G)
    (y : Received) (d' : Relay) (v : Last (Broadcast G × (Party G → Vals)) × RunState G) : Prop := ∃ c r, LandedRaw tt D.l.task y fields b c r ∧
  RunStateIn tt d' v.2 ∧ v.2.past = D.past ++ [c] ∧ Computes X ((RunState.landing b spread c.got).run (D.lively step)) v
variable {tt : MoulinMajority.Task G}

namespace AtRunState'
def landed (X : Tables) (D : RunState G) (spread : Bool) (c : Cargo) : Last (Broadcast G × (Party G → Vals)) × RunState G :=
  let l := D.l; let t := l.task; let x := cutCommon l c.common
  let rid := if l.n = 0 then X.hashed "rid" (l.parts ++ t.partyList.map x.bytes) else l.sid
  let dg := X.hashed "view" [if l.n = 0 then rid else l.digest, c.common]
  let l₁ : Link G := { l with sid := rid, n := l.n + 1, digest := dg }
  let a : MoulinMajority.Stream := if l.n + 1 = 3 then X.gOf "audit" [rid, x.word] else 0
  let r := l₁.common x ⟨fun _ => [], [], [], [], []⟩ a c.common
  let l₂ : Link G := { l₁ with ditherSalt := if l₁.n = 2 then x.word else l₁.ditherSalt, audited := if l₁.n = 3 then r.audited else l₁.audited }
  let held (j : Party G) := MoulinMajority.unpack [firstForm l.fields] (c.entry t 0 j)
  (.done (r, if spread then fun j => codeword t.f (held j) (G.point l.party) else r.list),
    { D with l := l₂, past := D.past ++ [c], drawn := if l₂.n = 3 then r else D.drawn, form := firstForm l.fields
             shares := if spread then held else r.list })
theorem computes_landed (last : b.last = false) {c : Cargo} (br : b.Brings D.l.task c) (spread) :
    Computes X ((RunState.landing b spread c.got).run D) (landed X D spread c) := by
  unfold RunState.landing Cargo.got
  simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
  rw [if_neg (not_not.2 br), last, if_neg Bool.false_ne_true]
  refine computes_up (computes_ite (computes_hashAt _ _) (computes_pure _)) (computes_up (computes_hashAt _ _) ?_)
  refine computes_up (computes_ite (computes_gAt _ _) (computes_pure _)) ?_
  exact computes_pure _
theorem landing_spent {c : Cargo} (br : ¬ b.Brings D.l.task c) (spread) (l) : exec X ((RunState.landing b spread c.got).run D).run l = (.spent, l) := by
  unfold RunState.landing Cargo.got
  simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
  rw [if_pos br]; rfl
theorem computes_eq {α} {p : Prg α} {a a'} (h : Computes X p a) (h' : Computes X p a') : a = a' := by
  have := (h (taped [])).symm.trans (h' _); simpa using this
theorem boarding_eq (h : Computes X D.boarding b) : ∃ w, Computes X D.word w ∧
    b = ⟨D.l.fields, D.l.n - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0, w, D.l.attempts ≠ 0 ∧ D.l.n - D.l.start = 5,
      D.l.attempts = 0 ∧ D.l.n < if D.l.task.slots = 0 then 16 else 17,
      if D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n then [] else ((D.past.getD 1 {}).held.getD 0 []).getD 0 [],
      if D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n then [] else (List.range (openedIn D.l.task (D.l.n + 1))).map (coverOf D.l.task D.drawn (D.l.n + 1)),
      D.kept⟩ := by
  obtain ⟨w, hw⟩ : ∃ w, Computes X D.word w := by
    unfold RunState.word; dsimp only
    split_ifs <;> first | exact ⟨_, computes_pure _⟩ | exact ⟨_, (computes_ora _).map _⟩
  exact ⟨w, hw, computes_eq h (hw.map _)⟩
theorem flat_of (e : RunStateIn tt d D) {step} (h : Computes X (D.lively step).boarding b) (k : D.l.task.slots = 0 ∨ D.l.start = 0 ∧ (D.l.n < 2 ∨ 10 < D.l.n)) :
    Flat tt b := by
  obtain ⟨w, -, rfl⟩ := boarding_eq h
  have u := e.under; have la := e.late
  have nc : ∀ f ∈ (D.lively step).l.fields, (∀ x, f ≠ .clear x) ∧ f ≠ .packed 11 := by
    rcases k with k | ⟨-, k⟩
    · intro f m; have := unpacked (l := (D.lively step).l) k f m; cases f <;> simp_all [Packs]
    · show ∀ f ∈ (if D.l.attempts = 0 then D.l.task.rounds.getD D.l.n [] else _), _
      split_ifs
      · have a : (D.l.task.rounds.take 2 ++ D.l.task.rounds.drop 11).all (fun F => F.all fun f => !(f matches .clear _ | .packed 11)) = true := by
          rcases D.l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
        intro f m
        rcases u : D.l.task.rounds[D.l.n]? with _ | F
        · simp [List.getD, u] at m
        rw [List.getD, u, Option.getD_some] at m
        have : F ∈ D.l.task.rounds.take 2 ++ D.l.task.rounds.drop 11 := by
          rcases k with k | k
          · exact List.mem_append_left _ (List.mem_of_getElem? (i := D.l.n) (by rw [List.getElem?_take_of_lt k, u]))
          · exact List.mem_append_right _ (List.mem_of_getElem? (i := D.l.n - 11) (by rw [List.getElem?_drop, ← u]; congr 1; omega))
        have := List.all_eq_true.1 (List.all_eq_true.1 a F this) f m
        exact ⟨fun x q => by subst q; simp at this, fun q => by subst q; simp at this⟩
      · exact Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, (∀ x, f ≠ Field.clear x) ∧ f ≠ .packed 11) (by simp [onlineRounds]) (by simp)
  refine ⟨?_, fun x m => (nc _ m).1 x rfl, fun m => (nc _ m).2 rfl⟩
  show _ ∨ D.l.n - D.l.start + (if D.kept ∧ D.l.attempts = 0 then 1 else 0) < 2 ∨ 10 < D.l.n - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0
  cases q : D.kept
  · rw [q] at u; simp only [Bool.false_eq_true, if_false, false_and] at u ⊢; rw [← u]; omega
  · have := la q; omega
theorem send_run (spread step) (D : RunState G) : (RunState.oneRound spread step).run D = ((D.lively step).boarding >>= fun b =>
    query (.trade (some (stow (some b)))) >>= fun g => (RunState.landing b spread g).run (D.lively step)) := by
  simp [RunState.oneRound, up, StateT.run_bind]

theorem leftOf_clear (a : d.channel.left = []) (e : toldOf d.found = {}) : leftOf d = {} := by simp [leftOf, a, e, Told.join]
theorem line_clear (c : d.channel.left = [] ∧ toldOf d.found = {} ∧ d.channel.out = none ∧ d.channel.stopped = false) :
    runStateLine t d = { past := (d.channel.past.zipIdx d.channel.taken).map fun x => .got (cargoAt t x.2 x.1).got, host := none } := by
  simp [runStateLine, leftOf_clear c.1 c.2.1, c.2.2.1, c.2.2.2]
theorem fields_clone (v : alloc.vec.Vec wire.Field) : alloc.vec.CloneVec.clone wire.Field.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := wire.Field.Insts.CoreCloneClone.clone) (s := v.slice) fun x _ => Out.field_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem each_field_full (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) (n : Usize) (h : n.val ≤ held.val.length) :
    each_field held n = ok held := by
  unfold each_field each_field_loop
  rw [loop]; unfold each_field_loop.body
  rw [if_neg (by simpa using h)]; simp
theorem landed_at (h : QuorumFits d.quorum.val t) {fields data last logged kept n} (sd : b.Sound t) (hb : BoardIs tt n ⟨fields, data, last, logged, kept⟩ b)
    (ut : t = if b.kept then tt.afterCommit else tt) (ot : ∀ c ∈ fields.val, c.other_entry.val.length ≤ 4) (en : ∀ c ∈ fields.val, c.entry.val.length ≤ 5)
    (c : Inbound) (br : b.Brings t (cargoAt tt b.n c)) :
    ∃ y, Received.of_coordinator fields c.common c.held d.quorum = ok y ∧ LandedRaw tt t y fields b (cargoAt tt b.n c) c := by
  have fs := ut ▸ hb.fields
  have fl : fields.val.length = (codeFields b.fields).length := fs.length_eq
  have hl : (codeFields b.fields).length ≤ c.held.val.length := by
    obtain ⟨m, -, e⟩ := br
    have a : (b.cargo t m).held.length = (codeFields b.fields).length := by
      simp only [Board.cargo, Board.held, List.length_map, codeFields]
      conv_rhs => rw [← List.zipIdx_map_fst 0 b.fields, List.filter_map, List.length_map]
      rfl
    rw [← a, ← e]; unfold cargoAt; dsimp only; split_ifs <;> simp [cargoOf]
  have ft := common_fits h.batch sd br
  have big := Out.wide h.wide
  have le := common_le h sd fun f m => by
    by_cases q : ∃ e, f = .clear e
    · obtain ⟨_, rfl⟩ := q; simp [Field.senders]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show f ∈ codeFields b.fields from List.mem_filter.2 ⟨m, by cases f <;> simp_all⟩)
    have := ((List.forall₂_iff_get.1 fs).2 k (fl ▸ hk) hk).1
    rw [List.get_eq_getElem, List.get_eq_getElem] at this
    exact this ▸ Out.side_le h _
  refine ⟨⟨fields, ⟨c.common, .new _, 0#usize⟩, c.held, 0#usize, d.quorum⟩, ?_, rfl, ?_, rfl, rfl, rfl, br, ft, common_fits_at h.batch sd br⟩
  · simp only [Received.of_coordinator, each_field_full c.held (alloc.vec.Vec.len fields) (by simp [fl, hl]), bind_tc_ok,
      link.Reply.Insts.CoreDefaultDefault.default, alloc.sync.Arc.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    rfl
  · refine { gok := h.ok, group := h.is, small := Out.small h, ok := h.batch.1, fields := fs, bytesC := (cargoAt_common ..).symm, bytesP := rfl, held := hl
             short := ⟨by rw [← show _ = _ from ft]; omega, by simp; omega⟩, vecs := fun x m => ?_ }
    have := en _ m
    have := ot _ m
    have := Out.few h
    rw [Out.parties h]
    exact (Nat.mul_le_mul this (show _ ≤ 41 by omega)).trans (by omega)
theorem board_meets {T fields data last spread step R} (h : QuorumFits d.quorum.val D.l.task) (ut : D.l.task = if D.kept then tt.afterCommit else tt)
    (clear : d.channel.left = [] ∧ toldOf d.found = {} ∧ d.channel.out = none ∧ d.channel.stopped = false) (hb : Boards X tt d fields data last d.logged D step b)
    {k : core.result.Result Received End × Relay → Result (core.result.Result T End × Relay)}
    (err : ∀ d', k (.Err .NoRun, d') = ok (.Err .NoRun, d'))
    (go : ∀ y c r rest, LandedRaw tt D.l.task y fields b c r → let d' := { d with channel := { d.channel with past := rest, taken := d.channel.taken + 1 } }
      Meets X (runStateLine tt) endKind (k (.Ok y, d')) ((RunState.landing b spread c.got).run (D.lively step)) (runStateLine tt d') R) :
    Meets X (runStateLine tt) endKind (d.schedule fields data last >>= k) ((RunState.oneRound spread step).run D) (runStateLine tt d) R := by
  obtain ⟨cb, sd, bi, -, ot, en⟩ := hb
  have bk : b.kept = D.kept := by obtain ⟨w, -, rfl⟩ := boarding_eq cb; rfl
  obtain ⟨c1, c2, c3, c4⟩ := clear
  have cl := fields_clone fields
  intro good
  rw [send_run] at good ⊢
  rw [pointsAsked_prg_bind, cb] at good
  rw [exec_prg_bind, cb]
  dsimp only at good ⊢
  unfold Relay.schedule
  simp only [cl, bind_tc_ok, channel.Channel.trade, c4, Bool.false_eq_true, if_false]
  cases hp : d.channel.past with
  | nil =>
    have ex : exec X (query (.trade (some (stow (some b)))) >>= fun g => (RunState.landing b spread g).run (D.lively step)).run (runStateLine tt d) =
        (.stop, runStateLine tt { d with channel := { d.channel with out := some ⟨fields, data, last, d.logged, d.kept⟩, stopped := true } }) := by
      rw [line_clear ⟨c1, c2, c3, c4⟩]
      have lf : leftOf { d with channel := { d.channel with out := some ⟨fields, data, last, d.logged, d.kept⟩, stopped := true } } = {} := leftOf_clear c1 c2
      rw [runStateLine, lf]
      simp only [hp, boardOf_eq.2 bi, Option.map_some, if_true, List.map_nil, List.zipIdx_nil]
      rfl
    rw [ex]
    intro _
    refine ⟨.Err .NoRun, _, ?_, rfl, .fail, rfl⟩
    simp only [plain, bind_tc_ok, uncurry_apply_pair, err, hp]
  | cons c rest =>
    let d' : Relay := { d with channel := { d.channel with past := rest, taken := d.channel.taken + 1 } }
    have tr : (runStateLine tt d).trade (some (stow (some b))) = (some (cargoAt tt b.n c).got, runStateLine tt d') := by
      rw [line_clear ⟨c1, c2, c3, c4⟩, line_clear (d := d') ⟨c1, c2, c3, c4⟩, hp, bi.n]; rfl
    have ex : exec X (query (.trade (some (stow (some b)))) >>= fun g => (RunState.landing b spread g).run (D.lively step)).run (runStateLine tt d) =
        exec X ((RunState.landing b spread (cargoAt tt b.n c).got).run (D.lively step)).run (runStateLine tt d') := by
      show exec X (.ask (.trade _) _) _ = _
      rw [exec, tr]; rfl
    have pa : pointsAsked X (query (.trade (some (stow (some b)))) >>= fun g => (RunState.landing b spread g).run (D.lively step)).run (runStateLine tt d) =
        pointsAsked X ((RunState.landing b spread (cargoAt tt b.n c).got).run (D.lively step)).run (runStateLine tt d') := by
      show pointsAsked X (.ask (.trade _) _) _ = _
      rw [pointsAsked, tr]; rfl
    rw [ex]
    by_cases br : b.Brings D.l.task (cargoAt tt b.n c)
    swap; · rw [landing_spent (D := D.lively step) br]; trivial
    obtain ⟨y, e, la⟩ := landed_at h sd bi (bk ▸ ut) ot en c br
    have := go y _ c rest la fun z m => good z (List.mem_append_right _ (pa ▸ m))
    simp only [plain, bind_tc_ok, uncurry_apply_pair, e]
    simp only [c4] at this
    simp only [d', c4]
    exact this
theorem read_of {l : List wire.Field} {F : List (MoulinMajority.Field G)} (h : ∃ c ∈ l, c.to ≠ .Signers) (n : ∀ f ∈ F, ∀ a b x y, f ≠ .echo "locked" a b x y) : Read t l F :=
  fun _ => ⟨fun a => let ⟨c, m, u⟩ := h; (u (a c m)).elim, fun a => by
    obtain ⟨f, m, u⟩ := List.any_eq_true.1 a
    split at u
    exacts [(n _ m _ _ _ _ rfl).elim, nomatch u]⟩
theorem boards_one {f fields data last logged step} (hc : QuorumFits c D.l.task) (ut : D.l.task = if D.kept then tt.afterCommit else tt) (kp : d.kept = D.kept)
    (kl : D.kept = true → D.l.attempts = 0 ∧ 17 ≤ D.l.n ∧ D.l.start = 0 ∧ tt.slots ≠ 0) (pk : D.l.task.slots ≠ 0 → D.l.attempts = 0 ∧ D.l.start = 0 ∧ D.l.n < 18)
    (fl : d.channel.taken = D.l.n - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0) (F : (D.lively step).l.fields = [f])
    (kind : (∃ w to' x, f = .echo w D.l.task.partyList to' x []) ∨ (∃ w x, f = .batched w x) ∨ ∃ x, f = .toCoordinator D.l.task.partyList x)
    (late : D.l.attempts ≠ 0 ∧ D.l.task.slots = 0 ∨ (if D.l.task.slots = 0 then 3 else 10) < D.l.n) (lt : d.channel.taken < 32) (st : D.l.start ≤ D.l.n)
    (small : D.l.attempts ≤ 32 ∧ (D.lively step).l.live ≤ 32 ∧ D.l.taken ≤ 32) (e1 : last = decide (D.l.attempts ≠ 0 ∧ D.l.n - D.l.start = 5))
    (e2 : logged = decide (D.l.attempts = 0 ∧ D.l.n < if D.l.task.slots = 0 then 16 else 17))
    (fi : List.Forall₂ (FieldIs D.l.task d.channel.taken (logged ∧ d.channel.taken = 2)) fields.val [f])
    (ot : ∀ c ∈ fields.val, c.other_entry.val.length ≤ 4) (rd : Read D.l.task fields.val [f]) :
    Boards X tt d fields data last logged D step { fields := [f], n := d.channel.taken, word := [], last := last, logged := logged, kept := D.kept } := by
  have hb := hc.batch
  obtain ⟨j, hj⟩ : D.l.task.parties.Nonempty := hb.1.2.1
  have w : Computes X (D.lively step).word [] := by
    unfold RunState.word; dsimp only
    by_cases z : D.l.attempts ≠ 0
    · exact (if_pos z).symm ▸ computes_pure _
    · have n : (if (D.lively step).l.task.slots = 0 then 3 else 10) < (D.lively step).l.n := late.resolve_left fun u => z u.1
      rw [if_neg (show ¬ (D.lively step).l.attempts ≠ 0 from z), if_neg (by split_ifs at n <;> omega), if_neg (by split_ifs at n <;> omega)]
      split_ifs at n ⊢ <;> first | omega | exact computes_pure _
  have np : Packs f = false := by rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have na : ¬ Added f := by rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> nofun
  have cf : codeFields [f] = [f] := code_plain fun e m => by rw [← List.mem_singleton.1 m] at np; cases np
  have n11 : Field.packed 11 ∉ [f] := fun m => by rw [← List.mem_singleton.1 m] at np; cases np
  have flat : D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n := by split_ifs at late <;> omega
  have cl : ([f] = if tt.slots ≠ 0 ∧ d.channel.taken < 18 then tt.rounds.getD d.channel.taken [] else codeFields [f]) ∧
      D.kept = decide (tt.slots ≠ 0 ∧ 18 ≤ d.channel.taken) ∧ (D.kept = true → logged = false) := by
    cases q : D.kept
    · simp only [q, Bool.false_eq_true, if_false, false_and, Nat.add_zero] at ut fl
      rw [← ut, fl]
      by_cases k : D.l.task.slots = 0
      · simp [k, cf]
      · obtain ⟨z, s0, n18⟩ := pk k
        rw [s0, Nat.sub_zero, if_pos ⟨k, n18⟩, ← F]
        exact ⟨if_pos z, by simp; omega, nofun⟩
    · obtain ⟨z, n17, s0, k⟩ := kl q
      have k0 : D.l.task.slots = 0 := by rw [ut, if_pos q]; exact tt.after_k
      rw [q, z, s0] at fl; simp only [and_self, if_true] at fl
      rw [if_neg (by omega), cf, e2, if_pos k0]
      exact ⟨rfl, by simp [k]; omega, fun _ => by simp; omega⟩
  refine ⟨?_, ⟨lt, ⟨j, hj, f, List.mem_singleton_self _, ?_⟩, (D.lively step).l, rfl, ⟨F.symm, fun j g m => ?_⟩, ⟨?_, ?_, ?_⟩, small.1, small.2.1, small.2.2,
      fun m _ u => by rw [← List.mem_singleton.1 u] at np; cases np⟩,
    ⟨rfl, rfl, rfl, kp, by dsimp only; rw [cf, ← ut]; exact fi, ?_, fun _ => (if_neg n11).symm, cl.1, ut ▸ rd, cl.2, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩, st, ot, ?_⟩
  · have cb : Computes X (D.lively step).boarding _ := w.map _
    have f' : (D.lively step).l.task.slots = 0 ∨ (D.lively step).l.n < 2 ∨ 10 < (D.lively step).l.n := flat
    simp only [if_pos f'] at cb
    rw [← F, e1, e2, fl]; exact cb
  · rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Linking.Keep.mem_olds.2 hj
  · rw [F, List.mem_singleton] at m; subst m
    rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · intro n m; rw [F, List.mem_singleton] at m; subst m; exact (na trivial).elim
  · intro n m; rw [F, List.mem_singleton] at m; subst m; exact (na trivial).elim
  · intro n m; rw [F, List.mem_singleton] at m; subst m; cases np
  · dsimp only; rw [cf]; rintro (_ | k) g q a <;> simp at q; subst q; exact (na a).elim
  · dsimp only; rw [cf]; generalize fields.val = u at fi; cases fi with | cons _ r => cases r; exact .cons (by cases f <;> first | trivial | cases np) .nil
  · dsimp only; rw [cf]; rintro (_ | k) m q <;> simp at q; subst q; cases np
  · intro x m
    generalize fields.val = u at fi m; cases fi with | cons a r =>
    cases r; rw [List.mem_singleton.1 m]
    exact entry_le a ((slim_fields hc (l := (D.lively step).l) rfl small.1 small.2.1 small.2.2).2 f (F ▸ List.mem_singleton_self _))
      fun m u => by rw [u] at np; cases np
end AtRunState'
end Refine.MoulinMajorityFull.Coordinator
