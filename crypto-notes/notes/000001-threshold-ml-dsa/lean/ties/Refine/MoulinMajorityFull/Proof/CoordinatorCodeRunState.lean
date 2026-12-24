import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateBase
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyFirst
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.WireRounds
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open _root_.Rust MoulinMajority moulin_majority_full.coordinator moulin_majority_full.packed.commit moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : Relay} {D : RunState G} {b : Board G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'

namespace AtRunState'
theorem meets_computes {X : Tables} {T β} {kind : T → Halt → Prop} {p : Prg β} {v} (h : Computes X p v) {r : T} {R} (u : R r d v) :
    Meets X (runStateLine t) kind (ok (r, d)) p (runStateLine t d) R := fun _ => by rw [h]; exact ⟨r, d, rfl, rfl, u⟩
theorem meets_spec {X : Tables} {T β α} {kind : T → Halt → Prop} {p : Prg β} {l R} {c : Result α} {P : α → Prop} (h : c ⦃ a => P a ⦄)
    {f : α → Result (T × Relay)} (u : ∀ a, P a → Meets X (runStateLine t) kind (f a) p l R) : Meets X (runStateLine t) kind (c >>= f) p l R := by
  obtain ⟨a, e, q⟩ := spec_imp_exists h; rw [e, bind_tc_ok]; exact u a q
variable [X : Rust.Ext]
theorem digest_spec {y c fields r} (h : LandedRaw tt t y fields b c r) (before : Array U8 64#usize) :
    y.digest before ⦃ r => bytes r.val = X.hashed "view" [bytes before.val, c.common] ⦄ := by
  unfold link.received.Received.digest
  simp only [plain, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.lift]
  refine spec_mono (Code.hashed_spec (spells_toStr "view" (by decide +kernel)) _) fun r e => ?_
  rw [e, ← h.is.bytesC]
  simp [Rust.parts, Array.make, Array.to_slice, alloc.vec.Vec.deref]
end AtRunState'
variable [X : Rust.Ext]
theorem AtRunState'.send_core {g} (e : RunStateIn tt { d with logged := g } D) (n : D.l.n ≠ 0) {fields data spread step} (hb : Boards X.toTables tt d fields data false d.logged D step b) :
    Meets X.toTables (runStateLine tt) endKind (d.exchange_with fields data) ((RunState.oneRound spread step).run D) (runStateLine tt d)
      fun r d' v => ∃ y, r = .Ok y ∧ Flew X.toTables tt D spread step fields b y d' v := by
  unfold Relay.exchange_with
  obtain ⟨w, -, eb⟩ := boarding_eq hb.1
  refine board_meets (d := d) e.group e.under e.clear hb (fun _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair]) fun y c r rest la => ?_
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  refine meets_spec (digest_spec la _) fun a ea => ?_
  have cp := computes_landed (X := X.toTables) (D := D.lively step) hb.2.2.1.last.symm la.brings spread
  have lg : d.logged = decide (D.l.attempts = 0 ∧ D.l.n < if D.l.task.slots = 0 then 16 else 17) := hb.2.2.1.logged.trans (by rw [eb]; rfl)
  have st := hb.2.2.2.1
  refine meets_computes (d := { d with channel := { d.channel with past := rest, taken := d.channel.taken + 1 }, digest := a }) cp
    ⟨y, rfl, c, r, la, ⟨⟨e.group, fun _ => ?_, fun _ => ?_, fun _ => ?_, e.kept, ?_, e.clear⟩, e.under, fun q => ?_⟩, rfl, cp⟩
  · show _ = if D.l.n = 0 then _ else D.l.sid
    rw [if_neg n]; exact e.sid n
  · show _ = X.hashed "view" [if D.l.n = 0 then _ else D.l.digest, _]
    rw [if_neg n, ea, show bytes d.digest.val = _ from e.digest n]
  · exact lg.trans (decide_eq_decide.2 Iff.rfl)
  · show d.channel.taken + 1 = D.l.n + 1 - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0
    rw [show d.channel.taken = _ from e.staged]; omega
  · exact ⟨(e.late q).1, Nat.le_succ_of_le (e.late q).2.1, (e.late q).2.2⟩
theorem send_with_meets (e : RunStateIn tt d D) (n : D.l.n ≠ 0) {fields data spread step} (hb : Boards X.toTables tt d fields data false d.logged D step b) :
    Meets X.toTables (runStateLine tt) endKind (d.exchange_with fields data) ((RunState.oneRound spread step).run D) (runStateLine tt d)
      fun r d' v => ∃ y, r = .Ok y ∧ Flew X.toTables tt D spread step fields b y d' v := send_core (g := d.logged) e n hb
theorem send_meets (e : RunStateIn tt d D) (n : D.l.n ≠ 0) {fields spread step} (hb : Boards X.toTables tt d fields (.new _) false d.logged D step b) :
    Meets X.toTables (runStateLine tt) endKind (d.exchange fields) ((RunState.oneRound spread step).run D) (runStateLine tt d)
      fun r d' v => ∃ y, r = .Ok y ∧ Flew X.toTables tt D spread step fields b y d' v := send_with_meets e n hb
omit X in
theorem AtRunState'.fields_zero {l : Link G} (hb : Road.Batch l.task) (n : l.n = 0) (z : l.attempts = 0) :
    l.fields = [.nonces, .octets (l.task.rounders.sort (· ≤ ·))] := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, e⟩ := hb.form <;> rw [Link.fields, if_pos z, n, e] <;> rfl
omit X in
theorem AtRunState'.first_common {l : Link G} (hb : Road.Batch l.task) (n : l.n = 0) (z : l.attempts = 0) (ef : b.fields = l.fields) (en : b.n = 0)
    (sd : b.Sound l.task) {c} (br : b.Brings l.task c) : l.task.partyList.map (cutCommon l c.common).bytes = sixties c.common ∧
      bytesOf (·.common l.task) b.fields 0 c.common = c.common := by
  have on : b.On l := ⟨ef, fun j f _ => by rw [en]; cases f <;> simp only [sentForm, bareLink, n] <;> rfl⟩
  have ft := common_fits hb sd br
  obtain ⟨m, hm, rfl⟩ := br
  have fit := fitted_of on hm
  have a := fields_zero hb n z
  have wf : Road.WordFits l b.word := ⟨by simp [a], by simp [a], by simp [a]⟩
  refine ⟨?_, ?_⟩
  · show l.task.partyList.map (cutCommon l (b.common l.task m)).bytes = sixties (b.common l.task m)
    have u : (ByteBlame.formReply l m b.word).common = (l.task.partyList.map fun j => (Road.atN m j 0).headD []).flatten := by
      simp [ByteBlame.formReply, a, List.zipIdx_cons, Field.senders, Road.batch_news hb, List.flatMap_def, Road.atN]
    have v : ∀ y ∈ l.task.partyList.map fun j => (Road.atN m j 0).headD [], y.length = 64 := fun y u => by
      obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
      have c : j ∈ (Field.nonces (G := G)).senders l.task := List.mem_append_left _ u'
      have v := Road.at_fits (n := 0) hb fit (by simp [a, List.zipIdx_cons]) c
      rw [sentForm, if_neg (not_not.2 c)] at v
      generalize Road.atN m j 0 = x at v ⊢
      obtain _ | ⟨v, _⟩ := v
      exact fills_length v
    rw [common_said on, said_plain (by simp [ef, a]), cutCommon_formed hb fit wf, u, Early.sixties_flatten v]
    refine List.map_congr_left fun j q => ?_
    obtain ⟨y, e⟩ := Road.listed_some (l := l) (m := m) (word := b.word) (ps := []) (f := .nonces) (j := j) (by simp [a]) trivial
      (List.mem_append_left _ q)
    obtain ⟨k, u, -, -, rfl⟩ := Road.listed_spec e
    rw [Cut.bytes, e]
    obtain rfl : k = 0 := by simpa [a, List.zipIdx_cons] using u
    rfl
  · rw [CommonFits, ef, a] at ft
    rw [bytesOf, ef, a]
    simp only [formsOf, fieldForms, List.flatMap_cons, List.flatMap_nil, List.append_nil, show Field.common l.task (.octets _) = [] from rfl] at ft
    simp [formsOf, fieldForms, formsSize, show formsSize _ = _ from ft] at ft ⊢
    omega
theorem open_meets (e : RunStateIn tt d D) (n : D.l.n = 0) (z : D.l.attempts = 0) (k : task.Task) (kind : k.kind = .Batch ∨ k.kind = .Packed) (parts : (MoulinMajorityFull.asked k).parts = D.l.parts)
    (few : k.parties.val.length ≤ 128) {fields step} (hb : Boards X.toTables tt d fields (.new _) false true D step b) :
    Meets X.toTables (runStateLine tt) endKind (d.open k fields) ((RunState.oneRound false step).run D) (runStateLine tt d)
      fun r d' v => ∃ y, r = .Ok y ∧ Flew X.toTables tt D false step fields b y d' v := by
  unfold Relay.«open»
  obtain ⟨w, -, eb⟩ := boarding_eq hb.1
  rw [show k.kind.is_batch = ok true by rcases kind with q | q <;> rw [q] <;> rfl, bind_tc_ok]
  have fl := flat_of e hb.1 (by have := hb.2.2.2.1; omega)
  have kp : D.kept = false := by cases q : D.kept; exacts [rfl, absurd (e.late q).2.1 (by omega)]
  refine board_meets (d := { d with logged := true }) e.group e.under e.clear hb (fun _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair])
    fun y c r rest la => ?_
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨f1, f2⟩ := first_common (l := (D.lively step).l) e.group.batch n z (by rw [eb]) (by rw [eb]; show D.l.n - _ + (if D.kept ∧ _ then 1 else 0) = 0; simp [kp, n]) hb.2.1 la.brings
  have ne : 0 < b.fields.length := by rw [eb]; show 0 < (D.lively step).l.fields.length; rw [fields_zero (l := (D.lively step).l) e.group.batch n z]; simp
  refine meets_spec (landed_common_spec (la.plain fl).is la.fits 0#usize ne) fun s es => ?_
  refine meets_spec (task_sid_spec k (by omega) s) fun a ea => ?_
  refine meets_spec (AtRunState'.digest_spec la _) fun a₁ e₁ => ?_
  have cp := computes_landed (X := X.toTables) (D := D.lively step) hb.2.2.1.last.symm la.brings false
  have rd : bytes a.val = X.hashed "rid" (D.l.parts ++ D.l.task.partyList.map (cutCommon (D.lively step).l c.common).bytes) := by
    rw [ea, parts, es]; exact congrArg (X.hashed "rid" <| _ ++ ·) ((congrArg sixties f2).trans f1.symm)
  have st := hb.2.2.2.1
  refine meets_computes (d := { d with channel := { d.channel with past := rest, taken := d.channel.taken + 1 }, logged := true, rid := a, digest := a₁ }) cp
    ⟨y, rfl, c, r, la, ⟨⟨e.group, fun _ => ?_, fun _ => ?_, fun _ => ?_, e.kept, ?_, e.clear⟩, e.under, fun q => absurd (kp.symm.trans q) nofun⟩, rfl, cp⟩
  · show _ = if D.l.n = 0 then _ else D.l.sid
    rw [if_pos n]; exact rd
  · show _ = X.hashed "view" [if D.l.n = 0 then (if D.l.n = 0 then _ else _) else D.l.digest, _]
    rw [if_pos n, if_pos n, e₁, rd]; rfl
  · show true = decide (D.l.attempts = 0 ∧ D.l.n + 1 ≤ if D.l.task.slots = 0 then 16 else 17)
    split_ifs <;> simp [z, n]
  · show d.channel.taken + 1 = D.l.n + 1 - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0
    rw [e.staged]; omega
omit X in
theorem empty_spec (w : wire.Name) (t : _root_.MoulinMajority.Task G) (n kept) : empty w ⦃ v =>
    List.Forall₂ (FieldIs t n kept) v.val [.echo (nameOf w) t.partyList (targetParties t .Old)] ∧ ∀ c ∈ v.val, c.other_entry.val.length ≤ 4 ⦄ :=
  spec_mono (rounds_empty_spec (G := G) w) fun _ ⟨c, e, h⟩ => by
    rw [e]; exact ⟨.cons (h t n kept) .nil, by simpa using (h t n kept).2.2.2.2.2.1.length_eq.trans_le (by simp)⟩
omit X in
theorem committed_spec (h : QuorumFits c t) (n kept) : committed c ⦃ v =>
    List.Forall₂ (FieldIs t n kept) v.val [.echo "locked" t.partyList (holders t true)] ∧ (∀ c ∈ v.val, c.other_entry.val.length ≤ 4) ∧
      Read t v.val [.echo "locked" t.partyList (holders t true)] ⦄ := by
  unfold committed
  rw [kind_eq, bind_tc_ok]
  by_cases z : t.slots = 0
  · rw [if_neg (by rw [kind_batch h z]; decide)]
    refine spec_mono (empty_spec .Committed t n kept) fun v e => ?_
    rw [targetParties_zero z, show sideParties t .Old = holders t true by rw [holders, if_pos rfl, signers_plain z]; rfl] at e
    exact ⟨e.1, e.2, absurd z⟩
  · rw [if_pos (by rw [h.is.kind, kindOf_packed.2 z]; decide)]
    have to' : between .Committed .Old .Signers ⦃ l => ∀ c ∈ l.val, c.to = .Signers ⦄ := by
      unfold between
      step*
      subst_vars
      simp_all
    obtain ⟨l, el, c, e, u⟩ := spec_imp_exists (rounds_between_spec (G := G) .Committed .Old .Signers)
    rw [el] at to' ⊢
    refine (spec_ok _).2 ?_
    replace to' := (spec_ok _).1 to'
    have := u t n kept fun _ => ⟨nofun, nofun⟩
    rw [targetParties_signers] at this
    exact ⟨e ▸ .cons this .nil, by simpa [e] using this.2.2.2.2.2.1.length_eq.trans_le (by simp), fun _ => ⟨fun _ => rfl, fun _ => to'⟩⟩
def narrowed (D : RunState G) : RunState G := if D.l.task.slots = 0 then D else { D with l := { D.l with task := D.l.task.afterCommit, n := 17 }, kept := true }
theorem commit_meets (e : RunStateIn tt d D) (n : D.l.n = if D.l.task.slots = 0 then 16 else 17) (z : D.l.attempts = 0) (st : D.l.start = 0)
    (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) :
    Meets X.toTables (runStateLine tt) endKind d.commit ((RunState.oneRound false .commit).run D) (runStateLine tt d)
      fun r d' v => r = .Ok () ∧ RunStateIn tt d' (narrowed v.2) ∧ ∃ fields b y d₁, Flew X.toTables tt D false .commit fields b y d₁ v ∧ Flat tt b := by
  unfold Relay.commit
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have kp : D.kept = false := by
    cases q : D.kept; · rfl
    have := e.under; rw [q, if_pos rfl] at this
    have := (e.late q).2.1; rw [if_pos (by rw [‹D.l.task = _›]; exact tt.after_k)] at n; omega
  have fl : d.channel.taken = D.l.n := by rw [e.staged, kp, st]; simp
  refine meets_spec (committed_spec e.group d.channel.taken (false ∧ d.channel.taken = 2)) fun v ⟨fv, ov, rv⟩ => ?_
  have F : (D.lively .commit).l.fields = [.echo "locked" D.l.task.partyList (holders D.l.task true)] := by
    obtain ⟨S, key, ⟨K, _ | k, w⟩, q⟩ := e.group.batch.form <;> show (if D.l.attempts = 0 then D.l.task.rounds.getD D.l.n [] else _) = _ <;>
      rw [if_pos z, n, q] <;> rfl
  have hb := boards_one (X := X.toTables) (tt := tt) (d := { d with logged := false }) (data := .new _) (last := false) (logged := false) e.group e.under
    e.kept e.late (fun k => ⟨z, st, by rw [if_neg k] at n; omega⟩) e.staged F (.inl ⟨_, _, _, rfl⟩) (.inr (by split_ifs at n ⊢ <;> omega)) (by rw [fl]; split_ifs at n <;> omega) (by omega) ⟨by omega, small⟩
    (by simp [z]) (by simp [n]) fv ov rv
  have ft := flat_of (e := e) hb.1 (.inr ⟨st, by split_ifs at n <;> omega⟩)
  have m := send_core (d := { d with logged := false }) (g := d.logged) e (by split_ifs at n <;> omega) (spread := false) hb
  rw [← bind_pure ((RunState.oneRound false .commit).run D)]
  refine meets_bind (k := fun r d' => uncurry _ (r, d')) m ?_ ?_
  · rintro _ d' x ⟨y, rfl, fw⟩
    simp only [plain, bind_tc_ok, uncurry_apply_pair, kind_eq]
    obtain ⟨c, r, la, e', ps, cp⟩ := fw
    obtain rfl := computes_eq cp (computes_landed (D := D.lively .commit) rfl la.brings false)
    have cr : QuorumFits d'.quorum.val D.l.task := e'.group
    by_cases k0 : D.l.task.slots = 0
    · rw [if_neg (by rw [kind_batch cr k0]; decide)]
      exact meets_computes (computes_pure _) ⟨rfl, by erw [narrowed, if_pos k0]; exact e', _, _, _, _, ⟨c, r, la, e', ps, cp⟩, ft⟩
    · rw [if_pos (by rw [cr.is.kind, kindOf_packed.2 k0]; decide)]
      refine meets_spec (MoulinMajorityFull.Packed.commit_kept_spec cr.is k0) fun c3 h3 => ?_
      simp only [alloc.sync.Arc.new, bind_tc_ok]
      have u := e.under; rw [kp] at u; rw [if_neg k0] at n
      refine meets_computes (d := { d' with quorum := ⟨c3⟩, kept := true }) (computes_pure _) ⟨rfl, ?_, _, _, _, _, ⟨c, r, la, e', ps, cp⟩, ft⟩
      erw [narrowed, if_neg k0]
      refine ⟨⟨⟨h3, cr.ok, ⟨cr.batch.1.after cr.ok, ?_⟩, cr.wide⟩, fun _ => e'.sid (Nat.succ_ne_zero _), fun _ => e'.digest (Nat.succ_ne_zero _),
        fun _ => (e'.logged (Nat.succ_ne_zero _)).trans ?_, rfl, e'.staged.trans ?_, e'.clear⟩, congrArg Task.afterCommit u, fun _ => ⟨z, le_rfl, st, fun q => k0 ((congrArg Task.slots u).trans q)⟩⟩
      · obtain ⟨S, key, ⟨K, _ | k, w⟩, q⟩ := cr.batch.form <;> show D.l.task.afterCommit matches .batch .. <;> rw [q] <;> rfl
      · show decide (D.l.attempts = 0 ∧ D.l.n + 1 ≤ if D.l.task.slots = 0 then 16 else 17) = decide (D.l.attempts = 0 ∧ 17 ≤ if D.l.task.afterCommit.slots = 0 then 16 else 17)
        simp [k0, n]
      · show D.l.n + 1 - D.l.start + (if D.kept ∧ D.l.attempts = 0 then 1 else 0) = 17 - D.l.start + if true = true ∧ D.l.attempts = 0 then 1 else 0
        simp [kp, n, st, z]
  · intro r d' h q
    obtain ⟨x, rfl⟩ := endKind_err q
    exact ⟨.Err x, by simp only [plain, bind_tc_ok, uncurry_apply_pair], by cases x <;> first | exact q | (rename_i u; cases u <;> exact q)⟩
theorem last_meets (e : RunStateIn tt d D) (k0 : D.l.task.slots = 0) {fields step T} (hb : Boards X.toTables tt d fields (.new _) true d.logged D step b)
    {k : core.result.Result link.received.Received End × Relay → Result (core.result.Result T End × Relay)} {R}
    (err : ∀ x d', k (.Err x, d') = ok (.Err x, d'))
    (go : ∀ y d' c, LandedAt D.l.task y fields b c → d'.quorum = d.quorum → d'.found = d.found → d'.channel.left = [] → d'.channel.out = none →
      d'.channel.stopped = false → Meets X.toTables (runStateLine tt) endKind (k (.Ok y, d'))
        ((RunState.landing b false c.got).run (D.lively step)) (runStateLine tt d') R) :
    Meets X.toTables (runStateLine tt) endKind (d.last fields >>= k) ((RunState.oneRound false step).run D) (runStateLine tt d) R :=
  board_meets e.group e.under e.clear hb (err _) fun y c _ _ la => go y _ c (la.plain (flat_of e hb.1 (.inl k0))) rfl rfl e.clear.1 e.clear.2.2.1 e.clear.2.2.2
omit X in
theorem name_spec (h : QuorumFits d.quorum.val t) (s : Slice Usize) {l : List (Party G)} (hl : l ⊆ t.partyList) (e : nats s.val = l.map t.partyList.idxOf)
    (few : d.found.cheaters.val.length + l.length ≤ 256) : d.name s ⦃ d' => d' = { d with found := d'.found } ∧
      toldOf d'.found = { toldOf d.found with blamed := (toldOf d.found).blamed ++ l.map G.point } ⦄ := by
  have ln : s.val.length = l.length := by simpa [nats] using congrArg List.length e
  unfold Relay.name Relay.name_loop
  refine Plan.span_loop _ (fun k r => r = { d with found := r.found } ∧
    toldOf r.found = { toldOf d.found with blamed := (toldOf d.found).blamed ++ (l.take k).map G.point }) _ _ _ d (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' r _ hk nx ⟨er, hr⟩
    have hk : k.val < l.length := by simpa [ln] using hk
    have sl : r.found.cheaters.val.length = d.found.cheaters.val.length + k.val := by simpa [toldOf, nats, hk.le] using congrArg (·.blamed.length) hr
    have cr : r.quorum = d.quorum := by rw [er]
    simp only [Relay.name_loop.body, nx, plain, bind_tc_ok, uncurry_apply_pair, cr]
    step as ⟨p, hp⟩
    have at' : At t p l[k.val] := by
      have : p.val = t.partyList.idxOf l[k.val] := by simpa [nats, hp, ln, hk] using congrArg (·[k.val]?) e
      rw [At, this]; exact List.getElem?_idxOf (hl (List.getElem_mem _))
    refine spec_bind (Out.point h at') fun x ex => ?_
    step as ⟨v, hv⟩
    refine ⟨by rw [er], ?_⟩
    simp only [toldOf, Told.mk.injEq] at hr ⊢
    refine ⟨?_, hr.2⟩
    rw [hv, List.take_succ_eq_append_getElem hk, List.map_append, ← List.append_assoc, ← hr.1]; simp [nats, ex]
  · intro it r nx hr
    simp only [Relay.name_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa [ln] using hr
omit X in
theorem runStateLine_found (clear : d.channel.left = [] ∧ toldOf d.found = {} ∧ d.channel.stopped = false) (f : plan.Finding)
    (some' : toldOf f ≠ {}) (plain' : (toldOf f).disputes = [] ∧ (toldOf f).silent = []) :
    runStateLine t { d with found := f } = (runStateLine t d).leave (some (stow (toldOf f))) := by
  have : leftOf { d with found := f } = toldOf f := by
    simp only [leftOf, clear.1, List.nil_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    generalize toldOf f = y at plain'
    obtain ⟨a, b, c, e⟩ := y; cases plain'.1; cases plain'.2; simp [Told.join]
  simp [runStateLine, Line.leave, this, some', clear.2.2]
end Refine.MoulinMajorityFull.Coordinator
