import Refine.RimeEarned.Statement.HostCalls
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Host.Lists
import Refine.RimeEarned.Proof.Host.Sound
/-! # How a host is read, and its searches -/
noncomputable section
namespace Refine.RimeEarned.Hosting
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned ControlFlow
open Fips204 (Bytes)
open List (Forall₂)
open Aeneas.Std.alloc.vec (Vec)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {S : States}
/-- The claims on the calls that a host makes. -/
structure Tied (φ : Fns) (S : States) : Prop where
  (laws : Computes φ) (file : FileClaims φ S.file) (proc : ProcessClaims S.proc) (ends : EndClaims S)
  (party : ∀ y p, S.proc y p → ∀ account, PartyClaims φ S y p account)
  (seat : ∀ y p gid k, S.proc y p → p.key (bytes gid.val) = some k →
    ∃ s, process.Process.seat y gid = ok (.Ok s) ∧ RimeCapped.num (bytes s.val) 64 8 = k.date)
inductive IsState (S : States) : host.State → Host.State → Prop
  | committed {u d} : S.committed u d → IsState S (.Committed u) (.committed d)
  | opened {u d} : S.opened u d → IsState S (.Opened u) (.opened d)
  | refined {u d} : S.refined u d → IsState S (.Refined u) (.refined d)
  | revealed {u d} : S.revealed u d → IsState S (.Revealed u) (.revealed d)
  | flagged {u d} : S.flagged u d → IsState S (.Flagged u) (.flagged d)
  | ended : IsState S .Ended .ended
def IsReply (x : Array U8 64#usize × Vec U8) (y : Bytes × Bytes) : Prop := bytes x.1.val = y.1 ∧ Same x.2 y.2
structure IsSlot (S : States) (u : host.Slot) (s : Host.Slot) : Prop where
  (account : bytes u.account.val = s.account) (gid : bytes u.gid.val = s.gid) (cm : bytes u.cm.val = s.cm)
  (touched : u.touched.val = s.touched) (set : u.set.val = s.set) (message : u.message.map (bytes ·.val) = s.message)
  (state : IsState S u.state s.state) (replies : Forall₂ IsReply u.replies.val s.replies)
def IsSet (x : Array U8 64#usize × U64) (y : Bytes × ℕ) : Prop := y = (bytes x.1.val, x.2.val)
def IsRation (x : Array U8 128#usize × U64) (y : Bytes × ℕ) : Prop := y = (bytes x.1.val, x.2.val)
/-- The list holds each name once, with the value that f gives. -/
def IsRations (v : Vec (Array U8 128#usize × U64)) (f : Bytes → Option ℕ) : Prop :=
  ∃ L, Forall₂ IsRation v.val L ∧ (L.map (·.1)).Nodup ∧ ∀ t, L.lookup t = f t
structure IsCaller (S : States) (u : host.Caller) (c : Host.Caller) : Prop where
  (account : bytes u.account.val = c.account) (ration : IsRations u.rations c.ration) (files : Forall₂ S.file u.files.val c.files)
def IsApproval (x : Array U8 64#usize × Vec U8 × Vec U8) (y : Bytes × Bytes × Bytes) : Prop :=
  y = (bytes x.1.val, bytes x.2.1.val, bytes x.2.2.val)
structure IsHost (S : States) (y : host.Host) (h : Host) : Prop where
  (proc : S.proc y.process h.proc)
  (limits : h.limits = ⟨y.limits.accounts.val, y.limits.sessions.val, y.limits.files.val, y.limits.bytes.val⟩)
  (callers : Forall₂ (IsCaller S) y.callers.val h.callers) (slots : Forall₂ (IsSlot S) y.slots.val h.slots)
  (messages : Forall₂ IsApproval y.messages.val h.messages) (sets : Forall₂ IsSet y.sets.val h.sets) (ended : y.ended = h.ended)

omit [rime_earned.Ext] in section
theorem rel_deref {T U : Type} {R : T → U → Prop} {v : Vec T} {L} (h : Forall₂ R v.val L) : Forall₂ R v.deref.val L := by
  rwa [deref_val]
theorem find_at {U : Type} {L : List U} {Q : U → Bool} {i : ℕ} (e : i = L.findIdx Q) (h : i < L.length) : Q L[i] := by
  subst e; exact List.findIdx_getElem
theorem arr_bytes {N : Usize} (a b : Array U8 N) : a = b ↔ bytes a.val = bytes b.val :=
  ⟨fun e => e ▸ rfl, fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)⟩
theorem arr_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [array_eq]; exact congrArg ok (decide_eq_decide.2 (arr_bytes a b))
theorem arr_ne {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (!decide (bytes a.val = bytes b.val)) := by
  rw [array_ne]; simp [arr_bytes]
theorem vec_eq (v : Vec U8) (s : Slice U8) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v s = ok (decide (bytes v.val = bytes s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun x y => by simp]; simp
  · next c => simpa using fun e => c (by rw [e])
end
variable {y : host.Host} {h : Host}

/-! ## Tests on one item -/
theorem steps : wire.COMMIT.val = 1 ∧ wire.OPEN.val = 2 ∧ wire.REFINE.val = 3 ∧ wire.REVEAL.val = 4 ∧ wire.SIGN.val = 5 ∧
    wire.RESPOND.val = 6 := by
  unfold wire.COMMIT wire.OPEN wire.REFINE wire.REVEAL wire.SIGN wire.RESPOND
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem waits_spec {u s} (hu : IsSlot S u s) (account cm) (step : U8) : host.waits u account cm step
    ⦃ b => b = decide (s.cm = bytes cm.val ∧ s.account = bytes account.val ∧ s.state.waits = step.val) ⦄ := by
  have : ∃ k, host.State.waits_for u.state = ok k ∧ k.val = s.state.waits := by
    obtain ⟨-, e2, e3, e4, e5, e6⟩ := steps
    have := hu.state
    generalize u.state = a, s.state = b at this
    cases this
    exacts [⟨_, rfl, e2⟩, ⟨_, rfl, e3⟩, ⟨_, rfl, e4⟩, ⟨_, rfl, e5⟩, ⟨_, rfl, e6⟩, ⟨_, rfl, rfl⟩]
  obtain ⟨k, e, e'⟩ := this
  unfold host.waits
  simp only [arr_eq, bind_tc_ok, hu.cm, hu.account, e, ← e', UScalar.eq_equiv]
  split_ifs <;> simp_all
theorem awaits_spec (T : Tied φ S) {u s f F} (hu : IsSlot S u s) (hf : S.file f F) (account) : host.awaits u account f
    ⦃ b => b = decide (s.account = bytes account.val ∧ ∃ d, s.state = .opened d ∧ d.fd = F.fd) ⦄ := by
  unfold host.awaits
  simp only [arr_eq, bind_tc_ok, hu.account]
  split
  swap; · simp_all
  have := hu.state
  generalize u.state = a, s.state = b at this
  cases this
  case opened k =>
    refine spec_bind (T.ends.opened _ _ k).2 fun a ha => spec_bind (T.file.names f F hf).1 fun a' ha' => ?_
    simp_all [arr_eq]
  all_goals simp [host.State.needs]
theorem is_file_spec (T : Tied φ S) {f F} (hf : S.file f F) (gid fd) :
    host.is_file f gid fd ⦃ b => b = decide (F.gid = bytes gid.val ∧ F.fd = bytes fd.val) ⦄ := by
  refine spec_bind (T.file.names f F hf).2 fun a ha => ?_
  simp only [arr_eq, bind_tc_ok, ha]
  split
  · refine spec_bind (T.file.names f F hf).1 fun a' ha' => ?_
    simp_all [arr_eq]
  · simp_all
theorem names_spec {m M} (hm : IsApproval m M) (gid) (ctx msg : Slice U8) :
    host.names m gid ctx msg ⦃ b => b = decide (M = (bytes gid.val, bytes ctx.val, bytes msg.val)) ⦄ := by
  obtain ⟨a, v, w⟩ := m
  cases hm
  simp only [host.names, arr_eq, vec_eq, bind_tc_ok, Std.uncurry_apply_pair]
  split_ifs <;> simp_all
theorem is_set_spec {m M} (hm : IsSet m M) (gid) (set : U64) :
    host.is_set m gid set ⦃ b => b = decide (M = (bytes gid.val, set.val)) ⦄ := by
  obtain ⟨a, v⟩ := m
  cases hm
  simp only [host.is_set, arr_eq, bind_tc_ok, UScalar.eq_equiv, Std.uncurry_apply_pair]
  split_ifs <;> simp_all
theorem filed_spec (C : Laws φ) (b : Slice U8) (hb : b.length < 2 ^ 31) {β} {k : Array U8 64#usize → Result β} {P}
    (hk : ∀ a, bytes a.val = φ.H "filed" [bytes b.val] → k a ⦃ P ⦄) :
    (do let f ← frame.h (Array.make 5#usize [102#u8, 105#u8, 108#u8, 101#u8, 100#u8]).to_slice
        let f1 ← frame.Framed.part f b; let a ← frame.Framed.public 64#usize f1; k a) ⦃ P ⦄ := by
  have := @usize_big
  refine spec_bind (h_spec _ "filed" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f1 ⟨h1, l1⟩ => ?_
  exact spec_bind (public_spec C h1 _) hk
theorem message_name_spec (C : Laws φ) (ctx msg : Slice U8) (hb : ctx.length + msg.length < 2 ^ 31) :
    host.message_name ctx msg ⦃ a => bytes a.val = φ.H "filed" [bytes ctx.val, bytes msg.val] ⦄ := by
  have := @usize_big
  unfold host.message_name
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "filed" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by omega)) fun f2 ⟨h2, l2⟩ => ?_
  exact public_spec C h2 _

/-! ## Searches -/
theorem caller_spec (hy : IsHost S y h) (account) : y.caller account ⦃ Found h.callers (·.account = bytes account.val) ⦄ := by
  unfold host.Host.caller host.Host.caller_loop host.Host.caller_loop.body
  refine spec_bind (find_neg hy.callers y.callers.property (·.account = bytes account.val) (y.callers, ·) _ (by simp) _ (vec_at _)
    (fun c => core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 c.account account) fun c C hc => ?_) ?_
  · rw [arr_ne, hc.account, spec_ok]
  · rintro _ ⟨a, rfl, e⟩
    exact found_spec e (by simpa using hy.callers.length_eq)
theorem file_spec (T : Tied φ S) (hy : IsHost S y h) {a : Usize} (ha : a.val < y.callers.val.length) (gid fd) :
    y.file a gid fd ⦃ Found h.callers[a.val]!.files fun F => F.gid = bytes gid.val ∧ F.fd = bytes fd.val ⦄ := by
  have hc := (rel_get! hy.callers ha).files
  unfold host.Host.file host.file_at host.file_at_loop host.file_at_loop.body
  simp only [vec_is _ a ha, bind_tc_ok]
  refine spec_bind (find_pos (rel_deref hc) (Slice.property _) (fun F => F.gid = bytes gid.val ∧ F.fd = bytes fd.val) id _ (by simp) _ (slice_at _)
    (host.is_file · gid fd) fun f F hf => is_file_spec T hf gid fd) ?_
  rintro _ ⟨i, rfl, e⟩
  exact found_spec e (by simpa using hc.length_eq)
theorem awaited_spec (T : Tied φ S) (hy : IsHost S y h) (account) {f F} (hf : S.file f F) :
    y.awaited account f ⦃ b => b = !decide (h.Free (bytes account.val) F) ⦄ := by
  unfold host.Host.awaited host.Host.awaited_loop host.Host.awaited_loop.body
  refine spec_bind (find_pos hy.slots y.slots.property _ (y.slots, ·) _ (by simp) _ (vec_at _)
    (host.awaits · account f) fun u s hu => awaits_spec T hu hf account) ?_
  rintro _ ⟨a, rfl, e⟩
  refine (spec_ok _).2 ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.lt_equiv, e, vec_len_val, hy.slots.length_eq, List.findIdx_lt_length]
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  simp [Host.Free]
theorem free_spec (T : Tied φ S) (hy : IsHost S y h) (account) (files : Slice file.File) {Fs} (hf : Forall₂ S.file files.val Fs) :
    y.free account files ⦃ Found Fs (h.Free (bytes account.val) ·) ⦄ := by
  unfold host.Host.free host.Host.free_loop host.Host.free_loop.body
  refine spec_bind (find_neg hf files.property (h.Free (bytes account.val) ·) id _ rfl _ (slice_at _)
    (y.awaited account) fun f F hf => awaited_spec T hy account hf) ?_
  rintro _ ⟨i, rfl, e⟩
  exact found_spec e (by simpa using hf.length_eq)
theorem waiting_spec (hy : IsHost S y h) (account cm) (step : U8) : y.waiting account cm step
    ⦃ Found h.slots fun s => s.cm = bytes cm.val ∧ s.account = bytes account.val ∧ s.state.waits = step.val ⦄ := by
  unfold host.Host.waiting host.Host.waiting_loop host.Host.waiting_loop.body
  refine spec_bind (find_pos hy.slots y.slots.property _ (y.slots, ·) _ (by simp) _ (vec_at _)
    (host.waits · account cm step) fun u s hu => waits_spec hu account cm step) ?_
  rintro _ ⟨a, rfl, e⟩
  exact found_spec e (by simpa using hy.slots.length_eq)
theorem has_set_spec (hy : IsHost S y h) (gid) (set : U64) :
    host.has_set y.sets.deref gid set ⦃ b => b = decide ((bytes gid.val, set.val) ∈ h.sets) ⦄ := by
  unfold host.has_set host.has_set_loop host.has_set_loop.body
  refine spec_bind (find_pos (rel_deref hy.sets) (Slice.property _) _ id _ (Slice.len_val _) _ (slice_at _)
    (host.is_set · gid set) fun u s hu => is_set_spec hu gid set) ?_
  rintro _ ⟨a, rfl, e⟩
  refine (spec_ok _).2 ?_
  have : y.sets.deref.len.val = h.sets.length := (Slice.len_val _).trans (rel_deref hy.sets).length_eq
  rw [decide_eq_decide, UScalar.lt_equiv, this]
  exact (e ▸ List.findIdx_lt_length).trans (by simp)
theorem approval_spec (hy : IsHost S y h) (gid) (ctx msg : Slice U8) : host.approval_at y.messages.deref gid ctx msg
    ⦃ a => a.val = h.messages.findIdx (· = (bytes gid.val, bytes ctx.val, bytes msg.val)) ⦄ := by
  unfold host.approval_at host.approval_at_loop host.approval_at_loop.body
  refine spec_mono (find_pos (rel_deref hy.messages) (Slice.property _) _ id _ (Slice.len_val _) _ (slice_at _)
    (host.names · gid ctx msg) fun u s hu => names_spec hu gid ctx msg) ?_
  rintro _ ⟨a, rfl, e⟩
  exact e
theorem reply_at_spec (v : Vec (Array U8 64#usize × Vec U8)) {L} (hv : Forall₂ IsReply v.val L) (filed) :
    host.reply_at v.deref filed ⦃ a => a.val = L.findIdx (·.1 = bytes filed.val) ⦄ := by
  unfold host.reply_at host.reply_at_loop host.reply_at_loop.body
  refine spec_mono (find_neg (rel_deref hv) (Slice.property _) (·.1 = bytes filed.val) id _ (Slice.len_val _) _ (slice_at _)
    (fun x => core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x.1 filed) fun u s hu => ?_) ?_
  · rw [arr_ne, hu.1, spec_ok]
  · rintro _ ⟨a, rfl, e⟩
    exact e
omit [rime_earned.Ext] in
theorem lookup_eq {β : Type} (L : List (Bytes × β)) (k : Bytes) : L.lookup k = L[L.findIdx (·.1 = k)]?.map (·.2) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    by_cases e : a = k
    · simp [List.findIdx_cons, e]
    · have : (k == a) = false := by simpa using Ne.symm e
      simp [List.lookup_cons, List.findIdx_cons, e, this, ih]
omit [rime_earned.Ext] in
theorem lookup_slots (L : List Host.Slot) (c k : Bytes) : ((L.filter (·.account = c)).flatMap (·.replies)).lookup k =
    L[L.findIdx fun s => s.account = c ∧ ∃ r ∈ s.replies, r.1 = k]?.bind (·.replies.lookup k) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.findIdx_cons, List.filter_cons]
    by_cases e : s.account = c
    · rw [if_pos (by simpa using e), List.flatMap_cons, List.lookup_append, ih]
      by_cases e' : ∃ r ∈ s.replies, r.1 = k
      · rw [decide_eq_true ⟨e, e'⟩]
        have : s.replies.findIdx (·.1 = k) < s.replies.length := List.findIdx_lt_length.2 (by simpa using e')
        simp [lookup_eq, this]
      · rw [decide_eq_false fun x => e' x.2]
        have : ¬ s.replies.findIdx (·.1 = k) < s.replies.length := fun x => e' (by simpa using List.findIdx_lt_length.1 x)
        simp [lookup_eq s.replies, List.getElem?_eq_none (not_lt.1 this)]
    · simp [e, ih]
theorem key_of_spec {x g} (hx : IsGroup x g) : ∃ k, host.key_of x = ok k ∧ bytes k.val = g.key := by
  refine spec_imp_exists ?_
  unfold host.key_of
  simp only [lift, bind_tc_ok]
  step as ⟨s, back, e1, e2, e3⟩
  step as ⟨s2, e4⟩
  step as ⟨s3, back1, e5, e6, e7⟩
  step as ⟨s5, e8⟩
  rw [Group.key, ← hx.names.1, ← hx.names.2.2.2, ← bytes_append, e7, e3, e8, e4]
  refine congrArg bytes ?_
  simp [List.setSlice!, List.take_of_length_le]
theorem ration_at_spec (v : Vec (Array U8 128#usize × U64)) {L} (hv : Forall₂ IsRation v.val L) (tr) :
    host.ration_at v.deref tr ⦃ a => a.val = L.findIdx (·.1 = bytes tr.val) ⦄ := by
  unfold host.ration_at host.ration_at_loop host.ration_at_loop.body
  refine spec_mono (find_neg (rel_deref hv) (Slice.property _) (·.1 = bytes tr.val) id _ (Slice.len_val _) _ (slice_at _)
    (fun x => core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x.1 tr) fun u s hu => ?_) ?_
  · cases hu; rw [arr_ne, spec_ok]
  · rintro _ ⟨a, rfl, e⟩
    exact e
omit [rime_earned.Ext] in
theorem lookup_set (L : List (Bytes × ℕ)) (k : Bytes) (n : ℕ) (h : L.findIdx (·.1 = k) < L.length) :
    (L.set (L.findIdx (·.1 = k)) (k, n)).map (·.1) = L.map (·.1) ∧
      ∀ t, (L.set (L.findIdx (·.1 = k)) (k, n)).lookup t = if t = k then some n else L.lookup t := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    by_cases e : a = k
    · subst e
      refine ⟨by simp [List.findIdx_cons], fun t => ?_⟩
      by_cases c : t = a
      · simp [List.findIdx_cons, c]
      · have : (t == a) = false := by simpa using c
        simp [List.findIdx_cons, List.lookup_cons, c, this]
    · obtain ⟨h1, h2⟩ := ih (by simpa [List.findIdx_cons, e] using h)
      refine ⟨by simpa [List.findIdx_cons, e] using h1, fun t => ?_⟩
      by_cases c : t = a
      · subst c; simp [List.findIdx_cons, e]
      · have : (t == a) = false := by simpa using c
        simpa [List.findIdx_cons, List.lookup_cons, e, this] using h2 t
theorem put_ration_spec {v f} (hv : IsRations v f) (tr) (n : U64) (hl : (f (bytes tr.val)).isSome ∨ v.val.length < Usize.max) :
    host.put_ration v tr n ⦃ (IsRations · fun t => if t = bytes tr.val then some n.val else f t) ⦄ := by
  obtain ⟨L, hL, nd, hf⟩ := hv
  have l := hL.length_eq
  unfold host.put_ration
  refine spec_bind (ration_at_spec v hL tr) fun i hi => ?_
  dsimp only
  split
  · next c =>
    have c : i.val < v.val.length := by scalar_tac
    obtain ⟨back, e1, e2⟩ := vec_mut v i c
    obtain ⟨h1, h2⟩ := lookup_set L (bytes tr.val) n.val (by omega)
    simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, by rw [e2, hi]; exact rel_set hL _ rfl, h1 ▸ nd, fun t => by rw [h2, hf]⟩
  · next c =>
    have c : L.length ≤ L.findIdx (·.1 = bytes tr.val) := by scalar_tac
    have no : L.lookup (bytes tr.val) = none := by rw [lookup_eq, List.getElem?_eq_none c]; rfl
    refine spec_mono (Vec.push_spec _ _ (hl.resolve_left (by rw [← hf, no]; nofun))) fun w hw => ?_
    refine ⟨L ++ [(bytes tr.val, n.val)], hw ▸ rel_concat hL rfl, ?_, fun t => ?_⟩
    · rw [List.map_append, List.nodup_append_comm]
      refine List.nodup_cons.2 ⟨fun m => ?_, nd⟩
      obtain ⟨x, m, e⟩ := List.mem_map.1 m
      exact absurd (List.findIdx_lt_length.2 ⟨x, m, decide_eq_true e⟩) (not_lt.2 c)
    · dsimp only
      rw [List.lookup_append, ← hf]
      split
      · next e => simp [e, no]
      · next e =>
        have : (t == bytes tr.val) = false := by simpa using e
        simp [List.lookup_cons, this]
omit [rime_earned.Ext] in
/-- The list is no longer than the list of keys. -/
theorem rations_le {v p} {c : Host.Caller} (hv : IsRations v c.ration) (hc : CallerOk p c) : v.val.length ≤ p.keys.length := by
  obtain ⟨L, hL, nd, hf⟩ := hv
  have : L.map (·.1) ⊆ p.keys.map (·.a.g.key) := fun t m => by
    obtain ⟨x, m, e⟩ := List.mem_map.1 m
    have lt : L.findIdx (·.1 = t) < L.length := List.findIdx_lt_length.2 ⟨x, m, decide_eq_true e⟩
    obtain ⟨_, k, hk, e⟩ := hc.2 t (by rw [← hf, lookup_eq, List.getElem?_eq_getElem lt]; rfl)
    exact List.mem_map.2 ⟨k, List.mem_of_find?_eq_some hk, e⟩
  simpa [hL.length_eq] using (List.subperm_of_subset nd this).length_le
theorem stored_spec (hy : IsHost S y h) (account filed) : y.stored account filed ⦃ r => r.map (bytes ·.val) =
    ((h.slots.filter (·.account = bytes account.val)).flatMap (·.replies)).lookup (bytes filed.val) ⦄ := by
  unfold host.Host.stored host.Host.stored_loop host.Host.stored_loop.body
  refine spec_bind (find_pos hy.slots y.slots.property (fun s => s.account = bytes account.val ∧ ∃ r ∈ s.replies, r.1 = bytes filed.val)
    (y.slots, ·) _ (by simp) _ (vec_at _) (host.holds · account filed) fun u s hu => ?_) ?_
  · unfold host.holds
    simp only [arr_eq, bind_tc_ok, hu.account]
    split
    swap; · simp_all
    refine spec_bind (reply_at_spec _ hu.replies filed) fun i hi => (spec_ok _).2 ?_
    rw [decide_eq_decide, UScalar.lt_equiv, hi, vec_len_val, hu.replies.length_eq, List.findIdx_lt_length]
    simp_all
  rintro _ ⟨a, rfl, e⟩
  have l := hy.slots.length_eq
  rw [lookup_slots, ← e]
  simp only [Std.uncurry_apply_pair]
  split
  · next c => rw [List.getElem?_eq_none (by scalar_tac)]; exact (spec_ok _).2 rfl
  next c =>
  have ha : a.val < h.slots.length := lt_of_le_of_ne (e ▸ List.findIdx_le_length) (by scalar_tac)
  have hu := (rel_get hy.slots (l ▸ ha)).replies
  have q : h.slots[a.val].account = bytes account.val ∧ ∃ r ∈ h.slots[a.val].replies, r.1 = bytes filed.val :=
    of_decide_eq_true (find_at e ha)
  rw [vec_is _ a (l ▸ ha), bind_tc_ok]
  refine spec_bind (reply_at_spec _ hu filed) fun i hi => ?_
  have hl : i.val < h.slots[a.val].replies.length := hi ▸ List.findIdx_lt_length.2 (by simpa using q.2)
  have hr := (rel_get hu (hu.length_eq ▸ hl)).2
  rw [vec_is _ i (hu.length_eq ▸ hl), bind_tc_ok, List.getElem?_eq_getElem ha, Option.bind_some, lookup_eq, ← hi,
    List.getElem?_eq_getElem hl]
  generalize (y.slots.val[a.val]'(l ▸ ha)).replies.val[i.val]'(hu.length_eq ▸ hl) = z at hr
  obtain ⟨_, z⟩ := z
  simp only [vec_clone, bind_tc_ok, Std.uncurry_apply_pair]
  exact (spec_ok _).2 (congrArg some hr)
end Refine.RimeEarned.Hosting
