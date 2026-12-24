import Refine.RimeEarned.Proof.Host.Calls
import Refine.RimeEarned.Proof.HostDuties.Cases
/-! # Requests -/
noncomputable section
namespace Refine.RimeEarned.Hosting
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned ControlFlow
open Fips204 (Bytes)
open List (Forall₂)
open Aeneas.Std.alloc.vec (Vec)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable [rime_earned.Ext] {φ : Fns} {S : States} {y : host.Host} {h : Host}
/-- The move stands for the step on the state u. -/
inductive IsMoved (S : States) (u : host.State) : host.Moved → Step Host.State → Prop
  | on {v r x b} : IsState S v x → Same r b → IsMoved S u (.On v r) (.next x b)
  | stranger : IsMoved S u (.Stays u (.Err .Refused)) .stranger
  | wait {r b} : Same r b → IsMoved S u (.Stays u (.Ok r)) (.wait b)
  | ended (e) : IsMoved S u (.Ended e) (.ended (why e))
theorem moved_spec {N σ β : Type} {i : host.Filed N} {j : host.Filed σ} {f : N → host.State} {g : σ → host.State}
    (hi : ∀ x, i.state x = ok (f x)) (hj : ∀ x, j.state x = ok (g x)) {P : N → β → Prop} {F : β → Host.State}
    (hP : ∀ x d, P x d → IsState S (f x) (F d)) {u r s} (e : Ends P u r s) : host.moved i j r ⦃ (IsMoved S (g u) · (s.map F)) ⦄ := by
  unfold host.moved
  rcases r with ⟨x, v⟩ | (u' | ⟨u', v⟩ | w) <;> cases s <;> try exact e.elim
  all_goals simp only [hi, hj, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · exact .on (hP _ _ e.1) e.2
  · cases e; exact .stranger
  · obtain ⟨rfl, e⟩ := e; exact .wait e
  · cases e; exact .ended _
theorem row_ok (x : group.Group) : group.Group.impl.row x = ok x.row := rfl
theorem approved_set_spec (T : Tied φ S) (hy : IsHost S y h) (gid) (b : Slice U8) : y.approved_set gid b ⦃ r => r.map (·.val) =
    ((h.row (bytes gid.val)).bind (setNamed · (bytes b.val))).filter fun x => (bytes gid.val, x) ∈ h.sets ⦄ := by
  unfold host.Host.approved_set Host.row
  rcases group_spec T hy.proc gid with ⟨e1, e2⟩ | ⟨x, k, e1, e2, hx⟩ <;>
    simp only [e1, e2, bind_tc_ok, branch_none, branch_some, from_residual_eq, row_ok, Option.map_some, Option.bind_some]
  · exact (spec_ok _).2 rfl
  refine spec_bind (T.file.set _ _ b hx.row) fun r hr => ?_
  rw [← hr]
  cases r <;> simp only [bind_tc_ok, branch_none, branch_some, from_residual_eq]
  · exact (spec_ok _).2 rfl
  refine spec_bind (has_set_spec hy gid _) fun c hc => ?_
  rw [Option.map_some, Option.filter_some, ← hc]
  split <;> exact (spec_ok _).2 rfl
theorem named_file_spec (T : Tied φ S) (hy : IsHost S y h) {a : Usize} (ha : a.val < y.callers.val.length) (gid) (b : Slice U8) :
    y.named_file a gid b ⦃ r => let o := (fileNamed (bytes b.val)).bind (h.file a.val (bytes gid.val))
      (r = none ∧ o = none) ∨ ∃ i : Usize, r = some i ∧ ∃ hi : i.val < h.callers[a.val]!.files.length,
        o = some h.callers[a.val]!.files[i.val] ⦄ := by
  unfold host.Host.named_file
  refine spec_bind (T.file.named b) fun r hr => ?_
  rw [← hr]
  cases r <;> simp only [bind_tc_ok, branch_none, branch_some, from_residual_eq]
  · exact (spec_ok _).2 (.inl ⟨rfl, rfl⟩)
  refine spec_bind (file_spec T hy ha gid _) ?_
  rintro _ (⟨i, rfl, e⟩ | ⟨rfl, e⟩)
  · exact (spec_ok _).2 (.inr ⟨i, rfl, (find_get e).1, (find_get e).2.1⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, find_none e⟩)
theorem approved_message_spec (T : Tied φ S) (hy : IsHost S y h) (gid) (b : Slice U8) : y.approved_message gid b ⦃ r =>
    let o := ((h.row (bytes gid.val)).bind (messageNamed · (bytes b.val))).filter fun x => (bytes gid.val, x) ∈ h.messages
    (r = none ∧ o = none) ∨ ∃ (i : Usize) (x : Bytes × Bytes), r = some i ∧ h.messages[i.val]? = some (bytes gid.val, x) ∧ o = some x ⦄ := by
  unfold host.Host.approved_message Host.row
  rcases group_spec T hy.proc gid with ⟨e1, e2⟩ | ⟨x, k, e1, e2, hx⟩ <;>
    simp only [e1, e2, bind_tc_ok, branch_none, branch_some, from_residual_eq, row_ok, Option.map_some, Option.bind_some]
  · exact (spec_ok _).2 (.inl ⟨rfl, rfl⟩)
  refine spec_bind (T.file.message _ _ b hx.row) fun r hr => ?_
  rw [← hr]
  rcases r with _ | ⟨v, w⟩ <;> simp only [bind_tc_ok, branch_none, branch_some, from_residual_eq, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 (.inl ⟨rfl, rfl⟩)
  refine spec_bind (approval_spec hy gid _ _) fun i hi => spec_bind (found_spec hi (by simpa using hy.messages.length_eq)) ?_
  simp only [deref_val, Option.map_some, Option.filter_some]
  rintro _ (⟨i, rfl, e⟩ | ⟨rfl, e⟩)
  · obtain ⟨hi, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    have q := of_decide_eq_true q
    exact (spec_ok _).2 (.inr ⟨i, _, rfl, by rw [List.getElem?_eq_getElem hi, q], if_pos (decide_eq_true (q ▸ List.getElem_mem hi))⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, if_neg fun c => by simpa using List.findIdx?_eq_none_iff.1 e _ (of_decide_eq_true c)⟩)
theorem step_spec (T : Tied φ S) (hy : IsHost S y h) {a : Usize} (ha : a.val < y.callers.val.length)
    (hc : FilesOk h.proc h.callers[a.val]!) (gid) {u x} (hu : IsState S u x)
    (hx : ∀ n ∈ owner x, ∃ k ∈ h.proc.key n.gid, k.a.g.ρ = n.ρ) (b : Slice U8) (hb : b.length < 2 ^ 31) :
    y.step a gid u b ⦃ m y' => let s := h.step φ h.callers[a.val]!.account (bytes gid.val) a.val (bytes b.val) x
      IsMoved S u m s.1 ∧ ∃ q, S.proc q s.2 ∧ y' = { y with process := q } ⦄ := by
  have c := rel_get! hy.callers ha
  have P := T.party _ _ hy.proc y.callers.val[a.val].account
  have fit (n) (e : owner x = some n) : Fit h.proc n := fun k hk _ => by
    obtain ⟨k', hk', e⟩ := hx n e
    cases Option.mem_unique hk hk'; exact e
  unfold host.Host.step
  rw [vec_is _ a ha, bind_tc_ok, ← c.account]
  cases hu with
  | @committed u d hu =>
    simp only [host.Host.open, Host.step]
    refine spec_bind (approved_set_spec T hy gid b) fun s hs => spec_bind (named_file_spec T hy ha gid b) fun f hf => ?_
    rw [← hs]
    rcases s with _ | s
    · exact (spec_ok _).2 ⟨.stranger, _, hy.proc, rfl⟩
    rcases hf with ⟨rfl, e⟩ | ⟨i, rfl, hi, e⟩
    · rw [e]; exact (spec_ok _).2 ⟨.stranger, _, hy.proc, rfl⟩
    have hi' : i.val < y.callers.val[a.val].files.val.length := c.files.length_eq ▸ hi
    simp only [e, vec_is _ a ha, vec_is _ i hi', bind_tc_ok, Option.map_some]
    refine spec_bind (P.open u d _ _ s b hu (rel_get c.files hi') (fit _ rfl)) fun ⟨r, q⟩ ⟨h1, h2⟩ => ?_
    exact spec_bind (moved_spec (f := .Opened) (F := .opened) (P := S.opened) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .opened) h1) fun m hm =>
      (spec_ok _).2 ⟨hm, q, h2, rfl⟩
  | @opened u d hu =>
    simp only [Host.step, Host.file]
    refine spec_bind (T.ends.opened u d hu).2 fun fd hfd => spec_bind (file_spec T hy ha gid fd) ?_
    rw [hfd]
    rintro _ (⟨i, rfl, e⟩ | ⟨rfl, e⟩); swap
    · rw [find_none e]; exact (spec_ok _).2 ⟨.ended _, _, hy.proc, rfl⟩
    obtain ⟨hi, e, -⟩ := find_get e
    have hi' : i.val < y.callers.val[a.val].files.val.length := c.files.length_eq ▸ hi
    simp only [e, vec_is _ i hi', bind_tc_ok, Option.elim_some]
    refine spec_bind (P.refine u d _ _ b hu (rel_get c.files hi') (fit _ rfl) fun e' => ?_) fun r h1 => ?_
    · obtain ⟨k, hk, e1⟩ := hc _ (List.getElem_mem hi)
      obtain ⟨k', hk', e2⟩ := hx _ rfl
      cases Option.mem_unique (e' ▸ hk) hk'
      rw [e1, e2]
    exact spec_bind (moved_spec (f := .Refined) (F := .refined) (P := S.refined) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .refined) h1) fun m hm =>
      (spec_ok _).2 ⟨hm, _, hy.proc, rfl⟩
  | @refined u d hu =>
    simp only [host.Host.reveal, Host.step, bind_assoc]
    refine spec_bind (approved_message_spec T hy gid b) ?_
    rintro _ (⟨rfl, e⟩ | ⟨i, z, rfl, e', e⟩) <;> rw [e]
    · simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨.ended _, _, hy.proc, rfl⟩
    obtain ⟨hi, e'⟩ := List.getElem?_eq_some_iff.1 e'
    have hi' : i.val < y.messages.val.length := hy.messages.length_eq ▸ hi
    have m := rel_get hy.messages hi'
    simp only [vec_is _ i hi', bind_tc_ok, Option.elim_some]
    generalize y.messages.val[i.val] = t at m
    obtain ⟨g, v, w⟩ := t
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (e'.symm.trans m)
    simp only [Std.uncurry_apply_pair, bind_assoc, e1]
    refine spec_bind (P.reveal u d g v.deref w.deref b hu (fit _ rfl) hb) fun r h1 => ?_
    rw [deref_val, deref_val] at h1
    exact spec_bind (moved_spec (f := .Revealed) (F := .revealed) (P := S.revealed) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .revealed) h1) fun m hm =>
      (spec_ok _).2 ⟨hm, _, hy.proc, rfl⟩
  | @revealed u d hu =>
    refine spec_bind (P.sign u d b hu (fit _ rfl)) fun r h1 => ?_
    exact spec_bind (moved_spec (f := .Flagged) (F := .flagged) (P := S.flagged) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .flagged) h1) fun m hm =>
      (spec_ok _).2 ⟨hm, _, hy.proc, rfl⟩
  | @flagged u d hu =>
    refine spec_bind (P.respond u d b hu (fit _ rfl) hb) fun ⟨r, q⟩ ⟨h1, h2⟩ => ?_
    exact spec_bind (moved_spec (f := .Flagged) (F := .flagged) (P := S.flagged) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .flagged) h1) fun m hm =>
      (spec_ok _).2 ⟨hm, q, h2, rfl⟩
  | ended => exact (spec_ok _).2 ⟨.ended _, _, hy.proc, rfl⟩
omit [rime_earned.Ext] in
theorem named_length {ρ : Row} {b c m : Bytes} (e : messageNamed ρ b = some (c, m)) : c.length + m.length ≤ b.length := by
  unfold messageNamed at e
  split at e
  · cases e
  obtain ⟨live, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e <;> cases e
  simp only [Fips204.part, List.length_take, List.length_drop]
  omega
theorem note_spec (T : Tied φ S) {p} (hp : S.proc y.process p) (hk : p.keys = h.proc.keys) {i : Usize} (hi : i.val < y.slots.val.length) {s}
    (hu : IsSlot S y.slots.val[i.val] s) (step : U8) (b : Slice U8) (hb : b.length < 2 ^ 31) :
    y.note i step b ⦃ y' => ∃ v u, y' = { y with slots := v } ∧ v.val = y.slots.val.set i.val u ∧
      IsSlot S u (h.note φ step.val (bytes b.val) s) ⦄ := by
  obtain ⟨-, e2, -, e4, -⟩ := steps
  obtain ⟨back, e5, e6⟩ := vec_mut y.slots i hi
  unfold host.Host.note Host.note Host.row
  rw [vec_is _ i hi, bind_tc_ok, ← key_eq hk, ← hu.gid]
  rcases group_spec T hp y.slots.val[i.val].gid with ⟨e1, e3⟩ | ⟨x, k, e1, e3, hx⟩ <;>
    simp only [e1, e3, bind_tc_ok, row_ok, Option.map_some, Option.elim_some, UScalar.eq_equiv, e2, e4, e5, Std.uncurry_apply_pair, lift]
  · exact (spec_ok _).2 ⟨_, _, rfl, (List.set_getElem_self hi).symm, hu⟩
  split
  · refine spec_bind (T.file.set _ _ b hx.row) fun r hr => (spec_ok _).2 ⟨_, _, rfl, e6 _, { hu with gid := rfl, set := ?_ }⟩
    rw [← hr]; cases r <;> rfl
  split; swap
  · exact (spec_ok _).2 ⟨_, _, rfl, (List.set_getElem_self hi).symm, hu⟩
  unfold host.message_bound
  simp only [bind_assoc]
  refine spec_bind (T.file.message _ _ b hx.row) fun r hr => ?_
  rcases r with _ | ⟨v, w⟩ <;> simp only [bind_tc_ok, branch_none, branch_some, from_residual_eq, Std.uncurry_apply_pair, bind_assoc, ← hr]
  · exact (spec_ok _).2 ⟨_, _, rfl, e6 _, { hu with gid := rfl, message := rfl }⟩
  have := named_length hr.symm
  refine spec_bind (message_name_spec T.laws _ _ (by simp at this hb ⊢; omega)) fun n hn =>
    (spec_ok _).2 ⟨_, _, rfl, e6 _, { hu with gid := rfl, message := ?_ }⟩
  simpa using hn
theorem end_spec (T : Tied φ S) (hy : IsHost S y h) (q v) : host.Host.end { y with process := q, slots := v } ⦃ (Reads S · h.end) ⦄ := by
  refine spec_bind (T.proc.new _ _) fun p hp => (spec_ok _).2 ⟨⟨?_, ?_, .nil, .nil, hy.messages, hy.sets, rfl⟩, nofun, nofun⟩
  · exact hp
  · rw [Host.end, hy.limits]; rfl
theorem put_slot (hy : Reads S y h) (i : ℕ) {q p} {v : Vec host.Slot} {u s} (hp : S.proc q p) (hk : p.keys = h.proc.keys)
    (hv : v.val = y.slots.val.set i u) (hu : IsSlot S u s) (hs : SlotOk h.proc s) :
    Reads S { y with process := q, slots := v } { h with proc := p, slots := h.slots.set i s } :=
  ⟨{ hy.1 with proc := hp, slots := hv ▸ rel_set hy.1.slots i hu }, hy.2.of (.of_eq hk)
    (fun c m => (List.mem_or_eq_of_mem_set m).imp_right fun e => by rw [e]; exact hs.grow (.of_eq hk)) fun _ => .inl⟩
theorem date_spec (s : Array U8 74#usize) : host.date s ⦃ r => r.val = RimeCapped.num (bytes s.val) 64 8 ⦄ := by
  have eS : process.SEAT = ok 74#usize := by
    have eN : process.NAMES.val = 64 := by unfold process.NAMES; rfl
    have := usize_big
    obtain ⟨r, e, h⟩ := spec_imp_exists (show process.SEAT ⦃ r => r.val = 74 ⦄ by
      unfold process.SEAT
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      omega)
    rw [e, UScalar.eq_of_val_eq (show r.val = (74#usize).val from h)]
  have ls : s.val.length = 74 := s.property
  unfold host.date
  simp only [eS, lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  rw [u64_from_le, Array.from_slice_val _ _ (by rw [h2]; simpa [hi, hj] using l1), h2, h1, hi, hj, List.slice, bytes_take, bytes_drop, Array.val_to_slice]
  rfl
theorem commit_spec (T : Tied φ S) (hy : Reads S y h) {a : Usize} (ha : a.val < y.callers.val.length) (gid fresh) (now : U64) (b : Slice U8)
    {filed} (hf : bytes filed.val = φ.H "filed" [bytes b.val]) (hl : h.slots.length < 2 ^ 30) :
    y.commit a gid fresh now b filed ⦃ r y' => Leaves (Reads S) Same r y'
      (h.commit φ h.callers[a.val]!.account (bytes gid.val) a.val (bytes fresh.val) now.val (bytes b.val)) ⦄ := by
  have c := rel_get! hy.1.callers ha
  obtain ⟨back, e5, e6⟩ := vec_mut y.callers a ha
  unfold host.Host.commit Host.commit
  rcases group_spec T hy.1.proc gid with ⟨e1, e2⟩ | ⟨x, k, e1, e2, hx⟩ <;>
    simp only [e1, e2, vec_is _ a ha, bind_tc_ok, or_none, or_some, try_ok, try_err, resid, row_ok, lift, e5, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  have eK : (UScalar.cast .U64 x.row.k).val = k.a.g.ρ.K := (usize_cast_u64 _).trans hx.row.k
  have eL : h.limits.sessions = y.limits.sessions.val := by rw [hy.1.limits]
  obtain ⟨key, ek, ek'⟩ := key_of_spec hx
  rw [ek, bind_tc_ok]
  rcases ration_spec hy.1 ha key with ⟨m, e0, eR⟩ | ⟨e0, eR⟩ <;> rw [ek'] at eR <;>
    simp only [e0, try_ok, try_err, resid, bind_tc_ok]; swap
  · rw [if_pos (.inr (.inl (by rw [eR]; nofun)))]; exact (spec_ok _).2 ⟨rfl, hy⟩
  obtain ⟨seat, e3, e4⟩ := T.seat _ _ gid k hy.1.proc e2
  simp only [e3, bind_tc_ok, try_ok]
  refine spec_bind (date_spec seat) fun date hd => ?_
  rw [e4] at hd
  split
  · rw [if_pos (.inr (.inr (by scalar_tac)))]; exact (spec_ok _).2 ⟨rfl, hy⟩
  refine spec_bind (sessions_spec hy.1 _) fun n hn => ?_
  rw [c.account] at hn
  split
  · rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 ⟨rfl, hy⟩
  split
  · rw [if_pos (.inr (.inl (by rw [eR]; rintro _ ⟨⟩; scalar_tac)))]; exact (spec_ok _).2 ⟨rfl, hy⟩
  rw [if_neg (by simp only [eR, Option.mem_def, Option.some.injEq, forall_eq']; scalar_tac)]
  step as ⟨left, hleft⟩
  refine spec_bind (put_ration_spec c.ration key left (.inl (by rw [ek', eR]; rfl))) fun v hv => ?_
  rw [ek', show left.val = (h.callers[a.val]!.ration k.a.g.key).getD 0 - k.a.g.ρ.K by rw [eR, Option.getD_some]; omega] at hv
  refine spec_bind ((T.party _ _ hy.1.proc _).commit fresh b) fun ⟨r, q⟩ ⟨h1, h2⟩ => ?_
  rw [c.account] at h1 h2
  obtain ⟨k1, k2⟩ := commit_keeps (φ := φ) (p := h.proc) (account := h.callers[a.val]!.account) (b := bytes b.val) (bytes fresh.val)
  have spent := put_caller hy a.val (fun c => c.put k.a.g.key ((c.ration k.a.g.key).getD 0 - k.a.g.ρ.K))
    (e6 { y.callers.val[a.val] with rations := v }) { c with ration := hv } ((caller_get hy.2 a.val).put e2 _)
  generalize commit φ h.proc h.callers[a.val]!.account (bytes fresh.val) (bytes b.val) = z at h1 h2 k1 k2 ⊢
  obtain ⟨w | ⟨d, reply⟩, p⟩ := z <;> rcases r with ⟨u, v⟩ | e <;> try exact h1.elim
  all_goals simp only [try_ok, try_err, resid, bind_tc_ok, Std.uncurry_apply_pair, vec_clone]
  · exact (spec_ok _).2 ⟨h1, { spent.1 with proc := h2 }, spent.2.of (.of_eq k1) (fun _ => .inl) fun _ => .inl⟩
  refine spec_bind (T.ends.committed u d h1.1).1 fun cm hcm => ?_
  refine spec_bind (Vec.push_spec _ _ (small (hy.1.slots.length_eq ▸ hl))) fun s hs => (spec_ok _).2 ⟨h1.2, { spent.1 with
    proc := h2, slots := hs ▸ rel_concat hy.1.slots ⟨c.account, rfl, hcm, rfl, rfl, rfl, .committed h1.1, .cons ⟨hf, h1.2⟩ .nil⟩ }, ?_⟩
  refine spent.2.of (.of_eq k1) (fun s m => (List.mem_append.1 m).imp_right fun m => ?_) fun _ => .inl
  cases List.mem_singleton.1 m
  exact SlotOk.grow (p := h.proc) ⟨fun n e => by cases e; exact k2 d reply rfl, le_rfl⟩ (.of_eq k1)
theorem faulted_eq (e : Abort) : host.faulted (.Err e) = ok (decide (why e = .fault)) := by cases e <;> simp [host.faulted, why]
omit [rime_earned.Ext] in
theorem commit_unfaulted (h : Host) (account gid a fresh now b) : (h.commit φ account gid a fresh now b).1 ≠ .error .fault := by
  unfold Host.commit
  split
  · nofun
  split
  · nofun
  have n := Dutiful.commit_fault (φ := φ) (account := account) (fresh := fresh) (b := b) (p := h.proc)
  dsimp only
  generalize (commit φ h.proc account fresh b).1 = z at n
  rcases z with w | ⟨d, reply⟩
  · exact fun e => n (by cases e; rfl)
  · nofun
theorem request_spec (T : Tied φ S) (hy : Reads S y h) (account fresh) (now : U64) (b : Slice U8) (hl : h.slots.length < 2 ^ 30)
    (hb : b.length < 2 ^ 31) : y.request account fresh now b
      ⦃ r y' => Leaves (Reads S) Same r y' (h.request φ (bytes account.val) (bytes fresh.val) now.val (bytes b.val)) ⦄ := by
  unfold host.Host.request Host.request Host.caller
  refine spec_bind (caller_spec hy.1 account) ?_
  rintro _ (⟨a, rfl, e⟩ | ⟨rfl, e⟩) <;> rw [e] <;> simp only [try_ok, try_err, resid, bind_tc_ok]; swap
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  have ha : a.val < y.callers.val.length := hy.1.callers.length_eq ▸ (find_some e).2
  have ea : h.callers[a.val]!.account = bytes account.val := of_decide_eq_true (find_some e).1
  refine spec_bind (T.file.head b) fun o ho => ?_
  rw [← ho]
  rcases o with _ | ⟨step, cm⟩ <;> simp only [or_none, or_some, try_ok, try_err, resid, bind_tc_ok, Std.uncurry_apply_pair, lift, Option.map_some]
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  have eB : h.limits.bytes = y.limits.bytes.val := by rw [hy.1.limits]
  rw [bytes_length]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, hy⟩
  rw [if_neg (by scalar_tac)]
  refine filed_spec T.laws b hb fun filed hf => spec_bind (stored_spec hy.1 account filed) fun o ho => ?_
  rw [← hf, ← ho]
  rcases o with _ | reply; swap
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  simp only [Option.map_none, UScalar.eq_equiv, steps.1]
  split
  · refine spec_bind (ea ▸ commit_spec T hy ha cm fresh now b hf hl) fun ⟨r, y1⟩ q => ?_
    have no : host.faulted r = ok false := by
      cases r with
      | Ok v => rfl
      | Err e =>
        rw [faulted_eq, decide_eq_false fun k => ?_]
        have g := q.1
        have n := commit_unfaulted (φ := φ) h (bytes account.val) (bytes cm.val) a.val (bytes fresh.val) now.val (bytes b.val)
        generalize (h.commit φ (bytes account.val) (bytes cm.val) a.val (bytes fresh.val) now.val (bytes b.val)).1 = z at g n
        cases z with
        | ok _ => exact g
        | error w => exact n (by rw [← (g : why e = w), k])
    simp only [Std.uncurry_apply_pair, no, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 q
  refine spec_bind (waiting_spec hy.1 account cm step) ?_
  rintro _ (⟨i, rfl, e'⟩ | ⟨rfl, e'⟩) <;> rw [e'] <;> simp only [try_ok, try_err, resid, bind_tc_ok]; swap
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  have hi : i.val < y.slots.val.length := hy.1.slots.length_eq ▸ (find_some e').2
  have hu := rel_get! hy.1.slots hi
  have hs := slot_get hy.2 i.val
  obtain ⟨back, e1, e2⟩ := vec_mut y.slots i hi
  simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, core.mem.replace, Option.elim_some]
  generalize hw : back _ = w
  have e3 := hw ▸ e2 _
  have hi' : i.val < w.val.length := by rw [e3, List.length_set]; exact hi
  have e4 : w.val[i.val] = { y.slots.val[i.val] with state := .Ended } := by simp only [e3, List.getElem_set_self]
  rw [vec_is w i hi', bind_tc_ok, e4]
  have hy' : IsHost S { y with slots := w } { h with slots := h.slots.set i.val { h.slots[i.val]! with state := .ended } } :=
    { hy.1 with slots := e3 ▸ rel_set hy.1.slots _ { hu with state := .ended } }
  refine spec_bind (step_spec T hy' ha (caller_get hy.2 a.val).1 _ hu.state hs.1 b hb) fun ⟨m, y1⟩ ⟨h1, q, h2, e5⟩ => ?_
  subst e5
  have same (L) : Host.step φ { h with slots := L } h.callers[a.val]!.account (bytes y.slots.val[i.val].gid.val) a.val (bytes b.val)
      h.slots[i.val]!.state = h.step φ (bytes account.val) h.slots[i.val]!.gid a.val (bytes b.val) h.slots[i.val]!.state := by
    rw [ea, hu.gid]; cases h.slots[i.val]!.state <;> rfl
  simp only [same] at h1 h2
  obtain ⟨k1, k2⟩ := step_keeps (φ := φ) (h := h) (account := bytes account.val) (gid := h.slots[i.val]!.gid) (b := bytes b.val) a.val
    h.slots[i.val]!.state
  unfold Host.advance
  dsimp only
  generalize h.step φ (bytes account.val) h.slots[i.val]!.gid a.val (bytes b.val) h.slots[i.val]!.state = z at h1 h2 k1 k2 ⊢
  obtain ⟨z, p⟩ := z
  obtain ⟨back1, e6, e7⟩ := vec_mut w i hi'
  have put (x) : (back1 x).val = y.slots.val.set i.val x := by rw [e7, e3, List.set_set]
  cases h1 with
  | stranger =>
    simp only [bind_tc_ok, Std.uncurry_apply_pair, e6, e4, host.faulted, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨rfl, put_slot hy _ h2 k1 (put _) hu hs⟩
  | wait hr =>
    simp only [bind_tc_ok, Std.uncurry_apply_pair, e6, e4, host.faulted, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨hr, put_slot hy _ h2 k1 (put _) hu hs⟩
  | ended e =>
    simp only [bind_tc_ok, Std.uncurry_apply_pair, e6, e4, faulted_eq, decide_eq_true_eq]
    split
    · exact spec_bind (end_spec T hy.1 _ _) fun y' hy' => (spec_ok _).2 ⟨rfl, hy'⟩
    · exact (spec_ok _).2 ⟨rfl, put_slot hy _ h2 k1 (put _) { hu with state := .ended } ⟨nofun, hs.2.trans (room_le _)⟩⟩
  | @on v r x reply hv hr =>
    obtain ⟨k2, k3⟩ := k2 x reply rfl
    have l := hu.replies.length_eq
    have := hs.2.trans (room_le _)
    simp only [bind_tc_ok, Std.uncurry_apply_pair, e6, e4, vec_clone, bind_assoc]
    refine spec_bind (Vec.push_spec _ _ (small (by omega))) fun rs hrs => ?_
    generalize hw1 : back1 _ = w1
    have e8 := hw1 ▸ put _
    have hi1 : i.val < w1.val.length := by rw [e8, List.length_set]; exact hi
    obtain ⟨back2, e9, e10⟩ := vec_mut w1 i hi1
    simp only [e9, bind_tc_ok, Std.uncurry_apply_pair, e8, List.getElem_set_self]
    rw [bind_assoc]
    generalize hw2 : back2 _ = w2
    have e11 := hw2 ▸ (e10 _).trans ((congrArg (List.set · _ _) e8).trans (List.set_set ..))
    have hi2 : i.val < w2.val.length := by rw [e11, List.length_set]; exact hi
    refine spec_bind (note_spec (y := { y with process := q, slots := w2 }) (h := h) T h2 k1 hi2
      (s := { h.slots[i.val]! with state := .ended, touched := now.val, replies := h.slots[i.val]!.replies ++ [(bytes filed.val, reply)] })
      ?_ step b hb) ?_
    · simp only [e11, List.getElem_set_self]
      exact { hu with state := .ended, touched := rfl, replies := hrs ▸ rel_concat hu.replies ⟨rfl, hr⟩ }
    rintro _ ⟨w3, u, rfl, e12, hu'⟩
    have hi3 : i.val < w3.val.length := by rw [e12, List.length_set]; exact hi2
    obtain ⟨back3, e13, e14⟩ := vec_mut w3 i hi3
    simp only [e13, bind_tc_ok, Std.uncurry_apply_pair, e12, List.getElem_set_self, host.faulted, Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ⟨hr, put_slot hy _ h2 k1 ((e14 _).trans (by rw [e12, e11, List.set_set, List.set_set])) ?_
      ⟨k2 ▸ hs.1, by simp only [List.length_append, List.length_singleton]; have := hs.2; omega⟩⟩
    have : ∀ s : Host.Slot, ∀ z t r, h.note φ step.val (bytes b.val) { s with state := z, touched := t, replies := r } =
        { h.note φ step.val (bytes b.val) s with state := z, touched := t, replies := r } := fun s z t r => by
      unfold Host.note
      cases h.row s.gid
      · rfl
      · simp only [Option.elim_some]; split_ifs <;> rfl
    rw [this] at hu'
    exact { hu' with state := hv, replies := hf ▸ hu'.replies }
end Refine.RimeEarned.Hosting
