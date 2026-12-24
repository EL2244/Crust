import Refine.RimeEarned.Proof.Host.Rel
/-! # The calls of the host that serve no request -/
noncomputable section
namespace Refine.RimeEarned.Hosting
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned ControlFlow
open Fips204 (Bytes)
open List (Forall₂)
open Aeneas.Std.alloc.vec (Vec)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {S : States} {y : host.Host} {h : Host}
/-- y stands for h, which keeps its order. -/
def Reads (S : States) (y : host.Host) (h : Host) : Prop := IsHost S y h ∧ Sound h
omit [rime_earned.Ext] in section
variable {α β : Type}
theorem try_ok (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : Res α) = ok (.Continue x) := rfl
theorem try_err (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
theorem resid (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem or_some (x : α) (e : Abort) : core.option.Option.ok_or (some x) e = ok (.Ok x) := rfl
theorem or_none (e : Abort) : core.option.Option.ok_or (none : Option α) e = ok (.Err e) := rfl
theorem ok_bind (x : α) (f : α → Except Why β) : (Except.ok x >>= f) = f x := rfl
theorem err_bind (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem small {l : List α} (h : l.length < 2 ^ 30) : l.length < Usize.max := by have := @usize_big; omega
theorem mem_modify {L : List Host.Caller} {a f c} (m : c ∈ L.modify a f) : c ∈ L ∨ c = f L[a]! :=
  List.mem_or_eq_of_mem_set (modify_eq L a f ▸ m)
end
theorem group_spec (T : Tied φ S) {q p} (hp : S.proc q p) (gid) :
    (process.Process.group q gid = ok none ∧ p.key (bytes gid.val) = none) ∨
      ∃ x k, process.Process.group q gid = ok (some x) ∧ p.key (bytes gid.val) = some k ∧ IsGroup x k.a.g := by
  obtain ⟨o, e, r⟩ := spec_imp_exists (T.proc.shows _ _ gid hp).2.1
  rw [e]
  cases k : p.key (bytes gid.val) <;> rw [k] at r <;> cases r
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, ‹_›⟩]
theorem ration_spec (hy : IsHost S y h) {a : Usize} (ha : a.val < y.callers.val.length) (tr) :
    (∃ n : U64, y.ration a tr = ok (.Ok n) ∧ h.callers[a.val]!.ration (bytes tr.val) = some n.val) ∨
      y.ration a tr = ok (.Err .Refused) ∧ h.callers[a.val]!.ration (bytes tr.val) = none := by
  obtain ⟨L, hL, -, hf⟩ := (rel_get! hy.callers ha).ration
  obtain ⟨i, e, hi⟩ := spec_imp_exists (ration_at_spec _ hL tr)
  have l := hL.length_eq
  unfold host.Host.ration host.found
  simp only [vec_is _ a ha, bind_tc_ok, e, ← hf, lookup_eq, ← hi]
  split
  · next c =>
    have c : i.val < y.callers.val[a.val].rations.val.length := by scalar_tac
    have r := rel_get hL c
    simp only [try_ok, bind_tc_ok, vec_is _ i c, List.getElem?_eq_getElem (l ▸ c)]
    rw [r]
    exact .inl ⟨_, rfl, rfl⟩
  · next c =>
    simp only [try_err, resid, bind_tc_ok]
    exact .inr ⟨trivial, by rw [List.getElem?_eq_none (by scalar_tac)]; rfl⟩
theorem put_caller (hy : Reads S y h) (a : ℕ) {v : Vec host.Caller} {u} (f : Host.Caller → Host.Caller)
    (hv : v.val = y.callers.val.set a u) (hu : IsCaller S u (f h.callers[a]!)) (hk : CallerOk h.proc (f h.callers[a]!)) :
    Reads S { y with callers := v } { h with callers := h.callers.modify a f } :=
  ⟨{ hy.1 with callers := by rw [hv, modify_eq]; exact rel_set hy.1.callers a hu },
    hy.2.of (.of_eq rfl) (fun _ => .inl) fun c m => (mem_modify m).imp_right fun e => by rw [e]; exact hk⟩

theorem new_spec (T : Tied φ S) (machine label) (l : host.Limits) : host.Host.new machine label l
    ⦃ (Reads S · (.new (bytes machine.val) (bytes label.val) ⟨l.accounts.val, l.sessions.val, l.files.val, l.bytes.val⟩)) ⦄ :=
  spec_bind (T.proc.new machine label) fun _ hp => (spec_ok _).2 ⟨⟨hp, rfl, .nil, .nil, .nil, .nil, rfl⟩, nofun, nofun⟩
theorem sessions_spec (hy : IsHost S y h) (account) : y.sessions account ⦃ (·.val = h.sessions (bytes account.val)) ⦄ := by
  have l := hy.slots.length_eq
  have := y.slots.property
  unfold host.Host.sessions host.Host.sessions_loop Host.sessions
  refine index_loop _ (fun k (n : Usize) => n.val = (h.slots.take k).countP (·.account = bytes account.val) ∧ n.val ≤ k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    have hi : i.val < y.slots.val.length := by simpa using hi
    simp only [host.Host.sessions_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_is _ i hi, arr_eq, (rel_get hy.slots hi).account]
    rw [List.take_add_one, List.getElem?_eq_getElem (l ▸ hi), List.countP_append, ← h1]
    split
    · next c =>
      step as ⟨m, hm⟩
      exact ⟨m, rfl, by simp [c, hm], by omega⟩
    · next c => exact (spec_ok _).2 ⟨n, rfl, by simp [c], by omega⟩
  · rintro it it' n e ⟨h1, -⟩
    simp only [host.Host.sessions_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨n, rfl, by simpa [l] using h1⟩
theorem take_up_spec (T : Tied φ S) (hy : Reads S y h) {x a} (date : U64) (hx : IsSigner x a) (hk : h.proc.keys.length < 2 ^ 30) :
    y.take_up x date ⦃ b y' => b = (h.takeUp a date.val).1 ∧ Reads S y' (h.takeUp a date.val).2 ⦄ := by
  unfold host.Host.take_up Host.takeUp
  rw [hy.1.ended]
  split
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  refine spec_bind (T.proc.takeUp _ _ x a date hy.1.proc hx hk) fun ⟨b, p⟩ ⟨e, hp⟩ => (spec_ok _).2 ⟨e, ?_, ?_⟩
  · exact { hy.1 with proc := hp, ended := rfl }
  · exact hy.2.of (grows_takeUp _ _) (fun _ => .inl) fun _ => .inl
theorem admit_spec (T : Tied φ S) (hy : Reads S y h) (account) (hk : h.proc.accounts.length < 2 ^ 30) :
    y.admit account ⦃ r y' => Leaves (Reads S) (· = ·) r y' (h.admit (bytes account.val)) ⦄ := by
  unfold host.Host.admit Host.admit Host.caller
  refine spec_bind (caller_spec hy.1 account) ?_
  rintro _ (⟨a, rfl, e⟩ | ⟨rfl, e⟩) <;> rw [e, core.result.Result.is_ok, bind_tc_ok]
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  have l := hy.1.callers.length_eq
  have e' : h.limits.accounts = y.limits.accounts.val := by rw [hy.1.limits]
  simp only [Bool.false_eq_true, if_false, Option.isSome_none]
  split
  · rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, hy⟩
  rw [need_pos (by scalar_tac)]
  refine spec_bind (Vec.push_spec _ _ (by scalar_tac)) fun v hv => spec_bind (T.proc.admit _ _ account hy.1.proc hk) fun p hp =>
    (spec_ok _).2 ⟨trivial, { hy.1 with proc := hp, callers := hv ▸ rel_concat hy.1.callers ⟨rfl, ⟨[], .nil, .nil, fun _ => rfl⟩, .nil⟩ }, ?_⟩
  refine hy.2.of (.of_eq (keys_admit _)) (fun _ => .inl) fun c m => (List.mem_append.1 m).imp_right fun m => ?_
  cases List.mem_singleton.1 m
  exact ⟨nofun, nofun⟩
theorem grant_spec (T : Tied φ S) (hy : Reads S y h) (account gid) (n : U64) (hk : h.proc.keys.length < 2 ^ 30) :
    y.grant account gid n ⦃ r y' => Leaves (Reads S) (· = ·) r y' (h.grant (bytes account.val) (bytes gid.val) n.val) ⦄ := by
  unfold host.Host.grant Host.grant Host.caller
  refine spec_bind (caller_spec hy.1 account) ?_
  rintro _ (⟨a, rfl, e⟩ | ⟨rfl, e⟩) <;> rw [e]; swap
  · simp only [try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  have ha : a.val < y.callers.val.length := hy.1.callers.length_eq ▸ (find_some e).2
  obtain ⟨back, e1, e2⟩ := vec_mut y.callers a ha
  have c := rel_get! hy.1.callers ha
  have hs := caller_get hy.2 a.val
  simp only [try_ok, bind_tc_ok, must_some, ok_bind]
  rcases group_spec T hy.1.proc gid with ⟨e3, e4⟩ | ⟨x, k, e3, e4, hx⟩ <;> rw [e3, e4]
  · simp only [or_none, try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  obtain ⟨key, e5, e6⟩ := key_of_spec hx
  simp only [or_some, try_ok, bind_tc_ok, must_some, ok_bind, e1, e5, Std.uncurry_apply_pair]
  have := rations_le c.ration hs
  refine spec_bind (put_ration_spec c.ration key n (.inr (small (by omega)))) fun v hv => ?_
  rw [e6] at hv
  exact (spec_ok _).2 ⟨trivial, put_caller hy a.val _ (e2 _) { c with ration := hv } (hs.put e4 _)⟩
theorem install_spec (T : Tied φ S) (hy : Reads S y h) (account gid) (b : Slice U8) : y.install account gid b
    ⦃ r y' => Leaves (Reads S) (bytes ·.val = ·) r y' (h.install φ (bytes account.val) (bytes gid.val) (bytes b.val)) ⦄ := by
  unfold host.Host.install Host.install Host.caller
  refine spec_bind (caller_spec hy.1 account) ?_
  rintro _ (⟨a, rfl, e⟩ | ⟨rfl, e⟩) <;> rw [e]; swap
  · simp only [try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  have ha : a.val < y.callers.val.length := hy.1.callers.length_eq ▸ (find_some e).2
  simp only [try_ok, bind_tc_ok, must_some, ok_bind]
  rcases group_spec T hy.1.proc gid with ⟨e1, e2⟩ | ⟨x, k, e1, e2, hx⟩ <;> rw [e1, e2]
  · simp only [or_none, try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  simp only [or_some, try_ok, bind_tc_ok, must_some, ok_bind]
  obtain ⟨key, ek, ek'⟩ := key_of_spec hx
  rw [ek, bind_tc_ok]
  rcases ration_spec hy.1 ha key with ⟨n, e0, e0'⟩ | ⟨e0, e0'⟩ <;> rw [e0, ← ek', e0']; swap
  · rw [need_neg nofun]
    simp only [try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  rw [need_pos (Option.isSome_some ..)]
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (T.file.install x _ b hx) fun r hr => ?_
  cases hF : install φ k.a.g (bytes b.val) <;> rw [hF] at hr <;> cases r <;> try exact hr.elim
  · simp only [try_err, resid, bind_tc_ok]
    exact (spec_ok _).2 ⟨hr, hy⟩
  next F f =>
  have hk : ∃ k ∈ h.proc.key F.gid, F.k = k.a.g.ρ.k := by
    obtain ⟨_, -, hF⟩ := bind_ok hF
    cases hF
    exact ⟨k, by show h.proc.key k.a.g.gid = _; rw [key_gid e2, e2], rfl⟩
  simp only [try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (T.file.names f F hr).1 fun fd hfd => spec_bind (file_spec T hy.1 ha gid fd) ?_
  rw [hfd]
  unfold Host.file
  rintro _ (⟨i, rfl, e3⟩ | ⟨rfl, e3⟩)
  · rw [(find_get e3).2.1, core.result.Result.is_err, bind_tc_ok]; exact (spec_ok _).2 ⟨hfd, hy⟩
  have hc := rel_get! hy.1.callers ha
  have l := hc.files.length_eq
  have hs := caller_get hy.2 a.val
  obtain ⟨back, e4, e5⟩ := vec_mut y.callers a ha
  rw [find_none e3]
  simp only [core.result.Result.is_err, bind_tc_ok, if_true, vec_is _ a ha, Option.isSome_none, Bool.false_eq_true, if_false, hy.1.limits,
    e4, Std.uncurry_apply_pair]
  have last {E : List File} (hE : ∀ G ∈ E, G ∈ h.callers[a.val]!.files) : CallerOk h.proc { h.callers[a.val]! with files := E ++ [F] } :=
    ⟨fun G m => (List.mem_append.1 m).elim (fun m => hs.1 G (hE G m)) fun m => List.mem_singleton.1 m ▸ hk, hs.2⟩
  split; swap
  · next c =>
    have c : ¬ y.limits.files.val ≤ h.callers[a.val]!.files.length := by scalar_tac
    rw [need_pos fun z => absurd z c, if_neg c, ← hy.1.limits]
    refine spec_bind (Vec.push_spec _ _ (by scalar_tac)) fun v hv => (spec_ok _).2 ⟨hfd, ?_⟩
    exact put_caller hy a.val _ (e5 _) { hc with files := hv ▸ rel_concat hc.files hr } (last fun _ => id)
  next c =>
  have c : y.limits.files.val ≤ h.callers[a.val]!.files.length := by scalar_tac
  rw [if_pos c, List.eraseP_eq_eraseIdx, ← hy.1.limits]
  refine spec_bind (free_spec T hy.1 account _ (rel_deref hc.files)) ?_
  rintro _ (⟨i, rfl, e6⟩ | ⟨rfl, e6⟩); swap
  · rw [need_neg fun z => ?_]
    · simp only [try_err, resid, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, hy⟩
    obtain ⟨E, m, z⟩ := z c
    simpa [z] using List.findIdx?_eq_none_iff.1 e6 E m
  obtain ⟨hi, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e6
  rw [need_pos fun _ => ⟨_, List.getElem_mem hi, by simpa using q⟩, e6]
  simp only [try_ok, bind_tc_ok, alloc.vec.Vec.remove, List.getElem?_eq_getElem (l ▸ hi), Std.uncurry_apply_pair]
  generalize hw : back _ = w
  have e7 := hw ▸ e5 _
  obtain ⟨back', e8, e9⟩ := vec_mut w a (by rw [e7, List.length_set]; exact ha)
  have := y.callers.val[a.val].files.property
  simp only [e8, bind_tc_ok, Std.uncurry_apply_pair, e7, List.getElem_set_self]
  refine spec_bind (Vec.push_spec _ _ (by simp [List.length_eraseIdx, l ▸ hi]; omega)) fun v hv => (spec_ok _).2 ⟨hfd, ?_⟩
  refine put_caller hy a.val _ (u := { y.callers.val[a.val] with files := v }) ((e9 _).trans (by rw [e7, List.set_set]))
    { hc with files := ?_ } (last fun _ => List.mem_of_mem_eraseIdx)
  rw [hv]
  exact rel_concat (by simpa using rel_erase hc.files i.val) hr

/-! ## Approvals, and calls that drop sessions -/
theorem approve_message_spec (hy : Reads S y h) (gid) (ctx msg : Slice U8) (hl : h.messages.length < 2 ^ 30) :
    y.approve_message gid ctx msg ⦃ (Reads S · (h.approveMessage (bytes gid.val) (bytes ctx.val) (bytes msg.val))) ⦄ := by
  unfold host.Host.approve_message
  simp only [to_vec_eq, bind_tc_ok]
  exact spec_bind (Vec.push_spec _ _ (small (hy.1.messages.length_eq ▸ hl))) fun v hv =>
    (spec_ok _).2 ⟨{ hy.1 with messages := hv ▸ rel_concat hy.1.messages rfl }, hy.2⟩
theorem approve_set_spec (hy : Reads S y h) (gid) (set : U64) (hl : h.sets.length < 2 ^ 30) :
    y.approve_set gid set ⦃ (Reads S · (h.approveSet (bytes gid.val) set.val)) ⦄ := by
  unfold host.Host.approve_set Host.approveSet
  refine spec_bind (has_set_spec hy.1 gid set) fun b hb => ?_
  subst hb
  split
  · next c => rw [if_pos (by simpa using c)]; exact (spec_ok _).2 hy
  · next c =>
    rw [if_neg (by simpa using c)]
    exact spec_bind (Vec.push_spec _ _ (small (hy.1.sets.length_eq ▸ hl))) fun v hv =>
      (spec_ok _).2 ⟨{ hy.1 with sets := hv ▸ rel_concat hy.1.sets rfl }, hy.2⟩
theorem drop_slots_spec (hy : Reads S y h) (gone : host.Gone) (Q : Host.Slot → Bool)
    (hQ : ∀ u s, IsSlot S u s → gone.spares u ⦃ b => b = Q s ⦄) :
    y.drop_slots gone ⦃ (Reads S · { h with slots := h.slots.filter Q }) ⦄ := by
  unfold host.Host.drop_slots host.Host.drop_slots_loop
  refine spec_bind (keep_loop y.slots hy.1.slots Q gone.spares hQ _ (fun i it it' w k e => ?_) fun it it' w k e => ?_) fun ⟨w, k⟩ hw => ?_
  · simp only [host.Host.drop_slots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, Vec.deref_mut]; rfl
  · simp only [host.Host.drop_slots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact spec_bind (alloc.vec.Vec.truncate_spec _ w k) fun v hv => (spec_ok _).2 ⟨{ hy.1 with slots := hv ▸ hw },
      hy.2.of (.of_eq rfl) (fun _ m => .inl (List.mem_of_mem_filter m)) fun _ => .inl⟩
theorem expire_spec (hy : Reads S y h) (account cm) :
    y.expire account cm ⦃ (Reads S · (h.expire (bytes account.val) (bytes cm.val))) ⦄ := by
  refine drop_slots_spec hy _ _ fun u s hu => ?_
  simp only [host.Gone.spares, arr_eq, bind_tc_ok, hu.cm, hu.account]
  split <;> simp_all
theorem sweep_spec (hy : Reads S y h) (before : U64) : y.sweep before ⦃ (Reads S · (h.sweep before.val)) ⦄ := by
  refine drop_slots_spec hy _ _ fun u s hu => (spec_ok _).2 ?_
  rw [decide_eq_decide, ← hu.touched]
  exact Iff.rfl
theorem withdraw_set_spec (hy : Reads S y h) (gid) (set : U64) :
    y.withdraw_set gid set ⦃ (Reads S · (h.withdrawSet (bytes gid.val) set.val)) ⦄ := by
  unfold host.Host.withdraw_set host.Host.withdraw_set_loop
  refine spec_bind (drop_slots_spec hy _ (fun s => ¬ (s.gid = bytes gid.val ∧ s.set = set.val)) fun u s hu => ?_) fun y' hy' => ?_
  · simp only [host.Gone.spares, arr_eq, bind_tc_ok, hu.gid, ← hu.set, UScalar.eq_equiv]
    split <;> simp_all
  refine spec_bind (keep_loop y'.sets hy'.1.sets (· ≠ (bytes gid.val, set.val)) (fun x => do let b ← host.is_set x gid set; ok (¬ b))
    (fun x X hx => spec_bind (is_set_spec hx gid set) fun b hb => (spec_ok _).2 (by simp [hb])) _
    (fun i it it' w k e => ?_) fun it it' w k e => ?_) fun ⟨w, k⟩ hw => ?_
  · simp only [host.Host.withdraw_set_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, Vec.deref_mut, bind_assoc]; rfl
  · simp only [host.Host.withdraw_set_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact spec_bind (alloc.vec.Vec.truncate_spec _ w k) fun v hv => (spec_ok _).2 ⟨{ hy'.1 with sets := hv ▸ hw }, hy'.2⟩
theorem withdraw_message_spec (T : Tied φ S) (hy : Reads S y h) (gid) (ctx msg : Slice U8) (hl : ctx.length + msg.length < 2 ^ 31) :
    y.withdraw_message gid ctx msg ⦃ (Reads S · (h.withdrawMessage φ (bytes gid.val) (bytes ctx.val) (bytes msg.val))) ⦄ := by
  unfold host.Host.withdraw_message host.Host.withdraw_message_loop
  refine spec_bind (message_name_spec T.laws ctx msg hl) fun n hn => ?_
  refine spec_bind (drop_slots_spec hy _ (fun s => ¬ (s.gid = bytes gid.val ∧ s.message = some (φ.H "filed" [bytes ctx.val, bytes msg.val])))
    fun u s hu => ?_) fun y' hy' => ?_
  · simp only [host.Gone.spares, arr_eq, bind_tc_ok, hu.gid, ← hu.message, ← hn]
    cases u.message <;> split <;> simp_all [host.bound, arr_eq]
  refine spec_bind (keep_loop y'.messages hy'.1.messages (· ≠ (bytes gid.val, bytes ctx.val, bytes msg.val))
    (fun x => do let b ← host.names x gid ctx msg; ok (¬ b))
    (fun x X hx => spec_bind (names_spec hx gid ctx msg) fun b hb => (spec_ok _).2 (by simp [hb])) _
    (fun i it it' w k e => ?_) fun it it' w k e => ?_) fun ⟨w, k⟩ hw => ?_
  · simp only [host.Host.withdraw_message_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, Vec.deref_mut, bind_assoc]; rfl
  · simp only [host.Host.withdraw_message_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact spec_bind (alloc.vec.Vec.truncate_spec _ w k) fun v hv => (spec_ok _).2 ⟨{ hy'.1 with messages := hv ▸ hw }, hy'.2⟩
end Refine.RimeEarned.Hosting
