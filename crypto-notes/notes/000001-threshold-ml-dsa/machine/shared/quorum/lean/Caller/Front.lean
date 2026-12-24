import Caller.Meaning
import Caller.BindsProof
/-! A play with calling programs whose tests decide as stated is a play of the game. -/
namespace Threshold.Caller
open Skel hiding upd
open Lang Moulin CCode Classical
variable {tests : Test → Lang.Proc} {W : Num → Com} {w : World Store} {f : Frame} {code : Entry → Lang.Proc}

/-- Each phase begun at a party that was asked to approve has its approval. -/
def Logged (w : World Store) (log : List Approval) : Prop :=
  ∀ y ∈ w.begun, y.1.2 ∈ y.2.1 → ∃ M, y.2.2.2 = 0 :: 0 :: M ∧ (y.1, sha3 M ++ sha3 y.2.2.1 ++ indices y.2.1, M) ∈ log
theorem approved_of (fit : ∀ d, (W d).Fit) {log pk M} (i : Logged w log) (h : w.Signed W pk M) : Approved W log pk M := by
  obtain ⟨d, A, L, ⟨-, q, nd, lt⟩, h⟩ := h
  let G := (L.filter (· ∈ A)).filter (· ∉ (W d).bad)
  have c : (W d).T - (W d).f ≤ G.length := by
    have a := few_bad (bad := (W d).bad) (nd.filter (· ∈ A))
    have b := List.length_eq_countP_add_countP (fun x => decide (x ∈ (W d).bad)) (l := L.filter (· ∈ A))
    have := (fit d).2.2.2.2.1
    simp only [List.countP_eq_length_filter, decide_eq_true_eq] at b
    have e : G.length = ((L.filter (· ∈ A)).filter fun a => decide ¬(a ∈ (W d).bad)).length := rfl
    omega
  have g : ∀ j ∈ G, Honest W (d, j) ∧ j ∈ A ∧ ∃ N, M = 0 :: 0 :: N ∧ ((d, j), sha3 N ++ sha3 pk ++ indices A, N) ∈ log := fun j m => by
    simp only [G, List.mem_filter, decide_eq_true_eq] at m
    have o : Honest W (d, j) := ⟨lt j m.1.1, m.2⟩
    exact ⟨o, m.1.2, i _ (h j m.1.1 o) m.1.2⟩
  have := (fit d).2.1
  obtain ⟨j, m⟩ := List.exists_mem_of_length_pos (l := G) (by omega)
  obtain ⟨-, -, N, rfl, -⟩ := g j m
  refine ⟨d, A, G, N, rfl, (nd.filter _).filter _, c, fun j m => ?_⟩
  obtain ⟨a, b, N', e, k⟩ := g j m
  cases e; exact ⟨a, b, k⟩

theorem shadow_ok (K : f.Kept W w) : (f.started W (shadow w)).Ok := by
  have o := K.bytes.2.2.1
  simp only [Args.Ok, List.forall_mem_cons, Frame.started, input_shadow, show (shadow w).ek = w.ek from rfl] at o ⊢
  obtain ⟨a, b, c, d, e, g⟩ := o
  refine ⟨a, b, c, ?_, ?_, g⟩
  · revert d; cases f.secret <;> cases w.ek f.who <;> try exact id
    refine fun d => sealed_ok (by simp [shadow, zero]) (fun v m => ?_) d.1
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with ((m | m) | m | m) | m
    · exact d.2 v (by simp [sealed, m])
    · exact zero_bytes _ v m
    all_goals exact d.2 v (by simp [sealed, m])
  · revert e; cases f.share <;> cases w.input W f.who .batch 0 f.inp.nat <;> try exact id
    refine fun d => sealed_ok (by simp [zero]) (fun v m => ?_) d.1
    exact (List.mem_append.1 m).elim (fun m => d.2 v (by simp [sealed, m])) (zero_bytes _ v)
theorem lengths {x : Args} (h : x.pub.length = SHEET) : (x.at fText).length = 64 ∧ (mark x).length = ML :=
  have : 128 ≤ SHEET ∧ ML ≤ SHEET := by decide
  ⟨length_cut (by show 64 + 64 ≤ _; omega), by simp only [mark, List.length_take]; omega⟩
theorem start_sheet {x : Args} {r} (h : start x = some r) : x.pub.length = SHEET := by
  simp only [start, task, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some] at h
  obtain ⟨_, ⟨_, h, -⟩, -⟩ := h; exact h.1
theorem alike (K : f.Kept W w) (h : f.sheet.nat.length = SHEET) : Alike (f.started W w) (f.started W (shadow w)) := by
  obtain ⟨l1, l2⟩ := lengths (x := f.asked) h
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · have k := K.lengths.1
    simp only [Frame.started, show (shadow w).ek = w.ek from rfl]
    revert k; cases f.secret <;> cases w.ek f.who <;> intro k <;> try rfl
    show (secret (mark f.asked) _).map _ = (secret (mark f.asked) _).map _
    simp only [Option.elim_none, Option.elim_some, secret_sealed (k _ rfl) l1 l2, shadow, zero, List.length_replicate]
    split <;> rfl
  · have k := K.lengths.2
    simp only [Frame.started, input_shadow]
    revert k; cases f.share <;> cases w.input W f.who .batch 0 f.inp.nat <;> intro k <;> try rfl
    next y =>
    have := fun s => stored_sealed (x := f.started W w) (name := f.inp.nat.take 64) (want := f.msg.nat) (s := s) (k _ rfl)
    refine (congrArg _ (this (zero y.2))).trans (Eq.trans ?_ (congrArg _ (this y.2)).symm)
    simp only [zero, List.length_replicate]; split <;> simp only [Option.map_map, Option.map_none] <;> rfl
theorem goes_iff (D : Decides tests) (K : f.Kept W w) : (says tests .start (f.started W (shadow w))).1.head? = some 1 ↔
    (says tests .start (f.started W w)).1.head? = some 1 := by
  rw [(says_head D (shadow_ok K) (by decide)).1, (says_head D K.bytes.2.2.1 (by decide)).1]
  have t : ∀ {x y : Args}, (start y).map (·.1) = (start x).map (·.1) → (∃ r, start x = some r ∧ r.1.head? = some 1) → ∃ r, start y = some r ∧ r.1.head? = some 1 :=
    fun e ⟨r, a, b⟩ => by
      rw [a] at e; obtain ⟨s, c, d⟩ := Option.map_eq_some_iff.1 e; exact ⟨s, c, d ▸ b⟩
  exact ⟨fun h => t (alike K (h.elim fun _ y => start_sheet y.1)).start.symm h, fun h => t (alike K (h.elim fun _ y => start_sheet y.1)).start h⟩
theorem secret_tail {mk j : Bytes} {s : Secret} (h : secret mk j = some s) : ∃ b, opened none (EK + SK + 65 + ML) j = some b ∧
    b.drop (EK + SK + 65) = mk ∧ b.drop (EK + SK) = s.index :: s.text ++ mk := by
  simp only [secret, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨b, h, _, m, rfl⟩ := h
  have l : b.length = EK + SK + 65 + ML := by
    unfold opened at h; split at h <;> cases h
    next c => rw [List.length_take]; have := c.1; omega
  refine ⟨b, h, m, ?_⟩
  show _ = b.getD (EK + SK) 0 :: cut b (EK + SK + 1) 64 ++ mk
  rw [List.drop_eq_getElem_cons (by omega), ← m, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), cut,
    show EK + SK + 65 = EK + SK + 1 + 64 from rfl, ← List.drop_drop (j := EK + SK + 1), List.cons_append, List.take_append_drop]; rfl
/-- The yes of the operator makes the descriptions on the sheet true. -/
theorem heard_true (K : f.Kept W w) (e : (f.started W w).entry ∈ [1, 3, 4]) (y : (f.started W w).at fYes = sha3 (lineAt (f.started W w))) :
    let x := f.started W w
    (x.entry ∈ [1, 4] → w.comDescr W f.who.1 = some (x.desc.getD [])) ∧ (x.entry ∈ [3, 4] → w.comDescr W (Fin.ofNat _ x.other) = some (x.desc'.getD [])) ∧
    (x.entry = 4 → ∃ z ∈ w.files, z.2.1.take 64 = x.inp.take 64) := by
  obtain ⟨n, ok, ⟨h1, h2, h3⟩, l, a⟩ := K.heard e y
  have o : (namedAt (f.started W w)).Ok := ⟨e, (K.bytes.2.2.1 (f.started W w).inp (by simp)).2, by
    simp only [namedAt]; split
    · exact zero_bytes (List.replicate 64 0)
    · exact sha3_bytes _⟩
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := binds _ n _ o ok (y.symm.trans l) a
  have d : (Fin.ofNat _ n.d : Num) = f.who.1 := by
    rw [← b2, show (namedAt (f.started W w)).d = f.who.1 from K.party.1]; exact Fin.ext (Nat.mod_eq_of_lt f.who.1.isLt)
  have u : n.e = (f.started W w).entry := b1.symm
  rw [d] at h1
  rw [← b3] at h2
  rw [u] at h1 h2 h3
  rw [b1, u] at b5 b6
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [h1 c, ← b6 (by simp at c; omega)]; rfl
  · exact (h2 c).trans (by rw [← (b5 (by simp at c; omega)).2]; rfl)
  · rw [← (b5 (by omega)).1] at h3; exact h3 c
/-- A start that the test orders is the start of the game, on the same strings. -/
theorem start_input (K : f.Kept W w) {r} (h : start (f.started W w) = some r) (h1 : r.1.head? = some 1) : f.asked.entry ∈ [1, 2, 3, 4] ∧ ∃ ek y,
    w.ek f.who = some ek ∧ w.input W f.who (entryOf f.asked.entry) (Fin.ofNat _ f.asked.other) f.inp.nat = some y ∧
    r.1.drop 138 = ek ++ y.1 ∧ r.2 = w.secret f.who ++ y.2 := by
  obtain ⟨l1, l2⟩ := lengths (x := f.asked) (start_sheet (x := f.started W w) h)
  obtain ⟨k, s, hk, yes, hs, e1, e2⟩ := start_calls h h1
  obtain ⟨en, ⟨z, hz, z1, z2, z3, z4⟩, own, other⟩ := task_parts hk
  have sec : w.ek f.who = some k.ek ∧ k.sk = w.secret f.who := by
    have a := K.lengths.1; have b := K.other.1
    simp only [Frame.started] at hz
    revert hz a b; cases f.secret <;> cases w.ek f.who <;> intro hz a b
    · simp [secret, opened_nil] at hz
    · have : secret (mark f.asked) _ = _ := hz
      simp only [Option.elim_none, Option.elim_some, secret_sealed (a _ rfl) l1 l2] at this
      split at this <;> cases this
      exact ⟨by rw [z1], z2⟩
    all_goals
      obtain ⟨u, u1, -, u3⟩ := secret_tail hz
      exact absurd (u3.trans (by rw [z3, z4, ← K.party.2]; rfl)) (b _ rfl u u1)
  have file : f.asked.entry ∈ [2, 3] → w.input W f.who .batch 0 f.inp.nat = some s := fun e => by
    have a := K.lengths.2; have b := K.other.2
    rw [if_pos (show (f.started W w).entry ∈ _ from e)] at hs
    have hs : stored (f.started W w) _ _ (f.share.elim ((w.input W f.who .batch 0 f.inp.nat).elim [] fun y => sealed (some (mark (f.started W w))) (y.1 ++ y.2)) (·.nat)) = _ := hs
    revert hs a b; cases f.share <;> cases w.input W f.who .batch 0 f.inp.nat <;> intro a b hs
    · rw [Option.elim_none, Option.elim_none, stored_none opened_nil] at hs; cases hs
    · rw [Option.elim_none, Option.elim_some, stored_sealed (a _ rfl)] at hs
      split at hs
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 hs; exact congrArg _ e
      · cases hs
    all_goals
      simp only [Option.elim_some, stored, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some] at hs
      obtain ⟨u, u1, _, ⟨u2, u3, -, u4, -⟩, -⟩ := hs
      refine absurd ⟨?_, ?_, ?_⟩ (b _ rfl u u1)
      · rw [List.take_take] at u2; exact u2
      · rw [cut_take (by decide)] at u3; exact u3
      · rw [← K.party.2]; rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by decide)] at u4; exact (List.getD_eq_getElem?_getD ..).trans u4
  have heard := fun e : (f.started W w).entry ≠ 2 => heard_true K (by simp at en ⊢; omega) (yes e)
  refine ⟨en, k.ek, ?_⟩
  have me : (f.started W w).byte fMe = f.who.2 := K.party.2
  rw [show f.asked.entry = (f.started W w).entry from rfl, show f.asked.other = (f.started W w).other from rfl] at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at en
  rcases en with c | c | c | c <;> simp only [c, List.mem_cons, List.not_mem_nil, Nat.reduceEqDiff, or_false, false_or, if_true, if_false, or_self, true_or,
    or_true, ne_eq, not_false_eq_true, forall_const, not_true_eq_false, Option.some.injEq, me] at own other hs file heard
  · obtain ⟨n, t, d, o, -, o2, -⟩ := own
    refine ⟨(f.who.2 :: d, []), sec.1, ?_, by simp [e1, o, other, ← hs, descOf], by simp [e2, sec.2, ← hs]⟩
    simp only [c, entryOf, List.getD_cons_succ, List.getD_cons_zero, World.input, heard.1, o2, Option.getD_some, Option.map_some]
  · exact ⟨s, sec.1, by rw [c]; exact file, by simp [e1, own, other, descOf], by rw [e2, sec.2]⟩
  · obtain ⟨n, t, d, o, -, o2, -⟩ := other
    refine ⟨(s.1 ++ d, s.2), sec.1, ?_, by simp [e1, o, own, descOf], by rw [e2, sec.2]⟩
    simp only [World.input] at file
    simp only [c, entryOf, List.getD_cons_succ, List.getD_cons_zero, World.input, heard.2.1, o2, Option.getD_some, Option.map_some, file, Option.bind_some]
  · obtain ⟨n, t, d, o, -, o2, -⟩ := own
    obtain ⟨n, t, d', p, -, p2, -⟩ := other
    obtain ⟨y, m, a⟩ := heard.2.2
    refine ⟨(f.who.2 :: d ++ d', []), sec.1, ?_, by simp [e1, o, p, ← hs, descOf], by simp [e2, sec.2, ← hs]⟩
    simp only [c, entryOf, List.getD_cons_succ, List.getD_cons_zero, World.input, heard.1, heard.2.1, o2, p2, Option.getD_some, Option.map_some, Option.bind_some]
    exact if_neg (List.ne_nil_of_mem (List.mem_filter.2 ⟨m, decide_eq_true a⟩))

theorem asked_eq {i m : Bytes} (h : 32 ≤ i.length) : members (cut (i ++ m) 16 16) = asked i := by
  refine List.filter_congr fun j k => ?_
  have := List.mem_range.1 k
  rw [getD_cut (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
theorem Logged.more {log l} (i : Logged w log) : Logged w (l ++ log) := fun y a b => (i y a b).elim fun M k => ⟨M, k.1, List.mem_append_right _ k.2⟩
/-- An order to call names an entry that the game allows, and a phase that it begins at a party that is asked has its approval. -/
theorem call_fits (D : Decides tests) (K : f.Kept W w) {e msg yes} (h : f.order tests W w = .call e msg yes) :
    f.order tests W (shadow w) = .call e msg yes ∧ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist] ∧
    ∀ P ∈ w.procs[f.slot]?, e = .begin → P.task.e = .batch → ∃ M, msg.nat = 0 :: 0 :: M ∧
      (P.who, sha3 M ++ sha3 (cut P.task.msg (EK + 64) PK) ++ indices (asked f.inp.nat), M) ∈ yes := by
  have fr : ∀ c < 16, (says tests .frame f.framed).1.head? = some c → order f.asked = c := fun c hc k => by
    have := frame_order ((says_head D K.bytes.1 hc).2 k); rw [k] at this; exact (Option.some.inj this).symm
  unfold Frame.order at h ⊢
  simp only at h ⊢
  split at h
  · split at h <;> cases h
  · next c =>
    refine ⟨h, ?_⟩
    split at h
    · cases h; exact ⟨by decide, fun _ _ => nofun⟩
    split at h
    · next y =>
      cases h
      refine ⟨by decide, fun P hP _ b => ⟨_, rfl, ?_⟩⟩
      obtain ⟨r1, r2, r3, r4⟩ := request_calls ((says_head D K.bytes.2.1 (by decide)).2 y.1) (order_five (fr 5 (by decide) c))
      obtain ⟨P', p1, p2, p3⟩ := K.slot r1
      cases p1.symm.trans hP
      have n : f.inp.nat.length = f.asked.n := by rw [← K.bytes.2.2.2]; exact List.length_map ..
      have m : f.asked.msg.drop (f.asked.n + 64) = Octets.nat (f.msg.drop 64) := by
        rw [← n, ← List.drop_drop]; show ((f.inp.nat ++ f.msg.nat).drop _).drop 64 = _
        rw [List.drop_left]; exact (List.map_drop ..).symm
      split at r4
      · rw [r4, m, p3 b, p2, show f.asked.msg = f.inp.nat ++ f.msg.nat from rfl, asked_eq (by omega)]
        exact List.mem_singleton.2 rfl
      · rw [y.1] at r4; rcases r4 with r | r <;> cases r
    · split at h <;> cases h; exact ⟨by decide, fun _ _ => nofun⟩
  · next c =>
    have := (order_six (fr 6 (by decide) c)).2
    refine ⟨h, ?_⟩
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e | e <;> rw [e] <;> exact ⟨by decide, fun _ _ => nofun⟩
  · cases h
theorem matched (D : Decides tests) (w : World Store) (log : List Approval) (q : Move XQ) (i : Logged w log) : Matches tests W (code := code) Logged w log q := by
  cases q with
  | xof p => exact .inr (.inr ⟨_, log, rfl, rfl, fun _ => ⟨rfl, i⟩⟩)
  | make p =>
    refine .inr (.inr ⟨_, log, rfl, rfl, (follows_make W code w p).both ?_⟩)
    simp only [Move.counts, step]; split
    · exact fun _ => (Always.true _).map fun _ _ => i
    · exact i
  | claim p ek => exact .inr (.inr ⟨_, log, rfl, rfl, follows_claim W code w p ek, by simp only; split <;> exact i⟩)
  | copy h kg => exact .inr (.inr ⟨_, log, rfl, rfl, follows_copy W code w h kg, i⟩)
  | frame f =>
    by_cases K : f.Kept W w
    case neg => exact .inl (if_pos K)
    by_cases H : Honest W f.who
    case neg => exact .inr (.inl ⟨(if_neg (not_not_intro K)).trans (if_pos H), fun c k => by simp [command, H] at k⟩)
    simp only [Matches, serve, command, K, H, not_true_eq_false, if_false]
    cases o : f.order tests W w with
    | none =>
      have : f.order tests W (shadow w) = .none := by
        unfold Frame.order at o ⊢; simp only [goes_iff D K] at o ⊢
        split at o
        · split at o
          · cases o
          · next c => exact if_neg c
        all_goals exact o
      exact .inr (.inl ⟨rfl, by simp [this]⟩)
    | start e other msg priv =>
      have k : (says tests .start (f.started W w)).1.head? = some 1 ∧ e = entryOf f.asked.entry ∧ other = Fin.ofNat _ f.asked.other ∧
          msg = (says tests .start (f.started W w)).1.drop 138 ∧ priv = (says tests .start (f.started W w)).2 ∧
          ∃ a b, f.order tests W (shadow w) = .start e other a b := by
        unfold Frame.order at o ⊢; simp only [goes_iff D K] at o ⊢
        split at o
        · split at o <;> cases o
          next c => exact ⟨c, rfl, rfl, rfl, rfl, _, _, if_pos c⟩
        · repeat' split at o
          all_goals cases o
        all_goals cases o
      obtain ⟨c, rfl, rfl, rfl, rfl, a, b, s⟩ := k
      obtain ⟨en, ek, y, h1, h2, h3, h4⟩ := start_input K ((says_head D K.bytes.2.2.1 (by decide)).2 c) c
      refine .inr (.inr ⟨.start f.who (entryOf f.asked.entry) (Fin.ofNat _ f.asked.other) f.pub f.sec f.inp f.coins, log, by simp only [s, en, and_self, if_true], ?_, ?_⟩) <;> simp only [step, h1, h2, if_pos H]
      · rw [h3, h4]
      · refine (follows_start W code w f.who _ _ _ _ _ ⟨_, _, _, _, _⟩ _ _).both ((Always.true _).map fun l _ => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at en
        show Logged { w with begun := _ } log
        rw [if_neg (by rcases en with e | e | e | e <;> simp [e, entryOf])]; exact i
    | call e msg yes =>
      obtain ⟨s, en, a⟩ := call_fits D K o
      cases z : w.procs[f.slot]? with
      | none => exact .inr (.inl ⟨rfl, fun c k => by
          rw [s] at k; cases k; simp only [step, z, after, shadow, List.getElem?_map, Option.map_none, Option.elim_none, and_self]⟩)
      | some P =>
        refine .inr (.inr ⟨.call f.slot e f.inp msg, yes ++ log, by rw [s], ?_, ?_⟩) <;> simp only [step, z, if_pos en]
        refine (follows_call W code w z e f.inp msg _ _ fun _ _ => by split <;> exact ⟨rfl, rfl⟩).both ((Always.true _).map fun l _ => ?_)
        intro y m b
        simp only at m
        split at m
        · next c =>
          rcases List.mem_cons.1 m with rfl | m
          · rcases c.1 with e | e
            · obtain ⟨M, k1, k2⟩ := a P z e c.2.1
              exact ⟨M, k1, List.mem_append_left _ k2⟩
            · exact absurd b e.2
          · exact i.more y m b
        · exact i.more y m b
/-- **Calling programs in the game.** -/
theorem fronts_of (D : Decides tests) (code : Entry → Lang.Proc) : Fronts tests code (front tests) := fun W A fit =>
  ⟨served_le tests W (I := Logged) nofun (matched D) (fun _ _ _ _ => approved_of fit) A, fun _ hc _ => front_budget tests W hc⟩
end Threshold.Caller
