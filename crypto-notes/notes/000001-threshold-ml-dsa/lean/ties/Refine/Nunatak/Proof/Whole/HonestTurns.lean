import Refine.Nunatak.Proof.Whole.HonestCalls
/-! # The dealer's message and the exchange of an honest batch -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

variable {Y : Scene} {plan : nunatak.engine.Plan} {rq : Request} {B : Books} {u : U}
variable (hp : IsPlan plan rq.plan) (ok : rq.plan.Ok) (old : rq.plan.old = []) (hc : ∀ r, ¬ Y.c.At rq.plan.roles r)
include hp ok old hc in
theorem passes_deal (h : Asked Y plan rq [] B u) : Passes Y (Batch.deal Y.tr (rq.plan.roles 0) plan.roles (tagged Y rq)) B u
    fun a B u => a = le 4 (partOne Y rq).length ++ partOne Y rq ++ partTwo Y rq ∧ Asked Y plan rq (noted' Y rq) B u := by
  obtain ⟨u', e, -, s, -⟩ := host_deal Y (u := u) _ _ (hc 0) ok
  rw [if_pos ⟨rfl, rfl⟩] at e
  have l : (tagged Y rq).length = (requestBytes Y.tr rq).length + 64 := by simp [tagged, b32Bytes_length]
  have t : readRequest Y.tr ((tagged Y rq).take ((tagged Y rq).length - 64)) = some rq := by
    rw [l, Nat.add_sub_cancel, tagged, List.append_assoc, List.take_left' rfl]
    exact the_eq' ⟨⟨ok, hp.once⟩, rfl⟩ fun b hb => (requestBytes_inj ok hb.1.1 hb.2).symm
  have t₁ : toB32 ((tagged Y rq).drop ((tagged Y rq).length - 64)) = (Y.seed rq.plan.roles 0 (Y.name' rq)).requestTag 0 := by
    rw [l, Nat.add_sub_cancel, tagged, List.append_assoc, List.drop_left' rfl, toB32_append]
  have t₂ : toB32 ((tagged Y rq).drop ((tagged Y rq).length - 32)) = (Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1 := by
    rw [l, tagged, List.drop_left' (by rw [List.length_append, b32Bytes_length]; omega), toB32_b32Bytes]
  have r : IsRoles plan.roles rq.plan.roles := hp.roles
  unfold Batch.deal
  rw [if_neg (by omega)]
  simp only [t]
  rw [if_neg (not_or.2 ⟨not_not.2 r, not_not.2 rfl⟩), t₁, t₂]
  exact .ask e (.ret ⟨by rw [partOne_length]; simp only [partOne, partTwo, List.append_assoc]; rfl, h.one, h.two, h.calm,
    s.1.runs.trans h.runs, fun i n d => after_eq e (clean_deal old d i (h.tidy i n d) _ _) _ rfl⟩)

/-- The party of signer j. -/
abbrev signer (rq : Request) (j : Signer) : Party := rq.plan.roles (roleOf j)
theorem signer_ne (j : Signer) : signer rq (1 - j) ≠ signer rq j := fun h =>
  (by decide : ∀ j : Signer, roleOf (1 - j) ≠ roleOf j) j (rq.plan.roles.injective h)
/-- E₁ has sent its first message. -/
structure Dealt' (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (B : Books) (u : U) : Prop where
  one : B.stage (rq.plan.roles 1) = some (.running 0 plan rq (Y.name' rq))
  two : B.stage (rq.plan.roles 2) = some (.joined 1 plan rq)
  calm : Calm' B (rq.plan.roles 2)
  runs : u.1.1.runs = [(Y.ex rq).runs Y.T.1 (some (Y.gs rq)) 0 0, (Y.ex rq).run 1 fresh false none]
  bare : ∀ p, Bare' (B.notes.party p)
  tidy : Tidy Y rq (noted' Y rq) u
include hp ok old in
theorem passes_dealt (h : Asked Y plan rq (noted' Y rq) B u) :
    Passes Y (Batch.dealt (rq.plan.roles 1) (le 4 (partOne Y rq).length ++ partOne Y rq ++ partTwo Y rq)) B u
      fun a B u => a = le 4 (partTwo Y rq).length ++ partTwo Y rq ++ Y.wire rq 0 ∧ Dealt' Y plan rq B u := by
  have l := twoLen_lt ok
  unfold Batch.dealt
  refine .get ?_
  simp only [h.one]
  refine .step (semA_enter ..) (.unseen (h.calm _).2.1 old h.tidy fun u₁ z w => ?_)
  simp only [framed_eq' (show (partOne Y rq).length < 2 ^ 32 by rw [partOne_length]; omega)]
  refine .step (holdsOld_eq (no_old hp old)) ?_
  rw [if_neg (not_not.2 partOne_length)]
  have hr : u₁.1.1.runs[0]? = some ((Y.ex rq).run 0 fresh false none) := by rw [z, h.runs]; rfl
  have key := host_part Y (rq := rq) (sd := Y.name' rq) hr
    (Ex.run_request ..) rfl ⟨rfl, rfl, rfl⟩ (.inl (oneOf rq.plan (partOne Y rq))) (toB32 ((partOne Y rq).drop (oneLen rq.plan))) rfl
  change match Y.opened (Y.inputs ((Y.ex rq).run 0 fresh false none) rq (Y.name' rq)) _ _ with | none => _ | some P => _ at key
  rw [opened_one'] at key
  obtain ⟨u', e, -, s⟩ := (if_pos rfl).mp key
  rw [Y.inputs_eq, val_ev, val_ev, ev_nextBody, show ev Y.T.1 (((Y.ex rq).I 0).digests ((Y.ex rq).P 0)) = Y.gs rq from Deal.digests_one ..] at e s
  have bare (p) : Bare' ((Books.enter { B.enter (rq.plan.roles 1) none with seen := update B.seen (rq.plan.roles 1) (B.seen (rq.plan.roles 1) ++
      [Y.name' rq]) } (rq.plan.roles 1) (some (.running 0 plan rq (Y.name' rq)))).notes.party p) :=
    bare_enter (by exact bare_enter (h.calm p).2.2)
  refine .ask e (.step (semA_given_some ..) (.step (semA_given_some ..) (.step (semA_see ..) (.step (semA_enter ..)
    (.ret ⟨rfl, by simp [Books.enter, Books.note], by simp [Books.enter, Books.note, ne_roles, h.two],
      ⟨(h.calm (rq.plan.roles 2)).1, by simp [Books.enter, Books.note, ne_roles, (h.calm _).2.1], bare _⟩, ?_, bare,
      fun i n d => after_eq e (clean_part old d i (w i n d) hr (Ex.run_request ..) rfl _ _
        ⟨_, List.mem_singleton_self _, rfl, rfl, given_one⟩)⟩)))))
  rw [s.1.runs, RState.setRun, z, h.runs]; rfl
/-- The party holds one batch of the plan. -/
def Full' (plan : nunatak.engine.Plan) (n : Note) : Prop :=
  n.batches.length = 1 ∧ n.nonces.length = plan.fresh.val ∧ n.attempts.length = plan.attempts.val.length ∧ n.working = none ∧
    ∃ sid n', keep sid plan ⟨[], [], [], none, 0, none⟩ = .ok n' ∧ n = n'.forget
include hp ok old in
theorem keep_full {n : Note} (h : Bare' n) (w : n.working = none) (sid) : ∃ n', keep sid plan n = .ok n' ∧ Full' plan n'.forget := by
  obtain ⟨b, c, a, s, made, work⟩ := n
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  cases w
  suffices ∃ n', keep sid plan ⟨[], [], [], none, 0, none⟩ = .ok n' ∧ n'.forget.batches.length = 1 ∧
      n'.forget.nonces.length = plan.fresh.val ∧ n'.forget.attempts.length = plan.attempts.val.length ∧ n'.forget.working = none from
    this.imp fun n' x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, sid, n', x.1, rfl⟩
  unfold keep
  rw [no_old hp old]
  refine ⟨_, rfl, ?_⟩
  have lt : ∀ a ∈ plan.attempts.val, a.val < plan.fresh.val := fun a ha => by
    have := ok.2.2.2.2.1 a.val (hp.attempts ▸ List.mem_map_of_mem ha)
    rwa [Plan.nonces, old, List.length_nil, Nat.add_zero, ← hp.fresh] at this
  have ne : plan.attempts.val ≠ [] := fun e => ok.2.2.2.1 (by rw [← hp.attempts, e]; rfl)
  have gen (n : Note) (s : n.session = none) (w : n.working = none) (ns : ∀ m ∈ n.nonces, m.spent = false)
      (al : ∀ a ∈ n.attempts, a.used = false ∧ a.nonce < n.nonces.length ∧ a.batch = 0) (ne : n.attempts ≠ []) {y}
      (hb : n.batches = [y]) : n.forget.batches.length = 1 ∧ n.forget.nonces.length = n.nonces.length ∧
        n.forget.attempts.length = n.attempts.length ∧ n.forget.working = none := by
    have live : (n.attempts.filter fun a => !a.used && (n.nonces[a.nonce]?).elim false (!·.spent)) = n.attempts :=
      List.filter_eq_self.2 fun a ha => by
        simp [(al a ha).1, List.getElem?_eq_getElem (al a ha).2.1, ns _ (List.getElem_mem (al a ha).2.1)]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
    unfold Note.forget
    rw [if_neg (by simp [s, w])]
    dsimp only
    rw [live, hb, List.filter_eq_self.2 (by simpa using ⟨a, ha, (al a ha).2.2⟩), List.filter_eq_self.2 fun m hm => by simp [ns m hm]]
    simp [w]
  obtain ⟨x, y, z, v⟩ := gen ⟨[] ++ [(sid, plan.roles)], [] ++ (List.range plan.fresh.val).map fun j => ⟨(sid, j), plan.roles, false, false⟩,
    [] ++ plan.attempts.val.zipIdx.map fun a => ⟨0, a.2, ((List.range plan.fresh.val).map (0 + ·) ++ [])[a.1.val]!, false⟩, none, 0, none⟩
    rfl rfl (by simp) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ List.map _ _ from hx)
      simp [lt y.1 (List.fst_mem_of_mem_zipIdx hy)]) (by simpa using ne) rfl
  exact ⟨x, y.trans (by simp), z.trans (by simp), v⟩
include hp old in
theorem passes_after {p i r o d D Φ} (hr : u.1.1.runs[i]? = some r) (hq : r.request = some rq) (hs : r.sid = some (Y.name' rq))
    (h : ∀ B' u', u'.1.1.runs = u.1.1.runs → (Off u → Off u') → (Tidy Y rq D u → Tidy Y rq D u') → B'.notes.forged = B.notes.forged →
      B'.stage = (if d then B.stage else update B.stage p (some (.running i plan rq (Y.name' rq)))) →
      (∀ q ≠ p, B'.notes.party q = B.notes.party q) → (if d then keep (b64Bytes (Y.name' rq)) plan (B.notes.party p) = .ok (B'.notes.party p)
        else ∃ w, w.waits = true ∧ B'.notes.party p = { B.notes.party p with working := some w }) → Φ o B' u') :
    Passes Y (after p i plan rq (Y.name' rq) (o, d)) B u Φ := by
  unfold after
  cases d
  · exact .step (semA_enter ..) (.ret (h _ _ rfl id id rfl rfl (fun q e => note_other e) ⟨_, rfl, note_self⟩))
  have k (n : Note) : ∃ n', keep (b64Bytes (Y.name' rq)) plan n = .ok n' := by
    unfold keep; rw [no_old hp old]; exact ⟨_, rfl⟩
  obtain ⟨u', e, off, s⟩ := host_onlineKey Y hr hq hs
  obtain ⟨n', en⟩ := k (B.notes.party p)
  rw [if_pos rfl]
  refine .get ?_
  split
  · refine .ask e (.step (semA_given_some ..) (.step (semA_modify ..) (.step (semA_modify ..) (.get ?_))))
    simp only [en]
    exact .step (semA_note ..) (.ret (h _ _ s.1.runs off (fun t i n d => after_eq e (clean_key old d i (t i n d) hr hq hs)) rfl rfl
      (fun q e => note_other e) (en.trans (congrArg _ (note_self (f := fun _ => n')).symm))))
  · refine .step (semA_modify ..) (.get ?_)
    simp only [en]
    exact .step (semA_note ..) (.ret (h _ _ rfl id id rfl rfl (fun q e => note_other e) (en.trans (congrArg _ (note_self (f := fun _ => n')).symm))))
/-- Before body k is taken. -/
structure Mid (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (k : ℕ) (B : Books) (u : U) : Prop where
  runs : Y.At rq k u
  stage : ∀ j, ¬ (j = 0 ∧ k = (Y.ex rq).T + 11) → B.stage (signer rq j) = some (.running j.val plan rq (Y.name' rq)) ∧
    Bare' (B.notes.party (signer rq j))
  calm : B.notes.forged = false
  shut : k = (Y.ex rq).T + 11 → B.stage (signer rq 0) = none ∧ Full' plan (B.notes.party (signer rq 0))
  tidy : Tidy Y rq (noted' Y rq) u
/-- Both signers have kept the batch. -/
structure Over (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (B : Books) (u : U) : Prop where
  idle : B.stage (signer rq 0) = none
  full : ∀ j, Full' plan (B.notes.party (signer rq j))
  calm : B.notes.forged = false
  tidy : Tidy Y rq (noted' Y rq) u
  runs : ∃ r : ERun, u.1.1.runs = [(Y.ex rq).runs Y.T.1 (some (Y.gs rq)) ((Y.ex rq).T + 11) 0, r] ∧ r.me = 1 ∧ r.request = some rq ∧
    r.sid = some (Y.name' rq) ∧ r.st.part = some ((Y.ex rq).P 1)
/-- The reply to body k and the states after it. -/
def Next (Y : Scene) (plan : nunatak.engine.Plan) (rq : Request) (k : ℕ) (a : Option Bytes) (B : Books) (u : U) : Prop :=
  if k ≤ (Y.ex rq).T + 10 then a = some (Y.wire rq (k + 1)) ∧ Mid Y plan rq (k + 1) B u else a = none ∧ Over Y plan rq B u
attribute [local irreducible] Ex.tr Ex.T
include ok old in
theorem tidy_wire {k : ℕ} (hk : k ≤ (Y.ex rq).T + 11) (z : Y.At rq k u) {D} (t : Tidy Y rq D u) {o u'}
    (e : Y.host (.inr (.bytes (who (k + 1)).val (Y.wire rq k))) u = pure (o, u')) : Tidy Y rq D u' := by
  intro i n d
  have T := (Y.ex rq).T_cases
  have get (j : Signer) : u.1.1.runs[j.val]? = some ((Y.ex rq).runs Y.T.1 (some (Y.gs rq)) k j) := by
    rw [z, ← Nat.zero_add j.val]; exact pair_get [] _ _
  have live : decide (who (k + 1) = 0 ∧ k = (Y.ex rq).T + 11) = false := decide_eq_false fun x => by
    have := (Y.ex rq).who_twelve; rw [x.2] at x; exact absurd (x.1.symm.trans this) (by decide)
  have view : (⟨Y.name' rq, who (k + 1), rq.plan, Y.gs rq, ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).mine,
      ((Y.ex rq).stAt Y.T.1 k (who (k + 1))).theirs, true⟩ : View gfField) = Y.receiver rq k := by
    rw [Ex.stAt_receiver]; rfl
  refine after_eq e (clean_bytes old d i (t i n d) (get _) (Ex.run_request ..) rfl (Ex.stAt_part ..) rfl ⟨Ex.stAt_failed .., live⟩
    ((congrArg (Y.unwrap · _) view).trans (Y.unwrap_wire ok (by omega))) ?_ (fun x hx => ?_) ?_)
  · refine ⟨_, List.mem_of_getElem? (get (who k)), _, rfl, rfl, (sub_sub_cancel 1 _).symm, rfl, ?_⟩
    show ((Y.ex rq).stAt Y.T.1 k (who k)).mine[((Y.ex rq).stAt Y.T.1 k (who (k + 1))).theirs.length]? = _
    rw [Ex.stAt_sender, Ex.stAt_receiver, Ex.tr_succ]
    exact List.getElem?_concat_length ..
  · rw [Option.mem_def, Ex.body, next_coin] at hx
    split at hx
    swap
    · exact absurd hx (by simp)
    obtain rfl := Option.some.inj hx
    rw [← Y.ex_seed]
    show _ = Nunatak.Engine.shown (((Y.ex rq).seed (pieceOf (1 - (1 - who k))) (Y.ex rq).sd).coins (1 - who k))
      (five (Inputs.coinsIn ((Y.ex rq).stAt Y.T.1 k (who (k + 1)))).length)
    rw [other_other, Ex.stAt_receiver]
    rfl
  · rintro st ⟨-, r', hr', hne, -, P', hP', h⟩
    have tab (j : Signer) (x y g st) : (Run.inputs gfField etaMac Y.K.a.2 ((Y.ex rq).run j x y g) rq (Y.name' rq)
        fun J _ => Y.seed rq.plan.roles J (Y.name' rq)).dealerTables ((Y.ex rq).P j) st = ((Y.ex rq).I j).dealerTables ((Y.ex rq).P j) st := by
      rw [← Y.inputs_eq rq j x y g]
      have a (J) : Agree rq.plan (Y.name' rq) (fun _ => Y.seed rq.plan.roles J (Y.name' rq)) (Y.seed rq.plan.roles J) :=
        ⟨rfl, by simp [old]⟩
      simp only [Inputs.dealerTables, Run.inputs, Scene.inputs, local_loc (a _) (a 2)]
      rfl
    have true : ∀ s s', ¬ FalseRel (((Y.ex rq).I 0).dealerTables ((Y.ex rq).P 0) s) (((Y.ex rq).I 1).dealerTables ((Y.ex rq).P 1) s') :=
      fun s s' => by
        rw [Scene.ex, Deal.tables_one _ _ _ known (Deal.onPlan_zero _), Deal.tables_two _ _ _ known (Deal.onPlan_zero _),
          known.lanes.2.2.1, not_not]
        exact Deal.holds_zero known rfl
    rw [z, pair_mem] at hr'
    obtain ⟨j, rfl⟩ := hr'.resolve_left List.not_mem_nil
    obtain rfl : (Y.ex rq).P j = P' := Option.some.inj ((Ex.stAt_part ..).symm.trans hP')
    have hne : j ≠ who (k + 1) := hne
    generalize who (k + 1) = w at h hne
    rcases signer_cases w with rfl | rfl <;> rcases signer_cases j with rfl | rfl
    · exact hne rfl
    · exact true _ _ ((congrArg₂ FalseRel (tab 0 st _ _ _) (tab 1 _ _ _ _)).mp ((if_pos rfl).mp h))
    · exact true _ _ ((congrArg₂ FalseRel (tab 0 _ _ _ _) (tab 1 st _ _ _)).mp ((if_neg one_ne_zero).mp h))
    · exact hne rfl
include hp ok old in
theorem passes_body {k : ℕ} (hk : k ≤ (Y.ex rq).T + 11) (z : Y.At rq k u) (t : Tidy Y rq (noted' Y rq) u) : ∃ o u',
    Y.host (.inr (.bytes (who (k + 1)).val (Y.wire rq k))) u = pure (some o, u') ∧ ∀ B : Books, B.notes.forged = false →
      B.stage (signer rq (who (k + 1))) = none → Bare' (B.notes.party (signer rq (who (k + 1)))) →
      (B.notes.party (signer rq (who (k + 1)))).working = none →
      (k = (Y.ex rq).T + 11 → B.stage (signer rq 0) = none ∧ Full' plan (B.notes.party (signer rq 0))) →
      (k ≠ (Y.ex rq).T + 11 → B.stage (signer rq (who k)) = some (.running (who k).val plan rq (Y.name' rq)) ∧
        Bare' (B.notes.party (signer rq (who k)))) →
      Passes Y (after (signer rq (who (k + 1))) (who (k + 1)).val plan rq (Y.name' rq) o) B u' fun a B u =>
        Next Y plan rq k a (B.note (signer rq (who (k + 1))) Note.forget) u := by
  obtain ⟨u', e, z', r, hr, hq, hs, set, rme, part⟩ := Y.takes_wire ok hk z
  have t' := tidy_wire ok old hk z t e
  refine ⟨_, u', e, fun B c n b w v s => passes_after (D := noted' Y rq) hp old hr hq hs fun B' u'' ru _ ti fo st ot me => ?_⟩
  have e11 := (Y.ex rq).who_eleven
  have ne : signer rq (who k) ≠ signer rq (who (k + 1)) := (signer_ne (who k)).symm
  have mine : (B'.note (signer rq (who (k + 1))) Note.forget).notes.party (signer rq (who (k + 1))) =
      (B'.notes.party (signer rq (who (k + 1)))).forget := note_self
  have theirs : (B'.note (signer rq (who (k + 1))) Note.forget).notes.party (signer rq (who k)) = B.notes.party (signer rq (who k)) :=
    (note_other ne).trans (ot _ ne)
  have full (d : (Y.ex rq).T + 10 ≤ k) :
      Full' plan ((B'.note (signer rq (who (k + 1))) Note.forget).notes.party (signer rq (who (k + 1)))) := by
    obtain ⟨n', en, f⟩ := keep_full hp ok old b w (b64Bytes (Y.name' rq))
    rw [if_pos (decide_eq_true d), en] at me
    rw [mine, ← Except.ok.inj me]; exact f
  have other (j) : j ≠ who (k + 1) → j = who k := (by decide : ∀ j i : Signer, j ≠ 1 - i → j = i) j _
  unfold Next
  split
  · rename_i last
    refine ⟨rfl, ru.trans (z' last), fun j hj => ?_, fo.trans c, fun x => ?_, ti t'⟩
    swap
    · rw [← e11, ← x]
      exact ⟨by change B'.stage _ = _; rw [st, if_pos (decide_eq_true (by omega))]; exact n, full (by omega)⟩
    by_cases hj' : j = who (k + 1)
    · subst hj'
      have d : ¬ decide ((Y.ex rq).T + 10 ≤ k) = true := by
        simp only [decide_eq_true_eq]; intro x; exact hj ⟨by rw [show k + 1 = (Y.ex rq).T + 11 by omega, e11], by omega⟩
      rw [if_neg d] at me st
      obtain ⟨y, hy, me⟩ := me
      refine ⟨by change B'.stage _ = _; rw [st, update_self], ?_⟩
      rw [mine, me, Note.forget, if_pos (by simp [hy])]; exact b
    · obtain rfl := other j hj'
      refine ⟨?_, theirs ▸ (s (by omega)).2⟩
      change B'.stage _ = _
      rw [st]
      split
      · exact (s (by omega)).1
      · rw [update_of_ne ne]; exact (s (by omega)).1
  · have x : k = (Y.ex rq).T + 11 := by omega
    have w : who (k + 1) = 1 := by rw [x]; exact (Y.ex rq).who_twelve
    refine ⟨rfl, ?_, fun j => ?_, fo.trans c, ti t', r, ?_, rme.trans w, hq, hs, w ▸ part x⟩
    rotate_left 2
    · rw [ru, set, z, w, x]; rfl
    · change B'.stage _ = _
      rw [st, if_pos (decide_eq_true (by omega))]; exact (v x).1
    · by_cases hj' : j = who (k + 1)
      · exact hj' ▸ full (by omega)
      · obtain rfl := other j hj'
        rw [theirs, show who k = 0 from x ▸ e11]; exact (v x).2
include hp ok old in
theorem passes_running {k : ℕ} (hk : k ≤ (Y.ex rq).T + 11) (h : Mid Y plan rq k B u) :
    Passes Y (Batch.exchange (signer rq (who (k + 1))) (Y.wire rq k)) B u (Next Y plan rq k) := by
  have e12 := (Y.ex rq).who_twelve
  unfold Batch.exchange
  refine .get ?_
  have me := h.stage (who (k + 1)) fun x => by rw [x.2] at x; exact absurd (x.1.symm.trans e12) (by decide)
  simp only [me.1]
  obtain ⟨o, u', e, next⟩ := passes_body hp ok old hk h.runs h.tidy
  refine .step (semA_enter ..) (.bind (.try (.ask e (.step (semA_given_some ..)
    (.mono (next _ (by exact h.calm) (update_self ..) (bare_enter me.2) (congrArg Note.working note_self) (fun x => ?_)
      fun x => ?_) fun a B u x => .step (semA_note ..) (.ret x))))))
  · have e : who (k + 1) = 1 - 0 := by rw [x, e12]; rfl
    have ne : signer rq 0 ≠ signer rq (who (k + 1)) := by rw [e]; exact (signer_ne 0).symm
    exact ⟨(update_of_ne ne ..).trans (h.shut x).1, by
      rw [show (B.enter _ none).notes.party (signer rq 0) = _ from note_other ne]; exact (h.shut x).2⟩
  exact ⟨(update_of_ne (signer_ne (who k)).symm ..).trans (h.stage _ fun y => x y.2).1, bare_enter (h.stage _ fun y => x y.2).2⟩
include hp ok old in
theorem passes_joined (h : Dealt' Y plan rq B u) :
    Passes Y (Batch.exchange (rq.plan.roles 2) (le 4 (partTwo Y rq).length ++ partTwo Y rq ++ Y.wire rq 0)) B u
      (Next Y plan rq 0) := by
  have l := twoLen_lt ok
  unfold Batch.exchange
  refine .get ?_
  simp only [h.two]
  refine .step (semA_enter ..) (.bind (.try (.unseen h.calm.2.1 old h.tidy fun u₁ z w => .step (holdsOld_eq (no_old hp old)) ?_)))
  simp only [framed_eq' (show (partTwo Y rq).length < 2 ^ 32 by rw [partTwo_length]; omega)]
  rw [if_neg (not_not.2 partTwo_length)]
  have hr : u₁.1.1.runs[1]? = some ((Y.ex rq).run 1 fresh false none) := by rw [z, h.runs]; rfl
  have key := host_part Y (rq := rq) (sd := Y.name' rq) hr
    (Ex.run_request ..) rfl ⟨rfl, rfl, rfl⟩ (.inr (twoOf rq.plan (partTwo Y rq))) (toB32 ((partTwo Y rq).drop (twoLen rq.plan))) rfl
  change match Y.opened (Y.inputs ((Y.ex rq).run 1 fresh false none) rq (Y.name' rq)) _ _ with | none => _ | some P => _ at key
  rw [opened_two'] at key
  obtain ⟨u', e, -, s⟩ := (if_neg (show ¬ (1 : Signer) = 0 by decide)).mp key
  change Sees u' (u₁.1.1.setRun 1 { (Y.ex rq).run 1 fresh false none with
    st := _, gs := some (val Y.T.1 ((Y.inputs ((Y.ex rq).run 1 fresh false none) rq (Y.name' rq)).digests _)) }) _ at s
  rw [Y.inputs_eq, val_ev, show ev Y.T.1 (((Y.ex rq).I 1).digests ((Y.ex rq).P 1)) = Y.gs rq from
    Deal.digests_two _ _ _ known (Deal.onPlan_zero _)] at s
  have z' : Y.At rq 0 u' := by
    rw [Scene.At, s.1.runs, RState.setRun, z, h.runs]
    exact congrArg (fun st => [_, (Y.ex rq).run 1 st false (some (Y.gs rq))]) (by rw [Ex.stAt, if_neg (by decide), tr_zero]; rfl)
  obtain ⟨o, u₂, e₂, next⟩ := passes_body hp ok old (Nat.zero_le _) z' fun i n d =>
    after_eq e (clean_part old d i (w i n d) hr (Ex.run_request ..) rfl _ _ ⟨_, List.mem_singleton_self _, rfl, rfl, given_two⟩)
  refine .ask e (.step (semA_given_some ..) (.ask e₂ (.step (semA_given_some ..) (.step (semA_see ..)
    (.mono (next _ (by exact h.calm.1) (update_self ..) (by exact bare_enter (h.bare _))
      (show ((B.enter (rq.plan.roles 2) none).notes.party (rq.plan.roles 2)).working = none from congrArg Note.working note_self)
      (by omega) fun _ => ?_) fun a B u x => .step (semA_note ..) (.ret x))))))
  exact ⟨(update_of_ne (ne_roles _).symm ..).trans h.one, by exact bare_enter (h.bare _)⟩

end Refine.Nunatak.Whole
