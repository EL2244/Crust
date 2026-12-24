import Refine.SeedEngineFirm.Proof.Honest.Pair.Ends
/-! # The invariant holds in all states that party and coordinator reach -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes
open Safe (Good now_eq)
variable {x y : Member} {P : Plan} {D D' : Desk} {m replies : List Bytes} {out : Bytes} {aes : Cipher} {k : keys.Keys}

/-! ## Starts -/
theorem join_words (h : FirmOk x.plan) : (x.words aes k 0)[0]! = wholeOf (deg x.plan) .K 1
    (wordOf aes k (wordLabel x.views[0]! 0 x.views[0]!) (preparers x.plan) [askFor .K (wordCount (deg x.plan) .K 1) (0, 1)] 0 x.me) := by
  simp [Member.words, asks, worded, committed, commit_zero h]
theorem join_each (h : FirmOk x.plan) (w : Weights) : Each [.K] [(x.words aes k 0)[0]!.scale w] :=
  .cons ⟨by simp [Free], .scale (by rw [join_words h]; simp [wholeOf, Vec.Has, Vec.ks]) _⟩ .nil
theorem start_posted {c s q held coins} (h : FirmOk P) (e : Member.start aes k c s q held P coins = .ok (x, out)) :
    x.plan = P ∧ x.On k ∧ Posted x (blank x.rid 0) out := by
  unfold Member.start at e
  split at e
  swap
  · cases e
  rename_i a
  cases e
  exact ⟨rfl, ⟨rfl, rfl, a.2.2.2.2.2.2.2.1.symm, rfl⟩, .commit _ (if_neg nofun) rfl ⟨fun _ e => (Option.some.inj e).symm, rfl, rfl⟩
    (fun _ => ⟨fun _ _ _ _ => rfl, nofun⟩) rfl (by rw [entry_opens (join_each (by exact h) _) (secret_length ..)]; nofun) rfl rfl⟩
theorem open_idle {id names coins} (h : FirmOk P) (e : Member.open aes k id names P coins = .ok x) : x.plan.run = true ∧ Idle x (blank x.rid 1) := by
  unfold Member.open Online.start at e
  split at e
  swap
  · cases e
  rename_i c
  dsimp only at e
  obtain ⟨m, em⟩ := Safe.masks_keeps (aes := aes) (k := k) (Online.room ⟨⟨{ P with nodes := .new _ }, k.me.val, bytes k.«name».val, id, id, .Ready, 0,
    ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none, [], [], [], printOf k, List.replicate 32 0⟩, names, []⟩ P) 0
  generalize Online.masks aes k _ 0 = a at *
  obtain ⟨_ | u, y⟩ := a <;> cases e
  dsimp only at em
  subst em
  refine ⟨c.2.1, fun t => (nomatch (now_eq t nofun).2), fun _ => ⟨⟨fun _ e => (Option.some.inj e).symm, rfl, rfl⟩,
    fun b => (nomatch c.2.1.symm.trans b), fun b => (nomatch c.2.1.symm.trans b), fun d e => ?_⟩, fun t => nomatch (now_eq t nofun).2⟩
  exact nomatch (commit_zero h).symm.trans e

/-! ## send -/
theorem Along.on (a : Along x y) (h : x.On k) : y.On k :=
  ⟨h.1.trans a.2.1.symm, h.2.1.trans a.2.2.2.2.2.2.2.1.symm, a.1 ▸ h.2.2.1, h.2.2.2.trans a.2.2.2.2.2.2.2.2.1.symm⟩
theorem ends_ok {α : Type} {a : Member.Move α} {u} (e : Member.ends a = (.ok u, y)) : a = (.ok u, y) := by
  obtain ⟨_ | _, z⟩ := a
  exacts [(nomatch e), e]
theorem in_round (C : Safe.Core x.toParty) (now : x.now = .Working) (I : Idle x D) (S : Sent x y out) : InRound y D out := by
  obtain ⟨E, N, hand, bound⟩ := I.working now
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, a10⟩ := S.same
  obtain ⟨t, ⟨T1, T2, T3⟩, T⟩ := S.tail
  have rk : rank y = rank x := by rw [rank, a1, a2, rank]
  have la : lockAt y = lockAt x := by rw [lockAt, a1, rk, lockAt]
  have nt : note y = note x := by simp only [note, Member.secret, a2, a3, a6, a7]
  have rev : ∀ c ∈ revealIn x.plan (x.done + 1), let label := labelAt x.plan x.rid c; let view := x.views[x.done - 1]!
      let entry := tailOf x.plan (x.done + 1) x.me out
      Bound x D label view (ringsOf x.plan c) entry ∧ t = some ⟨label, view, entry, some (rootOf label view D.commits), true⟩ := fun c hc => by
    obtain ⟨entry, b, e⟩ := bound c hc
    obtain ⟨p, hp, e1, e2⟩ := T2 (Option.isSome_iff_exists.2 ⟨c, hc⟩)
    obtain rfl := Option.some.inj (hp.symm.trans e)
    exact ⟨e1 ▸ b, e1 ▸ e2⟩
  refine ⟨a1 ▸ a5 ▸ S.round, by unfold Even; rw [a4, a5, a6]; exact E, by unfold Notes; rw [a1, a5, a10, la, nt]; exact N, a1 ▸ a5 ▸ S.phase, ?_,
    a1 ▸ a2 ▸ a5 ▸ S.reads, a1 ▸ a2 ▸ a5 ▸ S.lists, ?_, ?_, ?_⟩
  · rw [a1, a2, a5, sentFirm, ← Nat.add_sub_cancel' S.room, ← List.length_drop]
    refine congrArg _ (show (tailOf ..).length = _ from ?_)
    unfold tails
    cases q : revealIn x.plan (x.done + 1) with
    | some c => exact entry_length (rev c q).1.2.2
    | none =>
      cases q' : commitIn x.plan (x.done + 1) with
      | none => rw [T3 q' q]; rfl
      | some c => obtain ⟨_, -, e, -⟩ := T1 c q'; rw [e]; exact Desk.digest_length ..
  · rw [a1, a2, a5, la, nt]
    exact fun b d i hi c s => hand b d ▸ S.note b d i hi _ c s (lock_facts C.1 b (rank_lt C)).2.2.2.1
  · rw [a1, a2, a3, a4, a5]
    intro c hc
    obtain ⟨entry, e1, e2, e3⟩ := T1 c hc
    refine ⟨entry, e1, e2, (T ?_).trans e3⟩
    have := S.phase.2
    rwa [if_neg fun q => ?_] at this
    obtain ⟨d, q⟩ := Option.isSome_iff_exists.1 q.1
    exact nomatch (Desk.revealIn_some C.1 q).2.2.symm.trans hc
  · unfold Bound
    rw [rk, a1, a2, a3, a5, a6]
    exact fun c hc => ⟨(rev c hc).1, fun p => (T p).trans (rev c hc).2⟩
theorem send_posted (W : Words64) (B : Proof.Below) {X : Ext} (A : Aes X aes) (K : Either k) (G : Good x) {r} (R : Acts r x) (I : Idle x D)
    (e : x.send aes k = .ok (.ok out, y)) : y.plan = x.plan ∧ y.On k ∧ Posted y D out := by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e
  have fit : x.On k := not_not.1 ‹_›
  split at e
  · rename_i c
    cases halts_pure.1 e
    obtain ⟨a, b, d, f⟩ := I.locked c.1 c.2
    exact ⟨rfl, fit, .lock ((if_neg nofun).trans (now_eq c.1 nofun).2) rfl a b d f rfl⟩
  split at e
  · rename_i c
    obtain ⟨se, E, N, entry, b, t⟩ := I.joining c
    replace e := ends_ok (halts_pure.1 e)
    simp only [Member.reveal, t, Option.isSome_some, and_self, if_true] at e
    cases e
    refine ⟨rfl, fit, .reveal c ?_ E N b rfl⟩
    have := (R.joining (now_eq c nofun).2).2.2
    rw [show (x.sent.set 0 out)[0]! = out by simp [this]]
    exact List.ne_nil_of_length_pos (by rw [join_bytes b.2.2]; omega)
  split at e
  swap
  · cases halts_pure.1 e
  obtain ⟨a, ea, e⟩ := halts_map.1 e
  have S := round_sent W B A K G R fit ‹_› (ends_ok e ▸ ea)
  exact ⟨S.same.1, S.same.on fit, .round (in_round G.1 ‹_› I S)⟩
theorem take_plan {reply a} (e : x.take aes k reply = .ok a) : a.2.plan = x.plan := by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; rfl
  replace e := halts_map.1 e
  obtain ⟨b, e, rfl⟩ := e
  suffices b.2.plan = x.plan by rcases (closing_is (x := x) b).2 with q | q <;> exact (congrArg (·.plan) q).trans this
  split at e
  · unfold Member.joining at e
    split at e
    · rw [← halts_pure.1 e, root_keeps]
    split at e
    · rw [← halts_pure.1 (need_bind.1 e).2]
    · rw [← halts_pure.1 e]
  by_cases s : x.stage = .Sent ∧ reply.length = repliedFirm x.plan (x.done + 1) x.me ∧ ∀ i < (places x.plan (x.done + 1)).length, x.openedAt reply i ≠ none
  · obtain ⟨_, _, -, _, q⟩ := taken_is s.1 s.2.1 s.2.2 e
    obtain ⟨_, _, _, q', -⟩ := Safe.takeTail_keeps _ _ _
    rw [q, q']; rfl
  · simp only [Member.taken] at e
    split at e
    · rw [← halts_pure.1 e]
    split at e
    · rw [← halts_pure.1 e]
    split at e
    · rw [← halts_pure.1 e]
    rename_i c1 c2 c3
    exact (s ⟨not_not.1 c1, not_not.1 c2, fun i hi c => c3 ⟨i, hi, c⟩⟩).elim

/-! ## Steps between messages -/
theorem commit_old {Q : Plan} {d : ℕ} (h : FirmOk P) (E : Extends P Q d) {c} (e : commitIn P d = some c) :
    commitIn Q d = some c ∧ ringsOf P c = ringsOf Q c ∧ (tallies P)[c]!.«name» = (tallies Q)[c]!.«name» := by
  obtain ⟨lt, ec⟩ := Desk.commitIn_some e
  have old : c < (tallies Q).length := by
    by_contra n
    have T := Desk.tally_ok h lt
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
    have := E.kinds.1.tallies.2 _ (Safe.post (l := tallies P) (Nat.le_of_not_lt n) lt) t ht
    have := (T.tests t ht).weighed.1
    omega
  have pr : (tallies Q).map (fun c => { c with rule := 0#u64 }) <+: (tallies P).map fun c => { c with rule := 0#u64 } := E.kinds.1.tallies.1
  have nm := pr.getElem (i := c) (by simpa using old)
  simp only [List.getElem_map, program.firm.Tallied.mk.injEq] at nm
  obtain ⟨-, t, cm⟩ := Safe.tally_old E old
  obtain ⟨c', e'⟩ := Option.isSome_iff_exists.1 (Desk.commitIn_isSome.2 ⟨c, old, cm ▸ ec⟩)
  obtain ⟨l', q⟩ := Desk.commitIn_some e'
  obtain rfl := Safe.commit_once h (Safe.tally_old E l').1 lt (by rw [(Safe.tally_old E l').2.2, q, ec])
  exact ⟨e', by rw [ringsOf, t, ringsOf], by rw [getElem!_pos (tallies P) _ lt, getElem!_pos (tallies Q) _ old]; simp [nm]⟩
theorem grow_idle (h : FirmOk P) (I : Idle x D) (e : x.grow aes k P = (.ok (), y)) (u) :
    y = (x.grow aes k P).2 ∧ y.plan.run = true ∧ Idle y { D with publics := u } := by
  refine ⟨by rw [e], ?_⟩
  unfold Member.grow at e
  split at e
  swap
  · cases e
  rename_i now
  obtain ⟨e1, rfl⟩ := Prod.mk.inj (ends_ok e)
  unfold Online.grow at e1 ⊢
  split at e1
  swap
  · cases e1
  rename_i c
  rw [if_pos c]
  obtain ⟨m, em⟩ := Safe.masks_keeps (aes := aes) (k := k) (x.toOnline.room P) x.plan.regions.val.length
  generalize Online.masks aes k _ _ = a at *
  obtain ⟨_ | _, z⟩ := a
  · cases e1
  dsimp only at em
  subst em
  have X := c.2.2
  obtain ⟨E, -, -, b⟩ := I.working now
  refine ⟨X.runs.1, fun t => (nomatch now.symm.trans t), fun _ => ⟨E, fun r => (nomatch X.runs.1.symm.trans r),
    fun r => (nomatch X.runs.1.symm.trans r), fun d hd => ?_⟩, fun t => nomatch now.symm.trans t⟩
  obtain ⟨q1, q2, q3⟩ := commit_old h X hd
  obtain ⟨entry, b1, b2⟩ := b d q1
  have pr : preparers P = preparers x.plan := by rw [preparers, X.runs.2.2.2.1]; rfl
  refine ⟨entry, ?_⟩
  simp only [Bound, rank, labelAt, ranks, allTargets, Online.ends, Online.room, pr, X.runs.2.2.2.1, q2, q3] at b1 b2 ⊢
  exact ⟨b1, b2⟩
/-- A step that changes the memory or the sums that wait, but no note of the lock. -/
theorem Idle.put (I : Idle x D) (C : Safe.Core x.toParty) {m : Mem} {w} (h : x.plan.run = false → ∀ p ∈ locks x.plan, m.handed p = x.mem.handed p ∧
    ∀ u ∈ (step x.plan p).public, m.publics u.val = x.mem.publics u.val) : Idle { x with mem := m, waiting := w } D :=
  have n (N : Notes x D) : Notes { x with mem := m, waiting := w } D :=
    fun r => ⟨fun p hp u hu => ((h r p hp).2 u hu).trans ((N r).1 p hp u hu), (N r).2⟩
  ⟨fun t => let ⟨a, b, c, d⟩ := I.joining t; ⟨a, b, n c, d⟩, fun t => let ⟨a, b, c, d⟩ := I.working t
    ⟨a, n b, fun r z => (h r _ (lock_facts C.1 r (rank_lt C)).1).1.trans (c r z), d⟩, fun t s => let ⟨a, b, c⟩ := I.locked t s; ⟨a, n b, c⟩⟩
theorem gift_idle (I : Idle x D) (C : Safe.Core x.toParty) (N : OwnNotes x.plan) {z} (g : Gift x.toParty z)
    (h : ∀ p ∈ locks x.plan, z.mem.handed p = x.mem.handed p) : (x.on z).plan = x.plan ∧ Idle (x.on z) D := by
  have pub {i v} (gv : (shown x.plan i).given = true) {p} (hp : p ∈ locks x.plan) {u} (hu : u ∈ (step x.plan p).public) :
      update x.mem.publics i v u.val = x.mem.publics u.val := update_of_ne (fun e => by simp [← e, (N p hp u hu).1] at gv) ..
  cases g with
  | give => exact ⟨rfl, I.put C fun _ p hp => ⟨rfl, fun _ _ => rfl⟩⟩
  | «show» _ _ _ _ a => exact ⟨rfl, I.put C fun _ p hp => ⟨rfl, fun _ => pub a.2.1 hp⟩⟩
  | picks _ _ a => exact ⟨rfl, I.put C fun _ p hp => ⟨rfl, fun _ => pub a.2.1.1 hp⟩⟩
  | enter => exact ⟨rfl, I.put C fun _ p hp => ⟨rfl, fun _ _ => rfl⟩⟩
  | hand => exact ⟨rfl, I.put C fun _ p hp => ⟨h p hp, fun _ _ => rfl⟩⟩
  | factors _ _ a => exact (Safe.no_factors C.1 a).elim
theorem Notes.give (N : OwnNotes x.plan) (C : Safe.Core x.toParty) {i v} (gv : (shown x.plan i).given = true) (n : Notes x D) :
    Notes x { D with publics := update D.publics i v } := fun r =>
  have off {p} (hp : p ∈ locks x.plan) {u} (hu : u ∈ (step x.plan p).public) : update D.publics i v u.val = D.publics u.val :=
    update_of_ne (fun e => by simp [← e, (N p hp u hu).1] at gv) ..
  ⟨fun p hp u hu => ((n r).1 p hp u hu).trans (off hp hu).symm,
    fun d u hu => (off (lock_facts C.1 r (rank_lt C)).1 hu).trans ((n r).2 d u hu)⟩

/-! ## All states -/
/-- The invariant. -/
def Inv (aes : Cipher) (k : keys.Keys) (x : Member) (D : Desk) (o : Option Bytes) : Prop :=
  Member.Reached aes x ∧ OwnNotes x.plan ∧ o.elim (Idle x D) fun out => x.On k ∧ Posted x D out
theorem logs_of {r} (R : Acts r x) : Logs x := ⟨R.logs.1, R.logs.2.1, R.logs.2.2.1⟩
theorem answer_ok {b} (e : answer P D m b = (.ok replies, D')) : ∃ c, coordinateFirm P { D with more := c } m = (.ok replies, D') := by
  rcases answer_cases (P := P) (D := D) (m := m) b with c | ⟨c, q⟩
  · rw [e] at c; cases c
  · exact ⟨c, q ▸ e⟩
theorem beside_inv (W : Words64) (B : Proof.Below) (S : SafeFirm) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Either k) {o}
    (h : Beside aes k x D o) : Inv aes k x D o := by
  induction h with
  | start c s q held P coins x out h a b e =>
    exact ⟨.start k c s q held P coins x out K h a b e, (start_posted h e).1 ▸ own_notes h, (start_posted h e).2⟩
  | «open» id coins names P x h e =>
    have R := Member.Reached.open k id coins names P x K h e
    exact ⟨R, own_notes (S W X aes A L x R).1, (open_idle h e).2⟩
  | send x D out y _ e ih =>
    obtain ⟨r, R⟩ := (S W X aes A L x ih.1).2.1
    obtain ⟨a, b⟩ := send_posted W B A K (Safe.reached_good ih.1) R ih.2.2 e
    exact ⟨.send x k _ ih.1 K e, a ▸ ih.2.1, b⟩
  | reply x D out m b replies D' a _ em ea e ih =>
    obtain ⟨R, N, fit, h⟩ := ih
    obtain ⟨r, R'⟩ := (S W X aes A L x R).2.1
    obtain ⟨c, ea⟩ := answer_ok ea
    obtain ⟨len, q, -⟩ := (h.change (u := D.publics) (b := c) id).reply (aes := aes) W B (Safe.reached_good R) (logs_of R') N fit em ea
    refine ⟨?_, take_plan e ▸ N, (q a e).2⟩
    by_cases live : x.now = .Joining ∨ x.now = .Working
    · obtain ⟨v, -, ev⟩ := spec_imp_exists (vec_spec _ (len live))
      exact .take x k v.deref a R K (by rwa [deref_val, ev])
    · rw [take_off (fun t => live (.inl t)) fun t => live (.inr t)] at e
      cases e
      exact R
  | grow x D P y _ h e ih =>
    obtain ⟨ey, -, I⟩ := grow_idle h ih.2.2 e _
    have R : Member.Reached aes y := ey ▸ .grow x k P ih.1 K h
    exact ⟨R, own_notes (S W X aes A L y R).1, I⟩
  | settle x D _ ih =>
    refine ⟨.settle x ih.1, ?_⟩
    unfold Member.settle
    split
    · exact ⟨ih.2.1, Idle.put ih.2.2 (Safe.reached_good ih.1).1 fun _ _ _ => ⟨congrFun (form_handed _) _, fun _ _ => congrFun (Safe.form_publics _) _⟩⟩
    · exact ⟨ih.2.1, idle_stop⟩
  | gift x D y _ g h ih =>
    obtain ⟨a, b⟩ := gift_idle ih.2.2 (Safe.reached_good ih.1).1 ih.2.1 g h
    exact ⟨.gift x y ih.1 g, a ▸ ih.2.1, b⟩
  | pour x D t Q s u y _ a b e ih =>
    have R : Member.Reached aes y := by simpa [e] using Member.Reached.pour x t x.me Q s u ih.1 a b
    have C := (Safe.reached_good ih.1).1
    unfold Member.pour at e
    split at e
    swap
    · cases e
    rename_i c
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ends_ok e)
    exact ⟨R, ih.2.1, Idle.put ih.2.2 C fun r => absurd c.2.1 (C.1.batch r).alone.1⟩
  | given x D o i v _ g ih =>
    have n := Notes.give (D := D) (v := v) ih.2.1 (Safe.reached_good ih.1).1 g
    refine ⟨ih.1, ih.2.1, ?_⟩
    cases o
    exacts [Idle.publics ih.2.2 n, ⟨ih.2.2.1, ih.2.2.2.change (b := D.more) n⟩]
theorem deskSpares (B : Proof.Below) (S : SafeFirm) : DeskSpares := fun W X aes A L k x D out m b U K h em e => by
  obtain ⟨R, -, -, h⟩ := beside_inv W B S A L K h
  obtain ⟨r, R'⟩ := (S W X aes A L x R).2.1
  have C := (Safe.reached_good R).1
  rcases answer_cases (P := x.plan) (D := D) (m := m) b with c | ⟨c, q⟩
  · rw [e] at c; cases c
  · exact (rank_mem C).2 ▸ (h.change (u := D.publics) (b := c) id).spares C (logs_of R') em U (q ▸ e)
theorem partyFollows (B : Proof.Below) (S : SafeFirm) : PartyFollows := fun W X aes A L k x D out m b replies D' K h em e => by
  obtain ⟨R, N, fit, h⟩ := beside_inv W B S A L K h
  obtain ⟨r, R'⟩ := (S W X aes A L x R).2.1
  obtain ⟨c, e⟩ := answer_ok e
  obtain ⟨-, q, l⟩ := (h.change (u := D.publics) (b := c) id).reply (aes := aes) W B (Safe.reached_good R) (logs_of R') N fit em e
  exact ⟨fun a ea => (q a ea).1, l⟩

end Refine.SeedEngineFirm.Honest.Pair
