import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsPlan
/-! # The inner steps of the batch and of the phase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (ownOf outOf)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {α β : Type} (U : Sequel)

/-- The run b of party j on the batch has taken n replies and has sent the message x. -/
structure Fly {H O Q : Type} {R : Q → Type} (n : ℕ) (j : Sit) (x : Message Tri) (b : Run Tri H O Q R β) (s : Outgoing Tri O) (k) : Prop where
  (party : b.party = j) (task : b.transcript.task = tB U.key) (len : b.transcript.past.length = n) (quiet : ∀ r ∈ b.transcript.past, r.request.1 = [])
  (wait : b.wait = some k) (head : b.log.head? = some (s, x))
def ShapesB (j : Sit) (p : PreCommit Tri (PrepResult Tri)) (past : List (Broadcast Tri)) : Prop :=
  ∃ fin live, Follows (MoulinMajority.Linking.Keep.okEarly (tB U.key) j) (fun _ => True) (fun _ _ => True) fin p past live
def EarlyB (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ b s k, m = { batch := some b } ∧ Fly U n j (U.B n j) b s k ∧ U.p n j = .send s k ∧
  ByteMove.Hand.Has (tB U.key) U.T 0 U.B n j b.own ∧ b.own.dither = 0 ∧ ShapesB U j (.send s k) b.transcript.past ∧ ∀ r ∈ b.transcript.past, r.word = 0
def LateB (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ a b s k, m.batch = some a ∧ a.transcript.task = tB U.key ∧ m.phases 0 = some b ∧ m.phases 1 = none ∧
  Fly U (17 + n) j (U.B (17 + n) j) b s k ∧ b.result = none ∧ U.q n j = .send s k ∧ b.own = U.own j
def HoldsB (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := if n < 17 then EarlyB U n j m else LateB U (n - 17) j m
def ReadyB (j : Sit) (m : Memory Tri) : Prop := ∃ a b, m.batch = some a ∧ a.transcript.task = tB U.key ∧ m.phases 0 = some b ∧ m.phases 1 = none ∧
  b.transcript.task = tB U.key ∧ b.result = some (some (U.pool j)) ∧ b.own = U.own j
def WaveB (n : ℕ) (j : Sit) (m : Memory Tri) : Prop := ∃ a b s k, m.batch = some a ∧ a.transcript.task = tB U.key ∧ m.phases 1 = some b ∧ b.party = j ∧ b.own = U.own j ∧
  U.qW n j = .send s k ∧ b.wait = some k ∧ b.log.head? = some (s, U.BW n j) ∧ Phased U.key n (faceAt b) ∧
  (n = 5 → (b.transcript.past.headD {}).list = listOf (tB U.key) (FW U.key 4) (U.BW 4))
variable {U} {j : Sit} {n : ℕ} {m : Memory Tri} {g : (x : Need Tri) → x.Ans} {level : List KeyInfo → ℕ → ℕ} {c : MoulinMajority.Sessions.Coins Tri}
theorem ShapesB.next {s k past} (h : ShapesB U j (.send s k) past) (r l) : ShapesB U j (k r l) (r :: past) := let ⟨f, _, h⟩ := h; ⟨f, _, h.2 r l⟩
theorem ShapesB.echo {s k past} (h : ShapesB U j (.send s k) past) (e : ((FB U.key past.length).find? MoulinMajority.Linking.Field.Tags).isSome = false) : s.echo = ∅ := by
  obtain ⟨_, _, h⟩ := h
  have := h.1.2.1
  unfold MoulinMajority.Linking.Shaped at this
  rw [show ((tB U.key).rounds.getD past.length []).find? MoulinMajority.Linking.Field.Tags = none from Option.isSome_eq_false_iff.1 e |> Option.isNone_iff_eq_none.1] at this
  exact this
theorem share_at (hj : j ∈ new) (key : KeyInfo) (v) : MoulinMajority.Sessions.share [(j, key, v)] (tB key) j = some v := by simp [MoulinMajority.Sessions.share, State.share, Task.parties, hj]
theorem tB_ok {key : KeyInfo} (h : key.committee = 1) : (tB key).Ok :=
  ⟨by show new ⊆ Tri.members key.committee; rw [h], ⟨⟨3, by decide⟩, show _ ∈ new by decide⟩, show 3 ≤ #new by decide, le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩
theorem eval_proceed (t) (a : Phase Tri) (p) : eval g (MoulinMajority.Sessions.proceed t a p) = eval g (send t true a (servedW (fun z => g (.ora z)) p).2) := by
  rw [MoulinMajority.Sessions.proceed, eval_bind, eval_asked]
theorem up_at {γ : Type} {d : DecidableEq ℕ} (f : ℕ → γ) (k : ℕ) (v : γ) : @update _ _ d f k v k = v := @update_self _ _ d k v f
/-- Round 2. -/
theorem begin_at (ok : U.Batch) (hj : j ∈ new) (hT : ∀ i out, g (.stream (tB U.key) i out) = if out then U.T j i else U.T i j) :
    ∃ b y m, eval g (MoulinMajority.Sessions.step level j [(j, U.key, U.v j)] c {} 0 (.inl (.other (.task (tB U.key))) : Command (types Tri Unit) ⊕ _)) = ((.sent b, y), m) ∧
      HoldsB U 1 j m := by
  obtain ⟨s₀, k₀, e₀, -, -, -, nx⟩ := ok.early 0 (by omega) j hj
  obtain ⟨s, k, e, -, bd, -⟩ := ok.early 1 (by omega) j hj
  have fit : U.Fits 0 {} → k₀ {} 0 = .send s k := fun f => (nx {} f).trans e
  have tok := tB_ok ok.home
  have sh₀ : ShapesB U j ((tB U.key).plan.party (tB U.key) j) [] := ⟨_, 0, (MoulinMajority.Linking.Core.member_shape (i := j) tok (mem_union_left _ hj)).follows⟩
  have one : k₀ {} 0 = .send s k := by
    have := ok.first j hj
    rw [e₀] at this
    let r₀ : Broadcast Tri := { audited := range 4 }
    have f₀ : U.Fits 0 r₀ := ⟨rfl, funext fun i => rfl, rfl, rfl, rfl⟩
    rw [← e, ← nx r₀ f₀]
    cases this; rfl
  have sh : ShapesB U j (.send s k) [{}] := by rw [← ok.first j hj, e₀] at sh₀; exact one ▸ sh₀.next {} 0
  have has : ByteMove.Hand.Has (tB U.key) U.T 0 U.B 1 j ⟨fun i => (U.T j i, U.T i j), 0, 0⟩ := ⟨fun _ => rfl, fun u => by omega⟩
  show ∃ b y m, eval g (MoulinMajority.Sessions.begin _ _ _ _) = _ ∧ _
  unfold MoulinMajority.Sessions.begin
  rw [if_pos ⟨rfl, tok, rfl, hj, by rw [share_at hj]; rfl⟩, eval_bind, ← ok.first j hj, e₀]
  dsimp only
  generalize hk : eval g (each Tri.n _) = ks
  obtain rfl : ks = fun i => (U.T j i, U.T i j) := by
    rw [← hk, eval_each]; funext i; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, hT, hT]; rfl
  rw [one, eval_bind, eval_send, eval_pure]
  dsimp only
  rw [bd _ has]
  refine ⟨_, _, _, rfl, (if_pos (by omega)).mpr ⟨_, s, k, rfl, ⟨rfl, rfl, rfl, by simp, rfl, rfl⟩, e, has, rfl, sh, by simp⟩⟩
/-- A later reply of the batch. -/
theorem reply_at (ok : U.Batch) (hj : j ∈ new) (ora : ∀ z, g (.ora z) = fineTable z) (h1 : 1 ≤ n) (hn : n < 19) (h : HoldsB U n j m) {r : Broadcast Tri} (fit : U.Fits n r) (rq : r.request = ([], []))
    (hc : nth (c j) = 0) (check : ∀ i e late past, i ≠ j → i ∈ new → (e = listOf (tB U.key) (FB U.key n) (U.B n) i ∧ (((FB U.key n).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 17 ≤ n) ∨
      e = handOf (tB U.key) (FB U.key n) (U.B n) j false i ∧ 17 ≤ n) → g (.check (tB U.key) i late past e 0) = true) :
    ∃ x y m', eval g (MoulinMajority.Sessions.step level j [(j, U.key, U.v j)] c m 0 (.inr (.reply r (handOf (tB U.key) (FB U.key n) (U.B n) j) 0) : Command (types Tri Unit) ⊕ _)) = ((x, y), m') ∧
      if n < 18 then (∃ b, x = .sent b) ∧ HoldsB U (n + 1) j m' else x = .quiet ∧ ReadyB U j m' := by
  have go : (fun z => g (.ora z)) = fineTable := funext ora
  have more {past : List (Broadcast Tri)} (q : ∀ x ∈ past, x.request.1 = []) : ∀ x ∈ r :: past, x.request.1 = [] := fun x u =>
    (List.mem_cons.1 u).elim (fun e => by rw [e, rq]) (q x)
  unfold HoldsB at h
  split_ifs at h with c₁
  · obtain ⟨b, s, k, rfl, fl, e, has, d0, sh, wd⟩ := h
    obtain ⟨s', k', e', sp, -, ls, nx⟩ := ok.early n c₁ j hj
    cases e.symm.trans e'
    have hr := eval_hear g (tB U.key) false b (r := r) (handed := handOf (tB U.key) (FB U.key n) (U.B n) j) (tags := 0) fl.wait fl.head r.list (by rw [sp]; rfl)
      (fun u => by rw [fl.party, fit.2.1, ls u]) fun i u => by
        rw [fl.party] at u
        refine check i _ _ _ (ne_of_mem_erase u) (ok.echo.1 n c₁ j hj _ _ e (mem_of_mem_erase u)) (.inl ⟨congrFun fit.2.1 i, .inl ?_⟩)
        by_contra w
        rw [sh.echo (by rw [fl.len]; simpa using w)] at u; simp at u
    let b' : Batch Tri := { b with transcript := ⟨tB U.key, r :: b.transcript.past⟩, wait := none, own := ownOf (tB U.key) U.T 0 U.B j }
    have own : (⟨b.own.streams, (tB U.key).receives b.transcript.past.length b.own.received (handOf (tB U.key) (FB U.key n) (U.B n) j),
        if b.transcript.past.length = 1 ∧ j ∈ (tB U.key).rounders ∧ (tB U.key).attempts ≠ 0 then nth (c j) else b.own.dither⟩ : PartyState Tri) = ownOf (tB U.key) U.T 0 U.B j := by
      rw [hc, d0, ite_self]
      show PartyState.mk _ (if (tB U.key).slots = 0 then _ else _) _ = _
      rw [if_pos (show (tB U.key).slots = 0 from rfl), fl.len, has.1 h1]
      split_ifs with u
      · subst u; rfl
      · rw [has.2 (by omega)]; rfl
    have wd' : ∀ x ∈ r :: b.transcript.past, x.word = 0 := fun x u => (List.mem_cons.1 u).elim (fun e => e ▸ fit.2.2.2.2) (wd x)
    have z : eval g (MoulinMajority.Sessions.step level j [(j, U.key, U.v j)] c { batch := some b } 0 (.inr (.reply r (handOf (tB U.key) (FB U.key n) (U.B n) j) 0) : Command (types Tri Unit) ⊕ _)) =
        eval g (match k r r.list with
        | .done κ => MoulinMajority.Sessions.commit j [(j, U.key, U.v j)] { batch := some b } b' κ
        | p => (fun y => (y.1, { batch := some y.2 })) <$> send (tB U.key) false b' p) := by
      simp only [MoulinMajority.Sessions.step, rq, ne_eq, not_true, if_false, if_true, MoulinMajority.Sessions.replyBefore, fl.task]
      rw [eval_bind, hr]; dsimp only; rw [own]; generalize k r r.list = p; cases p <;> rfl
    simp only [show n < 18 by omega, if_true]
    rw [z, nx r fit]
    by_cases last : n + 1 < 17
    · obtain ⟨s₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) last j hj
      have has' : ByteMove.Hand.Has (tB U.key) U.T 0 U.B (n + 1) j b'.own := ⟨fun _ => rfl, fun _ => rfl⟩
      rw [e₂]; dsimp only
      rw [eval_map, eval_send]
      refine ⟨_, _, _, rfl, ⟨_, rfl⟩, ?_⟩
      rw [HoldsB, if_pos last]
      exact ⟨_, s₂, k₂, rfl, ⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, by rw [bd _ has']; rfl⟩, e₂, has', rfl,
        e₂ ▸ nx r fit ▸ sh.next r r.list, wd'⟩
    · obtain rfl : n = 16 := by omega
      obtain ⟨s₂, k₂, e₂, bd, -⟩ := ok.late 0 (by omega) j hj
      have w4 : (b'.transcript.reply 4).word = 0 := by
        unfold Transcript.reply; rw [List.getD_eq_getElem?_getD]
        cases u : b'.transcript.past.reverse[4 - 1]? with
        | none => rfl
        | some x => exact wd' x (List.mem_reverse.1 (List.mem_of_getElem? u))
      rw [ok.done j hj]
      show ∃ x y m', eval g (MoulinMajority.Sessions.proceed (tB U.key) ⟨j, b'.transcript, update _ .key ((MoulinMajority.Sessions.share _ (tB U.key) j).getD 0), [], none, none⟩
        (some <$> openMaskedKey (tB U.key) j U.key (b'.transcript.reply 4).word (U.κ j).revealed) >>= _) = _ ∧ _
      rw [eval_bind, eval_proceed, go, w4, ok.enter j hj, e₂, share_at hj, eval_send, eval_pure]
      refine ⟨_, _, _, rfl, ⟨_, rfl⟩, ?_⟩
      rw [HoldsB, if_neg (by omega)]
      refine ⟨_, _, s₂, k₂, rfl, rfl, MoulinMajority.Sealed.Seen.put_at .., rfl, ?_, ?_, e₂, ?_⟩
      exacts [⟨rfl, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) bd⟩, rfl, rfl]
  · obtain ⟨n, rfl⟩ : ∃ x, n = 17 + x := ⟨n - 17, by omega⟩
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨a, b, s, k, bt, tk, ph, p1, fl, rs, e, own⟩ := h
    obtain ⟨s', k', e', -, ls, nx⟩ := ok.late n (by omega) j hj
    cases e.symm.trans e'
    have hr := eval_hear g (tB U.key) true b (r := r) (handed := handOf (tB U.key) (FB U.key (17 + n)) (U.B (17 + n)) j) (tags := 0) fl.wait fl.head _ (by rw [fit.2.1])
      (fun u => by rw [fl.party]; exact ls u) fun i u => by
        rw [fl.party] at u
        refine check i _ _ _ (ne_of_mem_erase u) (ok.echo.2 n (by omega) j hj _ _ e (mem_of_mem_erase u)) ?_
        split_ifs
        exacts [.inr ⟨rfl, by omega⟩, .inl ⟨rfl, .inr (by omega)⟩]
    simp only [MoulinMajority.Sessions.step, bt, rq, ne_eq, not_true, if_false, ph, tk, MoulinMajority.Sessions.replyAfter]
    rw [eval_bind, hr]; dsimp only [Sum.elim_inr]
    rw [eval_bind, eval_proceed, go, nx r fit, eval_pure]
    split_ifs with last
    · obtain ⟨s₂, k₂, e₂, bd, -⟩ := ok.late (n + 1) (by omega) j hj
      rw [e₂, eval_send]
      refine ⟨_, _, _, rfl, ⟨_, rfl⟩, ?_⟩
      rw [HoldsB, if_neg (by omega), show 17 + n + 1 - 17 = n + 1 by omega]
      refine ⟨a, _, s₂, k₂, rfl, tk, up_at m.phases 0 _, p1, ?_, ?_, e₂, ?_⟩
      exacts [⟨fl.party, fl.task, congrArg (· + 1) fl.len, more fl.quiet, rfl, congrArg (fun x => some (s₂, x)) (own ▸ bd)⟩, rs, own]
    · obtain rfl : n = 1 := by omega
      rw [(ok.ready j hj).1]
      refine ⟨_, _, _, rfl, rfl, a, _, rfl, tk, up_at m.phases 0 _, p1, ?_, ?_, ?_⟩
      exacts [fl.task, rfl, own]
/-- The phase opens. -/
theorem sign_at (ok₀ : U.Batch) (ok : U.Phase) (hj : j ∈ new) (ora : ∀ z, g (.ora z) = fineTable z) (h : ReadyB U j m) :
    ∃ y m', eval g (MoulinMajority.Sessions.step (formOf W).level j [(j, U.key, U.v j)] c m 1 (.inl (.sign (asked U.key)))) = ((.sent (U.BW 0 j), y), m') ∧ WaveB U 0 j m' := by
  have go : (fun z => g (.ora z)) = fineTable := funext ora
  obtain ⟨a, b, bt, tk, ph, p1, tb, rs, own⟩ := h
  obtain ⟨s, k, e, bd, kd, -⟩ := ok.wave 0 (by omega) j hj
  simp only [MoulinMajority.Sessions.step, asked, bt, ph, Option.elim, MoulinMajority.Sessions.sign, tb, rs, tk]
  rw [if_pos ⟨p1, by trivial, by trivial, nofun, by decide, by simp, fun τ u => by rw [List.mem_singleton.1 u]; exact (ok₀.ready j hj).2⟩, eval_bind, eval_proceed, go, ok.opens j hj, e, eval_send, eval_pure]
  dsimp only
  rw [own, bd]
  refine ⟨_, _, rfl, a, _, s, k, rfl, tk, MoulinMajority.Sealed.Seen.put_at _ _ (0 + 1) _, ?_⟩
  exact ⟨rfl, rfl, e, rfl, rfl, ⟨rfl, kd, [], _, rfl, rfl, nofun⟩, nofun⟩
/-- A reply in the phase. -/
theorem online_at (ok : U.Phase) (hj : j ∈ new) (ora : ∀ z, g (.ora z) = fineTable z) (hn : n < 5) (h : WaveB U n j m)
    (check : ∀ i late past, i ≠ j → i ∈ new → g (.check (tB U.key) i late past (gotW U.key (U.BW n) n j i) 0) = true) : ∃ b ∈ m.phases 1, (∃ k, b.wait = some k) ∧ (∃ x, b.log.head? = some x) ∧
      let r := formed (formOf W) (faceAt b) (gotW U.key (U.BW n) n j)
      ∃ y m', eval g (MoulinMajority.Sessions.step level j [(j, U.key, U.v j)] c m 1 (.inr (.reply r.1 r.2 0) : Command (types Tri Unit) ⊕ _)) = ((.sent (U.BW (n + 1) j), y), m') ∧
        WaveB U (n + 1) j m' := by
  have go : (fun z => g (.ora z)) = fineTable := funext ora
  obtain ⟨a, b, s, k, bt, tk, p1, pa, own, e, wt, hd, ph, -⟩ := h
  obtain ⟨s', k', e', -, kd, nx⟩ := ok.wave n hn.le j hj
  cases e.symm.trans e'
  obtain ⟨ls, nx⟩ := nx hn
  obtain ⟨s₂, k₂, e₂, bd, kd₂, -⟩ := ok.wave (n + 1) hn j hj
  refine ⟨b, p1, ⟨k, wt⟩, ⟨_, hd⟩, ?_⟩
  intro r
  have fa : faceAt b = ⟨b.transcript.task, b.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceAt, hd]
  have rf : r.1.sum = 0 ∧ r.1.request = ([], []) ∧ gotW U.key (U.BW n) n j = (if s.spread then r.2 false else r.1.list) ∧ (n = 4 → r.1.list = gotW U.key (U.BW n) n j) := by
    simp only [r, formed, fa, kd.spread, kd.lists]
    interval_cases n <;> simp
    funext i; simp only [gotW, listOf, MoulinMajority.ByteMove.Hand.listed, FW, onlineRounds, List.getD_cons_zero, List.find?_cons, List.find?_nil, zero_ne_one, if_false]
    split
    · simp only [Option.elim, Field.entry, ite_self, List.append_nil]; funext k; simp [cut, Form.span]
    · rfl
  have hr := eval_hear g (tB U.key) true b (r := r.1) (handed := r.2) (tags := 0) wt hd _ rf.2.2.1 (fun u => by rw [pa]; exact ls u) fun i u => by
    rw [pa] at u; exact check i _ _ (ne_of_mem_erase u) (by have := mem_of_mem_erase u; rwa [kd.echo, if_neg hn.ne] at this)
  simp only [MoulinMajority.Sessions.step, bt, rf.2.1, ne_eq, not_true, if_false, p1, tk, MoulinMajority.Sessions.replyAfter]
  rw [eval_bind, hr]; dsimp only [Sum.elim_inr]
  rw [eval_bind, eval_proceed, go, nx r.1 rf.1, eval_pure, e₂, eval_send]
  dsimp only
  rw [own, bd]
  obtain ⟨pre, base, pp, pl, pq⟩ := ph.past
  rw [fa] at pp
  refine ⟨_, _, rfl, a, _, s₂, k₂, rfl, tk, up_at m.phases 1 _, ?_⟩
  refine ⟨pa, rfl, e₂, rfl, rfl, ⟨by have := ph.task; rwa [fa] at this, kd₂, r.1 :: pre, base, congrArg (r.1 :: ·) pp, congrArg (· + 1) pl, fun x u =>
    (List.mem_cons.1 u).elim (fun e => by rw [e, rf.2.1]) (pq x)⟩, fun u => ?_⟩
  obtain rfl : n = 4 := by omega
  exact rf.2.2.2 rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
