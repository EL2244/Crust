import Refine.MoulinHelped.Join.OnlineCore
import Refine.MoulinHelped.Join.OnlineLocal
import Refine.MoulinHelped.Join.SettleLatePass
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

/-- The link and the session form one message. -/
theorem message_both {l : Link G} {H : Here G} (hS : Same l H.l) {sf : Safe G × KemState G} (hSec : Secrets sf.1 l H) (hok : l.task.Ok) (hn : 1 ≤ l.n)
    (B : Message G) (f : Feed) (L : Line) : ∃ msg, (∀ z w, Msg.runW k X ch (l.message B) w (z, sf) f = ((some msg, w), (z, sf), f)) ∧
      exec X (H.message B).run L = (.ok (.ok msg), L) ∧ (if H.Sends then some msg else none).getD [] = msg := by
  have one (w z) := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w) (b := (z, sf)) (f := f) (L := L) l H hS rfl hSec
    (ok_disjoint _ hok) (fun _ => .inr hn) B
  obtain ⟨m, -, e⟩ := one { pk := fun _ => [] } GameState.init
  refine ⟨m, fun z w => ?_, e, ?_⟩
  · obtain ⟨_, h1, h2⟩ := one w z
    cases e.symm.trans h2
    exact h1
  · split
    · rfl
    · rw [message_quiet H B ‹_›] at e; cases e; rfl

theorem serve_spend_ev (s : State G) (a : OnlineRun G) (pool : ReadyBatch) (m : Bytes) :
    (Tables.valueOf X.ora (s.serve a (.spend pool.key pool.A m))).1 = Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) m) := by
  simp only [State.serve, ev_map']

theorem online_same {l L : Link G} (hS : Same { l with isOpen := true, last := L.last } L) (n n' : ℕ) (dg : Bytes) (tr : ℕ) (htr : tr ≠ 0) (b : Bool) :
    Same (onlineLink l n dg tr b) { onlineLink L n' dg tr b with isOpen := l.isOpen, last := l.last } :=
  ⟨hS.party, hS.t, hS.parts, hS.nonce, hS.rid, rfl, hS.nu, hS.n, hS.n, rfl, rfl, by
    simp only [Link.fields, onlineLink, htr, if_false, Nat.sub_self, show l.task = L.task from hS.t]
    cases b <;> rfl, rfl, hS.audited, rfl, rfl, rfl, rfl⟩
theorem fields_online (L : Link G) (n : ℕ) (dg : Bytes) (tr : ℕ) (htr : tr ≠ 0) :
    (onlineLink L n dg tr false).fields = [.echo "sign" L.task.partyList L.task.partyList] := by
  simp only [Link.fields, onlineLink, htr, if_false, Nat.sub_self]
  rfl
theorem lands_fin (q : Prop) (F : PostCommit G Bool) : ∀ n, Lands q n (F >>= onlineFin) := by
  induction F with
  | done b => cases b <;> [exact fun _ => trivial; exact fun _ h => absurd rfl h]
  | fail => exact fun _ => trivial
  | send m k ih => exact fun _ r l => ih r l _
  | ask x k ih => exact fun _ y => ih y _
def onlineSettled (s : State G) (e : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes)
    (Kw : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool) : State G :=
  let mu := Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)
  let dg : Transcript G := ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
  { onlineState s e a pool ts msg with
    sessions := (pool.key.keyNo, dg, msg, mu) :: s.sessions
    runs := (onlineState s e a pool ts msg).runs.set s.runs.length
      ⟨a.party, dg, a.own, [({ echo := a.transcript.task.parties }, {})], some fun r l => Kw mu r l >>= onlineFin, none⟩
    tags := (a.party, dg, ({} : Message G).entry) :: s.tags }
def onlineOpen (l : Link G) (n : ℕ) (ts : List ℕ) (msg : Bytes) : Link G :=
  { onlineLink l n (List.ofFn (X.fn (.hash (encode [label "sign", l.digest, counted ts, msg, [2]])))) ts.length false with last := {}, isOpen := true }

/-- The start of a long phase in the game, and the first message of the session. -/
theorem online_both {s : OnState G} {c : ℕ} {H : Here G} {pool : ReadyBatch} {l e a} (hl : s.1.1.links[c]? = some l)
    (hS : Same { l with isOpen := true, last := H.l.last } H.l) (hSec : Secrets s.2.1 l H) (hat : l.runBelow = .inr e) (ha : s.1.2.2.2.runs[e]? = some a)
    (hseat : a.party = H.l.party) (htask : a.transcript.task = H.l.task) (hkept : a.result = some (some pool)) (hok : l.task.Ok) (hn : 2 ≤ l.n)
    {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg 2) (hold : H.l.party ∈ H.l.task.parties)
    {Kw : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool}
    (hK : signingHere H.l.task H.l.party pool ts msg = .ask (.spend pool.key pool.A msg) fun mu => .send { echo := H.l.task.parties } (Kw mu)) (f : Feed) (L : Line) :
    let H' := (onlineHere X H (counted ts) msg 2 pool.maskedKey).staged .other
    ∃ m, exec X (H'.message {}).run L = (.ok (.ok m), L) ∧ (if H'.Sends then some m else none).getD [] = m ∧
      wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f = (some m, ({ s.1.1 with links := s.1.1.links ++ [onlineOpen X l s.1.2.2.2.runs.length ts msg] },
        (s.1.2.2.1, onlineSettled X s.1.2.2.2 e a pool ts msg Kw), s.2), f) := by
  obtain ⟨sid, ts', hdec, hrid, hts', rfl, ⟨hI, h0⟩, hpw, him, hmet⟩ := hW
  have htr : ts'.tail.length ≠ 0 := by have := (mem_Icc.1 hI).1; rw [List.length_map] at this; omega
  have hcore := coreAt_online X ch e (ts'.tail.map (·.val)) msg s.1.2.2.1 s.1.2.2.2 f a pool ha hkept
    ⟨by rw [← List.length_pos_iff, List.length_map]; omega, hpw, him, by rw [htask, hseat]; exact hmet⟩
  rw [htask, hseat, settle_online X H.l.task H.l.party pool _ msg _ _ ⟨a.party, ⟨a.transcript.task, { request := (ts'.tail.map (·.val), msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
    (by simp [onlineState]) Kw hK] at hcore
  rw [← hts', onlineHere, ← show l.digest = H.l.digest from hS.dg]
  obtain ⟨m, h1, h2, h3⟩ := message_both k X ch (H := { H with l := _ }) (online_same hS s.1.2.2.2.runs.length 0
    (List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg, [2]]))))) _ htr false) (sf := s.2)
    ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩ hok (by show 1 ≤ l.n; omega) {} f L
  refine ⟨m, h2, h3, ?_⟩
  rw [wireAt_online, runW_online k X ch c data s.1.1 (s.1.2.2, s.2) f l e sid ts' msg 2 hl hdec hat
    ⟨hrid.trans hS.rid.symm, hts', .inr rfl, hS.attempts.trans h0, by simpa using hI⟩ (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg, [2]]))))) ts'.tail.length false) (by rfl), if_neg (by decide), vaultAt_online, hcore]
  dsimp only
  have hin : l.party ∈ l.task.partyList := by rw [show l.task = H.l.task from hS.t, show l.party = H.l.party from hS.party]; exact (Finset.mem_sort _).2 hold
  erw [runW_put_sent k X ch _ _ {} _ _ f m (h1 _)]
  rw [lastOf, fields_online _ _ _ _ htr, if_pos (hseat ▸ hold : a.party ∈ H.l.task.parties)]
  simp only [onlineOpen, onlineSettled, List.length_map, htask]
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  simp only [onlineLink, onlineState, List.any_cons, List.any_nil, hin, not_true, false_and, decide_false, Bool.or_false, Bool.not_false, htask]
  rw [← hts']

/-- The steps read the points o and keep alike. -/
def Blind {γ : Type} (o keep : OutputShares) : PostCommit G γ → Prop
  | .ask x k => (∀ key share, x ≠ .store key share) ∧ ∀ y, Blind o keep (k y)
  | .send s k => s.body o = s.body keep ∧ ∀ r l, Blind o keep (k r l)
  | _ => True
theorem Blind.late {γ : Type} {o keep : OutputShares} (K : Kem) {F : PostCommit G γ} (h : Blind o keep F) : Helped.late K keep (serve keep) F = Helped.late K o (serve o) F := by
  induction F with
  | done | fail => rfl
  | ask x k ih =>
    have e : (serve keep x : Run G _) = serve o x := by cases x <;> first | rfl | exact absurd rfl (h.1 _ _)
    show serve keep x >>= _ = serve o x >>= _
    rw [e]; exact congrArg _ (funext fun y => ih y (h.2 y))
  | send s k ih =>
    show Here.oneRound K (s.body keep) _ _ _ _ >>= _ = Here.oneRound K (s.body o) _ _ _ _ >>= _
    rw [h.1]; exact congrArg _ (congrArg _ (funext fun r => funext fun l => ih r l (h.2 r l)))
theorem Blind.bind {γ δ : Type} {o keep : OutputShares} {F : PostCommit G γ} (h : Blind o keep F) {g : γ → PostCommit G δ} (hg : ∀ a, Blind o keep (g a)) :
    Blind o keep (F >>= g) := by
  induction F with
  | done a => exact hg a
  | fail => trivial
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
theorem blind_fitted {o keep : OutputShares} (s f l) : Blind (G := G) o keep (fitted s f l) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem blind_listing {o keep : OutputShares} (i : Party G) (s e) {x : OutputShares → Vals} (h : x o = x keep) (st) : Blind o keep (listing i s e x st) :=
  ⟨by dsimp only; rw [h], fun _ _ => trivial⟩
theorem blind_opened {o keep : OutputShares} (t : MoulinHelped.Task G) (i) {x : OutputShares → Vals} (h : x o = x keep) (st) : Blind o keep (openChecked t i x st) :=
  (blind_listing i _ _ h st).bind fun _ => (blind_fitted ..).bind fun _ => trivial
theorem blind_signing {o keep : OutputShares} (h : ∀ x, x ≠ .part → x ≠ .pad → o x = keep x) (t : MoulinHelped.Task G) (i p ts m) : Blind o keep (signingHere t i p ts m) := by
  have e1 (τ) := h (.nonce τ) nofun nofun; have e2 (τ) := h (.cross τ) nofun nofun; have e3 (τ) := h (.noise τ) nofun nofun; have e4 := h .key nofun nofun
  have sp (n) {x : OutputShares → Vals} (h : x o = x keep) (st) : Blind o keep (openBatched t i n x 0 st) :=
    ⟨by dsimp only; rw [h], fun _ l => (blind_fitted t.parties t.f l).bind fun _ => (blind_listing i t.parties t.parties (by rfl) .other).bind fun y =>
      (blind_fitted t.parties t.f y).bind fun _ => by trivial⟩
  refine ⟨nofun, fun mu => ⟨rfl, fun _ _ => (sp _ (by simp only [e1]) _).bind ?_⟩⟩
  rintro ⟨w, _⟩
  refine ⟨nofun, fun pick => ?_⟩
  show Blind o keep (ite ..)
  split
  · trivial
  refine (blind_opened t i (by simp only [testShare, e1, e2, e3, e4]) _).bind fun v => (blind_opened t i (by simp only [e3]) _).bind fun accept => ?_
  show Blind o keep (ite ..)
  split
  · trivial
  exact ⟨by simp only [e1, e4], fun _ _ => trivial⟩
theorem Owes.apart {l : Link G} {o keep : OutputShares} {p : ReadyBatch} (h : Owes l o keep (some p)) : ∀ x, x ≠ .part → x ≠ .pad → o x = keep x := by
  obtain ⟨-, o₀, rfl, rfl⟩ := h
  intro x a b
  simp only [repaid, DepositPad.ready, Function.update_of_ne a, Function.update_of_ne b]
theorem next_ite {α : Type} {P : Next α → Prop} {c : Prop} [Decidable c] {A B : Next α} (ha : c → P A) (hb : ¬ c → P B) :
    P (if c then A else B) := by
  split_ifs with h
  exacts [ha h, hb h]

theorem online_join {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg 2)
    (_hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (h : Host) (f : Feed) (hH : HostIs k h H.l.party (s.1.2.2, s.2) f) :
    Agree k onlineOut s.1.1.links.length (fun s' p' => ∃ o, MirrorL k.K s' s.1.1.links.length p' o (serve o) onlineFin pure)
      (fun _ _ _ => True) (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((onlineRun k.K keep pool data).run H).run) ⟨h, none, none⟩) := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, hn, hmk, hbare, htaken, hround, hk⟩ := hR
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party pool ts msg
  obtain ⟨m, h1, h2, h3⟩ := online_both k X ch hl hS hSec hat ha hseat htask hkept hok hn hW hold hK f ⟨h, none, none⟩
  obtain ⟨sid, ts', hdec, hrid, hts', rfl, ⟨hI, h0⟩, hpw, him, hmet⟩ := hW
  have htr : ts'.tail.length ≠ 0 := by have := (mem_Icc.1 hI).1; rw [List.length_map] at this; omega
  rw [← hts'] at h1 h2
  rw [h3, show ((onlineRun k.K keep pool data).run H).run = Run.prog (onlineRun k.K keep pool data) H from rfl,
    online_local X k.K keep pool data H _ sid ts' msg 2 hdec ⟨hrid, hts', .inr rfl, hI, hpw, him, nofun⟩, if_neg (by decide), (blind_signing hkeep.apart ..).late,
    online_head X k.K a.own.2 H.l.task H.l.party pool _ msg s.1.2.2.2 a _ _ Kw hK, serve_spend_ev,
    late_send_next X k.K a.own.2 (serve a.own.2) { echo := H.l.task.parties } _ pure _ _ rfl m h1]
  have ht : l.task = H.l.task := hS.t
  have hin : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hold
  refine next_ite (fun hlast => absurd hlast (by
      show ¬ lastOf (onlineLink H.l 0 _ ts'.tail.length false) = true
      rw [lastOf, fields_online H.l 0 _ _ htr]; simp [onlineLink, hin])) fun _ => ⟨congrArg some h2.symm, ⟨_, _⟩, rfl, ?_, hH.seed, hH.hedge, hH.reads⟩
  exact ⟨a.own.2, onlineOpen X l s.1.2.2.2.runs.length (ts'.tail.map (·.val)) msg, s.1.2.2.2.runs.length, ⟨a.party, ⟨a.transcript.task, { request := (ts'.tail.map (·.val), msg) } :: a.transcript.past⟩, a.own,
      [({ echo := a.transcript.task.parties }, {})], some fun r l => Kw (Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)) r l >>= onlineFin, none⟩, Kw (Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)), false,
    by simp only [joined]; exact List.getElem?_concat_length,
    ⟨hS.party, ht, hS.parts, hS.nonce, hS.rid, by show List.ofFn _ = List.ofFn _; rw [← hts', show l.digest = H.l.digest from hS.dg], hS.nu, hS.n, hS.n,
      List.length_map _, rfl, by
        show (onlineLink l 0 [] (ts'.tail.map (·.val)).length false).fields = (onlineLink H.l 0 [] ts'.tail.length false).fields
        rw [List.length_map, fields_online _ _ _ _ htr, fields_online _ _ _ _ htr, ht], rfl, hS.audited, hS.open', rfl, rfl, rfl⟩,
    ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, rfl,
    by simp only [joined]; exact List.getElem?_set_self (by simp [onlineState]),
    ⟨hseat, rfl, htask, ⟨_, rfl, congrArg Task.parties htask, rfl, rfl, rfl⟩, rfl, hk.1,
      ⟨by show ((⟨a.transcript.task, _ :: a.transcript.past⟩ : Transcript G).reply 1).sid = _; rw [reply_cons_one _ _ hk.2.2.2]; exact hk.2.1,
        hk.2.2.1, by simp⟩, rfl⟩, rfl, rfl, rfl, hok, rfl, hn, hmk, hbare, htaken, hround, fun _ h => (by cases h), fun _ _ => ⟨lands_fin _ _ _, fun _ => loads_none (.inl (by
      show (ts'.tail.map (·.val)).length ≠ 0; rwa [List.length_map])) (fun b => by cases b; exacts [.inr rfl, .inl rfl]) _ _ _⟩⟩
end Refine.Helped
