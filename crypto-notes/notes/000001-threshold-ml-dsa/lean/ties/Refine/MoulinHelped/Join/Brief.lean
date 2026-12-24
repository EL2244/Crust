import Refine.MoulinHelped.Join.BriefReply
import Refine.MoulinHelped.Join.Stop
open MoulinHelped
/-! # Short phases in the game and in the session -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {c : ℕ}

theorem brisk_first (t : MoulinHelped.Task G) (a : ℕ) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) : Brisk 0 (.send (Short.first p ts) (Short.after1 t a p ts mu)) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ _ => trivial, fun _ _ => rfl⟩, fun r _ => ⟨rfl, fun y => ?_⟩⟩
  unfold Short.onPicks
  split
  · trivial
  · exact ⟨⟨rfl, rfl, rfl, fun _ _ => trivial, fun _ _ => rfl⟩, fun _ _ => ⟨⟨rfl, rfl, rfl, fun _ _ => trivial, fun _ _ => rfl⟩,
      fun _ _ => ⟨⟨rfl, rfl, rfl, fun h => absurd h (by decide), fun _ _ => rfl⟩, fun _ _ => trivial⟩⟩⟩
/-- The start of a short phase on both sides. -/
theorem brief_start {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes}
    (hW : OnlineOk s H pool data ts msg 1) (hbatch : ∃ S key K, H.l.task = .batch S key K) (hj : H.l.party ∈ H.l.task.signers) (h3 : 3 ≤ H.l.n)
    (low : ∀ τ, pool.image τ ≠ none → τ < H.l.task.attempts) (f : Feed) (L : Line) :
    (HostIs k L.host H.l.party (s.1.2.2, s.2) f → Agree k onlineOut s.1.1.links.length (fun s' p' => MirrorS k.K s' s.1.1.links.length p' keep)
      (fun _ _ _ => False) (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f) (next X (((onlineRun k.K keep pool data).run H).run) L)) ∧
    ∃ l e a l' log kf y, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧
      (l'.party = l.party ∧ l'.task = l.task ∧ l'.parts = l.parts ∧ l'.sid = l.sid ∧ l'.n = l.n ∧ l'.attempts = ts.length ∧ l'.runBelow = .inr s.1.2.2.2.runs.length) ∧
      let z := s.1.2.2.2; let dg : Transcript G := ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2 = (({ s.1.1 with links := s.1.1.links ++ [l'] }, (s.1.2.2.1, { z with
        attemptsSpent := z.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
        sessions := (pool.key.keyNo, dg, msg, Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)) :: z.sessions
        runs := z.runs.set e { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++
          [⟨a.party, dg, a.own, log, none, none⟩]
        fast := { z.fast with waits := (z.runs.length, kf) :: z.fast.waits, marks := ((a.party, dg), y) :: z.fast.marks } }), s.2), f) := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, ⟨hmask, o, ho, hkeep⟩, htask, hkept, hok, hn, -, -, htaken, -, hk0, -, -, -⟩ := hR
  obtain ⟨sid, ts', hdec, hrid, hts', rfl, ⟨hI, h0⟩, hpw, him, hmet⟩ := hW
  have htr : ts'.tail.length ≠ 0 := by have := (mem_Icc.1 hI).1; rw [List.length_map] at this; omega
  have ht : l.task = H.l.task := hS.t
  have hnH : l.n = H.l.n := hS.n
  have hj' : l.party = H.l.party := hS.party
  obtain ⟨attempts, few⟩ : l.task.attempts ≠ 0 ∧ l.task.attempts ≤ 32 := by
    obtain ⟨S, key, ⟨K, _⟩, eK⟩ := hbatch
    rw [ht, eK] at hok ⊢
    have : 4 ≤ K := hok.2.2.2.1
    have : K ≤ 32 := hok.2.2.2.2.1
    show K ≠ 0 ∧ K ≤ 32; omega
  generalize edg : List.ofFn (X.fn (.hash (encode (label "sign" :: [l.digest, ts', msg, [1]])))) = dg
  let n := s.1.2.2.2.runs.length
  let H1 : Here G := { H with l := { onlineLink H.l 0 dg ts'.tail.length true with isOpen := l.isOpen, last := l.last } }
  let l1 : Link G := { onlineLink l n dg ts'.tail.length true with picks := ts'.tail }
  have same : Like l1 H1.l := online_same hS n 0 dg _ htr true
  have sec : Secrets s.2.1 l1 H1 := ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩
  obtain ⟨pad, p1, p2⟩ := pads_alike k X ch (b := (s.1.2.2, s.2)) (f := f) (L := L) (l := l1) (H := H1) ht hj' sec (by show 1 ≤ l.n; omega)
  let ns := ts'.tail.map (·.val)
  let mu := Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)
  let a1 : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ns, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
  let a0 : OnlineRun G := { a with result := some (some { pool with image := fun τ => if τ ∈ ns then none else pool.image τ }) }
  let s0 : State G := { onlineState s.1.2.2.2 e a pool ns msg with runs := s.1.2.2.2.runs.set e a0 ++ [a1] }
  let s1 : State G := { s0 with sessions := (pool.key.keyNo, a1.transcript, msg, mu) :: s0.sessions }
  have ha0 : s0.runs[n]? = some a1 := by simp [s0, n]
  let m : Outgoing G OutputShares := Short.first pool ns
  let kf := Short.after1 H.l.task ((H.l.task.signers.sort (· ≤ ·)).idxOf H.l.party) pool ns mu
  let y := (m.body (additiveShares H.l.task H.l.party a.own.2)).sum + pad
  let y' := (m.body (additiveShares H.l.task H.l.party keep)).sum + pad
  have paid := paid_first (t := l.task) (i := l.party) (e := l.owed) (p := pool) (o := o) (ts := ns) mu hpw
    (fun τ u => by have := low τ (him τ u); rw [← ht] at this; omega) [] 0 0
  rw [← ho, ← hkeep] at paid
  obtain ⟨-, -, summed, paid⟩ := paid
  obtain ⟨eq, paid⟩ := paid l rfl rfl rfl nofun pad
  simp only [show l.owes (Short.first (G := G) pool ns).step = 0 from rfl, add_zero] at eq paid
  rw [ht, hj'] at eq paid summed
  have eq : m.shown y = m.shown y' := eq
  have sh' (v) : briefShown m v y' = m.shown y := (if_pos trivial).trans eq.symm
  have sh (v) : briefShown m v y = m.shown y := if_pos trivial
  let z1 : State G := { s1 with
    runs := s.1.2.2.2.runs.set e a0 ++ [{ a1 with log := [(m, { sum := m.shown y })] }]
    fast := { s1.fast with waits := (n, kf) :: s1.fast.waits, marks := ((a1.party, a1.transcript), y) :: s1.fast.marks } }
  have ez : briefStaged s1 n a1 m kf y = z1 := by
    rw [briefStaged, sh, if_pos (show m.holds _ from trivial), show s1.runs = s.1.2.2.2.runs.set e a0 ++ [a1] from rfl,
      List.set_append_right _ _ (by simp [n]), show n - _ = 0 by simp [n], List.set_cons_zero]
  have core : vaultAt k X ch (.fastSign l1 e ns msg) (s.1.2.2, s.2) f =
      (.sent { sum := m.shown y }, ((s.1.2.2.1, z1), s.2), f) := by
    rw [vault_brief k X ch p1]
    simp only [coreAt, StepCall.answer, State.answer, ha, hkept, Option.map]
    rw [if_pos ⟨by rw [← List.length_pos_iff, List.length_map]; omega, hpw, him, by rw [htask, hseat]; exact hmet, by rw [htask, hseat]; exact hj⟩,
      runC_map_ev ch X.ora (brief_noDraw ..)]
    erw [brief_head X n pad a1 _ s0 ha0]
    rw [htask, hseat, Short.short_eq]
    simp only [lateHead, State.serve, ev_map']
    erw [brief_send X n pad m kf s1 a1 ha0]
    rw [show additiveShares a1.transcript.task a1.party a1.own.2 = additiveShares H.l.task H.l.party a.own.2 by simp only [a1, htask, hseat]]
    dsimp only
    rw [sh, ez]
  have fs : l1.fields = [.sum (l.task.signers.sort (· ≤ ·)) [(true, 1536 * ts'.tail.length)]] := by
    simp only [l1, Link.fields, onlineLink, htr, if_false, Nat.sub_self]; rfl
  obtain ⟨w, w1, w2, w3⟩ := message_short k X ch (H := H1) same fs (sf := s.2) sec hok (by show 1 ≤ l.n; omega) { sum := m.shown y } f L
  have no : lastOf l1 = false := by rw [lastOf, fs]; simp [l1, onlineLink]
  have wire : wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f = (some w, ({ s.1.1 with links := s.1.1.links ++
      [{ l1 with last := { sum := m.shown y }, isOpen := true }] }, (s.1.2.2.1, z1), s.2), f) := by
    rw [wireAt_online, runW_online k X ch c data s.1.1 (s.1.2.2, s.2) f l e sid ts' msg 1 hl hdec hat
      ⟨hrid.trans hS.rid.symm, hts', .inl rfl, hS.attempts.trans h0, by simpa using hI⟩ l1 (by rw [edg]; rfl), if_pos rfl, core]
    dsimp only
    rw [runW_put_sent k X ch _ _ _ _ _ f w (w1 _), no, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
    rfl
  rw [wire]
  refine ⟨fun hH => ?_, l, e, a, { l1 with last := { sum := m.shown y }, isOpen := true },
    [(m, { sum := m.shown y })], kf, y, hl, hat, ha, ⟨rfl, rfl, rfl, rfl, rfl, (List.length_map _).symm, rfl⟩, rfl⟩
  rw [show ((onlineRun k.K keep pool data).run H).run = Run.prog (onlineRun k.K keep pool data) H from rfl,
    online_local X k.K keep pool data H _ sid ts' msg 1 hdec ⟨hrid, hts', .inl rfl, hI, hpw, him, fun _ => hj⟩, if_pos (by decide), Short.short_eq,
    map_eq_pure_bind, onlineHere, ← show l.digest = H.l.digest from hS.dg, edg, lateShort, LawfulMonad.bind_assoc (m := StateT (Here G) Prg),
    next_run_bind_ok X (serve_ends X keep s.1.2.2.2 a _ (fun _ _ h => by cases h) _ L), serve_spend_ev]
  have nx := short_send_next X k.K keep m kf { H with l := onlineLink H.l 0 dg ts'.tail.length true, full := 0, asked := ts'.tail, masked := pool.maskedKey } L
    (cx := dg) (endsP_pure _ _) p2 (by erw [sh']; exact w2)
  rw [if_neg (by erw [← lastOf_same same, show lastOf _ = false from no]; simp)] at nx
  refine (congrArg (Agree k onlineOut _ _ _ _) nx).mpr ?_
  have brisk := brisk_first H.l.task ((H.l.task.signers.sort (· ≤ ·)).idxOf H.l.party) pool ns mu
  refine ⟨congrArg some w3.symm, _, rfl, ⟨{ l1 with last := { sum := m.shown y }, isOpen := true }, n, { a1 with log := [(m, { sum := m.shown y })] }, kf, List.getElem?_concat_length,
    { same with last := congrArg (fun v => ({ sum := v } : Message G)) (sh' _).symm, open' := hS.open' }, ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, rfl,
    by show z1.runs[n]? = _; simp [z1, n], List.lookup_cons_self, fun r => ?_,
    rfl, ⟨rfl, rfl, hok, ht ▸ hk0, attempts, htr, h3.trans hnH.ge, le_rfl, Nat.lt_add_of_pos_right (by decide)⟩,
    ⟨hseat.trans hS.party.symm, ⟨⟨rfl, hmask, (if_pos rfl).symm⟩, summed⟩, htask.trans ht.symm, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, htaken⟩, fun _ h => (by cases h), rfl,
    fun r l' => ⟨rfl, by show Brisk (l.n - l.n + 1) _; rw [Nat.sub_self]; exact brisk.2 r l'⟩⟩, hH.seed, hH.hedge, hH.reads⟩
  show Paid l.task l.party l.owed a.own.2 keep (l.n - l.n + 1) [] ((List.lookup (a1.party, a1.transcript) (((a1.party, a1.transcript), y) :: s1.fast.marks)).getD 0)
    (if m.holds 0 then y' else 0) (kf r 0)
  rw [Nat.sub_self, List.lookup_cons_self, if_pos (show m.holds 0 from trivial), ht, hj']
  exact paid r
/-- The start of a short phase at a signer shows the session's first message, and the new link mirrors the session. -/
theorem brief_join {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes}
    (hW : OnlineOk s H pool data ts msg 1) (hbatch : ∃ S key K, H.l.task = .batch S key K) (hj : H.l.party ∈ H.l.task.signers) (h3 : 3 ≤ H.l.n)
    (low : ∀ τ, pool.image τ ≠ none → τ < H.l.task.attempts) (h : Host) (f : Feed) (hH : HostIs k h H.l.party (s.1.2.2, s.2) f) :
    Agree k onlineOut s.1.1.links.length (fun s' p' => MirrorS k.K s' s.1.1.links.length p' keep) (fun _ _ _ => False)
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f) (next X (((onlineRun k.K keep pool data).run H).run) ⟨h, none, none⟩) :=
  (brief_start k X ch hR hW hbatch hj h3 low f ⟨h, none, none⟩).1 hH
/-- The state after that start. -/
theorem brief_state {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes}
    (hW : OnlineOk s H pool data ts msg 1) (hbatch : ∃ S key K, H.l.task = .batch S key K) (hj : H.l.party ∈ H.l.task.signers) (h3 : 3 ≤ H.l.n)
    (low : ∀ τ, pool.image τ ≠ none → τ < H.l.task.attempts) (f : Feed) :
    ∃ l e a l' log kf y, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧
      (l'.party = l.party ∧ l'.task = l.task ∧ l'.parts = l.parts ∧ l'.sid = l.sid ∧ l'.n = l.n ∧ l'.attempts = ts.length ∧ l'.runBelow = .inr s.1.2.2.2.runs.length) ∧
      let z := s.1.2.2.2; let dg : Transcript G := ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2 = (({ s.1.1 with links := s.1.1.links ++ [l'] }, (s.1.2.2.1, { z with
        attemptsSpent := z.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
        sessions := (pool.key.keyNo, dg, msg, Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)) :: z.sessions
        runs := z.runs.set e { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++
          [⟨a.party, dg, a.own, log, none, none⟩]
        fast := { z.fast with waits := (z.runs.length, kf) :: z.fast.waits, marks := ((a.party, dg), y) :: z.fast.marks } }), s.2), f) :=
  (brief_start k X ch hR hW hbatch hj h3 low f ⟨⟨0, 0, 0⟩, none, none⟩).2
variable {p : Paused G (Last Bool)} {keep : OutputShares}
/-- A reply carries the mirror to the next wait, or ends both sides alike. -/
theorem brief_reply (_hX : Fits k X) (hM : MirrorS k.K s c p keep) (common private' : Bytes) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) :
    Agree k onlineOut c (fun s' p' => MirrorS k.K s' c p' keep) (fun _ _ _ => True)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) :=
  (brief_both k X ch hM common private' ⟨h, a, none⟩ f).1 hH
/-- What the reply does to the game's state, and that the session stores nothing and halts on a malformed reply alone. -/
theorem brief_moves (hM : MirrorS k.K s c p keep) (common private' : Bytes) (L : Line) (f : Feed) :
    let g := wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f
    g.2.1.1.stored = s.1.1.stored ∧ (∀ l', g.2.1.1.links[c]? = some l' → ∃ l, s.1.1.links[c]? = some l ∧ l'.runBelow = l.runBelow) ∧
      (g.2.1.2.1.2 = s.1.2.2.2 ∨ ∃ l e a r, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧ r.request.1 = [] ∧
        Briefed e a r s.1.2.2.2 g.2.1.2.1.2) ∧
      match next X (p.prog (some (common, private'))) L with
      | .wait _ _ L' | .done (.ok _) L' => L' = L | .done (.error e) L' => L' = L ∧ e = .malformed :=
  (brief_both k X ch hM common private' L f).2
/-- The request to end. -/
theorem brief_stop (hM : MirrorS k.K s c p keep) (f : Feed) : (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = none := by
  obtain ⟨l, e, a, kf, hl, -, -, hat, -, -, -, -, ⟨-, ho, -⟩, -⟩ := hM
  rw [wire_stop_vault k X ch hl ho, vaultAt_low]
  simp only [Vault.answer, hat]
  rfl
end Refine.Helped
