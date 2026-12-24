import MoulinHelped.Adaptive.Proof.AheadFlow
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
import MoulinHelped.Adaptive.Static.Proof.EarlyRid
/-! # A place of the draws for rounds of four is used once, and a party forms one message on a transcript -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- What holds of run number c before the commit point. -/
structure World.NoncedRun (w : World G) (c : ℕ) (a : PrepRun G) : Prop where
  task : a.transcript.task.Ok ∧ a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers
  nonce : ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c
  table : ∀ I ∈ a.transcript.sid, I ∈ w.tables.map (·.1)
  wait : a.wait.isSome → a.result = none
  low : ∀ k ∈ a.wait, ∀ r l, (k r l).Results PrepResult.Low
def World.Nonced (w : World G) : Prop := ∀ c a, w.runs[c]? = some a → w.NoncedRun c a
/-- Run b continues run a. -/
def Run.GoesOn (a b : PrepRun G) : Prop := b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past ∧
  (a.result.isSome → b.result.isSome)
/-- A place: the number of a session in the order of commits, a party, a first attempt and a round. -/
abbrev RoundPlace (G : Setup) := ℕ × Party G × ℕ × ℕ
/-- Party j has passed the commit point of session number no, in the run whose first reply is that of l. -/
def World.Ticket (w : World G) (j : Party G) (l : List (Broadcast G)) (no : ℕ) : Prop := ∃ b ∈ w.runs, b.party = j ∧ b.result.isSome ∧
  b.transcript.past.getLast? = l.getLast? ∧ ∃ y, w.committed[no]? = some y ∧ b.transcript.sid = some y.1
/-- Run a may open a session on attempt τ, now or later, when its transcript has L replies. -/
def OnlineRun.Holds (a : OnlineRun G) (τ L : ℕ) : Prop :=
  (∃ pool, a.result = some (some pool) ∧ pool.image τ ≠ none ∧ L = a.transcript.past.length) ∨
    ∃ k, a.wait = some k ∧ ∃ r l, (k r l).Yields τ L (a.transcript.past.length + 1)
/-- The first attempt of a session of four rounds that is about to send. -/
def OnlineRun.first (a : OnlineRun G) : ℕ := (a.transcript.past.getD a.log.length {}).request.1.headD 0
/-- The place of its next round. -/
def OnlineRun.spot (a : OnlineRun G) : RoundPlace G := (a.own.1, a.party, a.first, a.log.length)
variable (B : Party G → ℕ → ℕ) (R : Set (RoundPlace G)) (w : World G) (s : State G)
/-- Run a goes on with the steps p of a session of four rounds. B gives the length of the transcript of its ready batch, and R holds the places
that have been used. -/
structure OnlineRun.Aloft (a : OnlineRun G) (p : PostCommit G Unit) : Prop where
  idle : a.wait = none ∧ a.result = none
  seat : a.party ∈ a.transcript.task.signers
  len : a.transcript.past.length = B a.party a.own.1 + 1 + a.log.length
  lt : a.first < 32
  free : ∀ r, a.log.length ≤ r → (a.own.1, a.party, a.first, r) ∉ R
  sends : p.Thrice a.log.length
/-- No place that may still be used lies in R, and each message under a pad has its place in R. -/
structure UnspentAt : Prop where
  ticket : ∀ a ∈ s.runs, w.Ticket a.party a.transcript.past a.own.1
  read : ∀ x ∈ R, ∃ a ∈ s.runs, a.party = x.2.1 ∧ a.own.1 = x.1
  calm : ∀ a ∈ s.runs, a.wait.isSome → a.result = none
  held : ∀ a ∈ s.runs, ∀ τ L, a.Holds τ L → τ < 32 ∧ L = B a.party a.own.1 ∧ ∀ r, (a.own.1, a.party, τ, r) ∉ R
  lone : ∀ (c c' : ℕ) a a' τ L τ' L', s.runs[c]? = some a → s.runs[c']? = some a' → a'.party = a.party → a'.own.1 = a.own.1 →
    a.Holds τ L → a'.Holds τ' L' → c' = c
  waits : ∀ c k, (c, k) ∈ s.fast.waits → ∃ a, s.runs[c]? = some a ∧ 1 ≤ a.log.length ∧
    (a.own.1, a.party, OnlineRun.first (a.on {}), 0) ∈ R ∧ ∀ r l, OnlineRun.Aloft B R (a.on r) (k r l)
  apart : ∀ c k c' k' a a', (c, k) ∈ s.fast.waits → (c', k') ∈ s.fast.waits → s.runs[c]? = some a → s.runs[c']? = some a' →
    a'.party = a.party → a'.own.1 = a.own.1 → OnlineRun.first (a'.on {}) = OnlineRun.first (a.on {}) → c' = c
  marks : ∀ j d, (j, d) ∈ s.fast.marks.map (·.1) → ∃ no n, w.Ticket j d.past no ∧ d.past.length = B j no + 1 + n ∧
    (no, j, (d.past.getD n {}).request.1.headD 0, n) ∈ R
def Unspent : Prop := ∃ B, UnspentAt B R w s
/-- The same while run number c, which is a, goes on with the steps p of a session of four rounds. -/
def UnspentAloft (c : ℕ) (a : OnlineRun G) (p : PostCommit G Unit) : Prop := ∃ B, UnspentAt B R w s ∧ s.runs[c]? = some a ∧
  (∀ k, (c, k) ∉ s.fast.waits) ∧ a.Aloft B R p ∧ (a.log.length = 0 ∨ (a.own.1, a.party, a.first, 0) ∈ R) ∧
  (∀ b ∈ s.runs, b.party = a.party → b.own.1 = a.own.1 → ∀ L, ¬ b.Holds a.first L) ∧
  ∀ c' k b, (c', k) ∈ s.fast.waits → s.runs[c']? = some b → b.party = a.party → b.own.1 = a.own.1 → OnlineRun.first (b.on {}) ≠ a.first

variable {R w s} {w' : World G} {s' : State G} {c : ℕ} {a : OnlineRun G} {g : Oracles}
theorem Run.GoesOn.sid {a b : PrepRun G} {I : SessionId G} (h : Run.GoesOn a b) (e : a.transcript.sid = some I) : b.transcript.sid = some I := by
  have : Bad := ⟨fun _ => False⟩
  exact (rid_stays h.2.1 h.2.2.1 fun z => by simp [Transcript.sid, z] at e).trans e
theorem World.Ticket.congr {j l l' no} (h : w.Ticket j l no) (e : l'.getLast? = l.getLast?) : w.Ticket j l' no := by
  obtain ⟨b, hb, e1, e2, e3, y⟩ := h
  exact ⟨b, hb, e1, e2, e3.trans e.symm, y⟩
theorem World.Ticket.ne_nil {j l no} (h : w.Ticket j l no) : l ≠ [] := by
  obtain ⟨b, -, -, -, e, y, -, z⟩ := h
  rintro rfl
  simp [Transcript.sid, e] at z
theorem World.Ticket.last_cons {j l no} (h : w.Ticket j l no) (r : Broadcast G) : (r :: l).getLast? = l.getLast? := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  exact List.getLast?_cons_cons
theorem World.Ticket.goes {j l no} (h : w.Ticket j l no) (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b)
    (pre : w.committed <+: w'.committed) : w'.Ticket j l no := by
  obtain ⟨b, hb, e1, e2, e3, y, hy, z⟩ := h
  obtain ⟨b', hb', g⟩ := go b hb
  obtain ⟨x, hx⟩ := g.2.2.1
  obtain ⟨x', hx'⟩ := pre
  refine ⟨b', hb', g.1.trans e1, g.2.2.2 e2, ?_, y, ?_, g.sid z⟩
  · rw [← hx, List.getLast?_append_of_ne_nil _ fun q => by simp [Transcript.sid, q] at z, e3]
  · rw [← hx', List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
theorem World.Ticket.one {j l no no'} (h : w.Ticket j l no) (h' : w.Ticket j l no') (fair : w.Nonced)
    (nodup : (w.committed.map (·.1)).Nodup) : no' = no := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 h.ne_nil)
  obtain ⟨b, hb, e1, -, e3, y, hy, z⟩ := h
  obtain ⟨b', hb', e1', -, e3', y', hy', z'⟩ := h'
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  obtain ⟨i', hi'⟩ := List.getElem?_of_mem hb'
  have q := (fair i b hi).nonce r (e3.trans hr)
  have q' := (fair i' b' hi').nonce r (e3'.trans hr)
  rw [e1] at q; rw [e1', q] at q'
  cases q'
  obtain rfl := Option.some.inj (hi.symm.trans hi')
  have e : y'.1 = y.1 := Option.some.inj (z'.symm.trans z)
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 hy'
  exact (nodup.getElem_inj_iff (hi := by simpa using lt') (hj := by simpa using lt)).1 (by simpa using e)
theorem OnlineRun.idle_holds (h : a.wait = none ∧ a.result = none) (τ L : ℕ) : ¬ a.Holds τ L := by
  rintro (⟨_, e, -⟩ | ⟨_, e, -⟩)
  · rw [h.2] at e; cases e
  · rw [h.1] at e; cases e
theorem OnlineRun.first_on (h : 1 ≤ a.log.length) (r r' : Broadcast G) : OnlineRun.first (a.on r) = OnlineRun.first (a.on r') := by
  obtain ⟨n, hn⟩ : ∃ n, a.log.length = n + 1 := ⟨a.log.length - 1, by omega⟩
  simp only [OnlineRun.first, OnlineRun.on, hn, List.getD_cons_succ]
/-- A step made a' of the run a. -/
structure OnlineRun.Like (a a' : OnlineRun G) : Prop where
  party : a'.party = a.party
  no : a'.own.1 = a.own.1
  last : a'.transcript.past.getLast? = a.transcript.past.getLast?
  holds : ∀ τ L, a'.Holds τ L → a.Holds τ L
  calm : (a.wait.isSome → a.result = none) → a'.wait.isSome → a'.result = none
/-- The step left the run where it was. -/
structure OnlineRun.Still (a a' : OnlineRun G) : Prop where
  party : a'.party = a.party
  no : a'.own.1 = a.own.1
  said : a'.transcript = a.transcript
  log : a'.log.length = a.log.length
  idle : a.wait = none ∧ a.result = none → a'.wait = none ∧ a'.result = none
theorem OnlineRun.Like.rfl : a.Like a := ⟨.refl _, .refl _, .refl _, fun _ _ => id, id⟩
theorem OnlineRun.Still.rfl : a.Still a := ⟨.refl _, .refl _, .refl _, .refl _, id⟩
theorem OnlineRun.Still.first {a' : OnlineRun G} (h : a.Still a') (r : Broadcast G) : OnlineRun.first (a'.on r) = OnlineRun.first (a.on r) := by
  simp only [OnlineRun.first, OnlineRun.on, h.said, h.log]
variable {B}
theorem OnlineRun.Still.aloft {a' : OnlineRun G} (h : a.Still a') {r p} (f : OnlineRun.Aloft B R (a.on r) p) : OnlineRun.Aloft B R (a'.on r) p := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  refine ⟨h.idle f1, ?_, ?_, h.first r ▸ f4, ?_, ?_⟩
  · simpa only [OnlineRun.on, h.party, h.said] using f2
  · simpa only [OnlineRun.on, h.party, h.said, h.no, h.log] using f3
  · rw [h.first r]; simpa only [OnlineRun.on, h.party, h.no, h.log] using f5
  · simpa only [OnlineRun.on, h.log] using f6
theorem UnspentAt.step (h : UnspentAt B R w s) (marks : ∀ y ∈ s'.fast.marks.map (·.1), y ∈ s.fast.marks.map (·.1))
    (waits : ∀ c k, (c, k) ∈ s'.fast.waits → (c, k) ∈ s.fast.waits ∧ ∀ a, s.runs[c]? = some a → ∃ a', s'.runs[c]? = some a' ∧ a.Still a')
    (old : ∀ a ∈ s.runs, ∃ a' ∈ s'.runs, a'.party = a.party ∧ a'.own.1 = a.own.1)
    (new : ∀ (c : ℕ) a', s'.runs[c]? = some a' → (∃ a, s.runs[c]? = some a ∧ a.Like a') ∨ c = s.runs.length ∧
      w.Ticket a'.party a'.transcript.past a'.own.1 ∧ (a'.wait.isSome → a'.result = none) ∧ ∀ τ L, a'.Holds τ L →
        (τ < 32 ∧ L = B a'.party a'.own.1 ∧ ∀ r, (a'.own.1, a'.party, τ, r) ∉ R) ∧ ∀ b ∈ s.runs, b.party = a'.party → b.own.1 ≠ a'.own.1) :
    UnspentAt B R w s' := by
  refine ⟨fun a' ha => ?_, fun x hx => ?_, fun a' ha => ?_, fun a' ha τ L z => ?_, fun c c' a a' τ L τ' L' ha ha' e1 e2 z z' => ?_,
    fun c k hk => ?_, fun c k c' k' a a' hk hk' ha ha' e1 e2 e3 => ?_, fun j d hd => h.marks j d (marks _ hd)⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    rcases new c a' hc with ⟨a, q, like⟩ | ⟨-, q, -⟩
    · rw [like.party, like.no]; exact (h.ticket a (List.mem_of_getElem? q)).congr like.last
    · exact q
  · obtain ⟨a, ha, e1, e2⟩ := h.read x hx
    obtain ⟨a', ha', e3, e4⟩ := old a ha
    exact ⟨a', ha', e3.trans e1, e4.trans e2⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    rcases new c a' hc with ⟨a, q, like⟩ | ⟨-, -, q, -⟩
    · exact like.calm (h.calm a (List.mem_of_getElem? q))
    · exact q
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    rcases new c a' hc with ⟨a, q, like⟩ | ⟨-, -, -, q⟩
    · rw [like.party, like.no]; exact h.held a (List.mem_of_getElem? q) τ L (like.holds τ L z)
    · exact (q τ L z).1
  · rcases new c a ha with ⟨b, q, like⟩ | ⟨e, -, -, q⟩ <;> rcases new c' a' ha' with ⟨b', q', like'⟩ | ⟨e', -, -, q'⟩
    · exact h.lone c c' b b' τ L τ' L' q q' (like'.party.symm.trans (e1.trans like.party)) (like'.no.symm.trans (e2.trans like.no))
        (like.holds _ _ z) (like'.holds _ _ z')
    · exact absurd (like.no.symm.trans e2.symm) ((q' _ _ z').2 b (List.mem_of_getElem? q) (like.party.symm.trans e1.symm))
    · exact absurd (like'.no.symm.trans e2) ((q _ _ z).2 b' (List.mem_of_getElem? q') (like'.party.symm.trans e1))
    · exact e'.trans e.symm
  · obtain ⟨hk, st⟩ := waits c k hk
    obtain ⟨a, ha, q1, q2, q3⟩ := h.waits c k hk
    obtain ⟨a', ha', st⟩ := st a ha
    exact ⟨a', ha', st.log ▸ q1, by rw [st.no, st.party, st.first]; exact q2, fun r l => st.aloft (q3 r l)⟩
  · obtain ⟨hk, st⟩ := waits c k hk
    obtain ⟨hk', st'⟩ := waits c' k' hk'
    obtain ⟨b, hb, -⟩ := h.waits c k hk
    obtain ⟨b', hb', -⟩ := h.waits c' k' hk'
    obtain ⟨x, hx, st⟩ := st b hb
    obtain ⟨x', hx', st'⟩ := st' b' hb'
    obtain rfl := Option.some.inj (ha.symm.trans hx)
    obtain rfl := Option.some.inj (ha'.symm.trans hx')
    exact h.apart c k c' k' b b' hk hk' hb hb' (st'.party.symm.trans (e1.trans st.party)) (st'.no.symm.trans (e2.trans st.no))
      ((st'.first _).symm.trans (e3.trans (st.first _)))
theorem UnspentAt.same (h : UnspentAt B R w s) (runs : s'.runs = s.runs) (side : s'.fast = s.fast) : UnspentAt B R w s' :=
  h.step (side ▸ fun _ => id) (fun _ _ hk => ⟨side ▸ hk, fun a ha => ⟨a, runs ▸ ha, .rfl⟩⟩) (fun a ha => ⟨a, runs ▸ ha, rfl, rfl⟩)
    fun _ a ha => .inl ⟨a, runs ▸ ha, .rfl⟩
theorem Unspent.same (h : Unspent R w s) (runs : s'.runs = s.runs) (side : s'.fast = s.fast) : Unspent R w s' :=
  ⟨_, h.choose_spec.same runs side⟩
theorem unspent_init : Unspent (∅ : Set (RoundPlace G)) (Stand.init (G := G)).w Stand.init.s :=
  ⟨0, fun _ h => absurd h List.not_mem_nil, fun _ h => h.elim, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ _ _ _ _ _ _ _ h => absurd (List.mem_of_getElem? h) List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil,
    fun _ _ _ _ _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩
theorem Unspent.world (h : Unspent R w s) (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b) (pre : w.committed <+: w'.committed) : Unspent R w' s := by
  obtain ⟨B, h⟩ := h
  refine ⟨B, fun a ha => (h.ticket a ha).goes go pre, h.read, h.calm, h.held, h.lone, h.waits, h.apart, fun j d hd => ?_⟩
  obtain ⟨no, n, q, z⟩ := h.marks j d hd
  exact ⟨no, n, q.goes go pre, z⟩
theorem Unspent.ticket (h : Unspent R w s) : ∀ a ∈ s.runs, w.Ticket a.party a.transcript.past a.own.1 := h.choose_spec.ticket
theorem Unspent.fall {z : Stand G} (h : Unspent R w z.s) (j : Party G) : Unspent R w (z.without j).s := by
  obtain ⟨B, h⟩ := h
  let φ (a : OnlineRun G) : OnlineRun G := if a.party = j then { a with wait := none, result := none } else a
  have e : (z.without j).s.runs = z.s.runs.map φ := rfl
  have like (a : OnlineRun G) : a.Like (φ a) ∧ a.Still (φ a) := by
    by_cases q : a.party = j
    · simp only [φ, if_pos q]
      exact ⟨⟨rfl, rfl, rfl, fun τ L z => absurd z (OnlineRun.idle_holds ⟨rfl, rfl⟩ τ L), fun _ => nofun⟩, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · simp only [φ, if_neg q]; exact ⟨.rfl, .rfl⟩
  refine ⟨B, h.step (fun _ => id) (fun c k hk => ⟨(List.mem_filter.1 hk).1, fun a ha => ⟨φ a, by rw [e, List.getElem?_map, ha]; rfl, (like a).2⟩⟩)
    (fun a ha => ⟨φ a, e ▸ List.mem_map_of_mem ha, (like a).1.party, (like a).1.no⟩) fun c a' ha => ?_⟩
  rw [e, List.getElem?_map] at ha
  obtain ⟨a, q, rfl⟩ := Option.map_eq_some_iff.1 ha
  exact .inl ⟨a, q, (like a).1⟩
theorem UnspentAloft.unspent {p} (h : UnspentAloft R w s c a p) : Unspent R w s := ⟨_, h.choose_spec.1⟩
theorem UnspentAloft.get {p} (h : UnspentAloft R w s c a p) : s.runs[c]? = some a := h.choose_spec.2.1
/-- The place of the next round is new, and so is the message. -/
theorem UnspentAloft.new {f k} (h : UnspentAloft R w s c a (.send f k)) (fair : w.Nonced) (nodup : (w.committed.map (·.1)).Nodup) :
    a.spot ∉ R ∧ a.first < 32 ∧ a.log.length < 4 ∧ a.party ∈ a.transcript.task.signers ∧ (a.party, a.transcript) ∉ s.fast.marks.map (·.1) := by
  obtain ⟨B, h, ha, -, f, -⟩ := h
  refine ⟨f.free _ le_rfl, f.lt, f.sends.1, f.seat, fun hm => ?_⟩
  obtain ⟨no, n, q1, q2, q3⟩ := h.marks _ _ hm
  obtain rfl := (h.ticket a (List.mem_of_getElem? ha)).one q1 fair nodup
  obtain rfl : n = a.log.length := by have := f.len; omega
  exact f.free _ le_rfl q3
variable [Bad]
theorem UnspentAloft.ask {z k} (h : UnspentAloft R w s c a (.ask z k)) : UnspentAloft R w (s.did g a z) c a (k (z.ans g)) := by
  obtain ⟨B, h, ha, q1, f, q2⟩ := h
  have runs : (s.did g a z).runs = s.runs := did_runs ..
  have side : (s.did g a z).fast = s.fast := by cases z <;> rfl
  exact ⟨B, h.same runs side, runs ▸ ha, side ▸ q1, ⟨f.1, f.2, f.3, f.4, f.5, f.6 _⟩, runs ▸ side ▸ q2⟩
omit [Bad] in
theorem UnspentAloft.land {f k} (h : UnspentAloft R w s c a (.send f k)) (runs : s'.runs = s.runs) (waits : s'.fast.waits = s.fast.waits)
    (marks : ∀ y ∈ s'.fast.marks.map (·.1), y ∈ s.fast.marks.map (·.1) ∨ y = (a.party, a.transcript)) (v : Vals) :
    Unspent (insert a.spot R) w (s'.flew c a f k v).2 := by
  obtain ⟨B, h, ha, out, fl, zero, loose, far⟩ := h
  let b : OnlineRun G := { a with log := (f, { sum := v }) :: a.log }
  have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have e : (s'.flew c a f k v).2.runs = s.runs.set c b := runs ▸ rfl
  have ew : (s'.flew c a f k v).2.fast.waits = (c, k) :: s.fast.waits := waits ▸ rfl
  have get : (s.runs.set c b)[c]? = some b := List.getElem?_set_self hc
  have idle := OnlineRun.idle_holds (a := b) fl.idle
  have fst (r : Broadcast G) : OnlineRun.first (b.on r) = a.first := rfl
  have mem {x} (hx : x ∈ s.runs.set c b) : x ∈ s.runs ∨ x = b := List.mem_or_eq_of_mem_set hx
  have at' {i x} (hx : (s.runs.set c b)[i]? = some x) : i = c ∧ x = b ∨ i ≠ c ∧ s.runs[i]? = some x := by
    by_cases q : i = c
    · subst q; exact .inl ⟨rfl, Option.some.inj (hx.symm.trans get)⟩
    · exact .inr ⟨q, by rwa [List.getElem?_set_ne (Ne.symm q)] at hx⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j d hd => ?_⟩
  any_goals rw [e]
  any_goals rw [ew]
  · intro x hx
    rcases mem hx with hx | rfl
    exacts [h.ticket x hx, h.ticket a (List.mem_of_getElem? ha)]
  · rintro x (rfl | hx)
    · exact ⟨b, List.mem_of_getElem? get, rfl, rfl⟩
    · obtain ⟨y, hy, e1, e2⟩ := h.read x hx
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      by_cases q : i = c
      · subst q
        obtain rfl := Option.some.inj (ha.symm.trans hi)
        exact ⟨b, List.mem_of_getElem? get, e1, e2⟩
      · exact ⟨y, List.mem_of_getElem? (i := i) (by rwa [List.getElem?_set_ne (Ne.symm q)]), e1, e2⟩
  · intro x hx
    rcases mem hx with hx | rfl
    exacts [h.calm x hx, fun _ => fl.idle.2]
  · intro x hx τ L z
    rcases mem hx with hx | rfl
    · obtain ⟨q1, q2, q3⟩ := h.held x hx τ L z
      refine ⟨q1, q2, ?_⟩
      rintro r (q | q)
      · simp only [OnlineRun.spot, Prod.mk.injEq] at q
        exact loose x hx q.2.1 q.1 L (q.2.2.1 ▸ z)
      · exact q3 r q
    · exact absurd z (idle τ L)
  · intro i i' x x' τ L τ' L' hx hx' e1 e2 z z'
    rcases at' hx with ⟨-, rfl⟩ | ⟨-, hx⟩
    · exact absurd z (idle τ L)
    rcases at' hx' with ⟨-, rfl⟩ | ⟨-, hx'⟩
    · exact absurd z' (idle _ _)
    exact h.lone i i' x x' τ L τ' L' hx hx' e1 e2 z z'
  · intro i k' hk
    rcases List.mem_cons.1 hk with q | hk
    · cases q
      refine ⟨b, get, Nat.succ_pos _, ?_, fun r l => ⟨fl.idle, fl.seat, congrArg (· + 1) fl.len, fl.lt, ?_, fl.sends.2 r l⟩⟩
      · rcases zero with q | q
        exacts [.inl (by rw [OnlineRun.spot, q]; rfl), .inr q]
      · rintro r' hr (q | q)
        · have : r' = a.log.length := congrArg (·.2.2.2) q
          have : a.log.length + 1 ≤ r' := hr
          omega
        · exact fl.free r' (Nat.le_of_succ_le hr) q
    · obtain ⟨x, hx, q1, q2, q3⟩ := h.waits i k' hk
      have ne : i ≠ c := fun q => out k' (q ▸ hk)
      refine ⟨x, by rwa [List.getElem?_set_ne ne.symm], q1, .inr q2, fun r l => ?_⟩
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := q3 r l
      refine ⟨f1, f2, f3, f4, ?_, f6⟩
      rintro r' hr (q | q)
      · simp only [OnlineRun.spot, Prod.mk.injEq] at q
        exact far i k' x hk hx q.2.1 q.1 ((OnlineRun.first_on q1 _ r).trans q.2.2.1)
      · exact f5 r' hr q
  · intro i k₁ i' k₂ x x' hk hk' hx hx' e1 e2 e3
    rcases at' hx with ⟨rfl, rfl⟩ | ⟨ne, hx⟩ <;> rcases at' hx' with ⟨q, rfl⟩ | ⟨ne', hx'⟩
    · exact q
    · exact absurd e3 (far i' k₂ x' ((List.mem_cons.1 hk').resolve_left fun z => ne' (congrArg (·.1) z)) hx' e1 e2)
    · exact absurd e3.symm (far i k₁ x ((List.mem_cons.1 hk).resolve_left fun z => ne (congrArg (·.1) z)) hx e1.symm e2.symm)
    · exact h.apart i k₁ i' k₂ x x' ((List.mem_cons.1 hk).resolve_left fun z => ne (congrArg (·.1) z))
        ((List.mem_cons.1 hk').resolve_left fun z => ne' (congrArg (·.1) z)) hx hx' e1 e2 e3
  · rcases marks _ hd with q | q
    · obtain ⟨no, n, q1, q2, q3⟩ := h.marks j d q
      exact ⟨no, n, q1, q2, .inr q3⟩
    · cases q
      exact ⟨a.own.1, a.log.length, h.ticket a (List.mem_of_getElem? ha), fl.len, .inl rfl⟩
omit [Bad] in
/-- Run number c changes into b, and a run that holds nothing joins. -/
theorem UnspentAt.spawn (h : UnspentAt B R w s) (ha : s.runs[c]? = some a) {b x : OnlineRun G} (like : a.Like b) (busy : a.result ≠ none)
    (ticket : w.Ticket x.party x.transcript.past x.own.1) (idle : x.wait = none ∧ x.result = none) :
    UnspentAt B R w { s with runs := s.runs.set c b ++ [x] } := by
  have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine h.step (fun _ => id) (fun i k hk => ⟨hk, fun y hy => ⟨y, ?_, .rfl⟩⟩) (fun y hy => ?_) fun i y hy => ?_
  · obtain ⟨y', hy', -, -, q⟩ := h.waits i k hk
    have ne : c ≠ i := by
      rintro rfl
      exact busy (Option.some.inj (ha.symm.trans hy') ▸ (q {} 0).idle.2)
    show (s.runs.set c b ++ [x])[i]? = _
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 hy).1), List.getElem?_set_ne ne, hy]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    by_cases q : c = i
    · subst q
      obtain rfl := Option.some.inj (ha.symm.trans hi)
      exact ⟨b, List.mem_append_left _ (List.mem_of_getElem? (List.getElem?_set_self hc)), like.party, like.no⟩
    · exact ⟨y, List.mem_append_left _ (List.mem_of_getElem? (i := i) (by rwa [List.getElem?_set_ne q])), rfl, rfl⟩
  · change (s.runs.set c b ++ [x])[i]? = _ at hy
    by_cases lt : i < s.runs.length
    · rw [List.getElem?_append_left (by simpa using lt)] at hy
      by_cases q : c = i
      · subst q
        obtain rfl := Option.some.inj ((List.getElem?_set_self hc).symm.trans hy)
        exact .inl ⟨a, ha, like⟩
      · exact .inl ⟨y, by rwa [List.getElem?_set_ne q] at hy, .rfl⟩
    · have hl := (List.getElem?_eq_some_iff.1 hy).1
      obtain rfl : i = s.runs.length := by simp at hl; omega
      obtain rfl : x = y := by simpa using hy
      exact .inr ⟨rfl, ticket, by simp [idle.1], fun τ L z => absurd z (OnlineRun.idle_holds idle τ L)⟩
omit [Bad] in
theorem OnlineRun.like_left {pool} (hp : a.result = some (some pool)) (ts : List ℕ) : a.Like (a.left pool ts) := by
  refine ⟨rfl, rfl, rfl, ?_, fun q z => by rw [q z] at hp; cases hp⟩
  rintro τ L (⟨p, e, q, z⟩ | q)
  · cases e
    exact .inl ⟨pool, hp, fun y => q (by simp [y]), z⟩
  · exact .inr q
theorem Unspent.opens (h : Unspent R w s) (ha : s.runs[c]? = some a) {pool ts} (hp : a.result = some (some pool)) (ne : ts ≠ [])
    (live : ∀ τ ∈ ts, pool.image τ ≠ none) (seat : a.party ∈ a.transcript.task.signers) (msg : Bytes) :
    UnspentAloft R w { s with runs := s.runs.set c (a.left pool ts) ++ [a.short ts msg] } s.runs.length (a.short ts msg)
      (fastSigning a.transcript.task a.party pool ts msg) := by
  obtain ⟨B, h⟩ := h
  obtain ⟨τ, ts, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hm := List.mem_of_getElem? ha
  have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have holds : a.Holds τ a.transcript.past.length := .inl ⟨pool, hp, live τ List.mem_cons_self, rfl⟩
  obtain ⟨q1, q2, q3⟩ := h.held a hm τ _ holds
  have t := h.ticket a hm
  refine ⟨B, h.spawn ha (OnlineRun.like_left hp _) (by simp [hp]) (t.congr (t.last_cons _)) ⟨rfl, rfl⟩, ?_, fun k hk => ?_,
    ⟨⟨rfl, rfl⟩, seat, congrArg (· + 1) q2, q1, fun r _ => q3 r, thrice_signing _ _ _ _ _⟩, .inl rfl, fun b hb e1 e2 L z => ?_, fun i k b hk hb e1 e2 e3 => ?_⟩
  · have : (s.runs.set c (a.left pool (τ :: ts))).length = s.runs.length := List.length_set
    exact this ▸ List.getElem?_concat_length ..
  · obtain ⟨b, hb, -⟩ := h.waits _ k hk
    exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hb).1
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
      by_cases q : c = i
      · subst q
        obtain rfl := Option.some.inj ((List.getElem?_set_self hc).symm.trans hi)
        rcases z with ⟨p, e, y, -⟩ | ⟨k, e, -⟩
        · cases e; exact y (if_pos List.mem_cons_self)
        · have := h.calm a hm (by rw [show a.wait = some k from e]; rfl)
          rw [this] at hp; cases hp
      · rw [List.getElem?_set_ne q] at hi
        exact q (h.lone c i a b _ _ _ _ ha hi e1 e2 holds z).symm
    · obtain rfl := List.mem_singleton.1 hb
      exact OnlineRun.idle_holds ⟨rfl, rfl⟩ _ _ z
  · obtain ⟨y, hy, -, q, f⟩ := h.waits i k hk
    have ne : c ≠ i := by
      rintro rfl
      obtain rfl := Option.some.inj (ha.symm.trans hy)
      have : a.result = none := (f {} 0).idle.2
      rw [this] at hp; cases hp
    change (s.runs.set c _ ++ [_])[i]? = _ at hb
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 hy).1), List.getElem?_set_ne ne, hy] at hb
    cases hb
    rw [e1, e2, e3] at q
    exact q3 0 q
theorem Unspent.onward (h : Unspent R w s) (ha : s.runs[c]? = some a) {k} (hk : s.fast.waits.lookup c = some k) (r : Broadcast G) :
    UnspentAloft R w (s.onward c a r) c (a.on r) (k r 0) := by
  obtain ⟨B, h⟩ := h
  have hk : (c, k) ∈ s.fast.waits := by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hk
    simp [e]
  obtain ⟨x, hx, q1, q2, q3⟩ := h.waits c k hk
  obtain rfl := Option.some.inj (ha.symm.trans hx)
  have hm := List.mem_of_getElem? ha
  have idle : a.wait = none ∧ a.result = none := (q3 r 0).idle
  have get := onward_get ha r
  have flt {i k'} (z : (i, k') ∈ (s.onward c a r).fast.waits) : (i, k') ∈ s.fast.waits ∧ c ≠ i := by
    have := List.mem_filter.1 z
    exact ⟨this.1, Ne.symm (by simpa using this.2)⟩
  have other {i} (q : c ≠ i) : (s.onward c a r).runs[i]? = s.runs[i]? := List.getElem?_set_ne q
  refine ⟨B, h.step (fun _ => id) (fun i k' z => ⟨(flt z).1, fun y hy => ⟨y, (other (flt z).2).trans hy, .rfl⟩⟩) (fun y hy => ?_) fun i y hy => ?_,
    get, fun k' z => (flt z).2 rfl, q3 r 0, .inr (OnlineRun.first_on q1 r {} ▸ q2), fun b hb e1 e2 L z => ?_, fun i k' b z hb e1 e2 e3 => ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    by_cases q : c = i
    · subst q
      obtain rfl := Option.some.inj (ha.symm.trans hi)
      exact ⟨_, List.mem_of_getElem? get, rfl, rfl⟩
    · exact ⟨y, List.mem_of_getElem? ((other q).trans hi), rfl, rfl⟩
  · by_cases q : c = i
    · subst q
      obtain rfl := Option.some.inj (get.symm.trans hy)
      exact .inl ⟨a, ha, rfl, rfl, (h.ticket a hm).last_cons r, fun τ L z => absurd z (OnlineRun.idle_holds (a := a.on r) idle τ L), id⟩
    · exact .inl ⟨y, (other q).symm.trans hy, .rfl⟩
  · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · refine (h.held b hb _ L z).2.2 0 ?_
      rw [e1, e2, OnlineRun.first_on q1 r {}]; exact q2
    · exact OnlineRun.idle_holds (a := a.on r) idle _ _ z
  · exact (flt z).2 (h.apart c k i k' a b hk (flt z).1 ha ((other (flt z).2).symm.trans hb) e1 e2 (e3.trans (OnlineRun.first_on q1 r {}))).symm
variable (g) (D : Finset (Party G)) (n : Notes G) (l : List KeyState)
/-- The move before a step changes points alone. -/
theorem unspent_ahead (a : OnlineRun G) (x : Step) (s : State G) : ∀ r ∈ (onBox G g (Sim.ahead a x s n) l).support,
    ∃ φ : OnlineRun G → OutputShares, r.1.1 = { s with runs := s.runs.map fun b => { b with own := (b.own.1, φ b) } } := by
  have stay : ∀ r ∈ (onBox G g (pure (s, n)) l).support,
      ∃ φ : OnlineRun G → OutputShares, r.1.1 = { s with runs := s.runs.map fun b => { b with own := (b.own.1, φ b) } } := by
    intro r hr
    obtain rfl : r = ((s, n), l) := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨(·.own.2), by simp⟩
  unfold Sim.ahead
  dsimp only
  split
  · split
    · rename_i S key K ht _ y hy
      intro r hr
      have last (p : OverIdeal Mat) (hr : r ∈ (onBox G g (p >>= fun M => Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M >>= fun v => pure
          (({ s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b } : State G),
            ({ n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } } : Notes G))) l).support) :
          ∃ φ : OnlineRun G → OutputShares, r.1.1 = { s with runs := s.runs.map fun b => { b with own := (b.own.1, φ b) } } := by
        rw [onBox_bind] at hr
        obtain ⟨M, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        rw [onBox_bind] at hr
        obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        refine ⟨fun b => if b.own.1 = a.own.1 then b.own.2 + vanishing key.committee b.party • v.1 else b.own.2, ?_⟩
        dsimp only
        congr 2
        funext b
        split_ifs <;> rfl
      split at hr
      all_goals exact last _ hr
    · exact stay
  · exact stay
/-- What the steps p make of the runs, where run number c goes on. -/
def State.Settled (s : State G) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s' : State G) : Prop :=
  s'.fast = s.fast ∧ s'.runs.length = s.runs.length ∧ ∀ (i : ℕ) b', s'.runs[i]? = some b' → ∃ b, s.runs[i]? = some b ∧ b'.party = b.party ∧
    b'.own.1 = b.own.1 ∧ b'.transcript = b.transcript ∧
    (i = c → (b'.wait.isSome → b'.result = none) ∧ ∀ τ L, b'.Holds τ L → p.Yields τ L b.transcript.past.length) ∧
    (i ≠ c → b'.wait = b.wait ∧ b'.result = b.result ∧ b'.log = b.log)
theorem unspent_settle (p : PostCommit G (Option ReadyBatch)) : ∀ (s : State G) n l, s.runs[c]? = some a → a.wait = none ∧ a.result = none →
    ∀ r ∈ (onBox G g (State.settle (Sim.hooksAt D) c p s n) l).support, s.Settled c p r.1.1.2 := by
  induction p with
  | fail =>
    intro s n l ha idle r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨rfl, rfl, fun i b hb => ⟨b, hb, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    rintro rfl
    obtain rfl := Option.some.inj (ha.symm.trans hb)
    exact ⟨fun _ => idle.2, fun τ L z => absurd z (OnlineRun.idle_holds idle τ L)⟩
  | done v =>
    intro s n l ha idle r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨rfl, List.length_modify .., fun i b hb => ?_⟩
    change (s.runs.modify c _)[i]? = _ at hb
    by_cases q : c = i
    · subst q
      rw [List.getElem?_modify_eq, ha] at hb
      cases hb
      refine ⟨a, ha, rfl, rfl, rfl, fun _ => ⟨fun z => by simp [OnlineRun.ready, idle.1] at z, ?_⟩, fun z => absurd rfl z⟩
      rintro τ L (⟨pool, e, z⟩ | ⟨k, e, -⟩)
      · refine ⟨pool, ?_, z⟩
        cases v
        · cases e
        · cases e; rfl
      · cases idle.1.symm.trans e
    · rw [List.getElem?_modify_ne _ _ q] at hb
      exact ⟨b, hb, rfl, rfl, rfl, fun z => absurd z.symm q, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | ask x k ih =>
    intro s n l ha idle r hr
    simp only [State.settle, ha, Option.elim] at hr
    change r ∈ (onBox G g (((·, n) <$> viaIdeal (s.serve a x)) >>= _) l).support at hr
    rw [onBox_bind, onBox_map, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_map, PMF.pure_bind] at hr
    obtain ⟨e1, e2, e3⟩ := ih _ _ n l (by rw [did_runs]; exact ha) idle r hr
    rw [did_runs] at e2 e3
    refine ⟨e1.trans (by cases x <;> rfl), e2, fun i b' hb => ?_⟩
    obtain ⟨b, q1, q2, q3, q4, q5, q6⟩ := e3 i b' hb
    exact ⟨b, q1, q2, q3, q4, fun z => ⟨(q5 z).1, fun τ L y => ⟨_, (q5 z).2 τ L y⟩⟩, q6⟩
  | send f k _ =>
    intro s n l ha idle r hr
    simp only [State.settle, ha, Option.elim] at hr
    change r ∈ (onBox G g (@Sim.ahead G (Bad.of D) a f.step s n >>= _) l).support at hr
    rw [onBox_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨φ, e⟩ := @unspent_ahead G g (Bad.of D) n l a f.step s y hy
    obtain ⟨⟨s₁, n₁⟩, l₁⟩ := y
    obtain rfl : s₁ = _ := e
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    have hc : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨rfl, by simp, fun i b hb => ?_⟩
    simp only [List.getElem?_map, ha, Option.map_some, Option.getD_some, Run.send] at hb
    by_cases q : c = i
    · subst q
      rw [List.getElem?_set_self (by simpa using hc)] at hb
      cases hb
      refine ⟨a, ha, rfl, rfl, rfl, fun _ => ⟨fun _ => idle.2, ?_⟩, fun z => absurd rfl z⟩
      rintro τ L (⟨pool, e, -⟩ | ⟨k', e, z⟩)
      · rw [show _ = a.result from rfl, idle.2] at e; cases e
      · cases e; exact z
    · rw [List.getElem?_set_ne q, List.getElem?_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact ⟨b₀, hb₀, rfl, rfl, rfl, fun z => absurd z.symm q, fun _ => ⟨rfl, rfl, rfl⟩⟩
omit [Bad] in
theorem UnspentAt.settled {s₁ : State G} {p} {b : OnlineRun G} (h : UnspentAt B R w s) (st : s₁.Settled c p s') (side : s₁.fast = s.fast)
    (other : ∀ i ≠ c, s₁.runs[i]? = s.runs[i]?) (hb : s₁.runs[c]? = some b) (out : ∀ k, (c, k) ∉ s.fast.waits)
    (src : (∃ a, s.runs[c]? = some a ∧ b.party = a.party ∧ b.own.1 = a.own.1 ∧ b.transcript.past.getLast? = a.transcript.past.getLast? ∧
      ∀ τ L, p.Yields τ L b.transcript.past.length → a.Holds τ L) ∨ c = s.runs.length ∧ w.Ticket b.party b.transcript.past b.own.1 ∧
      ∀ τ L, p.Yields τ L b.transcript.past.length →
        (τ < 32 ∧ L = B b.party b.own.1 ∧ ∀ r, (b.own.1, b.party, τ, r) ∉ R) ∧ ∀ x ∈ s.runs, x.party = b.party → x.own.1 ≠ b.own.1) :
    UnspentAt B R w s' ∧ s'.fast.marks = s.fast.marks := by
  obtain ⟨e1, e2, e3⟩ := st
  have there {i x} (hx : s₁.runs[i]? = some x) : ∃ x', s'.runs[i]? = some x' :=
    ⟨_, List.getElem?_eq_getElem (e2 ▸ (List.getElem?_eq_some_iff.1 hx).1)⟩
  refine ⟨h.step (by rewrite [e1, side]; exact fun _ => id) (fun i k hk => ?_) (fun x hx => ?_) fun i x' hx => ?_, by rw [e1, side]⟩
  · rw [e1, side] at hk
    refine ⟨hk, fun x hx => ?_⟩
    have ne : i ≠ c := fun q => out k (q ▸ hk)
    rw [← other i ne] at hx
    obtain ⟨x', hx'⟩ := there hx
    obtain ⟨y, q1, q2, q3, q4, -, q6⟩ := e3 i x' hx'
    obtain rfl := Option.some.inj (hx.symm.trans q1)
    exact ⟨x', hx', q2, q3, q4, by rw [(q6 ne).2.2], fun z => ⟨(q6 ne).1.trans z.1, (q6 ne).2.1.trans z.2⟩⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    by_cases q : i = c
    · subst q
      obtain ⟨x', hx'⟩ := there hb
      obtain ⟨y, q1, q2, q3, -⟩ := e3 i x' hx'
      obtain rfl := Option.some.inj (hb.symm.trans q1)
      rcases src with ⟨a, ha, z1, z2, -⟩ | ⟨z, -⟩
      · obtain rfl := Option.some.inj (hi.symm.trans ha)
        exact ⟨x', List.mem_of_getElem? hx', q2.trans z1, q3.trans z2⟩
      · exact absurd (List.getElem?_eq_some_iff.1 hi).1 (z ▸ lt_irrefl _)
    · rw [← other i q] at hi
      obtain ⟨x', hx'⟩ := there hi
      obtain ⟨y, q1, q2, q3, -⟩ := e3 i x' hx'
      obtain rfl := Option.some.inj (hi.symm.trans q1)
      exact ⟨x', List.mem_of_getElem? hx', q2, q3⟩
  · obtain ⟨y, q1, q2, q3, q4, q5, q6⟩ := e3 i x' hx
    by_cases q : i = c
    · subst q
      obtain rfl := Option.some.inj (hb.symm.trans q1)
      obtain ⟨q5, q7⟩ := q5 rfl
      rcases src with ⟨a, ha, z1, z2, z3, z4⟩ | ⟨z, z1, z2⟩
      · exact .inl ⟨a, ha, q2.trans z1, q3.trans z2, q4 ▸ z3, fun τ L z => z4 τ L (q7 τ L z), fun _ => q5⟩
      · rw [q2, q3, q4]
        exact .inr ⟨z, z1, q5, fun τ L z => z2 τ L (q7 τ L z)⟩
    · obtain ⟨z1, z2, -⟩ := q6 q
      refine .inl ⟨y, other i q ▸ q1, q2, q3, by rw [q4], fun τ L z => ?_, by rw [z1, z2]; exact id⟩
      simpa only [OnlineRun.Holds, z1, z2, q4] using z
omit [Bad] in
/-- The length of a ready batch may be named anew for a party that has no run in the session. -/
theorem UnspentAt.rename (h : UnspentAt B R w s) {j : Party G} {no : ℕ} (new : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no) (L : ℕ) :
    UnspentAt (fun i m => if i = j ∧ m = no then L else B i m) R w s := by
  have keep {b} (hb : b ∈ s.runs) : (if b.party = j ∧ b.own.1 = no then L else B b.party b.own.1) = B b.party b.own.1 :=
    if_neg fun z => new b hb z.1 z.2
  refine ⟨h.ticket, h.read, h.calm, fun a ha τ L z => by simpa only [keep ha] using h.held a ha τ L z, h.lone, fun c k hk => ?_, h.apart, fun i d hd => ?_⟩
  · obtain ⟨a, ha, q1, q2, q3⟩ := h.waits c k hk
    refine ⟨a, ha, q1, q2, fun r l => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := q3 r l
    exact ⟨f1, f2, f3.trans (congrArg (· + 1 + a.log.length) (keep (List.mem_of_getElem? ha)).symm), f4, f5, f6⟩
  · obtain ⟨m, n, q1, q2, q3⟩ := h.marks i d hd
    obtain ⟨b, hb, e1, e2⟩ := h.read _ q3
    exact ⟨m, n, q1, by rw [q2, if_neg fun z => new b hb (e1.trans z.1) (e2.trans z.2)], q3⟩
theorem Unspent.enter (h : Unspent R w s) {e : Entry G} (ticket : w.Ticket e.party e.transcript.past e.runNo)
    (new : ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) (low : ∀ τ, e.revealed τ ≠ none → τ < 32) :
    ∀ r ∈ (onBox G g (State.enter (Sim.hooksAt D) e s n) l).support, Unspent R w r.1.1.2 ∧ r.1.1.2.fast.marks = s.fast.marks := by
  obtain ⟨B, h⟩ := h
  intro r hr
  have d0 : e.draw (Sim.hooksAt D) = pure 0 := by unfold Entry.draw; split <;> rfl
  rw [enter_eq, d0, pure_bind] at hr
  have st := unspent_settle g D e.flow _ n l (add_get s (e.run s 0)) ⟨rfl, rfl⟩ r hr
  refine ((h.rename new (e.transcript.past.length + 2)).settled st rfl (fun i ne => ?_) (add_get ..) (fun k hk => ?_)
    (.inr ⟨rfl, ticket, fun τ L z => ⟨?_, new⟩⟩)).imp_left fun z => ⟨_, z⟩
  · show (s.runs ++ [_])[i]? = _
    rcases lt_or_gt_of_ne ne with q | q
    · exact List.getElem?_append_left q
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le]
  · obtain ⟨b, hb, -⟩ := h.waits _ k hk
    exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hb).1
  · have z' : e.revealed τ ≠ none ∧ L = e.transcript.past.length + 2 := by
      unfold Entry.flow at z
      split at z
      exacts [absurd z (yields_none _ _ _ _), yields_open z, absurd z (yields_none _ _ _ _)]
    refine ⟨low τ z'.1, z'.2.trans (if_pos ⟨rfl, rfl⟩).symm, fun r q => ?_⟩
    obtain ⟨b, hb, e1, e2⟩ := h.read _ q
    exact new b hb e1 e2
theorem unspent_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) :
    ∀ r ∈ (onBox G g (((·, s) <$> State.peek (Sim.hooksAt D) a s p) n) l).support, r.1.1.2 = s := by
  intro r hr
  change r ∈ (onBox G g (State.peek (Sim.hooksAt D) a s p n >>= _) l).support at hr
  rw [onBox_bind] at hr
  obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rfl
theorem Unspent.answer (h : Unspent R w s) (x : OnlineMove G) (h₁ : ∀ c ts m, x ≠ .sign c ts m) (h₂ : ∀ c ts m y, x ≠ .fastSign c ts m y)
    (h₃ : ∀ c r y, x ≠ .fastNext c r y) :
    ∀ r ∈ (onBox G g (State.answer (Sim.hooksAt D) x s n) l).support, Unspent R w r.1.1.2 ∧ r.1.1.2.fast.marks = s.fast.marks := by
  have stay {β : Type} (y : β) : ∀ r ∈ (onBox G g ((pure (y, s) : Sims G (β × State G)) n) l).support,
      Unspent R w r.1.1.2 ∧ r.1.1.2.fast.marks = s.fast.marks := fun r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨h, rfl⟩
  cases x with
  | sign c ts m => exact absurd rfl (h₁ c ts m)
  | fastSign c ts m y => exact absurd rfl (h₂ c ts m y)
  | fastNext c r y => exact absurd rfl (h₃ c r y)
  | look => exact stay _
  | ora z =>
    intro r hr
    change r ∈ (onBox G g (((·, n) <$> viaIdeal (call z)) >>= _) l).support at hr
    rw [onBox_bind] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨h, rfl⟩
  | peek c r =>
    rw [answer_peek]
    split
    · intro y hy
      rw [unspent_peek g D n l _ _ _ y hy]; exact ⟨h, rfl⟩
    · exact stay _
  | next c r p =>
    rw [answer_next]
    split
    · exact stay _
    rename_i a ha
    obtain ⟨B, h'⟩ := id h
    have hm := List.mem_of_getElem? ha
    have go {y} (e : a.take s.tags (fun _ => False) r p = some y) : ∃ k, a.wait = some k ∧ ∀ P, y = .inr P → ∃ l, P = k r l := by
      simp only [Run.take, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨k, hk, ⟨f, b⟩, -, e⟩ := e
      refine ⟨k, hk, ?_⟩
      rintro P rfl
      simp only [Option.pure_def, Option.some.injEq] at e
      split_ifs at e
      all_goals
        generalize Finset.min (α := Party G) _ = o at e
        cases o with
        | top => exact ⟨_, (Sum.inr.inj e).symm⟩
        | coe _ => cases e
    have fin {k} (hk : a.wait = some k) {P s'} (hP : ∀ τ L, P.Yields τ L (a.transcript.past.length + 1) → a.Holds τ L)
        (st : (s.put c (a.took r)).Settled c P s') : Unspent R w s' ∧ s'.fast.marks = s.fast.marks := by
      refine (h'.settled st rfl (fun i ne => List.getElem?_set_ne ne.symm) (put_get ha _) (fun k' z => ?_)
        (.inl ⟨a, ha, rfl, rfl, (h'.ticket a hm).last_cons r, hP⟩)).imp_left fun z => ⟨_, z⟩
      obtain ⟨x, hx, -, -, q⟩ := h'.waits c k' z
      obtain rfl := Option.some.inj (ha.symm.trans hx)
      have : a.wait = none := (q {} 0).idle.1
      rw [this] at hk; cases hk
    split
    · exact stay _
    · rename_i x e
      obtain ⟨k, hk, -⟩ := go e
      intro y hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact fin hk (P := .fail) (fun _ _ z => z.elim) (unspent_settle g D .fail _ n l (put_get ha (a.took r))
        ⟨rfl, h'.calm a hm (by rw [hk]; rfl)⟩ (((.quiet, s.put c (a.took r)), n), l) ((PMF.mem_support_pure_iff _ _).2 rfl))
    · rename_i P e
      obtain ⟨k, hk, z⟩ := go e
      obtain ⟨l', rfl⟩ := z P rfl
      exact fun y hy => fin hk (fun τ L q => .inr ⟨k, hk, r, l', q⟩)
        (unspent_settle g D _ _ n l (put_get ha (a.took r)) ⟨rfl, h'.calm a hm (by rw [hk]; rfl)⟩ y hy)
theorem Unspent.open (h : Unspent R w s) (c : ℕ) (ts : List ℕ) (msg : Bytes) :
    ∀ r ∈ (onBox G g (State.open (Sim.hooksAt D) c ts msg s n) l).support, Unspent R w r.1.1.2 ∧ r.1.1.2.fast.marks = s.fast.marks := by
  have stay {β : Type} (y : β) : ∀ r ∈ (onBox G g ((pure (y, s) : Sims G (β × State G)) n) l).support,
      Unspent R w r.1.1.2 ∧ r.1.1.2.fast.marks = s.fast.marks := fun r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨h, rfl⟩
  unfold State.open
  rcases ha : s.runs[c]? with _ | a
  · exact stay _
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact stay _
  · exact stay _
  dsimp only
  split_ifs
  swap
  · exact stay _
  obtain ⟨B, h⟩ := h
  have t := h.ticket a (List.mem_of_getElem? ha)
  have h₁ := h.spawn ha (OnlineRun.like_left hp ts) (by simp [hp]) (x := a.wave ts msg) (t.congr (t.last_cons _)) ⟨rfl, rfl⟩
  have get : (s.runs.set c (a.left pool ts) ++ [a.wave ts msg])[s.runs.length]? = some (a.wave ts msg) := waved_get s c a pool ts msg
  intro r hr
  change r ∈ (onBox G g (State.settle (Sim.hooksAt D) s.runs.length _ { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] } n >>= _) l).support at hr
  rw [onBox_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine (h₁.settled (unspent_settle g D _ _ n l get ⟨rfl, rfl⟩ y hy) rfl (fun _ _ => rfl) get (fun k hk => ?_)
    (.inl ⟨_, get, rfl, rfl, rfl, fun τ L z => absurd z (yields_none _ _ _ _)⟩)).imp_left fun z => ⟨_, z⟩
  obtain ⟨b, hb, -⟩ := h.waits _ k hk
  exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hb).1
end MoulinHelped.Adaptive
