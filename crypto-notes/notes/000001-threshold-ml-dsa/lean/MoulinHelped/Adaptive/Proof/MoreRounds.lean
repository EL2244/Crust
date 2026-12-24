import MoulinHelped.Adaptive.Proof.MoreLag
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
/-! # Rounds of four on both sides: definitions -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

/-! ## What a round sends -/
/-- The key of a task. -/
def keyOf : Task G → KeyInfo | .batch _ key _ | .reshare _ key _ => key | _ => ⟨0, 0, 0, 0, 0⟩
section
variable (C : Crowd G) (i : Party G) (d : Transcript G)
/-- The key less its mask, as the list of the second reply gives it. -/
def diffAt : Vals := (fit G.point C.t.parties C.t.f (C.rep d 2).list).elim 0 fun c => cut (2816, 0) fun k => c (k % (C.t.f + 1)) (k / (C.t.f + 1))
/-- The batch that is ready, with all its attempts. -/
def poolAt : ReadyBatch := let key := keyOf C.t; let A := g (.a key.rho)
  ⟨key, A, fun k => (diffAt C d k).1, fun τ => (C.told τ).map fun x => fun k =>
    ((C.base.reply 4).word (1536 * τ + k)).2 + Common.image A (rounded C.t x 0) k⟩
/-- The challenges after round 1. -/
def chal (τ : ℕ) : Option Shared.Gauss.Chal := ((Ask.offsets C.t.row (poolAt g C d).A (C.mu g d (keyOf C.t))
  (tildes (poolAt g C d) (C.ts d) (C.rep d 4).sum)).ans g τ).map (·.c)
/-- The attempts that have one. -/
def liveAt : List ℕ := (C.ts d).filter (chal g C d · ≠ none)
/-- The steps of party i from the transcript d on. -/
def flowAt : PostCommit G Unit := let p := poolAt g C d
  match C.at d with
  | 3 => fastSigning C.t i p (C.ts d) (C.msg d)
  | 4 => shortGv C.t i p (C.ts d) (C.mu g d (keyOf C.t)) (C.rep d 4).sum
  | 5 => shortAcc C.t i (chal g C d) (liveAt g C d) (C.rep d 5).sum
  | 6 => shortShut C.t i (chal g C d) (liveAt g C d) (C.rep d 5).sum (C.rep d 6).sum
  | _ => .fail
/-- The message of party i on d. -/
def said : Outgoing G OutputShares := let p := poolAt g C d
  match C.at d with
  | 3 => sentW p.A (C.ts d) (p.on (C.ts d))
  | 4 => sentGv C.t p.maskedKey (chal g C d) (C.ts d) (liveAt g C d) (C.rep d 4).sum
  | 5 => sentAcc C.t i (chal g C d) (liveAt g C d) (C.rep d 5).sum
  | _ => sentShut C.t i (chal g C d) (liveAt g C d) (C.rep d 5).sum (C.rep d 6).sum
/-- Its step, which is the same for all parties. -/
def stepOf : Step := let p := poolAt g C d
  match C.at d with
  | 3 => .w p.A (p.on (C.ts d)) | 4 => .testValue (chal g C d) | 5 => .accept (gvOf (liveAt g C d) (C.rep d 5).sum)
  | _ => .release (gvOf (liveAt g C d) (C.rep d 5).sum)
/-- Its term, which is the same function for all parties. -/
def sumOf (o : OutputShares) : Vals := let p := poolAt g C d; let l := liveAt g C d
  match C.at d with
  | 3 => ((briefSent (G := G) (C.ts d) (0, 1536) (fieldW p.A) .other (fun _ => False) fun _ => True).body o).sum
  | 4 => ((briefSent (G := G) l (1, 8) (fieldGv C.t p.maskedKey (chal g C d) (C.ts d) (C.rep d 4).sum) .other (fun _ => False) fun _ => True).body o).sum
  | 5 => ((briefSent (G := G) l (4, 8 * #C.t.signers) (fieldAcc C.t (chal g C d) l (C.rep d 5).sum) .other (fun _ => False) fun _ => True).body o).sum
  | _ => ((briefSent (G := G) l (1280, 0) (fieldShut C.t (chal g C d) l (C.rep d 6).sum) .other (fun _ => False) fun _ => True).body o).sum
theorem said_step : (said g C i d).step = stepOf g C d := by unfold said stepOf; dsimp only; split <;> rfl
theorem said_sum (o : OutputShares) : ((said g C i d).body o).sum = sumOf g C d o := by unfold said sumOf; dsimp only; split <;> rfl
/-- d is the transcript of a round of four in the session of C. -/
structure Round : Prop where
  under : C.Under d
  short : C.Short d
  most : C.at d ≤ 6
  tries : C.ts d ≠ [] ∧ (C.ts d).Pairwise (· < ·) ∧ ∀ τ ∈ C.ts d, C.told τ ≠ none
/-- The place of the draws for this round. -/
def place : Fin 32 × Fin 4 := (.ofNat 32 ((C.ts d).headD 0), .ofNat 4 (C.at d - 3))
/-- The levels at which the round reads its attempts. -/
def rank (τ : ℕ) : ℕ := if τ ∈ C.ts d then min 3 (C.at d - 2) else 0
/-- The moves and the attempt τ after the calls of the first rounds up to d. -/
def after (σ : OutputShares) (τ : ℕ) (y : Try) : ℕ → OutputShares × Try
  | 0 => (0, y)
  | n + 1 => let p := after σ τ y n
    let q := one g C.t.row (mat g C.t) (C.rep d 3).request σ τ (stepOf g C (d.upto (C.len + 3 + n))) p.2
    (p.1 + q.1, q.2)
/-- Attempt τ of the session as it was made. -/
def base (l : List KeyState) (τ : ℕ) : Option Try := tryAt (bare l) (keyOf C.t).keyNo (8 * C.no + τ / 4) (.ofNat 4 τ)
/-- What the calls of all rounds up to d add for attempt τ. -/
def gain (l : List KeyState) (σ : OutputShares) (τ : ℕ) : OutputShares := (base C l τ).elim 0 fun y => (after g C d σ τ y (C.at d - 2)).1
/-- The same for all attempts. -/
def gains (l : List KeyState) (σ : OutputShares) : OutputShares := ∑ τ : Fin 32, gain g C d l σ τ
end
/-- The transcript of the round before. -/
def pred (d : Transcript G) : Transcript G := ⟨d.task, d.past.tail⟩
/-- d is the last closed round of its session, where Cl names the closed rounds. -/
def Top (Cl : Transcript G → Prop) (d : Transcript G) : Prop := Cl d ∧ ∀ r, ¬ Cl ⟨d.task, r :: d.past⟩
/-- What the calls of all closed rounds add in the session of C. -/
def owed (Cl : Transcript G → Prop) (C : Crowd G) (l : List KeyState) (σ : OutputShares) : OutputShares :=
  ∑ τ : Fin 32, if h : ∃ d, Top Cl d ∧ C.Under d ∧ τ.val ∈ C.ts d then gain g C h.choose l σ τ else 0
/-- A property of attempts by session, read by block. -/
def onBlocks (S : ℕ → ℕ → Prop) (b : ℕ) (i : Fin 4) : Prop := S (b / 8) (4 * (b % 8) + i)

/-! ## The form of a move of four rounds -/
/-- The two moves. -/
inductive Turn (G : Setup) | sign (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) | reply (c : ℕ) (r : Broadcast G) (x : Vals)
/-- As moves of the game. -/
def Turn.move : Turn G → Move G | .sign c ts msg x => .online (.fastSign c ts msg x) | .reply c r x => .online (.fastNext c r x)
/-- Their replies. -/
def Turn.out : (t : Turn G) → Response G → t.move.Reply | .sign .., r => r | .reply .., r => r
/-- The pad that the adversary names. -/
def Turn.x : Turn G → Vals | .sign _ _ _ x | .reply _ _ x => x
/-- A run that steps: its number, the run, its steps, the state and the entry for the log of openings. -/
structure Start (G : Setup) where
  (c : ℕ) (a : OnlineRun G) (p : PostCommit G Unit) (s : State G) (op : List (Party G × Task G × ℕ))
/-- The run that the move lets step, if any. -/
def prelude (z : Stand G) : Turn G → Option (Start G)
  | .sign c ts msg _ => z.s.runs[c]?.bind fun a => a.result.join.bind fun pool =>
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers then
      some ⟨z.s.runs.length, a.short ts msg, fastSigning a.transcript.task a.party pool ts msg,
        { z.s with runs := z.s.runs.set c (a.left pool ts) ++ [a.short ts msg] }, [(a.party, a.transcript.task, ts.length)]⟩ else none
  | .reply c r _ => z.s.runs[c]?.bind fun a => (z.s.fast.waits.lookup c).map fun k => ⟨c, a.on r, k r 0, z.s.onward c a r, []⟩
/-- The streams for pads, by transcript. -/
abbrev Links (G : Setup) := List (Transcript G × Table G)
/-- The draws at one place. -/
abbrev Lot (G : Setup) := Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)
/-- Reads the draws of the next round of a, and puts back what k leaves. -/
def spend (a : OnlineRun G) (k : Lot G → Lot G) (n : Notes G) : Lot G × Notes G :=
  (n.moved[a.own.1]?.bind fun y => n.coins[y.k]?.map (y.k, ·)).elim (0, n) fun y => let v := y.2.round a.party a.place.1 a.place.2
    (v, { n with coins := n.coins.set y.1 { y.2 with round := update y.2.round a.party (update (y.2.round a.party) a.place.1
      (update (y.2.round a.party a.place.1) a.place.2 (k v))) } })
/-- The streams of the transcript of a, drawn if they are new. -/
def linked (a : OnlineRun G) (L : Links G) (n : Notes G) : Table G × Links G × Notes G :=
  let v := spend a (fun v => (0, v.2.1, 0)) n
  (L.lookup a.transcript).elim (v.1.1, L ++ [(a.transcript, v.1.1)], { v.2 with masks := update v.2.masks a.transcript (nth v.1.2.2) })
    fun π => (π, L, n)
/-- What leaves in a round. -/
def padAt (F D : Finset (Party G)) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (L : Links G) (n : Notes G) :
    OverIdeal (((Vals × State G) × Links G) × Notes G) :=
  let u := linked a L n; let v := spend a (fun v => (v.1, 0, v.2.2)) u.2.2
  if f.holds (s.last a) then (fun r => ((r.1, u.2.1), r.2)) <$> Sim.roundAt F D (nth v.1.2.1) u.1 a f x s v.2
  else pure (((0, s), u.2.1), u.2.2)

/-! ## The shape of the state after the commit point -/
/-- Party i has made its step on d. -/
def Stepped (s : State G) (C : Crowd G) (i : Party G) (d : Transcript G) : Prop := ∃ a ∈ s.runs, a.party = i ∧ a.own.1 = C.no ∧
  C.Short a.transcript ∧ d.Pre a.transcript ∧ 3 ≤ C.at d ∧ C.at d - 3 < a.log.length
/-- All signers outside D have formed their message on the round d. -/
def Shut (D : Finset (Party G)) (z : Stand G) (d : Transcript G) : Prop :=
  (∃ C ∈ crowds z.w, Round C d) ∧ ∀ i ∈ d.task.signers \ D, z.s.Marked i d
/-- Party i was the last of them. -/
def Closer (D : Finset (Party G)) (s : State G) (i : Party G) (d : Transcript G) : Prop :=
  s.Marked i d ∧ ∀ i' ∈ d.task.signers \ D, (i', d) ∈ (s.fast.marks.map (·.1)).dropWhile (· ≠ (i, d))
/-- What the sessions that have passed their commit points have in common. -/
structure Roster (w : World G) : Prop where
  one : ∀ no C, (crowds w)[no]? = some C → C.no = no ∧ C.t.Ok ∧ C.t.holders = C.t.parties ∧ (∃ I ∈ w.committed[no]?, C.t = I.1.1.afterCommit) ∧
    (∀ τ, C.told τ ≠ none ↔ Told w no τ) ∧ ∀ τ, C.told τ ≠ none → τ < 32
  apart : ∀ C ∈ crowds w, ∀ C' ∈ crowds w, ∀ d, C.Under d → C'.Under d → C' = C
/-- What holds of one run after the commit point, where F have fallen. -/
structure Seated (F : Finset (Party G)) (C : Crowd G) (a : OnlineRun G) : Prop where
  under : C.Under a.transcript ∧ a.party ∈ C.t.parties ∪ C.t.receivers ∧ C.Tries a.transcript
  gone : a.party ∈ F → a.wait = none ∧ a.result = none
  load : C.t matches .batch .. → C.at a.transcript < 3 → ∀ k ∈ a.wait, ∃ f m, a.log.head? = some (f, m) ∧
    (C.at a.transcript = 0 ∧ some <$> openMaskedKey C.t a.party (keyOf C.t) (C.base.reply 4).word C.told = .send f k ∨ C.at a.transcript = 1 ∧
      ∃ own, some <$> (spreadRest C.t a.party (2816, 0) own 0 >>= loadEnd C.t (keyOf C.t) (C.base.reply 4).word C.told) = .send f k)
  plain : ¬ C.t matches .batch .. ∨ 3 ≤ C.at a.transcript → (∀ p, a.result ≠ some (some p)) ∧
    ∀ k ∈ a.wait, ∀ r l, ∃ q : PostCommit G Unit, k r l = (fun _ => none) <$> q
  kept : ∀ p, a.result = some (some p) → a.wait = none ∧ C.at a.transcript = 2 ∧ p.key = keyOf C.t ∧ p.A = (poolAt g C a.transcript).A ∧
    p.maskedKey = (poolAt g C a.transcript).maskedKey ∧ ∀ τ, p.image τ = none ∨ p.image τ = (poolAt g C a.transcript).image τ
  short : C.Short a.transcript → a.wait = none ∧ a.party ∈ C.t.signers ∧ a.log.length ≤ C.at a.transcript - 2 ∧ a.log.length ≤ 4 ∧
    ∀ n y, a.log.reverse[n]? = some y → y.1 = said g C a.party (a.transcript.upto (C.len + 3 + n))
/-- The run waits for nothing and holds none of the attempts ts. -/
def Spent (a : OnlineRun G) (ts : List ℕ) : Prop := a.wait = none ∧ ∀ p, a.result = some (some p) → ∀ τ ∈ ts, p.image τ = none
/-- Two runs of one party in one session hold the same points. One of them signs, and no attempt serves both. -/
def Apart (cs : List (Crowd G)) (a b : OnlineRun G) : Prop := a.party = b.party → a.own.1 = b.own.1 → a.own.2 = b.own.2 ∧ ∀ C ∈ cs[a.own.1]?,
  (¬ C.Wave a.transcript → C.Wave b.transcript ∧ Spent a (C.ts b.transcript)) ∧
    (C.Wave a.transcript → C.Wave b.transcript → (C.ts a.transcript).Disjoint (C.ts b.transcript))
/-- The entry of a run in the log of openings. -/
def opening (cs : List (Crowd G)) (a : OnlineRun G) : Option (Party G × Task G × ℕ) := cs[a.own.1]?.bind fun C =>
  if C.Wave a.transcript then some (a.party, a.transcript.task, (C.ts a.transcript).length) else none
/-- The shape of the state after the commit point. It does not read the points, but for their equality among the runs of one party in one session. -/
structure Shape (F : Finset (Party G)) (cs : List (Crowd G)) (s : State G) (L : Links G) (op : List (Party G × Task G × ℕ)) : Prop where
  index : ∀ (no : ℕ) (C : Crowd G), cs[no]? = some C → C.no = no
  alone : ∀ C ∈ cs, ∀ C' ∈ cs, ∀ d, C.Under d → C'.Under d → C' = C
  runs : ∀ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, Seated g F C a
  apart : ∀ (c c' : ℕ) a b, s.runs[c]? = some a → s.runs[c']? = some b → c ≠ c' → Apart cs a b
  tags : ∀ τ ∈ s.tags, ∃ a ∈ s.runs, ∃ C ∈ cs[a.own.1]?, a.party = τ.1 ∧ C.Had a τ.2.1 ∧ C.Under τ.2.1 ∧ ¬ C.Short τ.2.1
  waits : ∀ c k, (c, k) ∈ s.fast.waits → ∃ a ∈ s.runs[c]?, ∃ C ∈ cs[a.own.1]?, a.party ∉ F ∧ C.Short a.transcript ∧
    a.log.length = C.at a.transcript - 2 ∧ (flowAt g C a.party a.transcript).head g = .send (said g C a.party a.transcript) k
  marked : ∀ C ∈ cs, ∀ i d, Stepped s C i d → C.at d < 6 → s.Marked i d
  once : (s.fast.marks.map (·.1)).Nodup
  marks : ∀ i d, s.Marked i d → ∃ C ∈ cs, Stepped s C i d
  links : (L.map (·.1)).Nodup ∧ (∀ d, d ∈ L.map (·.1) ↔ ∃ C ∈ cs, ∃ i, Stepped s C i d) ∧
    ∀ k d, (L.map (·.1))[k]? = some d → ∀ C ∈ cs, C.Under d → 3 < C.at d → pred d ∈ (L.map (·.1)).take k
  opened : op = s.runs.filterMap (opening cs)
/-- Party i has passed the commit point of session number no. -/
def Came (w : World G) (no : ℕ) (i : Party G) : Prop :=
  ∃ I ∈ w.committed[no]?, ∃ b ∈ w.runs, b.party = i ∧ b.transcript.sid = some I.1 ∧ b.result.isSome
/-- The shape of the whole state. -/
structure Neat (z : Stand G) : Prop extends Shape g z.fallen (crowds z.w) z.s z.links z.opened where
  roster : Roster z.w
  came : ∀ a ∈ z.s.runs, Came z.w a.own.1 a.party
/-- What later moves keep. -/
structure Onward (z z₁ : Stand G) : Prop where
  crowds : crowds z.w <+: crowds z₁.w
  marks : z.s.fast.marks <:+ z₁.s.fast.marks
  links : z.links <+: z₁.links
  runs : ∀ a ∈ z.s.runs, ∃ b ∈ z₁.s.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ a.transcript.Pre b.transcript ∧ a.log <:+ b.log
  fallen : z.fallen ⊆ z₁.fallen
  ready : ∀ a ∈ z.s.runs, Loaded a → a.party ∈ z₁.fallen ∨ ∃ b ∈ z₁.s.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ Loaded b
/-- The caps fail at each final set that holds P and j. -/
def Over (D : Finset (Party G)) (z : Stand G) : Prop := ∀ E, D ⊆ E → G.Bears E →
  G.maxAttempts < ((z.opened.filter fun y => @Task.IsSpender (Bad.of E) G y.2.1 y.1).map (·.2.2)).sum
/-- Attempt τ of session number no lies in a round that is closed outside D. -/
def Brief (D : Finset (Party G)) (z : Stand G) (no τ : ℕ) : Prop := ∃ C ∈ (crowds z.w)[no]?, ∃ d, Shut D z d ∧ C.Under d ∧ τ ∈ C.ts d
variable (Sx Sp : ℕ → ℕ → Prop)
/-- Sx holds of the attempts of six rounds, and Sp of all attempts that may be spent. -/
structure Scope (D : Finset (Party G)) (z : Stand G) : Prop where
  six : ∀ no τ, Six D z no τ → Sx no τ
  brief : ∀ no τ, Brief D z no τ → ¬ Sx no τ ∧ Sp no τ
  sub : ∀ no τ, Sx no τ → Sp no τ
  few : Few G (onBlocks Sp)
/-- The closed rounds form lines. -/
structure Chain (w : World G) (Cl : Transcript G → Prop) : Prop where
  round : ∀ d, Cl d → ∃ C ∈ crowds w, Round C d
  pred : ∀ d, Cl d → ∀ C ∈ crowds w, C.Under d → 3 < C.at d → Cl (pred d)
  line : ∀ d d', Cl d → Cl d' → ∀ C ∈ crowds w, C.Under d → C.Under d' → ∀ τ ∈ C.ts d, τ ∈ C.ts d' → C.at d ≤ C.at d' → d.Pre d'
  off : ∀ d, Cl d → ∀ C ∈ crowds w, C.Under d → ∀ τ ∈ C.ts d, ¬ Sx C.no τ ∧ Sp C.no τ

/-! ## What the closed rounds have left -/
/-- The ideal signer, the moves and the sums are those of the closed rounds. -/
structure Boxed (Cl : Transcript G → Prop) (w : World G) (n : Notes G) (l : List KeyState) : Prop where
  tame : Tame (onBlocks Sp) l
  extra : ∀ no, n.extra no = ((crowds w)[no]?.bind fun C => n.moved[no]?.map fun y => owed g Cl C l y.secret).getD 0
  stage : ∀ C ∈ crowds w, ∀ y ∈ n.moved[C.no]?, ∀ d, Top Cl d → C.Under d → ∀ τ ∈ C.ts d,
    tryAt l (keyOf C.t).keyNo (8 * C.no + τ / 4) (.ofNat 4 τ) = (base C l τ).map fun b => (after g C d y.secret τ b (C.at d - 2)).2
  fresh : ∀ key b i, ∀ y ∈ tryAt l key b i, y.2.2.2.stage = .made ∨ onBlocks Sx b i ∨
    ∃ C ∈ crowds w, C.no = b / 8 ∧ key = (keyOf C.t).keyNo ∧ ∃ d, Cl d ∧ C.Under d ∧ 4 * (b % 8) + i ∈ C.ts d
  sums : (∀ d, ¬ Cl d → n.sums d = 0) ∧ ∀ C ∈ crowds w, ∀ y ∈ n.moved[C.no]?, ∀ d, Cl d → C.Under d → let σ := y.secret + gains g C d l y.secret
    n.sums d = sumOf g C d (update σ .part 0) + n.mask d σ (stepOf g C d)
  mus : ∀ C ∈ crowds w, ∀ d, Cl d → C.Under d → ∀ τ ∈ C.ts d, ∀ b ∈ base C l τ, Up.Table.mu g b.2.2.1 (C.msg d) ∈ musAt l (keyOf C.t).keyNo
/-- The sum of all messages outside D on the round d. -/
def whole (D : Finset (Party G)) (s : State G) (n : Notes G) (l : List KeyState) (C : Crowd G) (y : Moved G) (d : Transcript G) : Vals :=
  let v := gains g C d l y.secret
  ∑ i ∈ d.task.signers \ D, sumOf g C d (additiveShares d.task i (s.sharesOf C.no i + zeroOn D d.task.committee i • v)) +
    n.mask d (y.secret + v) (stepOf g C d)
/-- The messages of the parties outside D. -/
structure Said (D : Finset (Party G)) (z : Stand G) (n : Notes G) (l : List KeyState) : Prop where
  zero : ∀ d i, ¬ (i ∈ d.task.signers \ D ∧ z.s.Marked i d) → n.sent d i = 0
  short : ∀ d i, cut (2 ^ 21, 2 ^ 21) (n.sent d i) = n.sent d i
  total : ∀ C ∈ crowds z.w, ∀ y ∈ n.moved[C.no]?, ∀ d, Shut D z d → C.Under d → ∑ i ∈ d.task.signers \ D, n.sent d i = whole g D z.s n l C y d
/-- The round d reads the place p of the draws number k. -/
def At (z : Stand G) (n : Notes G) (k : ℕ) (p : Fin 32 × Fin 4) (d : Transcript G) : Prop :=
  ∃ C ∈ crowds z.w, Round C d ∧ place C d = p ∧ ∃ y ∈ n.moved[C.no]?, y.k = k
/-- The draws of party i at this place. -/
abbrev lot (ω : ℕ → Coins G) (k : ℕ) (i : Party G) (p : Fin 32 × Fin 4) : Lot G := (ω k).round i p.1 p.2
/-- What is spent of the draws ω, and where it went. -/
structure Drawn (ω : ℕ → Coins G) (D : Finset (Party G)) (z : Stand G) (n : Notes G) (who : Who G) : Prop where
  length : n.coins.length = z.w.tables.length
  shorn : ∀ k, shorn (now ω n k) = shorn (ω k)
  round : ∀ k i p, let v := lot ω k i p; let b := ∃ d, At z n k p d ∧ who d = some i
    lot (now ω n) k i p = (if b then 0 else v.1, if ∃ d, At z n k p d ∧ z.s.Marked i d then 0 else v.2.1, if b then 0 else v.2.2)
  first : ∀ d i, who d = some i → ∃ C ∈ crowds z.w, Stepped z.s C i d
  links : ∀ y ∈ z.links, ∃ i, who y.1 = some i ∧ ∀ k p, At z n k p y.1 → y.2 = (lot ω k i p).1
  sent : ∀ d k p, At z n k p d → ∀ i ∈ d.task.signers \ D, z.s.Marked i d → ¬ Closer D z.s i d → n.sent d i = nth (lot ω k i p).2.1

/-- What holds on either side, where the parties of D count as corrupt. -/
structure Lane (ω : ℕ → Coins G) (D : Finset (Party G)) (z : Stand G) (n : Notes G) (who : Who G) (l : List KeyState) : Prop where
  tidy : z.Tidy
  sub : z.fallen ⊆ D
  neat : Neat g z
  recs : n.moved.length = z.w.committed.length ∧ ∀ (no : ℕ) y, n.moved[no]? = some y → y.k < n.coins.length ∧
    ∀ (no' : ℕ) y', n.moved[no']? = some y' → y'.k = y.k → no' = no
  boxed : Boxed g Sx Sp (Shut D z) z.w n l
  drawn : Drawn ω D z n who
/-- The records keep their draws, and their secrets move at attempts of six rounds alone. -/
def Drift (w : World G) (n n₁ : Notes G) : Prop := ∀ no : ℕ, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, ∃ y₁ ∈ n₁.moved[no]?, y₁.k = y.k ∧
  y₁.secret - y.secret = y₁.total - y.total ∧ Hidden (mat g I.1.1) (fun τ => if Sx no τ then 0 else 3) (y₁.total - y.total)
/-- What later moves of the left run keep, where j counts as corrupt. -/
structure Keeps (j : Party G) (z : Stand G) (n : Notes G) (who : Who G) (l : List KeyState) (z₁ : Stand G) (n₁ : Notes G) (who₁ : Who G)
    (l₁ : List KeyState) : Prop where
  onward : Onward z z₁
  passed : z.w.committed <+: z₁.w.committed
  sent : ∀ d i, z.s.Marked i d → n₁.sent d i = n.sent d i
  first : ∀ d i, who d = some i → who₁ d = some i
  drift : Drift g Sx z.w n n₁
  base : ∀ C ∈ crowds z.w, ∀ τ < 32, base C l₁ τ = base C l τ
  points : ∀ no, (∃ b ∈ z.s.runs, b.party = j ∧ b.own.1 = no ∧ Signs z.w b) → z₁.s.sharesOf no j = z.s.sharesOf no j
/-- The forms of a move of four rounds: no run steps, the run ends, or it sends. -/
inductive Turned (D : Finset (Party G)) (z : Stand G) (n : Notes G) (l : List KeyState) (t : Turn G) :
    t.move.Reply → Stand G → Notes G → Calls → List KeyState → Prop
  | idle : prelude z t = none → Turned D z n l t (t.out .quiet) z n [] l
  | stop {u} : prelude z t = some u → (∀ f k, u.p.head g ≠ .send f k) →
      Turned D z n l t (t.out .quiet) { z with s := u.s.called g u.a u.p, opened := z.opened ++ u.op } n [] l
  | send {u f k τ v s L n₁ l₁} : prelude z t = some u → u.p.head g = .send f k →
      Goes (box G g) (padAt z.fallen D u.a f t.x (u.s.called g u.a u.p) z.links n) l τ (((v, s), L), n₁) l₁ →
      Turned D z n l t (t.out (.sent { sum := v })) { z with s := (s.flew u.c u.a f k v).2, opened := z.opened ++ u.op, links := L } n₁ τ l₁
/-- What is known of a run that steps in the session of C. -/
structure Starts (z : Stand G) (t : Turn G) (u : Start G) (C : Crowd G) : Prop where
  crowd : (crowds z.w)[u.a.own.1]? = some C
  get : u.s.runs[u.c]? = some u.a
  under : C.Under u.a.transcript ∧ C.Short u.a.transcript
  tries : C.ts u.a.transcript ≠ [] ∧ (C.ts u.a.transcript).Pairwise (· < ·) ∧ ∀ τ ∈ C.ts u.a.transcript, C.told τ ≠ none
  flow : u.p = flowAt g C u.a.party u.a.transcript
  seat : u.a.party ∈ u.a.transcript.task.signers \ z.fallen
  new : ¬ Stepped z.s C u.a.party u.a.transcript ∧ ∀ d, Stepped z.s C u.a.party d → C.at u.a.transcript ≤ 6 → place C d ≠ place C u.a.transcript
  log : u.a.log.length = C.at u.a.transcript - 3 ∧ u.a.place = place C u.a.transcript
  before : 3 < C.at u.a.transcript → C.at u.a.transcript ≤ 6 → z.s.Marked u.a.party (pred u.a.transcript)
  own : u.a.own.2 = z.s.sharesOf u.a.own.1 u.a.party ∧ (∃ b ∈ z.s.runs, b.party = u.a.party ∧ b.own.1 = u.a.own.1) ∧
    ∀ no i, (u.s.called g u.a u.p).sharesOf no i = z.s.sharesOf no i
  marks : (u.s.called g u.a u.p).fast.marks = z.s.fast.marks
  mover : mover z (.move t.move) = some u.a.party

/-! ## The right side -/
variable (P : Finset (Party G)) (j : Party G)
/-- The streams of d. -/
def linkAt (z : Stand G) (d : Transcript G) : Table G := (z.links.lookup d).getD 0
/-- The right message of party i on d, less its pads with P, from the last state of the left run. -/
def want (zf : Stand G) (nf : Notes G) (d : Transcript G) (i : Party G) : Vals := let π := linkAt zf d
  if i = j then ((crowds zf.w).find? (·.Under d)).elim 0 (fun C => sumOf g C d (additiveShares d.task j (zf.s.sharesOf C.no j))) +
    padAmong π (insert j (d.task.signers \ insert j P)) j
  else nf.sent d i + if j ∈ d.task.signers then padAmong π {i, j} i else 0
/-- How the right draws for rounds stand to the left ones. bend moves the stream between j and one other signer. -/
structure Dealt' (ω ω' : ℕ → Coins G) (bend : Transcript G → Table G) (zf : Stand G) (nf : Notes G) (who : Who G) : Prop where
  first : ∀ d k p i, At zf nf k p d → who d = some i → (lot ω' k i p).1 = (lot ω k i p).1 + bend d
  mask : ∀ k i p, (lot ω' k i p).2.2 = (lot ω k i p).2.2
  msg : ∀ d k p, At zf nf k p d → ∀ i ∈ d.task.signers \ P, zf.s.Marked i d → ¬ Closer P zf.s i d → nth (lot ω' k i p).2.1 = want g P j zf nf d i
  away : ∀ d a b, a ∈ P ∨ b ∈ P → bend d a b = 0
/-- The two states in what rounds of four keep. -/
structure Abreast (bend : Transcript G → Table G) (zf : Stand G) (nf : Notes G) (z : Stand G) (n : Notes G) (z' : Stand G) (n' : Notes G) : Prop where
  links : z'.links = z.links.map fun y => (y.1, y.2 + bend y.1)
  masks : n'.masks = n.masks
  sent : ∀ d i, n'.sent d i = if i ∈ d.task.signers \ P ∧ z.s.Marked i d then want g P j zf nf d i else 0
/-- The final moves of the right side in rounds of four. -/
def owing (zf : Stand G) (nf : Notes G) (lf : List KeyState) (no : ℕ) : OutputShares :=
  ((crowds zf.w)[no]?.bind fun C => nf.moved[no]?.map fun y => owed g (Shut P zf) C lf y.secret).getD 0
section
variable (zf : Stand G) (nf : Notes G) (who : Who G) (ω : ℕ → Coins G)
/-- The party whose uniform message the left side leaves unread on d, and whose place the right side reads. -/
def source (d : Transcript G) : Option (Party G) := if zf.s.Marked j d ∧ ¬ Closer P zf.s j d then some j else
  ((d.task.signers \ insert j P).filter (Closer (insert j P) zf.s · d)).min
/-- That message. -/
def free (d : Transcript G) : Vals := if h : ∃ x : ℕ × Fin 32 × Fin 4, At zf nf x.1 x.2 d then
  (source P j zf d).elim 0 fun i => nth (lot ω h.choose.1 i h.choose.2).2.1 else 0
/-- It goes into the stream between j and the least other signer that stands. -/
def bend (d : Transcript G) : Table G := letI := Bad.of P; let H := d.task.signers \ insert j P
  if j ∈ d.task.signers ∧ (zf.s.Marked j d ∨ Shut (insert j P) zf d) then H.min.elim 0 fun h =>
    movePads {j, h} .online h (Pi.single j (free P j zf nf ω d - padAmong (linkAt zf d) (insert j H) j)) else 0
/-- The right draws for rounds. -/
def turn (k : ℕ) (i : Party G) (p : Fin 32) (q : Fin 4) : Lot G := let v := lot ω k i (p, q)
  (v.1 + if h : ∃ d, At zf nf k (p, q) d ∧ who d = some i then bend P j zf nf ω h.choose else 0,
    if h : ∃ d, At zf nf k (p, q) d ∧ i ∈ d.task.signers \ P ∧ zf.s.Marked i d ∧ ¬ Closer P zf.s i d then toArc (want g P j zf nf h.choose i) else v.2.1,
    v.2.2)
end
/-- The patch of all sessions and rounds at the fall of j. -/
def mend (z : Stand G × Notes G) : OverIdeal (Stand G × Notes G) := let y := patch P j z
  ((List.range y.1.links.length).foldlM (Stand.patchRound P j) y.1).run y.2
end MoulinHelped.Adaptive.More
