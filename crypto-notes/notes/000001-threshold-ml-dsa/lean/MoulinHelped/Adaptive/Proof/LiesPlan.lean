import MoulinHelped.Adaptive.Proof.BriefAll
import MoulinHelped.Adaptive.Proof.WrapBothPlan
import MoulinHelped.Adaptive.Proof.WrapWent
/-! # A MAC or a verdict misses a false value: the plan

The game is cut before each move. A first miss needs a step of round 3 or 4 by a signer that stands. For the set C of the parties that
have fallen by then, the static game bounds the chance of a first miss at this step by a price times the chance to reach the step. The
prices of all steps of a game add up to a fixed sum for each run, so no union over the sets C is needed.

In the static game the keys and masks of the MACs sit in a box. Until a first miss the view does not depend on them, and at each time at
least half of their values have seen no miss. This gives the factor in the price. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Call Trail Caller Hosts boxL boxR boxI stage back)
open MoulinHelped.Adaptive.Gap (Obeys Flying Tied Entries Shift less flightOf blank boxOf)
open MoulinHelped.Adaptive.Queue (caller Lie Fooled Logged Queued bleached)
open scoped ENNReal
variable {G : Setup} {α β : Type} (g : Oracles)

/-- The game with a second flag, for shares that have disagreed at some time. -/
def tornHost : Falling G (((Stand G × Unit) × Bool) × Bool) := fun x z =>
  (flagged (realHost g) x z.1).map fun r => (r.1, r.2, z.2 || decide r.2.1.1.Split)
def SplitsEver : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (tornHost g) (fun _ z => if z.1.2 = false ∧ z.2 = true ∧ z.1.1.1.Capped then 1 else 0) A (((.init, ()), false), false) ≤
    G.maxRuns * G.sets / 2 ^ 335

namespace Liar
/-! ## Prices -/
def rateQ : ℝ≥0∞ := (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹
def rateP : ℝ≥0∞ := (Fintype.card MacField.K : ℝ≥0∞)⁻¹
/-- The number of attempts that a step serves. -/
def served (v : ℕ → Option Moulin.Fp) : ℕ := #{τ ∈ range 32 | v τ ≠ none}
def price : Step → ℝ≥0∞ | .accept v => served v * (2 * rateQ) | .release v => served v * (2 * (rateP + 2 * rateQ)) | _ => 0

/-! ## The box -/
/-- The true sum of each transcript on which a signer was asked for a message. -/
abbrev Truth (G : Setup) := Transcript G → Vals
def learn (t : Truth G) : Brief.Ask G → Truth G | .inr c => update t c.dg c.true' | _ => t
section
variable (b : Brief.Box G) (t : Truth G) (c : Call G) (τ : ℕ)
/-- The w that the signer got for attempt τ is false. -/
def FalseW : Prop := ∃ n < 1536,
  ((c.dg.past.getD (stage c.step - 1) {}).sum (1536 * c.ts.idxOf τ + n)).2 ≠ (t c.first (1536 * c.ts.idxOf τ + n)).2
/-- In round 4, the v that the signer got is false or the attempt is rejected. -/
def FalseV : Prop := ¬ (((c.dg.past.getD 1 {}).sum (c.live.idxOf τ)).1 = (t (back c.dg 2) (c.live.idxOf τ)).1 ∧
  c.acc (Brief.Step.gvs c.step) τ = 1)
def gapAt : Brief.Two' := Brief.elt #c.dg.task.signers τ 0 (b.guards c.no) + c.got τ
/-- A MAC misses a false value. -/
def Slips : Prop := ∃ τ ∈ c.live, stage c.step = 2 ∧ FalseW t c τ ∧ (gapAt b c τ).2 = 0 ∨ stage c.step = 3 ∧ FalseV t c τ ∧ (gapAt b c τ).1 = 0
/-- The verdict is asked on a false w. -/
def Tried : Prop := stage c.step = 3 ∧ ∃ τ ∈ c.live, FalseW t c τ
def Beats : Prop := c.holds (b.last c) ∧ (Slips b t c ∨ Tried t c)
def Passes : Brief.Ask G → Prop | .inr c => c.holds (b.last c) ∧ Tried t c | _ => False
end
section
variable [Bad]
/-- The misses after which the view depends on the keys. -/
def Breaks (b : Brief.Box G) (t : Truth G) : Brief.Ask G → Prop
  | .inr c => c.holds (b.last c) ∧ (b.Last c ∧ Slips b t c ∨ Tried t c) | _ => False
abbrev Seen (G : Setup) := Brief.Box G × Truth G × Bool
/-- A box beside the true sums and a flag. -/
def watch (h : Brief.Host G) (bad : Brief.Box G → Truth G → Brief.Ask G → Prop) : Hosts G (Seen G) := fun x z =>
  (h x z.1).map fun r => (r.1, r.2, learn z.2.1 x, z.2.2 || decide (bad z.1 z.2.1 x))
def Seen.init : Seen G := ({}, 0, false)
def Same (l : Trail G) : Brief.Ask G → Prop | .inr c => ∀ x y, (.inr x, y) ∈ l → x.dg = c.dg → x.true' = c.true' | _ => True
def Rule (l : Trail G) (x : Brief.Ask G) : Prop := Brief.Ok l x ∧ Same l x
/-- The caller keeps the rules, and so would the call that its output names. -/
def Names (A : Caller G α) (fc : α → Option (Call G)) : Prop := Obeys Rule A [] fun a l => ∀ c ∈ fc a, Rule l (.inr c)
/-- The value of the payoff on the paths with no flag. -/
def clean (h : Brief.Host G) (bad : Brief.Box G → Truth G → Brief.Ask G → Prop) (pay : α → Brief.Box G → Truth G → ℝ≥0∞) (A : Caller G α) : ℝ≥0∞ :=
  Hop.val (watch h bad) (fun a z => if z.2.2 then 0 else pay a z.1 z.2.1) A Seen.init
/-- The price of the MACs in a step. -/
def fee (c : Call G) : ℝ≥0∞ := c.live.length * if stage c.step = 2 then rateQ else if stage c.step = 3 then rateP else 0
/-- The keys of the MACs are kept aside. -/
def MasksBoth : Prop := ∀ (G : Setup) (α : Type) (A : Caller G α) fc, G.maxRuns ≤ 2 ^ 168 → Names A fc →
  clean boxR Breaks (fun a b t => if ∃ c ∈ fc a, Beats b t c then 1 else 0) A ≤
    clean boxI Passes (fun a b t => (fc a).elim 0 fun c => fee c + if Passes b t (.inr c) then 1 else 0) A ∧
  ∀ w : α → ℝ≥0∞, clean boxI Passes (fun a _ _ => w a) A ≤ 2 * clean boxR Breaks (fun a _ _ => w a) A
/-- The hidden places of the verdicts are kept aside. -/
def Verdicts : Prop := ∀ (G : Setup) (α : Type) (A : Caller G α) fc, G.maxRuns ≤ 2 ^ 168 → Names A fc →
  clean boxI Passes (fun a b t => if ∃ c ∈ fc a, Passes b t (.inr c) then 1 else 0) A ≤
    clean boxI Passes (fun a _ _ => (fc a).elim 0 fun c => if stage c.step = 3 ∧ c.live ≠ [] then 2 * rateQ else 0) A
def Ratio : Prop := ∀ (G : Setup) (α : Type) (A : Caller G α) fc, G.maxRuns ≤ 2 ^ 168 → Names A fc →
  clean boxR Breaks (fun a b t => if ∃ c ∈ fc a, Beats b t c then 1 else 0) A ≤
    Hop.val (watch boxR Breaks) (fun a _ => (fc a).elim 0 (price ·.step)) A Seen.init

/-! ## Misses in the terms of the state -/
def total (s : State G) (t : Task G) (no : ℕ) : OutputShares := secretOf t.parties t.f (s.sharesOf no)
end
def maskedOf (o : OutputShares) (k : ℕ) : Moulin.Fp := (cut (2816, 0) (o .key - o .keyMask) k).1
/-- The step x on d, after the steps of the log, meets a false value that its MAC or verdict would have to catch. -/
def Hit (d : Transcript G) (x : Step) (log : List (Outgoing G OutputShares × Message G)) (tot : OutputShares) : Prop :=
  ∃ S key K, d.task = .batch S key K ∧ ∃ y ∈ log, ∃ c, y.1.step = .testValue c ∧ Lie g key d (stage x) x c (maskedOf tot) tot
/-- The run and the step that the reply r to the session c would bring. -/
def upcoming (s : State G) (c : ℕ) (r : Broadcast G) : Option (OnlineRun G × Outgoing G OutputShares) :=
  s.runs[c]?.bind fun a => (s.fast.waits.lookup c).bind fun k => match (k r 0).head g with | .send f _ => some (a, f) | _ => none
def weighs (s : State G) (c : ℕ) (r : Broadcast G) : ℝ≥0∞ := (upcoming g s c r).elim 0 (price ·.2.step)
abbrev Marks (G : Setup) := Party G → Transcript G → Option Vals
def marksOf (s : State G) : Marks G := fun j d => s.fast.marks.lookup (j, d)
section
variable [Bad]
/-- This step goes out with a miss, where m gives the messages that were formed. -/
def Strikes (s : State G) (m : Marks G) (c : ℕ) (r : Broadcast G) : Prop := ∃ y ∈ upcoming g s c r, y.1.party ∉ G.corrupt ∧
  y.2.holds ((m y.1.party y.1.transcript).getD 0) ∧ Hit g (y.1.on r).transcript y.2.step y.1.log (total s y.1.transcript.task y.1.own.1)
/-- Such a step has gone out. -/
def Told (s : State G) : Prop := ∃ a ∈ s.runs, a.party ∉ G.corrupt ∧ ∃ post y pre, ∃ d : Transcript G, a.log = post ++ y :: pre ∧
  d.Pre a.transcript ∧ pre.length = stage y.1.step ∧ s.Marked a.party d ∧ s.Marked a.party (back d pre.length) ∧
  ¬ s.Marked a.party (back d (pre.length + 1)) ∧ Hit g d y.1.step pre (total s d.task a.own.1)
/-- What the static proof gives of a state, in the terms of the state alone. -/
structure Nice (s : State G) : Prop where
  norm : s.Lied g → Told g s
  fit : ∀ a ∈ s.runs, a.party ∉ G.corrupt → ∀ d : Transcript G, d.Pre a.transcript → s.Marked a.party d → d.task.Ok ∧ d.task.receivers = ∅ ∧
    d.task.holders = d.task.parties ∧ (∀ i ∈ d.task.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = a.own.1) ∧
    ∃ c : ℕ → OutputShares, ∀ i ∈ d.task.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → x ≠ .part →
      s.sharesOf a.own.1 i x = curve d.task.f (c · x) (G.point i)
  idle : ∀ a ∈ s.runs, a.party ∉ G.corrupt → a.wait.isSome → ∀ r, ∀ d : Transcript G, d.Pre (a.on r).transcript → ¬ s.Marked a.party d
  opens : ∀ a ∈ s.runs, a.party ∉ G.corrupt → ∀ pool, a.result = some (some pool) → ∀ ts msg, ts ≠ [] → (∀ τ ∈ ts, pool.image τ ≠ none) →
    ∀ b ∈ s.runs, b.party = a.party → ¬ (a.short ts msg).transcript.Pre b.transcript
  goes : ∀ c a k r, s.runs[c]? = some a → a.party ∉ G.corrupt → s.fast.waits.lookup c = some k →
    (∀ b ∈ s.runs, b.party = a.party → ¬ (a.on r).transcript.Pre b.transcript) ∧ ¬ s.Marked a.party (a.on r).transcript ∧
    ∀ f k', (k r 0).head g = .send f k' → a.log.length = stage f.step ∧
      ∀ n, s.Marked a.party (back (a.on r).transcript n) ↔ 1 ≤ n ∧ n ≤ stage f.step

/-! ## The static game as a program over the box -/
def Factors : Prop := ∀ (G : Setup) (α : Type) g (pay : α → Held G → ℝ≥0∞) (pay' : α → Queue.Stage G → Marks G → ℝ≥0∞) A, G.Ok →
  (∀ a h, h.lost = true → pay a h = 0) → (∀ a y m, y.2.lost = true → pay' a y m = 0) →
  (∀ a w h u, h.lost = false → pay a h = pay' a (w, bleached h u) (marksOf h.s)) →
  worth Task.plan (heldMode g G.maxRuns) pay A Held.init = Hop.val boxL (fun r b => pay' r.1 r.2 b.marks) (caller g false World.ideal A) {}
def Dark (y : Queue.Stage G) : Prop := y.2.lost = true ∨ y.2.s.Torn
/-- The call that the reply r to the session c would bring. -/
def callAt (y : Queue.Stage G) (p : ℕ × Broadcast G) : Option (Call G) :=
  if Dark y then none else (Gap.onwardOf g y.2.s p.1 p.2 0).getLeft?.map (·.call true)
def Named : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Move G) Move.Reply α) (aim : α → Option (ℕ × Broadcast G)), G.Ok →
  Names (caller g true (Aim.unguarded World.ideal) A) fun r => (aim r.1).bind (callAt g r.2)
/-- The log of a session of four rounds holds the steps on its transcripts, in order. -/
structure Logs (s : State G) (cs : List (Crowd G)) : Prop where
  steps : ∀ a ∈ s.runs, ∀ C ∈ cs[a.own.1]?, C.Short a.transcript → ∀ S key K, C.t = .batch S key K → ∀ n y, a.log.reverse[n]? = some y →
    3 + n ≤ C.at a.transcript ∧ n ≤ 3 ∧ y.1 = C.briefSent g a.party (a.transcript.upto (C.len + (3 + n))) key
  waits : ∀ c k, (c, k) ∈ s.fast.waits → ∀ a ∈ s.runs[c]?, ∀ C ∈ cs[a.own.1]?, a.log.length + 2 = C.at a.transcript
/-- The table holds the true w and v of each transcript on which a message was formed. -/
def Truthful (s : State G) (cs : List (Crowd G)) (t : Truth G) : Prop := ∀ j d, s.Marked j d → ∃ C : Crowd G, cs[C.no]? = some C ∧ C.Under d ∧
  ∃ S key K, C.t = .batch S key K ∧
    (C.at d = 3 → ∀ τ ∈ C.ts d, ∀ n < 1536, (t d (1536 * (C.ts d).idxOf τ + n)).2 = imaged (C.pool g key).A τ C.tot n) ∧
    (C.at d = 4 → ∀ τ ∈ C.live' g d key, (t d ((C.live' g d key).idxOf τ)).1 =
      testShare C.t (C.pool g key).maskedKey ((C.c' g d key τ).getD 0) τ C.tot)
structure Guard (s : State G) (cs : List (Crowd G)) (t : Truth G) (fl : Bool) : Prop where
  logged : Logged g s cs
  logs : Logs g s cs
  truth : Truthful g s cs t
  flag : fl = true → Fooled g s cs
def Guards : Prop := ∀ (G : Setup) g (w : World G) s ds p γ b b' t fl, G.Ok → Well w g s ds → Tied g w s ds p γ b b' →
  Guard g s (w.crowds ds) t fl →
  (∀ y, flightOf g s y = none → ∀ r ∈ (fixed g (State.answer Gap.mute y s)).support, Guard g r.2 (w.crowds ds) t fl) ∧
  (∀ y F r, flightOf g s y = some F → let x : Brief.Ask G := .inr ((F.less γ).call true); (Breaks b' t x → r ≠ none) →
    Guard g (F.heard r).2 (w.crowds ds) (learn t x) (fl || decide (Breaks b' t x))) ∧
  (∀ e, ∀ r ∈ (fixed g (State.enter Gap.mute e s)).support, Well w g r.2 ds → Guard g r.2 (w.crowds ds) t fl) ∧
  ∀ C, Guard g s (w.crowds ds ++ [C]) t fl
/-- The relation between the game in which the parties hold the keys of the MACs and the game in which the box holds them. -/
def Bound (y : Queue.Stage G × Brief.Box G) (y' : Queue.Stage G × Seen G) : Prop := ∃ ds p γ, y'.1.1 = { y.1.1 with committed := p } ∧
  (y.1.2.lost = false ∧ y'.1.2.lost = false) ∧ Well y.1.1 g y.1.2.s ds ∧ Tied g y.1.1 y.1.2.s ds p γ y.2 y'.2.1 ∧ y'.1.2.s = less y.1.2.s γ ∧
  Queued y.1.1 ds p y.1.2 y'.1.2 ∧ Guard g y.1.2.s (y.1.1.crowds ds) y'.2.2.1 y'.2.2.2
def Couples : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Move G) Move.Reply α) θ (pay : α → Queue.Stage G × Brief.Box G → ℝ≥0∞)
  (pay' : α → Queue.Stage G × Seen G → ℝ≥0∞), G.Ok → (∀ a y, Dark y.1 → pay a y = θ) → (∀ a y, Dark y.1 → pay' a y = θ) →
  (∀ a y y', Bound g y y' → ¬ Dark y.1 → ¬ Dark y'.1 → pay a y ≤ pay' a y') →
  Hop.val boxL (fun r b => pay r.1 (r.2, b)) (caller g false World.ideal A) {} ≤
    Hop.val (watch boxR Breaks) (fun r z => pay' r.1 (r.2, z)) (caller g true (Aim.unguarded World.ideal) A) Seen.init
/-- What the relation gives at the end. -/
def Meets : Prop := ∀ (G : Setup) g y y', G.Ok → Bound (G := G) g y y' → ¬ Dark y.1 → ¬ Dark y'.1 → ∀ p : ℕ × Broadcast G,
  (callAt g y'.1 p).elim 0 (price ·.step) = weighs g y.1.2.s p.1 p.2 ∧
  (Strikes g y.1.2.s y.2.marks p.1 p.2 → ∃ c ∈ callAt g y'.1 p, Beats y'.2.1 y'.2.2.1 c)
def Nices : Prop := ∀ (G : Setup) g (w : World G) s ds, G.Ok → Well w g s ds → Logged g s (w.crowds ds) → Logs g s (w.crowds ds) →
  ¬ s.Torn → Nice g s
/-- The static game after the draws at first commits: a state that is not nice has chance 0, and a first miss costs its price. -/
def Static : Prop := ∀ (G : Setup) (α : Type) g (B : Prog (Move G) Move.Reply α), G.Ok →
  worth Task.plan (heldMode g G.maxRuns) (fun _ h => if h.lost = false ∧ ¬ h.s.Torn ∧ ¬ Nice g h.s then 1 else 0) B Held.init = 0 ∧
  ∀ aim : α → Option (ℕ × Broadcast G), G.maxRuns ≤ 2 ^ 168 → worth Task.plan (heldMode g G.maxRuns)
      (fun o h => if h.lost = false ∧ ¬ h.s.Torn ∧ ¬ Told g h.s ∧ ∃ p ∈ aim o, Strikes g h.s (marksOf h.s) p.1 p.2 then 1 else 0) B Held.init ≤
    worth Task.plan (heldMode g G.maxRuns) (fun o h => if h.lost then 0 else (aim o).elim 0 fun p => weighs g h.s p.1 p.2) B Held.init
end

/-! ## The game with falls -/
/-- The session and the reply that a move names. -/
def aimOf : Act G → Option (ℕ × Broadcast G) | .move (.online (.fastNext c r _)) => some (c, r) | _ => none
def toll (x : Act G) (s : State G) : ℝ≥0∞ := (aimOf x).elim 0 fun p => weighs g s p.1 p.2
def Struck (C : Finset (Party G)) (x : Act G) (s : State G) : Prop := letI := Bad.of C; ∃ p ∈ aimOf x, Strikes g s (marksOf s) p.1 p.2
/-- What passes between a state of the game with falls and its mirror in the static game. -/
def Mirrors : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (s s' : State G), Mirror C s s' → Apart.Gone C s → letI := Bad.of C
  (s'.Torn → s.Torn) ∧ (Nice g s' → Nice g s) ∧ (Told g s' → Told g s) ∧ ∀ c r, ∀ a ∈ s.runs[c]?, a.party ∉ C →
    let c' := handle C (s.runs.map (·.party)) c
    weighs g s' c' r = weighs g s c r ∧ (Strikes g s (marksOf s) c r → Strikes g s' (marksOf s') c' r)
/-- A miss that shows after a move showed before it, or the move made it. Caps that hold after a move held before it. -/
def Backs : Prop := ∀ (G : Setup) g x (z : Stand G × Unit), G.Fit → z.1.Tidy → Apart.Gone z.1.fallen z.1.s → ∀ r ∈ (realHost g x z).support,
  (r.2.1.Capped → z.1.Capped) ∧ (@Nice G g (Bad.of z.1.fallen) z.1.s → @Told G g (Bad.of r.2.1.fallen) r.2.1.s →
    @Told G g (Bad.of z.1.fallen) z.1.s ∨ Struck g z.1.fallen x z.1.s)
/-- The prices of all steps of a game. -/
def Tolls : Prop := ∀ (G : Setup) g, ∃ Ψ : Stand G → ℝ≥0∞, Ψ .init ≤ G.maxRuns * (32 * (2 * rateQ + 2 * (rateP + 2 * rateQ))) ∧
  ∀ x z, ∀ r ∈ (realHost g x z).support, Ψ r.2.1 + toll g x z.1.s ≤ Ψ z.1
end Liar
end MoulinHelped.Adaptive
