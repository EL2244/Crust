import MoulinHelped.Proof.Fast.BoxPlan
/-! # Controls on conditional release, in the two game hops that carry the four rounds

The term 2^-169 a run comes from one game hop (`Brief.Veils`). A caller plays the coordinator and the corrupt signers against the last honest
message of each round. With real MAC keys, covers and verdicts it sees what it sees when the response stays under a uniform value unless w
and v are true and the test accepts. Here the hop takes four flags, one for each rule: the factor Z, the test of the own verdict, the
share of the own verdict that a signer withholds, and one phase for each attempt. With all rules the hop is the one of the proof. Without any one of them a caller wins
surely on the real side and with chance at most 1/P on the ideal side. It stands at 2 of 3 beside one honest signer, and it wins if the sum of round 4 has no cover at its first place. In the proof it reports a false v or a false w.
The hop before it (`Brief.Pads`) replaces the pads among honest signers by uniform messages with the true sum. It fails if the pads of a phase
follow its first transcript alone, so that its rounds share one pad. That these two hops carry the four rounds of `Model/Game` is proved for the full rules alone (`briefs_holds` in `Proof/Simulation/All`).
The caller of a hop also names the honest values and the bits of the test, so no control runs the whole game or ends in a forgery. -/
open Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief.Ablation
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} (c : Call G) (b : Box G)

/-- The gap of v and b, with the factor Z or with 1 in its place. -/
def gapF (factor : Bool) (gv : ℕ → Option Fp) (e : Fp) (τ : ℕ) : K :=
  algebraMap Fp K (-e) + (if factor then AdjoinRoot.root _ else 1) * (algebraMap Fp K (c.acc gv τ) - 1)
/-- What the MACs add to the sum of a round. -/
def realF (factor : Bool) (_ : Vals) : Vals := let t := c.dg.task; let u := b.guards c.no; let o : OutputShares := fun _ => u; let l := c.live
  let x (τ : ℕ) := macTimes t τ o (MacField.wide (macOf t τ o) + MacField.element (c.dg.past.headD {}).sum (l.idxOf τ))
  match c.step with
  | .testValue _ => rows l (0, 8) fun τ => inner u (skip (0, 1536 * c.ts.idxOf τ) (-b.err c 0)) - macOf t τ o
  | .accept gv => rows l (4, 8 * #t.signers) fun τ =>
      MacField.narrow ((MacField.wide u).1 * gapF c factor gv (b.err c 0 (l.idxOf τ)).1 τ - (MacField.wide (macOf t τ o)).1, 0) + ofQ fun k => (x τ k).2
  | .release _ => rows l (1280, 0) x
  | _ => 0
/-- The form of a call, with or without the test of the verdict, and with or without the withheld share. -/
structure FormedF (verdict withheld : Bool) : Prop where
  seat : c.seat ∈ honest c.dg ∧ #c.dg.task.signers ≤ 128
  stage : stage c.step ≤ 3 ∧ stage c.step < c.dg.past.length
  ts : c.ts.Pairwise (· < ·) ∧ ∀ τ ∈ c.ts, τ < 32
  holds : c.holds = if Brief.stage c.step < 3 ∨ verdict = false then fun _ => True else
    fun v => ∀ k, c.Own k → ((c.dg.past.headD {}).sum k).2 + (v k).2 = 0
  shown : withheld → Brief.stage c.step = 2 → ∀ v v' : Vals, (∀ k, (v k).1 = (v' k).1 ∧ (¬ c.Own k → (v k).2 = (v' k).2)) → c.shown v = c.shown v'
  plain : ∀ k, (Brief.stage c.step = 1 → (c.true' k).2 = 0) ∧ (Brief.stage c.step = 2 → (c.true' k).1 = 0)
/-- A call beside an earlier call x, where a signer may or may not serve an attempt in two phases. -/
structure BesideF (fresh : Bool) (x : Call G) : Prop where
  same : x.dg = c.dg → x.no = c.no ∧ x.step = c.step
  batch : x.no = c.no → x.dg.task = c.dg.task ∧ x.hot = c.hot
  chain : x.no = c.no → x.seat = c.seat → if x.first = c.first then stage x.step < stage c.step else fresh → x.ts.Disjoint c.ts
/-- The rules on a call after the calls l. -/
def OkF (verdict withheld fresh : Bool) (l : Trail G) : Ask G → Prop
  | .inl no => no < G.maxRuns ∧ ∀ y, (.inl no, y) ∉ l
  | .inr c => FormedF c verdict withheld ∧ (∃ y, (.inl c.no, y) ∈ l) ∧ (∀ x y, (.inr x, y) ∈ l → BesideF c fresh x) ∧
      (0 < stage c.step → ∃ x, (.inr x, true) ∈ l ∧ c.Follows x)
/-- The hop under the four flags. -/
def VeilsF (factor verdict withheld fresh : Bool) : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), (∀ a, pay a ≤ 1) →
  Ruled (OkF verdict withheld fresh) A [] → worth (lazy (realF · · factor)) pay A ≤ worth boxI pay A + G.maxRuns / 2 ^ 169
/-- A valid batch of a committee with T = 2, N = 3 and f = 1. -/
def Small (t : Task G) : Prop := G.n = 3 ∧ t.Ok ∧ G.threshold t.committee = 2 ∧ t.f = 1
/-- A call at the one honest signer of such a batch, where all values that the caller names are 0, so that the reply holds what the MACs add. -/
def Bare (c : Call G) : Prop := Small c.dg.task ∧ honest c.dg = {c.seat} ∧ c.all = 0 ∧ c.true' = 0 ∧ c.named = 0
/-- Each call is of this kind, and each path ends with a call of round 4. The caller wins if the reply is 0 at its first place. -/
def Uncovers : Caller G Bool → Prop
  | .ret _ => False
  | .draw _ k => ∀ b, Uncovers (k b)
  | .ask (.inl _) k => ∀ r, Uncovers (k r)
  | .ask (.inr c) k => Bare c ∧ if stage c.step = 3 then c.shown = id ∧ ∀ r, k r = .ret (r.elim false fun v => decide ((v 0).1 = 0)) else ∀ r, Uncovers (k r)
/-- In a fit setup with one run, a caller within the remaining rules removes the cover surely on the real side and with chance at most 1/P on the ideal side. -/
def Opens (factor verdict withheld fresh : Bool) : Prop := ∃ (G : Setup) (A : Caller G Bool), G.Ok ∧ G.maxRuns = 1 ∧ Uncovers A ∧
  Ruled (OkF verdict withheld fresh) A [] ∧ worth (lazy (realF · · factor)) Hop.indB A = 1 ∧ worth boxI Hop.indB A ≤ (Moulin.P : ℝ≥0∞)⁻¹
/-- The pads among honest signers, drawn for each transcript or for the first transcript of the phase. -/
def eagerF (moves : Bool) : Host G
  | .inl _, b => pure (none, b)
  | .inr c, b => let e := if moves then c.dg else c.first
    if c.holds (b.last c) then ((b.pads e).elim
      ((unif (Table G)).map fun π j => padOver j (honest c.dg) (fun i => (π j i, π i j)) .online) pure).map fun v =>
        Box.formed c { b with pads := update b.pads e (some v) } (c.own + v c.seat + c.named)
    else pure (none, b)
def PadsF (moves : Bool) : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), Ruled (fun l x => Ok l x ∧ Sums l x) A [] →
  worth (eagerF moves) pay A = worth boxL pay A
/-- A caller within the rules asks one of two honest signers for two messages of one phase, on own values 0, and compares their first places. They agree surely under these pads, and with
chance at most 1/P among uniform messages. -/
def Repeats : Prop := ∃ (G : Setup) (c c' : Call G), G.Ok ∧ Small c.dg.task ∧ #(honest c.dg) = 2 ∧ c'.seat = c.seat ∧ c'.first = c.first ∧ stage c.step = 0 ∧ stage c'.step = 1 ∧
  (∀ x ∈ [c, c'], x.own = 0 ∧ x.named = 0 ∧ x.shown = id) ∧
  let A : Caller G Bool := .ask (.inl 0) fun _ => .ask (.inr c) fun x => .ask (.inr c') fun y => .ret (decide ((y.getD 0 0).1 = (x.getD 0 0).1))
  Ruled (fun l x => Ok l x ∧ Sums l x) A [] ∧
  worth (eagerF false) Hop.indB A = 1 ∧ worth boxL Hop.indB A ≤ (Moulin.P : ℝ≥0∞)⁻¹
/-- With all rules the hops are those of the proof and hold. Without one of them a hop fails. -/
def Controls : Prop := (VeilsF true true true true ↔ Veils) ∧ VeilsF true true true true ∧
  (Opens false true true true ∧ Opens true false true true ∧ Opens true true false true ∧ Opens true true true false) ∧
  (¬ VeilsF false true true true ∧ ¬ VeilsF true false true true ∧ ¬ VeilsF true true false true ∧ ¬ VeilsF true true true false) ∧
  (PadsF true ↔ Pads) ∧ PadsF true ∧ Repeats ∧ ¬ PadsF false
end MoulinHelped.Brief.Ablation
