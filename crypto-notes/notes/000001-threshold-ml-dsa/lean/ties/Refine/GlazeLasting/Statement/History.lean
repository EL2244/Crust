import Refine.GlazeLasting.Statement.Rules
/-! # What stands behind a response

Rules of the translated signer over its history. An approval is an argument of the caller. A start that passes clears the history, so single use across
pools is no claim. The history does not carry the rules on refusals, the write of marks before a verdict, the gate of Multiply, the test of the own string at Call toss
or the refusal of the last sid: Signs gives them one step at a time. Signs also fixes which output of the sampler a nonce is. -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (F Four cshake pack four fourOf fp text)
open MoulinUnaided.Wire (readMod)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key setting keyOf context cut zeros packF unpackF verified padCommit cellPad bound climb sumNode sumLeaf openSum steer InWindow)

/-- A call, its result, and the load and the pool of the code that it met. -/
abbrev Event := Call × Except Abort Out × Loaded × Option sign.Pool
def Event.Starts : Event → Prop | (.start .., .ok _, _) => True | _ => False
/-- The signers that calls reach from a new one, each with the calls since the last start that passed, oldest first. A call comes with any loaded
store, which is the party's if it bears the name of the pool's load and a session stands. -/
inductive Ran [Ext] (g : glaze_joined.keys.Group) (Γ : Setting) (K : glaze_joined.keys.Key) : List Event → sign.Signer → Prop
  | new {s} : sign.Signer.new ⟨g⟩ K = .ok s → Ran g Γ K [] s
  | step {h s L l} {a : Ask} {r s' L' y} : Ran g Γ K h s → IsLoaded L l → (∀ p ∈ s.pool, L.load = p.run.load → p.run.session ≠ none → L.store.party = K.id) →
      a.Ok Γ → a.run s L = .ok (r, s', L') → Alike OutIs r y → 
      Ran g Γ K (if Event.Starts (a.call', y, l, s.pool) then [] else h ++ [(a.call', y, l, s.pool)]) s'
/-- The block that a request names. -/
def named (m : Bytes) : ℕ := number ((m.drop 8).take 4)
/-- The rank and the block of a step that passed, with the rank 7 for a response, and the group that Prove or Fix took. -/
def Event.reply : Event → Option (ℕ × ℕ)
  | (.resume, .ok _, _, some ⟨_, _, _, some (.Answer b ..)⟩) => some (7, b.val)
  | (c, .ok _, _) => c.needs.map fun (i, m) => (i, named m)
  | _ => none
def Event.group (Γ : Setting) : Event → Option ℕ | (.prove m _, .ok _, _) | (.fix m _, .ok _, _) => (readCall Γ m).map (·.group) | _ => none
/-- The steps that passed on a block have rising ranks, and no group served twice. -/
def Once (Γ : Setting) (h : List Event) : Prop :=
  (∀ b, (((h.filterMap Event.reply).filter (·.2 = b)).map (·.1)).Pairwise (· < ·)) ∧ (h.filterMap (Event.group Γ)).Nodup

/-- The approved message, the replies to Commit, Reveal, Score and Prove or Fix, their requests, and the padded shares that Prove or Fix met. -/
structure Trace where
  (M committed seed scored called reveal score call : Bytes)
  mu : List Four
  e : List F
variable (C : Check.Fns) (Γ : Setting) (κ : Key) (r : Pool.Run) (b : ℕ)
/-- The history holds these calls on block b, with an approval for this key and set, and with Fix just for a tossed key. -/
def Trace.In (t : Trace) (tossed : Bool) (h : List Event) : Prop := (tossed ↔ κ.form.1 = 4) ∧ ∃ m u u' u'' z z' z'' l x,
  [(.commit m u, .ok (.send t.committed), z), (.reveal t.reveal κ.group κ.set t.M, .ok (.send t.seed), z'), (.score t.score u', .ok (.send t.scored), z''),
    (if tossed then .fix t.call u'' else .prove t.call u'', .ok (.send t.called), l, some x)].Sublist h ∧
  (∀ y ∈ [m, t.reveal, t.score, t.call], named y = b) ∧ x.run.listed.mu.val.map fourOf = t.mu ∧ x.run.listed.e.val.map fp = t.e
/-- The call c opens the digest that Reveal bound and holds the own seed and score. The scores and the last opening lie in the window. The challenge is
admissible, was scored, and is the pick of steering on the opened sum for the approved message. The nonce is an output of the sampler whose padded cells
Commit sent for this attempt. The lanes come from the first view, for this coin and group, and the link is mu + lambda' E and opens the reply. -/
def Trace.Gated (t : Trace) (c : Called) : Prop := ∃ x ∈ readCall Γ t.call, ∃ toss ∈ r.toss, ∃ ρ ∈ r.record,
  let k := x.k; let e := t.reveal.drop 12; let each := cut 32 r.ask.set.length x.seeds
  (k < Γ.per ∧ c.attempt = k ∧ c.group = x.group ∧ c.scores = x.scores ∧ c.ct = (cut Γ.hb Γ.per (t.score.drop 12))[k]! ++ zeros (64 - Γ.hb)) ∧
  c.content = Strings.content cshake r.sid toss b r.ask.set (Γ.mu t.M) e ∧ c.first = Strings.firstView cshake c.content r.last k x.group x.scores ∧
  bound cshake ((r.ask.set.zip each).map fun (i, s) => padCommit cshake (context r.sid i b) s) (climb (sumNode cshake) (sumLeaf cshake r.sid b k x.sum) k x.path) = e ∧
  each[r.place]! = t.seed ∧ (∃ own ∈ unpackF Γ.per t.scored, x.scores[r.place]! = own[k]!) ∧
  InWindow Γ (x.scores ++ [ρ.last r.ask.L (b * Γ.per + k)]) ∧ Admits Γ.S (challenge Γ.S c.ct) ∧
  (∃ cells ∈ openSum cshake Γ.cells 32 r.sid r.ask.set b k x.sum x.seeds, ∃ y ∈ steer Γ.S Γ.file (Γ.mu t.M) cells Γ.signers, y.ct = c.ct) ∧
  Lanes.of cshake r.ask.L r.ask.far ρ (b * Γ.per + k) x.group c.first = some c.lanes ∧
  (∃ lam ∈ Strings.lambda cshake toss (b * Γ.per + k), c.link = (fun j => t.mu[b]! j + lam j * t.e[b * Γ.per + k]!) ∧ packF (List.ofFn c.link) <+: t.called) ∧
  ∃ z f i, ∃ y ∈ κ.nonce z f i, c.y = y.1.y.take Γ.l ∧ (cut Γ.cb Γ.per (t.committed.drop 64))[k]! =
    pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) y.1.cells (cellPad cshake (context r.sid κ.id b) t.seed k Γ.cells))
/-- The call c on block b passed with the result y, on the load l and on the session of the code, which reads as σ. -/
def Passed (h : List Event) (c : Call) (y : Out) (l : Loaded) (σ : Sess) : Prop := ∃ x s, (c, .ok y, l, some x) ∈ h ∧ x.run.session = some s ∧ SessionIs s σ
/-- A request m for Weigh or Call toss on block b passed, with the links of w, the own one at the own place, and gave the view of w. In the tossed form
a request for Open passed, each opening met the node that its member listed, and the positions and the digest for Check come from the secrets. At that Weigh
or Open the call k of Check ran on the group and the claims of the lanes of w, with the sum of the links and the sums of m, and its message opens the reply. -/
def Weighed.Ran (w : Weighed) (k : Check.Call) (h : List Event) : Prop := ∃ m strings sums vw out l σ,
  let n := r.size; let sent := (m.drop 12).take (22 * n); let c := w.called
  named m = b ∧ (cut 22 n sent).mapM (fun x => (unpackF 4 x).map four) = some w.view.links ∧ w.view.links[r.place]! = c.link ∧
  w.view.digest = Strings.secondView cshake c.first sent strings sums ∧
  (match w.tossed with
    | none => Passed h (.weigh m) (.send out) l σ ∧ strings = [] ∧ sums = m.drop (12 + 22 * n) ∧ vw = w.view.digest
    | some o => let each := cut 80 n o.sent; let secrets := each.flatMap (·.take 32)
      (∃ x, (.call m, x) ∈ h ∧ ∃ y, x.1 = .ok y) ∧ (∃ m', Passed h (.open m') (.send out) l σ ∧ named m' = b ∧ o.sent = m'.drop 12) ∧
      strings = (m.drop (12 + 22 * n)).take (48 * n) ∧ o.strings = strings ∧ sums = m.drop (12 + 70 * n) ∧
      (∀ j < n, Tossed.node cshake (context r.sid r.ask.set[j]! b) (each[j]!.drop 32) (each[j]!.take 32) = r.entryOf r.list j b) ∧
      r.ask.set.mapM (Merged.positions cshake r.sid b w.view.digest secrets) = some o.positions ∧
      vw = Strings.tossedLanes cshake r.sid b w.view.digest secrets) ∧
  ∃ toss ∈ r.toss, ∃ ρ ∈ r.record, ∃ lam ∈ Strings.lambda cshake toss (b * Γ.per + c.attempt), ∃ y σ', y <+: out ∧
    (C.check σ l c.group (c.lanes.claims r.ask.L ρ (readMod Moulin.P sums) lam w.view.links.sum) vw).run = some (.ok ((k, y), σ'))
/-- An Answer on block b passed: the test of the call k on its messages gave the verdict t and the write, and y is the rest of the request. -/
def Answered (k : Check.Call) (t : Check.Tested) (y : Bytes) (h : List Event) : Prop := ∃ m write l σ l' σ',
  let n := (r.size - 1) * Check.size r.ask.plan.lanes
  Passed h (.answer m) (.write write) l σ ∧ named m = b ∧ y = m.drop (12 + n) ∧ (C.test σ l k ((m.drop 12).take n)).run = some (.ok ((t, write, l'), σ'))

/-- **Single use, and no response without the gates.** After any run of calls on any loads, steps, responses and groups have served once since the start.
If a verdict t of Check waits for block b, the calls before it stand in the history and their gates hold. If resume then replies, Check has accepted t on the
session, the proofs of the T - 1 members before the party hold, and the reply is the response on the nonce and the challenge of the trace. -/
def Histories : Prop := ∀ [Ext] S C O [Pool.Laws S], Signs S C O → ∀ g A Φ K, Premises g A Φ K → let Γ := setting g A Φ; let κ := keyOf g A K
  ∀ h s, Ran g Γ K h s → Once Γ h ∧ ∃ σ, SignerIs O g A Φ K s σ ∧ ∀ p ∈ σ.pool, ∀ b w t y, p.waiting = some (.answer b w t y) →
    (∃ x : Trace, x.In κ b w.tossed.isSome h ∧ x.Gated Γ κ p.run b w.called) ∧ (∃ k, w.Ran C Γ p.run b k h ∧ Answered C p.run b k t y h) ∧
    ∀ L l z s', IsLoaded L l → σ.On κ l → s.resume L = .ok (.Ok z, s') → let places := verified p.run.place p.run.size Γ.T
      (∃ σ ∈ p.run.session, C.accept σ l t = .ok ()) ∧
      (∃ replies ∈ GlazeJoined.Pool.framed places.length y, ∀ x ∈ places.zip replies, p.holds cshake Γ b w x.1 x.2 = some true) ∧
      text z = GlazeJoined.Pool.respond cshake Γ κ (Strings.label cshake w.view.digest) (challenge Γ.S w.called.ct) w.called.y

end Refine.GlazeLasting.Sign
