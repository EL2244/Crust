import Refine.GlazeLevers.Statement.Rules
import Refine.GlazeLasting.Statement.History
/-! # What stands behind a response

Rules of the translated signer over its history. An approval is an argument of the caller. A start that passes clears the history, so single use across
pools is no claim. The history does not carry the rounds of the session, so sid, toss seed, nodes, record and digest of a block and the spare sums are those that the
pool holds. Nor does it carry the shares and the proof in the reply to Prove, the rules on refusals, the write of marks before a verdict, the gate of Multiply or the refusal of the last sid:
Signs gives them one step at a time, and it alone joins the sessions of the steps. Signs also fixes which output of the sampler a nonce is. -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting.error (Abort)
open GlazeLasting.Sign (Premises Trace named readCall)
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
/-- The rank and the block of a step that passed, the group that Prove took, and whether an Answer passed (true) or a response left (false). -/
def Event.reply : Event → Option (ℕ × ℕ) | (c, .ok _, _) => c.needs.map fun (i, m) => (i, named m) | _ => none
def Event.group (Γ : Setting) : Event → Option ℕ | (.prove m _, .ok _, _) => (readCall Γ m).map (·.group) | _ => none
def Event.turn : Event → Option Bool
  | (.answer _, .ok _, _) => some true | (.resume, .ok _, _, some ⟨_, _, _, some (.Answer ..)⟩) => some false | _ => none
/-- The steps that passed on a block have rising ranks, no group served twice, and Answers and responses alternate. -/
def Once (Γ : Setting) (h : List Event) : Prop :=
  (∀ b, (((h.filterMap Event.reply).filter (·.2 = b)).map (·.1)).Pairwise (· < ·)) ∧ (h.filterMap (Event.group Γ)).Nodup ∧
  (false :: h.filterMap Event.turn).IsChain (· ≠ ·)

variable (C : Check.Fns) (O : GlazeSamples.Prover.Fns) (Γ : Setting) (κ : Key) (r : Pool.Run) (b : ℕ)
/-- The history holds these calls on block b, with an approval for this key and set. -/
def Traced (t : Trace) (h : List Event) : Prop := ∃ m u u' u'' z z' z'' l x,
  [(.commit m u, .ok (.send t.committed), z), (.reveal t.reveal κ.group κ.set t.M, .ok (.send t.seed), z'), (.score t.score u', .ok (.send t.scored), z''),
    (.prove t.call u'', .ok (.send t.called), l, some x)].Sublist h ∧
  (∀ y ∈ [m, t.reveal, t.score, t.call], named y = b) ∧ x.run.listed.mu.val.map fourOf = t.mu ∧ x.run.listed.e.val.map fp = t.e
/-- The call c opens the digest that Reveal bound and holds the own seed and score. The scores and the last opening lie in the window. The challenge is
admissible, was scored, and is the pick of steering on the opened sum for the approved message. The nonce is an output of the sampler whose padded cells
Commit sent for this attempt. The block is ready. The lanes come from the first view, on its digest and record, for this coin and group, and the link is mu + lambda' E and opens the reply. -/
def Earns (t : Trace) (c : Called) : Prop := ∃ x ∈ readCall Γ t.call, ∃ toss ∈ r.toss, ∃ v ∈ r.ready[b]!, let ρ := v.1
  let k := x.k; let e := t.reveal.drop 12; let each := cut 32 r.ask.set.length x.seeds
  (k < Γ.per ∧ c.attempt = k ∧ c.group = x.group ∧ c.scores = x.scores ∧ c.ct = (cut Γ.hb Γ.per (t.score.drop 12))[k]! ++ zeros (64 - Γ.hb)) ∧
  c.content = Strings.content cshake r.sid toss b r.ask.set (Γ.mu t.M) e ∧ c.first = Strings.firstView cshake c.content v.2 k x.group x.scores ∧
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
/-- A request m for Weigh on block b passed, with the links of w, the own one at the own place, and gave the view of w. There the call k of Check ran on the
group and the claims of the lanes of w, with the sum of the links and the sums of m, and its messages are the reply. -/
def Weighed.Ran (w : Weighed) (k : GlazeSamples.Check.Call) (h : List Event) : Prop := ∃ m out l σ,
  let n := r.size; let sent := (m.drop 12).take (22 * n); let sums := m.drop (12 + 22 * n); let c := w.called
  Passed h (.weigh m) (.send out) l σ ∧ named m = b ∧ (cut 22 n sent).mapM (fun x => (unpackF 4 x).map four) = some w.view.links ∧
  w.view.links[r.place]! = c.link ∧ w.view.digest = Strings.secondView cshake c.first sent [] sums ∧
  ∃ toss ∈ r.toss, ∃ lam ∈ Strings.lambda cshake toss (b * Γ.per + c.attempt), ∃ σ',
    (C.check σ l c.group (c.lanes.claims r.ask.L r.spare (readMod Moulin.P sums) lam w.view.links.sum) w.view.digest).run = some (.ok ((k, out), σ'))
/-- The Answer m on block b passed the tests that read no digit and ran the digit tests, on the load l and on the session σ of the code, which has the set
and the place of the pool. It gave the verdict t, and each call since was refused. -/
def Answered (w : Weighed) (k : GlazeSamples.Check.Call) (t : GlazeSamples.Check.Tested) (m : Bytes) (l : Loaded) (σ : Sess) (h : List Event) : Prop := ∃ write l' x s before after,
  h = before ++ (.answer m, .ok (.write write), l, some x) :: after ∧ (∀ e ∈ after, ∃ y, e.2.1 = .error y) ∧ x.run.session = some s ∧ SessionIs s σ ∧
  (σ.pairs.set = r.ask.set ∧ σ.pairs.place = r.place) ∧ named m = b ∧
  Pool.Passes cshake O C Γ ⟨{ r with session := some σ }, [], [], none⟩ l b m w k t write l'

/-- **Single use, and no response without the gates.** After any run of calls on any loads, steps and groups have served once since the start. If a verdict
t waits, it is that of the last call that passed, an Answer, the calls on its block stand in the history and their gates hold. If resume then replies, Check
has accepted t on the session, on the text of Check the T - 1 proofs of that Answer held, and the reply is the response on the nonce and the challenge of
the trace. -/
def Histories : Prop := ∀ [Ext] S C O [Pool.Laws S], Signs S C O → ∀ g A Φ K, Premises g A Φ K → let Γ := setting g A Φ; let κ := keyOf g A K
  ∀ h s, Ran g Γ K h s → Once Γ h ∧ ∃ σ, SignerIs g A Φ K s σ ∧ ∀ p ∈ σ.pool, ∀ w t, p.waiting = some (.answer w t) → ∃ b m l₀ σ₀,
    (∃ x : Trace, Traced κ b x h ∧ Earns Γ κ p.run b x w.called) ∧ (∃ k, w.Ran C Γ p.run b k h ∧ Answered C O Γ p.run b w k t m l₀ σ₀ h) ∧
    ∀ L l z s', IsLoaded L l → σ.On κ l → s.resume L = .ok (.Ok z, s') → (∃ σ ∈ p.run.session, C.accept σ l t = .ok ()) ∧
      (C = Check.text → Pool.Held cshake O Γ ⟨{ p.run with session := some σ₀ }, [], [], none⟩ l₀ b m w) ∧ text z = Pool.respond cshake Γ κ w
/-- **Each Prove that passed met a pool in which its block was ready.** -/
def Readied : Prop := ∀ [Ext] S C O [Pool.Laws S], Signs S C O → ∀ g A Φ K, Premises g A Φ K → ∀ h s, Ran g (setting g A Φ) K h s →
  ∀ m u y l x, ((.prove m u, .ok y, l, some x) : Event) ∈ h → ∃ p, PoolIs (setting g A Φ) (keyOf g A K) x p ∧ p.run.ready[named m]!.isSome

end Refine.GlazeLevers.Sign
