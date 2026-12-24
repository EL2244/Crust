import Refine.MoulinHelped.Core.Proof.Shamir.SpecSymbols
import Refine.MoulinHelped.Proof.Engine.Relations
import Refine.MoulinHelped.Proof.Fold.Base
import Refine.MoulinHelped.Proof.Packed.Layout
import Refine.MoulinHelped.Proof.Prepare.Program
import MoulinHelped.Proof.Packed.FlowSteps
open Common MoulinHelped MoulinHelped.Packed
/-! # What a party holds in a packed batch, round by round

The state after n replies is read against every course of replies and every holding of the party that agree with the
session up to reply n. So a reading needs no proof that it ignores later replies. -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (RelationsIs Writing Pending ClaimIs KsAre MClaim)
variable {G : Setup}

/-- The replies γ and the holding o agree with the session H up to its last reply. -/
structure Later (H : Here G) (γ : ℕ → Broadcast G) (o : PartyState G) : Prop where
  replies : ∀ e, 1 ≤ e → e ≤ H.l.n → γ e = H.reply e
  keys : H.l.n ≠ 0 → o.streams = H.own.streams
  dith : 2 ≤ H.l.n → o.dither = H.dith
  handed : ∀ b x, x < place H.l.task b (H.l.n + 1) → o.received b H.l.party x = H.handed b H.l.party x

variable (t : MoulinHelped.Task G) (i : Party G) (γ : ℕ → Broadcast G) (o : PartyState G)
/-- The party's points of deal b before the coordinator's sums join them. -/
def ownPart (b : Bool) : MoulinMajority.Vals :=
  outputs t fun j => if j = i then Packed.poly t i o b (G.point i) else nth ((o.streams j).2 (.point b))
/-- A claim that has landed, and those of the rounds from 3 to n. -/
def landed (x : SlotRelation) : OpenedRelation := ((x.pairs, x.l), 0)
def seenTo (n : ℕ) : List OpenedRelation := ((List.range' 3 (n - 2)).flatMap (checkedAt t γ)).map landed
/-- The claims that lead round n, and those of the program with their masks, from mask number first on. -/
def leads (r : Broadcast G) (n : ℕ) : List Pending := (leading t r n).map fun x => ⟨x.pairs, 0, 0⟩
def masked (first : ℕ) (l : List (Relation Affine)) : List Pending := l.zipIdx.map fun y => ⟨y.1.pairs, y.1.v, plainValue t (first + y.2)⟩
/-- The claims that wait after round n, from 4 to 11. -/
def waitAt (r : Broadcast G) (n : ℕ) : List Pending := if n < 11 then leads t r n ++ masked t (start t n) (claimsAt t n)
  else (claimsAt t 11).map fun x => ⟨x.pairs, x.v, 0⟩
/-- The claims on kept points that wait after round 7. -/
def waitKept (r : Broadcast G) : List Pending := (crossRelations t r).zipIdx.map fun y => ⟨y.1.1, 0, keptValue t (2816 + y.2)⟩
/-- The bits of the coins, what round n gives the program, and the tests and sets of the coins after step s. -/
def coinBit (g j : ℕ) : Affine := out t 4 (3 * polysPerVector t + 764 * g + j)
def outsAt (n len : ℕ) : List (Moulin.Fp × Affine) := (List.range len).map fun j => (0, out t n j)
def coinsAt : ℕ → List (List (Affine × Affine)) × (ℕ → ℕ → Affine)
  | 0 => let p := pairsOf (attemptGroups t) (outsAt t 5 (320 * attemptGroups t))
    ((List.range (15 * attemptGroups t)).map (testOf (coinBit t) p), fun k => startSets (gateOf (coinBit t) p k))
  | s + 1 => let x := coinsAt s; let r := outsAt t (s + 6) (midClaims (attemptGroups t) (s + 1) x.1 x.2).length
    let first := (x.1.flatMap roundClaims).length
    (joinAll x.1 ((r.take first).map (·.2)), setsAfter (s + 1) first x.2 r)

/-- A part of the check's claim M, under the weights w and r. The factors in the extension stand apart. -/
structure PartIs (P : packed.verify.Part) (w r : MoulinMajority.Check.Kp) (M : MClaim) (k : ℕ × ℕ) : Prop where
  claim : ∃ z, ClaimIs P.claim w r ⟨M.x, fun e => if P.at.val ≤ e ∧ e < P.at.val + P.wide.val.length then 0 else M.y e, z⟩
  wide : KsAre P.wide.val P.wide.val.length fun e => M.y (P.at.val + e)
  inside : P.at.val + P.wide.val.length ≤ P.claim.y.val.length ∧ P.claim.y.val.length ≤ k.1 * k.2 ∧ P.wide.val.length ≤ k.2
/-- X and Y of a claim after the first fold, with the pair in front. -/
def FoldedIs (x : Array (secret.Secret (alloc.vec.Vec (extension.Ext field.Fp 8#usize))) 2#usize) (k : ℕ) (M : MClaim) : Prop :=
  KsAre (x.val[0]'(by simp)).val (k + 1) M.x ∧ KsAre (x.val[1]'(by simp)).val (k + 1) M.y

/-- What every role holds. -/
structure Public (role : Role) (n : ℕ) (p : packed.Packed) : Prop where
  layout : LayoutIs p.l t
  images : 7 ≤ n → HoldsQ p.images.val (1536 * t.attempts) (γ 7).word
  fresh : n ≤ 10 → p.outputs.attempts.val = []
  outputs : 11 ≤ n → i ∈ t.holders →
    OutputsAre role p.outputs t.attempts t.macCount ((ended t γ).out i o) (γ 7).word (ended t γ).revealed
  sigma : 12 ≤ n → KIs p.sigma (course t γ).σ
  parts : n ≤ 11 → p.parts.val = []
  folded : n ≤ 13 → p.folded.val = []

/-- A role without kept points: the coordinator's follower, or a helper. -/
structure Unkept (p : packed.Packed) : Prop where
  (kept : p.kept.val = []) (keptQ : p.kept_q.val = []) (nonces : p.nonces.val = []) (tied : p.tied.val = [])
  (correlations : p.correlations.val = []) (second : ∀ v, RelationsIs p.second v [] [] false)
/-- The coordinator's follower holds no points. -/
structure Idle (p : packed.Packed) : Prop extends Unkept p where
  (relations : ∀ v, RelationsIs p.work.relations v [] [] false) (folded : p.folded.val = [])

/-- What a party holds on plain points. -/
structure Plain (n : ℕ) (p : packed.Packed) : Prop where
  own : n = 1 → Fps p.work.plain.val (count t false).1 fun e => (ownPart t i o false e).1
  covers : 1 ≤ n → n ≤ 10 → Fps p.covers.val (Packed.width t * coverDealings t) (Packed.covers t i o)
  plain : 2 ≤ n → n ≤ 13 → Fps p.work.plain.val (count t false).1 (vals t i o false)
  given : n ≤ 11 → Fps p.given.val (place t false (n + 1) - (count t false).1)
    fun e => vals t i o false ((count t false).1 + e)
  next : 3 ≤ n → n ≤ 9 → p.work.next.val = rest t false + start t (n + 2)
  waits : 3 ≤ n → n ≤ 10 → RelationsIs p.work.relations (vals t i o) (seenTo t γ n) (waitAt t (γ 3) (n + 1)) true
  seen : n = 11 → RelationsIs p.work.relations (vals t i o) (seenTo t γ 11) [] false
  sums : n = 4 → Fps p.sums.val (3 * polysPerVector t) fun e => eval t i o (out t 4 e)
  unmixed : n ≤ 4 → p.mixed.val = []
  mixed : 5 ≤ n → n ≤ 11 → Fps p.mixed.val (polysPerVector t) fun e => eval t i o (Packed.mixed t e)
  bits : n = 4 → CoinsIs (eval t i o) p.coins (attemptGroups t) (coinBit t) [] 0 0
  coins : 5 ≤ n → n ≤ 9 → CoinsIs (eval t i o) p.coins (attemptGroups t) (coinBit t) (coinsAt t (n - 5)).1 (coinsAt t (n - 5)).2 (2 * attemptGroups t)
  part : 12 ≤ n → n ≤ 13 → ∃ P, p.parts.val[0]? = some P ∧ PartIs P (course t γ).r₀.1 (course t γ).r₀.1
    (c₁ t (course t γ) (vals t i o) (G.point i)) ((plan t).k1, (plan t).k2)
  fit : 12 ≤ n → n ≤ 15 → bytes (p.fits.val[0]'(by simp)).val = MoulinHelped.pack [(false, 8)] (fitOf t i (course t γ).r₀ false o)
  folded : 14 ≤ n → n ≤ 15 → p.folded.val.length = (if i ∈ t.holders then 2 else 1) ∧ ∃ x, p.folded.val[0]? = some x ∧
    FoldedIs x (plan t).k2 (c₃ t (course t γ) (vals t i o) (G.point i))

/-- What a holder holds on kept points. -/
structure Held' (n : ℕ) (p : packed.Packed) : Prop where
  own : n = 1 → Fps p.kept.val (count t true).1 (fun e => (ownPart t i o true e).1) ∧
    HoldsQ p.kept_q.val (count t true).2 (ownPart t i o true)
  kept : 2 ≤ n → Fps p.kept.val (count t true).1 (vals t i o true)
  keptQ : 2 ≤ n → HoldsQ p.kept_q.val (count t true).2 (Packed.points t i o true)
  given : 6 ≤ n → n ≤ 11 → Fps p.given_kept.val (t.slots * polysPerVector t) fun e => vals t i o true ((count t true).1 + e)
  before : n ≤ 5 → p.nonces.val = [] ∧ RelationsIs p.second (vals t i o) [] [] false
  nonces : 6 ≤ n → n ≤ 11 → Fps p.nonces.val (t.slots * polysPerVector t) fun e => eval t i o (nonceSlot t (γ 3) (e % polysPerVector t) (e / polysPerVector t))
  waits : n = 6 → RelationsIs p.second (vals t i o) [] (waitKept t (γ 3)) true
  seen : 7 ≤ n → n ≤ 11 → RelationsIs p.second (vals t i o) (spent t γ) [] false
  correlations : 7 ≤ n → n ≤ 10 → Fps p.correlations.val (256 * t.attempts) fun e => eval t i o (keptValue t (2816 + e)) + ((γ 7).sum e).1
  untied : n ≤ 10 → p.tied.val = []
  tied : n = 11 → Fps p.tied.val (t.slots * openedIn t 11) fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2
  part : 12 ≤ n → n ≤ 13 → (∃ P, p.parts.val[1]? = some P ∧ PartIs P ((course t γ).r₀.1 ^ ((checked t γ).length + 1))
    (course t γ).r₀.1 (c₁' t (course t γ) (vals t i o)) ((plan t).k1, (plan t).k2)) ∧
    KIs (p.z.val[0]'(by simp)) (c₁' t (course t γ) (vals t i o)).z
  fit : 12 ≤ n → n ≤ 15 → bytes (p.fits.val[1]'(by simp)).val = MoulinHelped.pack [(false, 8), (true, 16)] (fitOf t i (course t γ).r₀ true o)
  first : n = 13 → KsAre p.h.val (2 * (plan t).k1 - 2) fun e => nth (course t γ).τ₂ e + mask2 t (vals t i o) e
  folded : 14 ≤ n → n ≤ 15 → (∃ x, p.folded.val[1]? = some x ∧ FoldedIs x (plan t).k2 (c₃' t (course t γ) (vals t i o))) ∧
    KIs (p.z.val[0]'(by simp)) (c₃' t (course t γ) (vals t i o)).z
  second : n = 15 → KsAre p.h.val (2 * (plan t).k2) fun e => nth (course t γ).τ₄ e + mask4 t (vals t i o) e

/-- The state p after n replies. -/
structure State (role : Role) (n : ℕ) (p : packed.Packed) : Prop where
  all : Public t i γ o role n p
  idle : role = .follower → Idle p
  plain : role ≠ .follower → Plain t i γ o n p
  held : role ≠ .follower → i ∈ t.holders → Held' t i γ o n p
  helper : i ∉ t.holders → Unkept p

/-- The relation that the rounds of a packed batch keep. -/
structure At (role : Role) (t : MoulinHelped.Task G) (p : packed.Packed) (H : Here G) (k : EarlyRest G) : Prop where
  task : H.l.task = t
  bound : H.l.n < 17
  quiet : H.l.n ≠ 0 → H.spread = false
  flow : ∃ s, (t.plan.party t H.l.party).after (Frame.heardTo H.reply H.l.n) = .send s k
  state : ∀ γ o, Later H γ o → State t H.l.party γ o role H.l.n p

theorem ok_branch {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
theorem err_branch {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
theorem err_back (U : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
abbrev Message := alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)
variable (X : Tables)
/-- What a round reads: the session H before reply n + 1, the session H' after it, and a course that agrees with H'. -/
structure Round (role : Role) (n : ℕ) (H H' : Here G) (e : prepare.Early) (d : wire.Landed) (x : Cut G) (common : Bytes)
    (γ : ℕ → Broadcast G) (o : PartyState G) : Prop where
  count : H.l.n = n
  landed : LandedIs role H.l d x common
  took : Took X H x common H'
  early : EarlyIs X role e H'
  later : Later H' γ o
  goes : Packed.Goes H'.l.task γ n
/-- The message is that of round n, on the replies and the holding of the session, and the state is that after n - 1 replies. -/
def Sends (role : Role) (n : ℕ) (H' : Here G) (γ : ℕ → Broadcast G) (o : PartyState G) (z : Message × packed.Packed) : Prop :=
  let s := sentAt H'.l.task γ H'.l.party n
  (γ = H'.reply → o = H'.own → Helped.PartIs X role (H'.sent' s) (s.body o) (programFields H'.l) z.1) ∧
    State H'.l.task H'.l.party γ o role (n - 1) z.2
/-- The round passes the test on reply n - 1 and sends, or it aborts with the kind of the failed test. -/
def Passes (role : Role) (n : ℕ) (H' : Here G) (γ : ℕ → Broadcast G) (o : PartyState G) (z : core.result.Result Message Abort × packed.Packed) : Prop :=
  if Test H'.l.task γ (n - 1) then ∃ m, z.1 = .Ok m ∧ Sends X role n H' γ o (m, z.2) else z.1 = .Err (faultOf H'.why)
end Refine.Helped.Packed
