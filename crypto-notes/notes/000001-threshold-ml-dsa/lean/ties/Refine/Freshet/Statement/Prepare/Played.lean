import Refine.Freshet.Statement.Prepare.Ends
import Refine.Freshet.Statement.Run
import Refine.RangeKeys.Statement.Signs
/-!
# The honest preparation on the translated calls

The host makes the calls in the order of the run, and passes on the bytes that they return. Each call returns, and the states of the
preparation keep the invariants that Prepares asks of them. No dispute arises, so leave_out, settle and expose are not called. One view follows,
on freshly loaded holdings, and no claim chains two views. In it the parties read the head of the notarization and accept it, and the
test of its signatures is left to the caller, as in the claim Paths.

The crate's own hashes and ML-DSA meet the premises of the run, while its conditions stay conditions for them. The runs that meet all
conditions have stand-ins for ML-KEM and for both kinds of signature.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64 Wide Strings sentTo candidate)
open Refine.Nilas (first label)
open freshet.prepare

/-- The value of a call. A refusal counts as a failure. -/
def value {α ε : Type} (r : Result (core.result.Result α ε)) : Result α := r >>= fun | .Ok a => ok a | .Err _ => fail .panic
def vector {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
def word (l : ℕ) : Usize := ⟨.ofNat _ l⟩
/-- A view: the message, the receiver's coins, and the voters whose votes it takes. -/
structure View where (M : Slice U8) (coins : A32) (who : List ℕ)
section
variable (O : Oracles) (g : Group) (u : Inputs) (v : View)
/-- The message names a view within the supply, and T parties of S vote. -/
def View.Fair : Prop := let τ := (shapeOf u.sh).terms []
  Short v.M.val ∧ (∃ p < (shapeOf u.sh).nonces g u.S.length, τ.viewOf (bytes v.M.val) >>= τ.place = .ok p) ∧
    v.who.Nodup ∧ v.who ⊆ u.S ∧ v.who.length = g.s.t
/-- The call returns a value that meets I and k. -/
def Val {α : Type} (r : Result α) (I k : α → Prop) : Prop := ∃ x, r = ok x ∧ I x ∧ k x
/-- The same for the call of each party of S. -/
def Each {α : Type} (r : ℕ → Result α) (I : ℕ → α → Prop) (k : (ℕ → α) → Prop) : Prop :=
  ∃ x, (∀ l ∈ u.S, r l = ok (x l) ∧ I l (x l)) ∧ k x
/-- One string for each party, as the coordinator's calls take them. -/
def texts (x : ℕ → Bytes) : Strings := (vector ((among g u x).map fun b => vector (unbytes b))).deref
def any {α : Type} (_ : α) : Prop := True
/-- The view. Each party votes from its table t and holding h, and a receiver gathers the votes on the table T. Given joins the last
condition: H and the matrix are the standard's, and the challenge is quiet. Then the verifier takes the finalization under the card. -/
def Voted [Lock] [Ext] (given : Prop → Prop → Prop) (s : setting.Setting) (e : Ended) (T : table.Table) (t : ℕ → table.Table)
    (h : ℕ → holding.Holding) (k : card.Carded) : Prop :=
  let order := (vector (v.who.map word)).deref
  Each u (fun l => Run.step ((h l).notarize (t l) v.M)) (fun _ => any) fun a =>
  Val (notarization.Rows.new s T.tab v.M >>= v.who.foldlM (fun r l => Prod.snd <$> Run.step (r.add s (word l) (a l).1.deref)) >>=
    fun r => Run.found (notarization.Rows.open r s order)) any fun r =>
  Val (value (notarization.Claim.read s v.M r.1.deref) >>= (·.accept)) any fun o =>
  Each u (fun l => Run.step ((a l).2.finalize (t l) v.M o)) (fun _ => any) fun b =>
  Val (finalization.Shares.new s T.tab v.M >>= v.who.foldlM fun z l => Prod.snd <$> Run.step (z.add s (word l) (b l).1.deref)) any fun z =>
  Val (value (o.challenge T)) any fun ch => given (Real O g ∧ e.Quiet O g (challengeOf ch)) <|
  Val (Run.found (z.assemble T o v.coins order)) (·.2.val = []) fun fin => k.verify v.M fin.1.deref = ok true
/-- The calls of the run, and then the view. The values read as those that e holds. -/
def Played [Lock] [Ext] (given : Prop → Prop → Prop) (grp : shape.Group) (e : Ended) : Prop :=
  let b (x : alloc.vec.Vec U8) := bytes x.val
  -- Rounds 1 and 2
  Each u (fun l => value (party.hello grp (word l) (u.seed l 1) (u.lasting l))) (fun _ y => GreetedGood g y.1) fun x₁ =>
  Val (coordinator.lives grp (texts g u fun l => b (x₁ l).2)) any fun ls =>
  Each u (fun l => value ((x₁ l).1.join grp u.sh ls.deref (u.seed l 2) (u.lasting l))) (fun _ y => (joinedOf y.1).Ok g) fun x₂ =>
  Val (value (coordinator.Checking.new grp u.sh ls.deref (texts g u fun l => b (x₂ l).2.1 ++ u.sign l (b (x₂ l).2.2))))
    (fun y => (checkingOf y.1).Ok g) fun c₂ =>
  -- Round 3
  Each u (fun l => value ((x₂ l).1.draw grp (sentTo c₂.2 l) (u.seed l 3) (u.lasting l)))
    (fun l y => DrawnGood g y ∧ drawnOf y = e.drawn l) fun d =>
  Each u (fun l => value (party.Drawn.«seal» (d l) grp)) (fun _ y => DealtGood g y.1) fun x₃ =>
  Val (u.S.foldlM (fun c i => Prod.snd <$> c.take grp (word i) (x₃ i).2.front.deref (x₃ i).2.back.deref) c₂.1)
    (fun c => (checkingOf c).Ok g) fun c₃ => let parcel i l := sentTo (x₃ i).2.parcels l
  (∀ i ∈ u.S, ∀ l ∈ u.S, l ≠ i → c₃.fits grp (word i) (word l) (parcel i l) = ok true) ∧
  -- Rounds 4 and 5
  Each u (fun l => u.S.foldlM (fun (x : party.Dealt) i => c₃.front (word i) >>= fun a =>
      Prod.snd <$> Run.step (x.take grp (word i) a (parcel i l))) (x₃ l).1 >>= (·.check))
    (fun l y => CheckedGood g y.1 ∧ b y.2 = e.verdicts l) fun x₄ =>
  Val (u.S.foldlM (fun c l => c.judge grp (word l) (x₄ l).2.deref) c₃ >>= fun c => value (c.count grp u.salt))
    (fun y => (countedOf y.1).Ok g) fun c₅ =>
  Each u (fun l => value ((x₄ l).1.echo grp c₅.2.deref)) (fun _ y => EchoedGood g y.1) fun x₅ =>
  -- Round 6
  Val (coordinator.relay grp (texts g u fun l => b (x₅ l).2)) any fun t₅ =>
  Each u (fun l => value ((x₅ l).1.spares grp (sentTo t₅ l))) (fun l y => SparedGood g y.1 ∧ sparedOf y.1 = e.spared l) fun x₆ =>
  Val (value (c₅.1.spares grp (texts g u fun l => b (x₆ l).2.1) (u.seed 0 6))) (fun j => JudgingGood g j ∧ judgingOf j = e.judging) fun j =>
  Val (j.dealers >>= fun n => (List.range n.val).mapM fun k => j.examine grp (word k)) (·.map examinedOf = e.examined) fun es =>
  (j.short grp (vector es).deref = ok (.new U8) ∧ ∀ l ∈ u.S, j.disputes (vector es).deref (word l) = ok (.new U8) ∧ ∀ D : Slice U8, (nats D.val).Sublist u.S →
    Val (value (party.Spared.«show» (x₆ l).1 grp D)) (fun y => (e.spared l).show O g (bytes D.val) = .ok (b y)) any) ∧
  -- Rounds 7 and 8
  Val (value (j.plan grp (vector es) (u.seed 0 7))) (fun y => CoPlannedGood g y.1) fun p =>
  Each u (fun l => value ((x₆ l).1.echo grp p.2.deref)) (fun _ y => PlannedGood g y.1) fun x₇ =>
  Val (coordinator.relay grp (texts g u fun l => b (x₇ l).2)) any fun t₇ =>
  Each u (fun l => value (party.PlanEchoed.open (x₇ l).1 grp (sentTo t₇ l))) (fun _ y => OpenedGood g y.1) fun x₈ =>
  Val (value (coordinator.Planned.open p.1 grp (texts g u fun l => b (x₈ l).2) (u.seed 0 8)))
    (fun t => TablingGood g t ∧ tablingOf t = e.tabling) fun t =>
  -- Round 9
  Val (t.nonces grp >>= fun n => (List.range n.val).mapM fun v => t.entry grp (word v) u.shifts) any fun entries =>
  Val (value (t.close grp (vector entries).deref)) (fun y => TableGood y.1 ∧ tableOf y.1 = e.table) fun T =>
  Each u (fun l => value ((x₈ l).1.vouch grp T.2.deref (texts g u fun i => bytes (sentTo (x₆ i).2.2 l).val) (u.seed l 9) (u.lasting l)))
    (fun l y => TableGood y.table ∧ finishedOf y = e.done l) fun y =>
  Each u (fun l => value (holding.Holding.load (y l).table (y l).holding))
    (fun l h => HoldingGood e.table h ∧ load e.table (e.done l).holding = .ok (holdingOf h)) fun h =>
  Val (value (coordinator.card grp T.1 (texts g u fun l => u.sign l (b (y l).body)) u.count)) (b · = e.card) fun k =>
  Val (value (card.Carded.check grp.setting grp.members u.count k.deref))
    (fun c => CardedGood g.s c ∧ cardedOf c = ⟨e.table.tab, e.table.terms⟩) (Voted O g u v given grp.setting e T.1 (y · |>.table) h)
end
/-- **The code runs it, and signs.** Under the conditions of the run its end is good, the translated calls return and reach it, and a
quiet view gives a finalization that the verifier takes. -/
def CodeRuns : Prop := ∀ [Lock] X O grp g u (v : View), On X O grp g → Lawful O g → Fair g u → v.Fair g u →
  Ran O g u (· → ·) fun e => e.Good O g u ∧ @Played O g u v _ X (· → ·) grp e

/-- **The crate's own bodies meet the premises**, with any ML-KEM that returns and takes the keys that it makes, in each group on whose
seed ExpandA ends within the bound of the crate mldsa. Signatures of ML-DSA-65 have their length and verify. The premise on cSHAKE256 is that of Joins. -/
def BodiesMeet : Prop := (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) → ∀ (K : Outer) Q, K.Returns →
  (∀ s r k, K.key s = ok k → K.valid k.deref = ok true ∧ ∃ y, K.encaps k.deref r = ok (some y)) →
  ∃ O : Oracles, Refine.Nilas.IsReal O.toRange.toOracles ∧ O.score = rowScore ∧ Runs (made K Q) O ∧
    (∀ g : Group, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn g.a.1)).isSome →
      Lawful O g ∧ (g.a.2 = O.mat g.a.1 → Real O g)) ∧
    ∀ s, ∀ k ∈ O.keygen 65 s, ∀ m r, ∀ σ ∈ O.sign 65 k.2 m r, σ.length = 3309 ∧ O.verify 65 k.1 m σ = true
/-- **A group exists.** For each number of parties, all members that fit it and each domain, the crate makes a group. The shapes that
it offers for one view and for 16 full keys fit. -/
def GroupsExist : Prop := ∀ [X : Ext] (O : Oracles) x s m domain, Under X O x s → (membersOf m).Fit s →
  ∃ grp g, shape.Group.new x m domain = ok grp ∧ On X O grp g ∧ g.s = s ∧ Shape.Fits ⟨[1], 0, 1, 1, 48, 15, 0⟩ g ∧ Shape.Fits ⟨[1], 0, 16 * s.span, s.span, 48, 15, 0⟩ g
/-- G is cSHAKE256 but for its bytes under the labels off, and the score is the crate's. ML-KEM and the signatures are stand-ins that hide
nothing: a key begins with its seed, and Verify takes one string for each key and message, a hash of both. -/
def Hashed (off : List String) (O : Oracles) : Prop := Refine.RangeKeys.Hashed off O.toRange ∧ O.score = rowScore ∧
  (∀ s : Fin 64 → Fin 256, .ofFn s <+: O.kemKey (.ofFn s)) ∧ (∀ s, ∃ k ∈ O.keygen 87 s, .ofFn s <+: k.1) ∧ ∀ set k m σ,
    O.verify set k m σ = true ↔ σ = first (Fips204.Keccak.cshake256 (label "stand-in") (k ++ m)) (if set = 65 then 3309 else 4627)
/-- The crate makes the setting for n parties, members from distinct keys and the group g, which meet all premises. -/
def Made (X : Ext) (O : Oracles) (n : Usize) (grp : shape.Group) (g : Group) : Prop := ∃ x frame keys m domain,
  setting.Setting.new n = ok (.Ok x) ∧ members.Members.new x frame keys = ok (.Ok m) ∧ shape.Group.new x m domain = ok grp ∧
    On X O grp g ∧ g.s.n = n.val ∧ Lawful O g ∧ Real O g
/-- **Runs meet all conditions.** On the standards' hashes and for each number of parties, each fair preparation meets its conditions
and passes, in the specification and on the code. All parties in the crate's largest shape are fair. -/
def HonestLive : Prop := Wide → ∃ X O, Hashed [] O ∧ ∀ [Lock] (n : Usize), (⟨n.val⟩ : Setting).Ok → ∃ grp g sign, Made X O n grp g ∧
  (∃ u, ∃ v : View, u.sign = sign ∧ Fair g u ∧ v.Fair g u ∧ u.S = g.s.parties ∧
    shapeOf u.sh = ⟨[1], 0, 16 * g.s.span, g.s.span, 48, 15, 0⟩) ∧ ∀ u (v : View), u.sign = sign → Fair g u → v.Fair g u →
    Ran O g u (· ∧ ·) fun e => e.Good O g u ∧ @Played O g u v _ X (· → ·) grp e
/-- **A prepared view signs**, with four parties in the crate's shape and all 8,192 shifts. The seed of the matrix, the bytes that the lots
sample, the rotations and the salt are chosen. One dealer draws the key that KeyGen gives on the seed of a published case and a nonce that
cancels the first shift, and all other lots and the rotations are 0. So the entry has shift 0 and high bits 0, the response is the challenge
times the key, and the run tests nothing of the steering. -/
def SignsLive : Prop := Wide → ∀ [Lock], ∃ X O grp g u, ∃ v : View,
  Hashed ["freshet/rho", "freshet/draw", "freshet/spins", "freshet/salt"] O ∧ Made X O 4#usize grp g ∧ Fair g u ∧ v.Fair g u ∧
  u.S = [1, 2, 3, 4] ∧ shapeOf u.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ u.shifts.val = 16 ∧
  Ran O g u (· ∧ ·) fun e => @Played O g u v _ X (· ∧ ·) grp e ∧
    ∃ sk, Fips204.keyGen Fips204.ml65 Fips204.real .least Fips204.Witness.key65.seed = some (e.table.terms.keys, sk)
/-- **The crate's own bodies meet all premises together**, in a group that the crate makes for each number of parties and all members
that fit it. The premises on cSHAKE256 and ML-KEM are those of BodiesMeet. -/
def BodiesJoin : Prop := (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) → Wide → ∀ (K : Outer) Q,
  K.Returns → (∀ s r k, K.key s = ok k → K.valid k.deref = ok true ∧ ∃ y, K.encaps k.deref r = ok (some y)) →
  ∀ (n : Usize) (m : members.Members), (⟨n.val⟩ : Setting).Ok → (membersOf m).Fit ⟨n.val⟩ →
    ∃ O x domain grp g, Refine.Nilas.IsReal O.toRange.toOracles ∧
    setting.Setting.new n = ok (.Ok x) ∧ @shape.Group.new (made K Q) x m domain = ok grp ∧ On (made K Q) O grp g ∧ g.s.n = n.val ∧
    Lawful O g ∧ Real O g
/-- **Control.** Fewer than T votes, of any parties and on any bytes, open no head and give no finalization. -/
def NeedsVotes : Prop := ∀ [Lock] O (T : Table) M (votes : List (ℕ × Bytes)) order, votes.length < T.s.t →
  (∀ r, votes.foldlM (fun (r : Spec.Rows) v => r.add T.s v.1 v.2) (.new O T.s T.tab M) = .ok r → (r.open O T.s order).1 = none) ∧
  ∀ z o coins, votes.foldlM (fun (z : Spec.Shares) v => z.add T.s v.1 v.2) (.new O T.s T.tab M) = .ok z →
    (z.assemble O T o coins order).1 = none

end Refine.Freshet.Prepare.Honest
