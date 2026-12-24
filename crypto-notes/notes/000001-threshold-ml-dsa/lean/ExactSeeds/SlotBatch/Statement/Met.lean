import ExactSeeds.SlotBatch.Statement.WholeCalls
import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.SlotBatch.Statement.Completes
/-! # Honest requests are admitted, and the premises can be met

The bounds of this folder also hold for parties that refuse each run. `Admitted` treats one refusal, the test (L2). After batches under Table 1
of proofs/exact-on-slots.md, and with the row of this table on the key, a request has slots in which one party holds all that the run may
read. `Statement.Completes` shows a run of all parties.

The instance has the profile of the last column of Table 3. As there, the uses of digits share 81 stocks, only places keep powers, and the
checks do not fold. A batch takes 142 rounds before Verdict, or 145 with Name, Join and Verdict.

**The batch is larger than the priced one.**
* It is a first batch with 4,176 places of digits and 146,592 powers, or a batch that carries all 36 kept parts of one batch. The 46 kB of the
  table rest on batches with 9 or 18 new kept parts (3,258 or 3,564 places, 119,052 or 128,232 powers), which have no instance.
* The first batch opens 222,561 places of bits, where the script code/calc/variants/exact_slots_costs.py prices 209,331, and the other opens 110,538. Its
  circuits keep each node in each request, so
  carrying saves none. Both requests make 36 gates, against 2 or 7.
* Margins are for `2⁻⁷⁰` in each stock: 7,695 lines of digits and 55,575 nonce lines. A group of digit lines serves all nine pairs of its slot,
  where proofs/exact-on-slots.md takes whole groups. Places are served use by use, so two missing lines can stop two attempts.
* A holder keeps `w₁` twice, about 25 kB for an attempt against 19 without lever (b). Dealers of columns do not turn, all 25 holders send each place, each row has
  a weight of its own, trees have 30 layers, and ties modulo 1021 take quotients of 43 bits. Circuits are shown to exist and are not written.

By the formula of the script a party sends about 360 kB for this batch, against 300 kB for the priced first batch (an estimate).
`Witness.JoinFewer` has an instance with 17 of the 25 online, where runs fold and are not packed. It runs on the same batch, which has neither
layout of Table 4. Batches and key generation with folds have no instance. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Rg Wire Engine)
open Prep.Design (program)
open Setup

variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (Λ : J.D.Pattern)
/-- **The key in Table 1.** It stands in all slots modulo `p`, and in the first slot modulo `q`. If Low and Release are packed, each polynomial
modulo `q` also stands in the slots of the places that meet it. Low reads `x` only if `x` goes out, and a packed Low reads it. -/
structure Setup.KeyRow : Prop where
  short : ∀ t, (∀ i, J.keyed .short (.key₁ i) t) ∧ ∀ k, J.keyed .short (.key₂ k) t
  long : (∀ i, J.keyed .long (.key₁ i) G.base) ∧ ∀ k, J.keyed .long (.key₂ k) G.base
  spread : ∀ z ∈ Λ.spread, (∀ k k' : Fin (6 * 256), k'.divNat = k.divNat → J.keyed .long (.key₂ k') (J.slot.symm (z.1 k))) ∧
    ∀ i i' : Fin (5 * 256), i'.divNat = i.divNat → J.keyed .long (.key₁ i') (J.slot.symm (z.2 i))
  lever : (G.direct ∨ (∃ x, G.packs .long x) → Λ.spread ≠ none) ∧ (∀ k, G.packs .long (.low k) → G.direct) ∧
    ∀ k, ¬ G.packs .long (.band k)
variable {J}
/-- The party has passed the batch of `x` on an order of Table 1 that meets `Here`, and it holds the outputs of this order. -/
def Setup.Passed (node : J.D.Node → J.E.σ) (books : List J.Book) (x : Name) (Here : J.D.Order → Prop) : Prop :=
  ∃ B ∈ books[x.1]?, ∃ o ∈ B.out, ∃ y ∈ J.order B.x, y.Ok ∧ y.Table Λ node ∧
    (∀ s z, (program y).out s z ≠ none → o.held s z ≠ none) ∧ Here y

/-- **Requests are admitted.** Let the engine of runs be valid and admit all layouts. Let a party have passed the batches that made the
attempts, parts and gates of a request, and let it hold both parts of each attempt in the slot of its residues. Table 1 gives this for new
parts, and the engine tests it for carried ones. Then the request has slots that the party admits, and these read `w₁` where the
pattern spreads it. No claim derives the premise on carried parts from the game, and no instance admits a run on a carried part. -/
def Admitted : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (Λ : J.D.Pattern) (node : J.D.Node → J.E.σ)
    (books : List J.Book) (r : RunReq Γ.N), G.Valid → J.D.batch.slots = Γ.σ → (∀ L, G.admits L) → J.KeyRow Λ →
  (∀ x ∈ r.gates, Passed Λ node books x fun y => x.2 < y.r.gates) →
  (∀ x ∈ r.attempts, Passed Λ node books x fun y => ∃ a : Fin J.D.n, a.val = x.2 ∧ x.2 < y.r.attempts.length ∧
    ∃ p ∈ (books[x.1]?).bind (·.req.attempts[x.2]?),
      Passed Λ node books p.1 (fun y' => p.1.2 < y'.r.kept) ∧ Passed Λ node books p.2 (fun y' => p.2.2 < y'.r.fresh) ∧
      (∀ i, Holds books .long (.kept p.1 i) (J.slot.symm (y.slots.carried a))) ∧
      ∀ i, Holds books .long (.fresh p.2 i) (J.slot.symm (y.slots.carried a))) →
  ∃ l : G.Plan, Admits books r l ∧ l.attempts.length = r.attempts.length ∧
    ∀ z ∈ Λ.top, ∀ L ∈ l.attempts, ∀ k i, J.slot (L.1.top k i) = z k i

/-! ## An instance among 25 holders on nine slots -/

/-- All 25 holders prepare and are online, eight may be corrupt, and nine approve in a round of their own. Kept parts are carried, checks of
runs do not fold, and gates have the late mark. -/
def Wide (Γ : Profile) : Prop := (Γ.N = 25 ∧ Γ.M = 25 ∧ Γ.T = 25 ∧ Γ.f = 8 ∧ Γ.approvers = 9) ∧ Γ.σ = design ∧ Γ.σ.delta < 1 ∧
  Γ.carry = true ∧ Γ.approval = true ∧ Γ.fast = true ∧ Γ.late = true
/-- The engine of runs has nine slots and the sizes of the design, and it admits all layouts. Checks have at most four levels. Top and
Fetch are packed, and under lever (b) Low and Release are packed too. -/
structure RunsMet (G : Engine Γ) (C : Finset G.H) (lever brief : Bool) : Prop where
  fits : G.Fits C (Engine.least brief)
  sized : G.Sized
  levels : G.deep ≤ 4 ∧ ∀ one, G.levels one ≤ 4
  slots : G.kappa = 9 ∧ (∀ L, G.admits L) ∧ G.direct = lever ∧ G.family.Nonempty
  packs : ∀ c x, G.packs c x ↔ Engine.Packable Γ c x ∧ (c = .long → lever)
  short : brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7
variable (J) in
/-- The set-up fits at the ring sizes of the design. Each input names an order of Table 1 for 36 attempts, on circuits that keep to slots.
All lines of digits are dealt under one use, at most 222,561 places of bits open, and the check does not fold. Without lever (b) the key modulo `q` stands in the first slot only, `x` does
not go out, and each output but a bit of `w₁` has one sharing. For each message there is a session of `Statement.Completes` on 36 attempts,
which fits as if no holder were corrupt and whose attempts all give output but for `90 · 2⁻⁷⁰`.
This session takes all attempts in one run. For some input on new parts, each list among its first 36 attempts and gates has slots
that pass the test (L2) of a party that holds its outputs. Some input carries its kept parts. -/
structure Setup.Met (A : Mat) (C : Finset G.H) (lever brief : Bool) : Prop where
  fits : J.Fits A C (Engine.least brief) ∧ J.D.Sound
  rings : J.E.Paired 256 ∧ J.E.Rings 256 J.X.used ∧ J.X.width ≤ 2 ^ 32
  size : Fintype.card J.E.Place ≤ 2 ^ 30 ∧ J.E.deep ≤ 30 ∧ ∀ x z, J.X.parse x = some z → z.prog.last ≤ 142 ∧ ∀ c, ¬ z.prog.Folds c
  pool : ∃ u, ∀ x, ∀ y ∈ J.order x, J.D.digits y.r u ≤ 7695 ∧ ∀ u' ≠ u, J.D.digits y.r u' = 0
  opens : ∀ x, ∀ y ∈ J.order x, #{o | (program y).Checked (.opens o)} ≤ 222561
  family : ∀ B, B ∈ G.family ↔ B.map J.holder.toEmbedding ∈ J.E.family
  table : ∃ (Λ : J.D.Pattern) (node : J.D.Node → J.E.σ), Λ.Drops ∧ Λ.Keeps (fun _ => node) ∧ J.KeyRow Λ ∧ Λ.top ≠ none ∧
    (Λ.spread ≠ none ↔ lever) ∧ (∀ s, #{x | node x = s} ≤ 2 ^ 21) ∧ ∀ x, ∀ y ∈ J.order x, y.Table Λ node ∧ y.r.attempts.length = 36
  key : lever = false → ∀ w t, J.keyed .long w t → t = G.base
  memory : lever = false → ∀ x, ∀ y ∈ J.order x, (∀ l s, ¬ y.slots.holds (.scaled l) s) ∧
    ∀ o s s', (∀ l e, o ≠ .w1 l e) → y.slots.holds o s → y.slots.holds o s' → s = s'
  session : ∀ msg, ∃ x : J.Session, x.msg = msg ∧ x.Fits ∅ 36 ∧ short x.y 36 ≤ 90 / 2 ^ 70
  admits : ∃ x, ∃ y ∈ J.order x, ∃ req ∈ J.request x 0 fun _ => none, 36 ≤ y.r.gates ∧
    ∀ run rid (o : J.E.Result), (∀ s z, (program y).out s z ≠ none → o.held s z ≠ none) → ∀ r : RunReq Γ.N,
      (∀ a ∈ r.attempts ++ r.gates, a.1 = 0 ∧ a.2 < 36) → ∃ l, Admits [(⟨x, run, rid, req, some o⟩ : J.Book)] r l
  carries : ∃ x, ∃ y ∈ J.order x, ∀ p ∈ y.r.attempts, p.1.1 ≠ 0
/-- Key generation fits at the ring sizes of the design and the counts of `KeyBatch.Enough`. All its kept and open places are packed, its check
does not fold, and it gives out the key from the same pieces or under masks of its own, as `again` says. The plan of an honest run fits. One family of
sets has keys for covers. -/
structure Suite.Met (S : Suite Γ G) (expandA : Rho → Mat) (C : Finset G.H) (lever brief again : Bool) : Prop where
  fits : S.Fits expandA C (Engine.least brief)
  rings : S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ S.X.width ≤ 2 ^ 32
  counts : S.K.c = 6308 ∧ S.K.g = 630 ∧ S.K.again = again ∧ Fintype.card S.E.Place ≤ 2 ^ 20
  inputs : (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν) ∧ ∀ x z, S.X.parse x = some z →
    z.prog.last ≤ 70 ∧ (∀ c, ¬ z.prog.Folds c) ∧ ∀ p, z.prog.Checked p → z.prog.bundle p ≠ none
  plan : ∃ p : S.E.Plan, p.Fits S.X
  family : (∀ B, B ∈ G.family ↔ B.map S.holder.toEmbedding ∈ S.E.family) ∧
    ∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family
  batches : ∀ A, (S.J A).Met A C lever brief

/-- **The premises for one key can be met,** with and without lever (b), with whole and with short verdicts, for each corrupt set. No run of
the game is shown. -/
def PremisesMet : Prop := ∀ lever brief : Bool, ∃ Γ : Profile, Wide Γ ∧ ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (J : Mat → Setup Γ G), RunsMet G C lever brief ∧ ∀ A, (J A).Met A C lever brief
/-- **The premises for many keys can be met,** also for each function in place of ExpandA and both ways to give out the key. -/
def KeysMet : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), RunsMet G C lever brief ∧ S.Met expandA C lever brief again
/-- **A signature comes out.** Among 25 honest holders on nine slots, with and without lever (b) and short verdicts, there are a matrix and such a
set-up in which one batch of 36 attempts and one run give a signature with chance at least 0.176. This holds for every hash and message
and each short key with `s₁ = 0`. -/
def CanSign : Prop := ∀ lever brief : Bool, ∃ (Γ : Profile) (G : Engine Γ) (A : Mat) (J : Setup Γ G), Wide Γ ∧ RunsMet G ∅ lever brief ∧
  J.Met A ∅ lever brief ∧ ∀ msg, ∃ x : J.Session, x.msg = msg ∧ x.Fits ∅ 36 ∧
    ∀ (H : Bytes → Out) (rho : Rho) (s : Pair), s.1 = 0 → size s.2 ≤ 4 → 0.176 ≤ x.delivers H ∅ (rho, A) s
end ExactSeeds.SlotBatch.Joined
