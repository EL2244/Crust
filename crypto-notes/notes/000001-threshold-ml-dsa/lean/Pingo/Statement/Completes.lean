import Pingo.Statement.Inner
import Common.Threshold.Rounds

/-! # Pingo: an honest run

The coordinator of the specification, printed as a network of the common game. It starts one pool, has a message approved, and
takes the blocks in order until Combine gives a signature. It runs the code of the corrupt parties, so all signers follow the
protocol. The claims say why such a run can stop, and what a block gives once all provers have sent their proofs.

**Claims.** A signer refuses only at Roots, if a masked `κ` does not fit, or at Prove, if its rotation is void, the test of
Entries fails or a masked entry does not fit. A block also ends if no attempt with a pick lies in the window. Otherwise all signers
answer, each check value is zero, the parts toward each keeper sum to its key, and the responses less the locks sum to the summed
nonce plus `c` times the sum of the key and the public vector. Combine gives a signature if three conditions hold: the response
meets the bound of the format, the verifier's point lies within `2γ₂` of the candidate of the pick, and at most 55 hints are set.
The stock verifier accepts each signature of Combine, which follows from Combine's own tests, whatever the responses are.
So the content of `Unbroken` lies in the absence of other refusals and in the clauses that tie the responses to the key (`Job.Ties`).

**Not bounded.** No claim of this file bounds the chance of a reason to stop or of the three conditions, so a design that never signs
meets all claims. `Statement/Refusals` bounds an unfit masked value in a run, and the failure of Entries for one attempt. A void rotation,
the window with the scores and the format have no bound in a run. Witnesses show that proper families sign with a chance above zero.

**Model.** The ideal parts are those of `Statement/Protocol`. The claims hold at each fixed table of the oracles and for each value of
each draw (`Completes`), and a run on random oracles is a run at each table that extends its last one (`Tables`). They read the secrets
off the last states. The radius of a proof is not kept, so the reason for a refusal names any radius that the draw can give, and not the one
that was drawn. `Refuses` reads the drawn radius, for one step. A run has one pool and one message, and starts from the set-up. All signers
get one digest of the engine. The coordinator commits a block when it takes it, where the specification also lets it commit ahead.
It calls the first attempt in the window, also if a rotation is void, where the specification allows any rule.

**Premises.** The sizes of the row (`Roomy`, which the sixteen rows meet) and of the job (`Job.Fit`). The shares of each team sum to the key plus a public vector,
which is the fraction of a ramp key and zero for other keys. The draws are honest in the sense of `Squares.Secrets.Honest`. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function
open Common Common.Threshold
open Pingo.Coin (Row Score total shown rows)
open Relation (Fits Holds kappaSize)
open JointTest (Rules challenges seedOf offsetVec parts)
variable {Γ : Family} {α β ι : Type}

/-! ## Moves -/
/-- The network makes moves of the game. -/
abbrev Net (Γ : Family) := Prog (Move (scheme Γ)) Move.Reply
def oracle (z : Other Γ) : Net Γ z.Ans := call (R := Move.Reply) (Move.oracle (S := scheme Γ) (.other z))
def standard (p : P α) : Net Γ α := p.via fun y => oracle (.fips y)
def resource (x : Ask Γ) : Net Γ (Option x.Ans) := call (R := Move.Reply) (Move.ideal (S := scheme Γ) none x)
/-- Goes on with the values if all are there, and ends with `z` otherwise. -/
def needs (v : ι → Option β) (z : α) (k : (ι → β) → Net Γ α) : Net Γ α :=
  if h : ∀ a, (v a).isSome then k fun a => (v a).get (h a) else pure z
/-- What the coordinator is given: a layout, any place in it, the digest of the engine, the message, and the public vector by which
the shares of a team pass the key. -/
structure Job (Γ : Family) where
  (L : Layout Γ) (j : Place Γ) (dig : Dig) (msg : Bytes × Bytes) (off : Γ.X → Finset (Party Γ) → Vec 5 Fq)
variable (J : Job Γ) (p : Public Γ.X)
/-- One round in the run `n`: each listed place gets its input, and `read` decodes its reply. Silence and other forms give `none`. -/
def Job.round [Fintype ι] (n : ℕ) (who : ι → Place Γ) (x : Command (types Γ) ⊕ In Γ) (read : Said Γ → Option β) :
    Net Γ (ι → Option β) :=
  every fun a => (fun r => (r.bind (·.1)).bind read) <$> call (R := Move.Reply) (Move.step (S := scheme Γ) (J.L.S (who a)) n x)

/-! ## The pool -/
/-- The public values of a pool that is ready. -/
structure Ready (Γ : Family) where (pid tr : Dig) (coins : Coins) (m : Place Γ → Roots Γ)
/-- How steps 1 to 4 end. A fault is a refusal outside Roots. -/
inductive Made (Γ : Family) | fault | unfit (pid : Dig) (m : Place Γ → Option (Roots Γ)) | ready (x : Ready Γ)
/-- The coefficients of the polynomial through the points of the first `f + 1` places. -/
def coefficients (y : Place Γ → F) (k : Fin (Γ.row.f + 1)) : F :=
  (Lagrange.interpolate {j : Place Γ | j.val ≤ Γ.row.f} Γ.places.x y).coeff k
/-- Steps 1 to 4, in run 0. -/
def Job.pool : Net Γ (Made Γ) := do
  needs (← J.round 0 id (.inl (.other (some J.L))) fun | .fresh x => some x | _ => none) .fault fun list => do
  needs (← J.round 0 id (.inr (.coins list)) fun | .done => some () | _ => none) .fault fun _ => do
  let pid ← oracle (.digest (.pool J.L list))
  let _ ← every (β := Option Unit) fun j => resource (.pass pid J.L (J.L.S j) J.dig)
  ((← resource (.peek pid J.L)).bind id).elim (pure .fault) fun d => do
  let r ← J.round 0 id (.inr .roots) fun | .roots m => some m | _ => none
  needs r (.unfit pid r) fun m => do
  needs (← J.round 0 id (.inr (.toss m)) fun | .point y => some y | _ => none) .fault fun y => do
  needs (← J.round 0 id (.inr (.ready (coefficients y))) fun | .done => some () | _ => none) .fault fun _ => do
  let lst ← oracle (.digest (.list pid m))
  pure (.ready ⟨pid, ← oracle (.digest (.turn lst J.dig d (coefficients y))), d, m⟩)

/-! ## A block -/
/-- Steering, which also returns the number of the choice. -/
def choose (ρ : Rules) (k : KeyOnly.Public) (mu : Bytes) (x : Pad 10) : P (Option (Fin 64 × Pick)) := do
  let y ← each 64 fun j => call (mu ++ w1Encode (ρ.high k x j))
  let c ← challenges (fun ct => call (List.ofFn ct)) y
  pure ((ρ.pick k x c).map fun j => (j, ⟨seedOf (y j), c j⟩))
/-- What steps 5 to 7 open: the content, and for each attempt the sum of the cells, the pick and the scores. -/
structure Opened (Γ : Family) where (ct : Dig) (sum : Cells) (pick : Serial → Option (Fin 64 × Pick)) (o : Serial → Slot Γ → Score)
/-- What step 9 gives: the proofs, the view, the sum of the parts toward each keeper, and the responses less the locks. -/
structure Answered (Γ : Family) where (π : Slot Γ → Proof) (vw : Dig) (keys : Slot Γ → F) (sum : Vec 5 Fq)
/-- How a block ends, with the called attempt and its pick. A fault is a refusal outside Prove. -/
inductive Tried (Γ : Family)
  | fault | missed (u : Opened Γ) | refused (u : Opened Γ) (k : Serial) (c : Fin 64 × Pick) (π : Slot Γ → Option Proof)
  | answered (u : Opened Γ) (k : Serial) (c : Fin 64 × Pick) (v : Answered Γ)
variable (x : Ready Γ) (b : Serial)
/-- The place and the party in a slot. -/
abbrev Job.seat (a : Slot Γ) : Place Γ := Γ.seat J.j b a
abbrev Job.party (a : Slot Γ) : Party Γ := J.L.S (J.seat b a)
/-- Steps 5 to 7. The approvals lie in run 1. -/
def Job.opening : Net Γ (Option (Opened Γ)) := do
  needs (← J.round 0 (J.seat b) (.inr (.commit b)) fun | .commit cm v => some (cm, v) | _ => none) none fun y => do
  let cm a := (y a).1; let sum : Cells := ∑ a, (y a).2
  let g ← oracle (.digest (.sum x.pid b sum))
  let mu ← standard (digest call p.key.pk (format J.msg)); let ct ← oracle (.digest (.content x.tr b mu cm g))
  needs (← J.round 0 (fun j : {j // ¬ Γ.Active b j} => j.1) (.inr (.reveal 1 b cm (.inr g))) fun | .gates v => some v | _ => none)
    none fun gate => do
  needs (← J.round 0 (J.seat b) (.inr (.reveal 1 b cm (.inl sum))) fun | .sd v => some v | _ => none) none fun reply => do
  let cover ← every fun a => every fun j : {j // ¬ Γ.Active b j} =>
    if Keeps a then oracle (.cover ct (J.L.S j) (J.party b a) ((gate j a).getD 0)) else pure 0
  let sd a := reply a - ∑ j, cover a j
  needs (← J.round 0 (J.seat b) (.inr (.score b sd)) fun | .scores o => some o | _ => none) none fun o => do
  let z ← below J.L.size (0, none) fun k => do
    let pad ← every fun a => oracle (.pad x.pid b (J.party b a) (sd a) k)
    (sum k - ∑ a, pad a, ·) <$> standard (choose Γ.rules p.key mu (sum k - ∑ a, pad a))
  pure (some ⟨ct, fun k => (z k).1, fun k => (z k).2, fun k a => o a k⟩)
/-- The attempt has a pick, and its sum lies in the window. -/
def Opened.Callable (u : Opened Γ) (k : Serial) : Prop := (u.pick k).isSome ∧ Γ.row.InWindow (total (x.coins b k) univ (u.o k))
/-- The first such attempt, with its pick. -/
def Opened.called (u : Opened Γ) : Option (Serial × Fin 64 × Pick) :=
  (Finset.min {k | u.Callable x b k} : Option Serial).bind fun k => (u.pick k).map (k, ·)
/-- Steps 8 and 9 on the called attempt. -/
def Job.closing (u : Opened Γ) (k : Serial) (c : Fin 64 × Pick) : Net Γ (Tried Γ) := do
  let r ← J.round 0 (J.seat b) (.inr (.prove b k (u.o k))) fun | .proof π => some π | _ => none
  needs r (.refused u k c r) fun π => do
  needs (← J.round 0 id (.inr (.answer b k c.2.ct (u.o k) π)) fun | .answer y z => some (y, z) | _ => none) .fault fun r => do
  let v : Dig × (Slot Γ → F) ← call (R := Move.Reply) (Move.oracle (S := scheme Γ) (.view ⟨u.ct, k, c.2.ct, u.o k, π⟩))
  let keys a := ∑ j, ((r j).1 a).getD 0
  let lock ← every fun a => if Keeps a then oracle (.lock v.1 (J.party b a) (keys a)) else pure 0
  pure (.answered u k c ⟨π, v.1, keys, ∑ a, ((r (J.seat b a)).2.getD 0 - lock a)⟩)
def Job.block : Net Γ (Tried Γ) := do
  (← J.opening p x b).elim (pure .fault) fun u => (u.called x b).elim (pure (.missed u)) fun y => J.closing b u y.1 y.2

/-! ## Combine -/
/-- `A z - 2¹³ c t₁`, the point that the verifier rounds. -/
def rounded (k : PK) (c : Challenge) (z : Vec 5 Fq) : Vec 6 Fq := k.A.app z - scale c (scaleUp k.t1)
/-- The hints mark the places where the high bits differ from `w₁`. -/
def hints (r : Vec 6 Fq) (w : KeyOnly.High) : Vec 6 Bool := fun i => highBits r i ≠ w i
/-- The tests of Combine, on the candidate `w` of the pick. -/
def combine (k : PK) (w : KeyOnly.High) (c : Pick) (z : Vec 5 Fq) : Option Sig :=
  let r := rounded k c.c z; let h := hints r w
  if size (centred z) < 524288 - 196 ∧ (∀ i, useHint (h i) (r i) = w i) ∧ weight h ≤ 55 then some ⟨List.ofFn c.ct, z, h⟩ else none
/-- The offset `U` of steering on the opened sum `y`. -/
def offset (y : Pad 10) : Vec 5 ℤ := offsetVec (Γ.rules.offset p.key y)
/-- The response `z`: the offset, plus the responses less the locks, less `c` times the public vector. -/
def Job.response (y : Pad 10) (c : Challenge) (sum : Vec 5 Fq) : Vec 5 Fq :=
  modq (offset p y) + sum - scale c (J.off p.more (J.L.team b))
/-- The signature of a block. -/
def Job.signature : Tried Γ → Option Sig
  | .answered u k c v => combine p.key.pk (Γ.rules.high p.key (u.sum k) c.1) c.2 (J.response p b (u.sum k) c.2.c v.sum)
  | _ => none

/-! ## The whole run -/
/-- The listed blocks in order, up to the first signature. -/
def Job.blocks : List Serial → Net Γ (List (Serial × Tried Γ))
  | [] => pure []
  | b :: l => do let t ← J.block p x b; if (J.signature p b t).isSome then pure [(b, t)] else ((b, t) :: ·) <$> blocks l
/-- The numbers of all blocks. -/
def Job.numbers : List Serial := List.ofFn fun k : Fin J.L.blocks => k.castLE J.L.blocks.2.le
/-- What the coordinator reports. -/
structure Report (Γ : Family) where (made : Made Γ) (tried : List (Serial × Tried Γ))
def Job.coordinate : Net Γ (Report Γ) := do
  match ← J.pool with
  | .ready x => do
    let _ ← J.round 1 id (.inl (.sign ⟨holding p, univ.map J.L.S.toEmbedding, J.msg, none⟩)) some
    (⟨.ready x, ·⟩) <$> J.blocks p x J.numbers
  | y => pure ⟨y, []⟩
/-- The states of the corrupt parties. -/
abbrev Kept (Γ : Family) := Party Γ → Option (State Γ)
/-- The network takes the steps of the corrupt parties by their code, and passes all other moves on. -/
def obeying : (y : Move (scheme Γ)) → Kept Γ → Net Γ (y.Reply × Kept Γ)
  | .step i n y, s => (s i).elim ((·, s) <$> call (Move.step i n y)) fun z =>
      (fun o => (o.map (·.1), update s i (some (o.elim z (·.2))))) <$> Rounds.obey i ((scheme Γ).step i n y () z)
  | y, s => (·, s) <$> call y
def Job.network : Adversary (scheme Γ) (Report Γ × Kept Γ) := fun v => (J.coordinate v.1).serve obeying v.2
/-- The run, with the parties in `C` corrupt. -/
def Job.run (C : Finset (Party Γ)) := (Model.static fun _ => Γ.row.f : Model (scheme Γ)).play C J.network

/-! ## What the claims read -/
/-- A table of all oracles. -/
abbrev Table (Γ : Family) := (z : Ora Γ) → Ora.Ans z
/-- The end of a run: the table, the public values, the states of all parties, the resources, and the key. -/
structure End (Γ : Family) where (g : Table Γ) (pub : Public Γ.X) (state : Party Γ → State Γ) (ideal : Ideal Γ) (s : Pair)
/-- The end of the run `r`. The network holds the states of the corrupt parties. -/
def End.of (g : Table Γ) (r : (Report Γ × Kept Γ) × Config (scheme Γ)) (s : Pair) : End Γ :=
  ⟨g, r.2.log.pub, fun i => (r.1.2 i).getD (r.2.state i), r.2.shared, s⟩
/-- The draws for the part `x` under the matrix `A` give honest secrets, at each string that is not void and each admissible challenge. -/
def Draws (A : Mat) (x : Part) : Prop := ∀ w c, ¬ Γ.tw.void w → JointTest.Fit c →
  ∀ a ∈ Γ.draws.fix.support, ∀ y ∈ (Γ.draws.commit A x w a.1 a.2).support, ∀ n ∈ (Γ.draws.score x c y.2).support,
  ∀ ϱ ∈ (Γ.draws.radius n.2).support, ∀ sums,
    let z : Squares.Secrets := ⟨x.kappa, fun t => a.1 (.dir t), a.1 .u, ϱ, n.1, sums⟩
    z.Honest Γ.row (publicOf c w (shown n.1 z.mask))
/-- At the radius `ϱ` the test of Entries fails, or a masked entry does not fit. -/
def Failing (T : Tapes Γ) (L : Layout Γ) (j : Place Γ) (x : Part) (n : Name Γ) (P : Relation.Public) (a : Secret Γ) (ϱ : ℤ) : Prop :=
  let r := Relation.masks j (masksAt T L n j)
  let z : Squares.Secrets := ⟨x.kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩
  ¬ z.Passes Γ.row P ∨ ¬ ((z.filled Γ.row P).masked r).Lengths Γ.row
/-- **The responses are tied to the key `s` and the summed nonce `y`.** Here `z` is the response, `r` the verifier's point and `w` the
candidate of the pick. These clauses read no oracle. -/
structure Job.Ties (s y : Pair) (u : Opened Γ) (k : Serial) (c : Fin 64 × Pick) (v : Answered Γ) : Prop where
  sum : v.sum = modq y.1 + scale c.2.c (modq s.1 + J.off p.more (J.L.team b))
  response : J.response p b (u.sum k) c.2.c v.sum = modq (offset p (u.sum k) + y.1 + scale c.2.c s.1)
  /-- The point of steering, moved by the second part of the response, by `c t₀` and by the rounding of the cells. -/
  point : ∃ δ : Vec 6 ℤ, size δ ≤ 4093 * Γ.row.active ∧ rounded p.key.pk c.2.c (J.response p b (u.sum k) c.2.c v.sum) =
    Γ.rules.point p.key (u.sum k) + modq (δ - (y.2 + scale c.2.c s.2) + scale c.2.c (low p.key.2))
  forms : let z := J.response p b (u.sum k) c.2.c v.sum; let r := rounded p.key.pk c.2.c z; let w := Γ.rules.high p.key (u.sum k) c.1
    size (centred z) < 524288 - 196 → size (centred (r - fun i => 523776 * ((w i).val : Fq))) < 523776 → weight (hints r w) ≤ 55 →
    J.signature p b (.answered u k c v) = some ⟨List.ofFn c.2.ct, z, hints r w⟩

namespace End
variable (e : End Γ) (k : Serial)
/-- The part of place `j` in the team of turn or block `n`. -/
def part (n : ℕ) (j : Place Γ) : Part := (e.state (J.L.S j)).part (J.L.team n)
/-- FIPS 204's hash, and the string under twist for a slot. -/
def hash (y : Bytes) : Out := e.g (.other (.fips y))
def twist (a : Slot Γ) : Γ.tw.W := e.g (.other (.twist x.tr b k (J.party b a)))
/-- The key and the parts are those of the deal `d`. -/
def Dealt (d : Pair × Γ.X × (Party Γ → Finset (Party Γ) → Part)) : Prop :=
  e.s = d.1 ∧ e.pub.key.2 = image e.pub.key.1.2 d.1 ∧ e.pub.more = d.2.1 ∧ ∀ i, (e.state i).part = d.2.2 i
/-- The premises on the deal: the shares of each team sum to the key plus the public vector, and the draws are honest. -/
def Sound : Prop := ∀ n : ℕ, ∑ j ∈ Γ.actives n, (e.part J n j).share = modq e.s.1 + J.off e.pub.more (J.L.team n) ∧
  ∀ j ∈ Γ.actives n, Draws (Γ := Γ) e.pub.key.1.2 (e.part J n j)

/-- **Steps 1 to 4.** A signer is silent at Roots only if one of its masked `κ` does not fit. The coins are those of the resource. -/
def Pooled : Made Γ → Prop
  | .fault => False
  | .unfit pid m => (∃ j, m j = none) ∧ ∀ j, m j = none → ∃ n t, J.L.Uses n ∧ Γ.Active n j ∧ ¬ Fits (kappaSize + Γ.row.extra)
      ((e.part J n j).kappa t + value (without j (piecesAt e.ideal.tapes J.L (.kappa pid n (J.L.S j) t))))
  | .ready x => x.coins = e.ideal.coins x.pid J.L
variable (u : Opened Γ)
/-- **Steps 5 to 7**, for attempt `k` with the secrets `a` of the active signers. Leaf, nonce and score are draws. The opened sum is
that of the cells of the nonces, and the pick, with the number of its choice, is that of steering. A signer sends its score less its
mask. If there is a pick and no rotation is void, the window reads the coin plus the scores. -/
structure Opens (a : Slot Γ → Secret Γ) : Prop where
  kept : ∀ i, ((e.state (J.party b i)).vault 0).att b k = some (a i)
  drawn : ∀ i, ∃ h h', ((a i).leaf, h) ∈ Γ.draws.fix.support ∧
    ((a i).nonce, h') ∈ (Γ.draws.commit e.pub.key.1.2 (e.part J b (J.seat b i)) (e.twist J x b k i) (a i).leaf h).support ∧
    ∀ c ∈ u.pick k, ¬ Γ.tw.void (e.twist J x b k i) →
      ((a i).score, (a i).held) ∈ (Γ.draws.score (e.part J b (J.seat b i)) c.2.c h').support
  sum : u.sum k = ∑ i, JointTest.cells (image e.pub.key.1.2 (parts (a i).nonce))
  pick : fixed e.hash (do steer Γ.rules e.pub.key (← digest call e.pub.key.pk (format J.msg)) (u.sum k)) = pure ((u.pick k).map (·.2))
  choice : fixed e.hash (do choose Γ.rules e.pub.key (← digest call e.pub.key.pk (format J.msg)) (u.sum k)) = pure (u.pick k)
  sent : ∀ i, (u.pick k).isSome → ¬ Γ.tw.void (e.twist J x b k i) →
    u.o k i = Coin.shown (a i).score (Coin.mask (J.seat b i) (bitsAt e.ideal.tapes J.L x.pid b k (J.seat b i)))
  window : (u.pick k).isSome → (∀ i, ¬ Γ.tw.void (e.twist J x b k i)) →
    total (x.coins b k) univ (u.o k) = (Γ.row.coin (e.ideal.fair x.pid b k) + ∑ i, (a i).score : ℤ)
variable (c : Fin 64 × Pick)
/-- The name and the public values of the proof in a slot. -/
def name (i : Slot Γ) : Name Γ := ⟨x.pid, b, J.party b i, u.ct, k, c.2.ct⟩
def shows (i : Slot Γ) : Relation.Public := publicOf c.2.c (e.twist J x b k i) (u.o k i)
/-- **Step 8.** The signer in slot `i` with the secrets `a` has a reason to refuse. -/
def Excused (i : Slot Γ) (a : Secret Γ) : Prop := Γ.tw.void (e.twist J x b k i) ∨ ∃ ϱ ∈ (Γ.draws.radius a.held).support,
  Failing e.ideal.tapes J.L (J.seat b i) (e.part J b (J.seat b i)) (name J x b k u c i) (e.shows J x b k u c i) a ϱ
/-- The proof `π` in slot `i` stands for integers that meet all equations with the score `n`, and its check value is zero. -/
def Checks (i : Slot Γ) (π : Proof) (n : ℤ) : Prop :=
  ∃ w, fixed e.g (Folding.coins (S := Γ.shape) ⟨⟨name J x b k u c i, u.o k i, π.leaf, π.later⟩, π.pairs, π.last⟩) = pure w ∧
    let κ := ((x.m (J.seat b i)).kappa (turnOf J.j b)).getD 0
    let y : Item Γ := ⟨name J x b k u c i, e.shows J x b k u c i, J.seat b i, κ, π, w⟩
    Holds Γ.row y.P (y.values e.ideal.tapes J.L) ∧ (y.values e.ideal.tapes J.L).score y.P = n ∧ y.delta e.ideal.tapes J.L = 0
/-- **Step 9 and Combine.** The responses are tied to the key and the summed nonce. -/
structure Answers (v : Answered Γ) (a : Slot Γ → Secret Γ) : Prop extends J.Ties e.pub b e.s (∑ i, parts (a i).nonce) u k c v where
  checks : ∀ i, e.Checks J x b k u c i (v.π i) (a i).score
  keys : ∀ i, Keeps i → v.keys i = keyAt e.ideal.tapes J.L v.vw (J.seat b i)
  accepts : ∀ σ ∈ J.signature e.pub b (.answered u k c v), fixed e.g ((scheme Γ).verify e.pub e.pub.key.pk J.msg σ) = pure True
/-- The called attempt lies in the block, has the pick `c` and passes the window. -/
def Calls : Prop := k < J.L.size ∧ u.pick k = some c ∧ u.Callable x b k
/-- **A block.** -/
def Ends : Tried Γ → Prop
  | .fault => False
  | .missed u => ∀ k < J.L.size, (∃ a, e.Opens J x b k u a) ∧ ¬ u.Callable x b k
  | .refused u k c π => Calls J x b k u c ∧ ∃ a, e.Opens J x b k u a ∧ (∃ i, π i = none) ∧
      ∀ i, π i = none → e.Excused J x b k u c i (a i)
  | .answered u k c v => Calls J x b k u c ∧ ∃ a, e.Opens J x b k u a ∧ e.Answers J x b k u c v a
/-- **The run.** Blocks are taken once the pool is ready. They are taken in order, and all are taken unless one gives a signature. -/
def Good (r : Report Γ) : Prop := e.Pooled J r.made ∧ (r.tried = [] ∨ ∃ x, r.made = .ready x) ∧ ∀ x, r.made = .ready x →
  (∀ t ∈ r.tried, e.Ends J x t.1 t.2) ∧ r.tried.map (·.1) <+: J.numbers ∧
  (r.tried.map (·.1) = J.numbers ∨ ∃ t ∈ r.tried, (J.signature e.pub t.1 t.2).isSome)
end End

/-! ## The claims -/
/-- The sizes that an honest run needs. -/
def Roomy (r : Row) : Prop := 2 * r.f + 1 ≤ r.T ∧ r.active ≤ r.T ∧ Relation.dev r ≤ 0.17
/-- The row has these sizes, steering sums the cells of the active signers, one signer is honest, the pool has 1 to `2^16` attempts, and
the context string has at most 255 bytes. -/
def Job.Fit (C : Finset (Party Γ)) : Prop := Roomy Γ.row ∧ Γ.rules.signers = Γ.row.active ∧ #C < Γ.row.T ∧
  0 < J.L.blocks.val * J.L.size ∧ J.L.blocks.val * J.L.size ≤ 2 ^ 16 ∧ J.msg.1.length < 256

/-- **An honest run**, at each table of the oracles and for each value of the draws. -/
def Completes : Prop := ∀ (Γ : Family) (J : Job Γ) (C : Finset (Party Γ)) (g : Table Γ), J.Fit C →
  ∀ r ∈ (fixed g (J.run C)).support, ∃ d ∈ Γ.deal.support,
    (End.of g r d.1).Dealt d ∧ ((End.of g r d.1).Sound J → (End.of g r d.1).Good J r.1.1)
/-- **The vault refuses to prove exactly at the radii that fail.** For each table, state of the resources and secrets, the chance of
this refusal is the mass of these radii. A void rotation also ends step 8, before the vault is asked. -/
def Refuses : Prop := ∀ (Γ : Family) (g : Table Γ) bad (z : Ideal Γ) part (L : Layout Γ) j n P (a : Secret Γ),
  (fixed g ((prove part L j n P a).serve ((scheme Γ).link bad (L.S j)) z)).map (·.1 = none) =
    (Γ.draws.radius a.held).map (Failing z.tapes L j (part (L.team n.b)) n P a)
/-- **The sixteen rows have these sizes.** -/
def RowsRoomy : Prop := ∀ r ∈ rows, Roomy r
/-- **A run on random oracles is a run at each table that extends its last one.** -/
def Tables : Prop := ∀ (Γ : Family) (α : Type) (p : Prog (Ora Γ) Ora.Ans α) (g : Table Γ),
  ∀ r ∈ (lawWith (rom Γ).answer p fun _ => none).support, (∀ z v, r.2 z = some v → g z = v) → r.1 ∈ (fixed g p).support

/-- The summed nonce that the active signers of a block keep for attempt `k`. -/
def Job.nonce (state : Party Γ → State Γ) (k : Serial) : Pair :=
  ∑ i, parts ((((state (J.party b i)).vault 0).att b k).elim 0 (·.nonce))
/-- Some deal gives the public values and the parts of the run, and the responses of an answered block are not tied to its key. -/
def Job.Astray (state : Party Γ → State Γ) (r : Report Γ) : Prop :=
  ∃ d ∈ Γ.deal.support, p.key.2 = image p.key.1.2 d.1 ∧ p.more = d.2.1 ∧ (∀ i, (state i).part = d.2.2 i) ∧
    ∃ b u k c v, (b, .answered u k c v) ∈ r.tried ∧ ¬ J.Ties p b d.1 (J.nonce b state k) u k c v
/-- The run has a fault, the verifier refuses a signature of the coordinator, or the responses are not tied to the key. -/
def Job.broken : Goal (scheme Γ) (Report Γ × Kept Γ) := fun r c => do
  let ok ← (r.1.tried.filterMap fun t => J.signature c.log.pub t.1 t.2).mapM ((scheme Γ).verify c.log.pub c.log.pub.key.pk J.msg)
  pure (r.1.made = .fault ∨ (∃ t ∈ r.1.tried, t.2 = .fault) ∨ (∃ v ∈ ok, ¬ v) ∨
    J.Astray c.log.pub (fun i => (r.2 i).getD (c.state i)) r.1)
/-- The coordinator forms a signature that the verifier accepts. -/
def Job.signed : Goal (scheme Γ) (Report Γ × Kept Γ) := fun r c => do
  let ok ← (r.1.tried.filterMap fun t => J.signature c.log.pub t.1 t.2).mapM ((scheme Γ).verify c.log.pub c.log.pub.key.pk J.msg)
  pure (∃ v ∈ ok, v)
/-- Each deal meets the premises, under each matrix. -/
def Job.Deals : Prop := ∀ d ∈ Γ.deal.support, ∀ n : ℕ,
  ∑ j ∈ Γ.actives n, (d.2.2 (J.L.S j) (J.L.team n)).share = modq d.1.1 + J.off d.2.1 (J.L.team n) ∧
  ∀ A, ∀ j ∈ Γ.actives n, Draws (Γ := Γ) A (d.2.2 (J.L.S j) (J.L.team n))
/-- **On random oracles** an honest run has no fault, the responses of each answered block are tied to the key, and each signature of
the coordinator is valid. A design that never signs meets this claim. -/
def Unbroken : Prop := ∀ (Γ : Family) (J : Job Γ) (C : Finset (Party Γ)), J.Fit C → J.Deals →
  (Model.static fun _ => Γ.row.f : Model (scheme Γ)).adv (rom Γ) C J.broken J.network = 0
end Pingo.Honest
