import ExactSeeds.SlotRuns.Statement.Parties
import ExactSeeds.Statement.Simulator
import ExactSeeds.Statement.Approvals
/-! # Runs on slots: the simulator and the theorem

The simulator makes the messages of honest parties from the known streams, the named points of corrupt parties in each slot, and the
answers of the ideal engine (`Protocol.host`). It runs the forger once, with the same order of acts as the parties (`front`). The forger's
calls of `H` and `H'` pass on unchanged. The simulator calls `H'` only where the parties do, and sees no table of it.

Under pads, a message that does not complete its place is uniform, and at a completion the honest messages sum to the true reply plus a
known offset. Let `n_h` online parties be honest. For a bundle the first `n_h - κ` honest points under a digest are uniform. The next one
completes the bundle. It and all later ones lie on the polynomial through the true replies on the slots, the points of corrupt parties
and the earlier honest points. The true reply comes from the ideal engine at open places, and is a uniform draw at Fetch, at the levels
and at Open.

`Realizes` is the part on runs of Theorem 2 of `proofs/exact-on-slots.md`, for this signer, with the step of section 4 there from its
functionality to the ideal game. Its ideal side is `Protocol.host`, the same as for `Shares`, which shows more than the functionality of that file and holds the
round of approval. Batches and key generation stay ideal.

**Costs.** `OracleCalls` and `Costs` count the calls and asks of the simulator. For runs of `k` attempts, one ask of the forger costs up to
`2 + k` asks to the ideal engine, and each of these up to `2 + 2k` calls of `H` further down. For each message the simulator draws a value
for each place and bundle and reads those of its round only, so it may draw them as it reads them. Running time is not counted. The bounds
are stated for a fixed hash, under which no call of `H` is counted, so the first count of `Costs` has content in other worlds only.

**Terms left out.** `bound` holds the terms of runs alone. By `proofs/seed-engine.md` and section 4 of `proofs/exact-on-slots.md`, calls of the oracle of
batches cost about `2⁻¹²¹` at `2¹²⁸` calls,
the link about `2⁻¹²⁶` over `2⁶⁴` batches, and streams from AES `2⁻³⁶` to `2⁻³³` over `2⁶⁴` signatures with one attempt at a time in
batches of 32 to 36, and up to `2⁻³⁰` in batches of 128 with eight at once. The keys for covers add PRF terms.
Tests of Verdict in batches are not counted either. With short verdicts each costs about `2⁻¹⁶⁰`.

**Not covered.** PRF terms, long streams, the set-up of seeds and of keys for covers, batches and key generation on points (Lemma 1,
Proposition 3 and the form of Theorem 5 stand in `ExactSeeds/SlotBatch`), run programs of other signers, a packed Band, levels beside other places than
the last Mark, the schedule for several attempts on a run of one attempt (lever (a)), layouts that read replies, block counts that read the layout, opened coins, adaptive
corruption, quantum calls of `H'`, copied memory, and counts of bytes. No claim of this folder joins the game to the engine for batches (`SeedEngine.Main`),
whose functionality lets the adversary name the last digest. `ExactSeeds/SlotBatch` takes that step. -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common Common.Regularity
open SeedEngine (lagrange)
open scoped BigOperators

namespace Engine
variable {Γ : Profile} (G : Engine Γ) (ρ : Rule)
/-- What the simulator keeps: the MACs and messages of honest parties by digest and sender, and for each attempt the true replies of
the places that have completed. -/
structure Log where (macs : G.Dg → G.H → Option (G.H → G.Mac)) (sent : G.Dg → G.H → Option G.Sent) (record : Name → G.One)
def Log.start : G.Log := ⟨fun _ _ => none, fun _ _ => none, 0⟩
variable {G ρ}

section Simulator
variable (C : Finset G.H) (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ) (x : G.Log) (u : G.Sight)
/-- All honest members of `S` but `j` have an entry. -/
def Others {β : Type} (S : Finset G.H) (j : G.H) (s : G.H → Option β) : Prop := ∀ l ∈ (S \ C).erase j, s l ≠ none
/-- The honest messages of a place under pads sum to the true reply plus this offset: their pads with `C`, less the terms of `C`. -/
def offset : G.Msg := fun a y =>
  ∑ j ∈ u.senders t a y \ C, padding t m.streams u C j a y - ∑ l ∈ u.senders t a y ∩ C, weighted A t (m.named l) m.streams u l a y
/-- The like offset of Verdict toward `v`. -/
def offsetTo (v : G.H) : G.Ver := fun c =>
  ∑ j ∈ u.req.O \ C, sealing m.streams u C v j c -
    ∑ l ∈ u.req.O ∩ C, G.cut c (((u.check t).map fun y => blinded A (m.named l) m.streams u y.1 y.2 v l c).getD 0)
/-- The sum of the values of Verdict that honest parties other than `j` have sent toward `v`. -/
def Log.toward (v j : G.H) : G.Ver := ∑ l ∈ (u.req.O \ C).erase j, ((x.sent u.g l).map (·.2.1 v)).getD 0
/-- In the ring `c`, each reply under the check of this round is the true one, at the rows and, if it folds, at the levels and Open. -/
def Log.Sound (c : Rg) : Prop := ∀ k a, u.check t = some (k, a) →
  let s := u.seen a
  (∀ y, Covers (Γ.short u.req) k c y → x.record s.name (.plain c y) = s.got (.plain c y)) ∧
  (Folds Γ k c → (∀ n i, x.record s.name (.level c n i) = s.got (.level c n i)) ∧
    ∀ n, x.record s.name (.opened c n) = s.got (.opened c n))
/-- The errors at Fetch on a side: the reply less the true reply. Shift of degree three reads none. -/
def Log.errors (s : G.Seen) (side : Bool) : PerSlot (ℕ → Fp) := fun P j h =>
  if k : Γ.fast = false ∧ OnSide side P ∧ j < Γ.σ.count P ∧ h < P.height then
    s.got (.plain .short (.fetch ⟨P, j, k.2.2.1⟩ ⟨h, k.2.2.2⟩)) - x.record s.name (.plain .short (.fetch ⟨P, j, k.2.2.1⟩ ⟨h, k.2.2.2⟩))
  else 0
/-- The true reply of a place, from the answer of the ideal engine, or else the uniform value `d`. -/
def truth (shown : Protocol.Answer ρ) (d : G.One) : G.One := fun y =>
  match y, shown with
  | .plain .two (.top k i), .tops w => bitOf (w k) i
  | .plain .short (.shift s), .value (.shifts v) => v s.1 s.2
  | .plain .two (.mark s), .value (.marks φ) => φ s.1 s.2
  | .plain .long (.low k), .value (.residues v) | .plain .long (.band k), .value (.residues v) => v k
  | .plain .long (.release i), .response z => z i
  | y, _ => d y

/-- The honest online parties that have sent under the digest of the view. -/
def Log.earlier : Finset G.H := {l ∈ u.req.O \ C | x.sent u.g l ≠ none}
/-- The message of `j` completes the place: it is the last honest one under pads, and number `n_h - κ + 1` at a packed place. -/
def Log.Ends (j : G.H) (a : ℕ) (y : G.Spot) : Prop := j ∈ u.senders t a y ∧
  if y.Packed then #(x.earlier C u) + G.kappa = #(u.req.O \ C) else Others C (u.senders t a y) j (x.sent u.g)
/-- The message of `j` from the true replies `τ` and uniform values `d`, `d'` and `d''`, and the new log. Toward a corrupt target the completing
value of Verdict makes the sum zero in a ring with true replies, and uniform in the others. -/
def forms (j : G.H) (τ d : G.Msg) (d' : G.H → G.Ver) (d'' : G.Packet) : G.Sent × G.Log :=
  let record : Name → G.One := fun name y =>
    if h : ∃ a : Fin G.most, (u.seen a).name = name ∧ x.Ends C t u j a y then τ h.choose y else x.record name y
  let round : G.Msg := fun a y =>
    if j ∈ u.senders t a y ∧ ¬ y.Packed then
      if x.Ends C t u j a y then
        τ a y + offset C A t m u a y - ∑ l ∈ (u.senders t a y \ C).erase j, ((x.sent u.g l).map (·.1 a y)).getD 0
      else d a y
    else 0
  let verdict : G.H → G.Ver := fun v c =>
    if v ∈ u.req.O.erase j ∧ u.Tests t c then
      if v ∈ C ∧ Others C u.req.O j (x.sent u.g) ∧ x.Sound t u c then offsetTo C A t m u v c - x.toward C u v j c else d' v c
    else 0
  let points : G.Packet := fun c n =>
    if j ∈ u.req.O ∧ (u.bundle t c n).Nonempty then
      if #(x.earlier C u) + G.kappa < #(u.req.O \ C) then d'' c n else
        lagrange (Sum.elim (G.slots c).a (G.pts c).x) (univ.disjSum (u.req.O ∩ C ∪ x.earlier C u))
          (Sum.elim (u.joined t c n fun a y => G.up c (record (u.seen a).name (.plain c y))) fun l =>
            if l ∈ C then packet A t (m.named l) m.streams u l c n else ((x.sent u.g l).map (·.2.2 c n)).getD 0) ((G.pts c).x j)
    else 0
  ((round, verdict, points),
    { x with sent := update x.sent u.g (update (x.sent u.g) j (some (round, verdict, points))), record := record })

variable {Q : Type} {R : Q → Type} (ask : Protocol.Ask Γ.N ρ → Prog Q R (Protocol.Answer ρ))
/-- What the ideal engine shows on the attempt at position `a` as `j` sends. Shift and Mark are read once all honest online parties have
sent them on one digest. Low, Band and Release show in the answer `last` to the newest reply. -/
def shows (j : G.H) (last : Protocol.Answer ρ) (a : ℕ) : Prog Q R (Protocol.Answer ρ) :=
  let whole := u.Active a ∧ Others C u.req.O j (x.sent u.g)
  match u.step t with
  | .top => if u.Active a then ask (.top (u.seen a).name) else pure last
  | .shift side => if whole ∧ (Γ.fast ∨ u.sub = 1) then ask (.look u.req u.view a (x.errors (u.seen a) side)) else pure last
  | .mark _ => if whole then ask (.look u.req u.view a 0) else pure last
  | _ => pure last
/-- The simulator, where `ask` reaches the ideal engine. -/
def simulator : G.Side ρ Q R G.Log where
  rules y x := (·, x) <$> ask y
  macs m i u x := do
    let d ← sample (unif (G.H → G.Mac))
    let y (v : G.H) := if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (if v ∈ C then m.streams.mac u.g i v else d v) else 0
    pure (y, { x with macs := update x.macs u.g (update (x.macs u.g) i (some y)) })
  admits m i u y x := pure (Others C u.req.S i (x.macs u.g) ∧
    y = ∑ j ∈ u.req.S.erase i, if j ∈ C then m.streams.mac u.g j i else ((x.macs u.g j).map (· i)).getD 0, x)
  passes m i u y x := pure (Others C u.req.O i (x.sent u.g) ∧ ∀ c, u.Tests t c →
    x.Sound t u c ∧ y c + offsetTo C A t m u i c - x.toward C u i i c = 0, x)
  sends m j u last x := do
    let shown ← each G.most fun a => shows C t x u ask j last a
    let d ← sample (unif G.Msg); let d' ← sample (unif G.Msg); let d'' ← sample (unif (G.H → G.Ver))
    let d₃ ← sample (unif G.Packet)
    pure (forms C A t m x u j (fun a => truth (shown a) (d a)) d' d'' d₃)
end Simulator

section Reduction
variable (G ρ) (W : World) (C : Finset G.H) (cap : ℕ)
/-- A program against the ideal engine. -/
abbrev Inner := Prog (W.Q ⊕ Protocol.Ask Γ.N ρ) (Two W.R fun _ => Protocol.Answer ρ)
/-- The program with the simulator, before `H'` is answered. -/
def through {α : Type} (pk : Online.Key) (B : G.Caller ρ W α) :
    Prog ((W.Q ⊕ Protocol.Ask Γ.N ρ) ⊕ G.Hash) (Two (Two W.R fun _ => Protocol.Answer ρ) Hash.Ans) α :=
  let go (y : (W.Q ⊕ Protocol.Ask Γ.N ρ) ⊕ G.Hash) := call (R := Two (Two W.R fun _ => Protocol.Answer ρ) Hash.Ans) y
  let up (y : W.Q) := go (.inl (.inl y))
  Prod.fst <$> B.serve (front up (fun z => go (.inr z)) (fun y => (W.hash y).via up) pk
    (simulator C pk.1.2 pk.2 fun y => go (.inl (.inr y)))) (Mem.start G ρ, Log.start G)
/-- The same with `H'` as a random oracle of its own. -/
def simulated {α : Type} (pk : Online.Key) (B : G.Caller ρ W α) : Inner (Γ := Γ) ρ W α := aside G.uniform (G.through ρ W C pk B)
/-- The forger against the ideal engine. -/
def toValues (B : G.Forger ρ W) : Protocol.Forger W Γ ρ := fun pk => G.simulated ρ W C pk (B pk)
variable {G} in
/-- A program against the ideal engine, under the key `s`. -/
def onValues (C : Finset (Fin Γ.N)) (cap : ℕ) {α : Type} (a : Rho × Mat) (s : Pair) (B : Inner (Γ := Γ) ρ W α) : W.Prog (Ends α) :=
  (fun y => (y.1, y.2.signed, y.2.given)) <$> B.serve (Protocol.host Γ ρ C cap (fun y => call y) W.hash (a, image a.2 s)
    (trueValues Γ.N ρ Γ.σ a.2 s)) (Protocol.State.start (Held.empty ρ))
end Reduction

/-! ## The bound -/

/-- The counts of a program: calls of `H'`, starts and replies (each makes one call at most), offers, tests of Verdict, and
tests of approvals. -/
structure Counts where (hashes steps offers tests approvals : ℕ)
/-- The program keeps to the counts. -/
def Counts.Bound (n : Counts) {W : World} {α : Type} (B : G.Caller ρ W α) : Prop :=
  B.Calls (fun | .inl (.inr _) => true | _ => false) n.hashes ∧
  B.Calls (fun | .inr (.start ..) | .inr (.reply ..) => true | _ => false) n.steps ∧
  B.Calls (fun | .inr (.offer _) => true | _ => false) n.offers ∧
  B.Calls (fun | .inr (.reply _ _ _ (some _)) => true | _ => false) n.tests ∧
  B.Calls (fun | .inr (.approved ..) => true | _ => false) n.approvals
variable (G)
/-- All calls of `H'`. -/
def Counts.calls (n : Counts) : ℕ := n.hashes + n.steps
/-- `Q_h`: the calls, the digests in a call that a party could make, and the digests of offers. -/
def all (n : Counts) : ℕ := (2 + 2 * G.most) * n.calls + n.offers
/-- `ε_call`. No check folds modulo `q`, so 2 stands for 14 there. -/
def perCall : ℝ := 14 / Fintype.card (G.K .two) + 14 / Fintype.card (G.K .short) + 2 / Fintype.card (G.K .long)
/-- The terms of `ε_run` that runs cost, and the term for approvals, for a number `k` of values that no ring of Verdict falls below. -/
def bound (n : Counts) (k : ℕ) : ℝ :=
  3 * (G.all n : ℝ) ^ 2 / Fintype.card G.Dg + n.tests / k + n.calls * G.perCall + n.approvals / Fintype.card G.Mac
/-- The profile and the engine are valid, `C⁺` holds `C`, and Verdict keeps `k` or more values in each ring. -/
structure Fits (C : Finset G.H) (k : ℕ) : Prop where
  profile : Γ.Valid
  engine : G.Valid
  corrupt : C ⊆ G.plus.1
  size : 0 < k ∧ ∀ c, k ≤ Fintype.card (G.Vd c)
end Engine
open Engine

/-! ## The claims -/

/-- **Theorem 2 on runs, for this signer and parties that hold all sharings.** For every function in place of the hash and of ExpandA,
every key and every program with counted calls, and under `Fits`, the parties on slots and the simulator over the ideal engine give the result, the signed
messages and the released pairs within `bound`. -/
def Realizes : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (cap k : ℕ) (a : Rho × Mat) (s : Pair) (α : Type) (B : G.Caller ρ (.plain H expandA) α) (n : Counts), G.Fits C k → n.Bound B →
  let W : World := .plain H expandA
  statDist (W.env.law (G.onShares ρ W C cap a s B)) (W.env.law (onValues ρ W C cap a s (G.simulated ρ W C (a, image a.2 s) B))) ≤
    G.bound n k
/-- **The game on slots reduces to the game over the ideal engine,** in the ordinary and in the strong form. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (cap k : ℕ) (strong : Bool) (B : G.Forger ρ (.plain H expandA)) (n : Counts), G.Fits C k → (∀ pk, n.Bound (B pk)) →
  let W : World := .plain H expandA
  W.Pr (G.game ρ W C cap strong B) ≤ W.Pr (Protocol.game W Γ ρ C cap strong (G.toValues ρ W C B)) + G.bound n k
/-- **Unforgeability on slots.** A forger that corrupts at most `f` holders and the coordinator, while `Q` attempts go on, gives a
forger of the stock signer with `L + 1` passes. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (Q L k : ℕ) (B : G.Forger ρ (.plain H expandA)) (n : Counts), G.Fits C k → (∀ pk, n.Bound (B pk)) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (Protocol.toOnline W Γ ρ C Q (G.toValues ρ W C B))
  W.Pr (G.game ρ W C Q false B) ≤ G.bound n k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (G.game ρ W C Q true B) ≤ G.bound n k + S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)
/-- With the simulator, a program makes at most as many calls of `H'` as it and the parties make. -/
def OracleCalls : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (pk : Online.Key) (α : Type) (B : G.Caller ρ (.plain H expandA) α) (n : Counts), n.Bound B →
  (G.through ρ _ C pk B).Calls Sum.isRight n.calls
/-- Let one hash value cost one call, and let a program make at most `h` calls to the world and `n` asks, with no run on more than `k`
attempts. With the simulator it makes at most `h + n (2 + 2k)` calls and `n (2 + k)` asks to the ideal engine, as `Approvals.HashesOnline`
takes them. -/
def Costs : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (h n k : ℕ) (B : G.Forger ρ W) pk,
  (∀ x, (W.hash x).Calls (fun _ => true) 1) → (B pk).Calls (fun | .inl (.inl _) => true | _ => false) h → (B pk).Calls Sum.isRight n →
  (B pk).Calls (fun | .inr (.start _ r _) => k < r.attempts.length | _ => false) 0 →
  Approvals.Budget (Approvals.long k) (G.toValues ρ W C B pk) (h + n * (2 + 2 * k)) (n * (2 + k))
/-- **What a run reads.** On each view to which a party's steps lead from the first view of a request, its message and its own values of
Verdict read only the sharings that the first view needs. -/
def ReadsHeld : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (k : ℕ) (a : Rho × Mat) (s : Pair)
    (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg) (u : G.Sight) (w w' : G.Wires) (z : G.Streams) (j : G.H), G.Fits C k →
  r.attempts.length ≤ G.most → r.attempts.Nodup → r.gates ≠ [] →
  let t := image a.2 s
  Relation.ReflTransGen (fun u v : G.Sight => ∃ e ch y, u.Goes t ∧ u.keep t e = e ∧ ¬ u.Stops t y.2 ∧ v = u.next t e ch y ∧
    Protocol.challenges Γ (LowerBounds.Exact.fixedHash H) (a, t) u.req (u.view ++ [u.said t e]) = pure ch) (m.first r l g) u →
  (∀ c x n, (m.first r l g).Needs c x n → w c x n = w' c x n) →
  message a.2 t w z u j = message a.2 t w' z u j ∧ toward a.2 t w z u j j = toward a.2 t w' z u j j
/-- The forger of the stock signer asks for at most one signature for each attempt that goes on. -/
def Asks : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (Q L : ℕ) (B : G.Forger ρ W) pk,
  (Online.toStock W Γ.setting L (Protocol.toOnline W Γ ρ C Q (G.toValues ρ W C B)) pk).Calls Sum.isRight Q
end ExactSeeds.SlotRuns
