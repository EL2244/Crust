import Ml87.Glaze.Game.Statement.Controls
-- A copy of `Glaze.Game.Statement.Untested` at the constants of ML-DSA-87.
/-! # Glaze over the ideal check: the tests on scores are needed

A party answers only if the sum of the scores lies in the window and the other members have proved their scores. Here each test is dropped in
turn. A network with `T - 1` corrupt parties then makes the one honest party answer whatever its score is (`Probe`). The network needs a set with a single
honest signer, so the claims that run it speak of the eight rows with `T' = T`, and of a set that reads the row `ρ` of the key (`Probe.Fits`). A set of more than `T` signers has several honest members, and no network
for it is given. `Answers`, `Differs` and the four claims on moments hold on all twelve rows.

* `Probes` and `Answers`: an answer less the parts that the network holds is `y₁ + c s₁`, for a nonce that no window has rejected. It fails to come only
  if steering is void, an honest entry is long or the honest proof fails.
* `Unrejected`, `MeanShows`, `MomentExceeds` and `PriceExceeded`: the moment of such a nonce against the simulated one passes the price of a release.
* `VariedShow` and `KeyShown`: least squares on the answers gives `s₁`, and `t` then fixes `s₂` modulo `q`.
* `ReuseShows`, `Differs` and `ReuseFinds`: with both tests kept, one block that serves twice gives `s₁` with `0.18 e^(-Λ)` times the chance of two
  different challenges, which is about `steers²`.

`KeyShown` reads the share of admissible challenges through `steers`. The proved share of one in 3,401 makes `2⁴⁶` pools enough (`SteersOften`), where the cap on
answers is `2⁶⁴`. At the measured share of 0.198 the claim holds from `2⁴¹` pools on. With all rules kept, scheme and model are those of `ToKeyOnly` (`AllKept`).
`Statement/Tested` runs this network against them. The harm here is recovery of `s₁`, and `Statement/Forging` turns it into a forgery.
The four claims on moments name no game and hold of a nonce before any test. -/
noncomputable section
namespace Glaze.Game.Untested
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
open scoped Matrix
variable {Γ : Setting}

/-! ## The changed schemes -/
/-- The rules that a party keeps: the window at Prove, the proofs of the others at Answer, and the single use of a block. -/
structure Duties where (window proofs once : Prop)
variable (κ : Duties)
/-- `control`, where Prove tests the window only if this rule is kept, and Reveal takes a used block again if single use is not kept.
The block then counts as committed under the commitment that the input names, also if Reveal refuses. The printed network names the true one. -/
def Duties.control (k : Public) (i : Party Γ.ρ) (run : ℕ) : Command (types Γ) ⊕ In Γ → Ledger Γ → Code Γ (Said Γ × Ledger Γ)
  | .inr (.prove id b n os), l => match l.pools id with
    | some p => match p.stage b with
      | .scored ct picks o => match picks n with
        | some c => if os i = o n ∧ (κ.window → (Γ.row #p.set).InWindow (∑ j ∈ p.set, os j)) then do
            if ← op (.prove id (number b n) ct c (o n)) then pure (.proved ct n (o n), l.staged id p b (.proved ct n c os))
            else pure (.refused, l.staged id p b .used)
          else pure (.refused, l.staged id p b .used)
        | none => pure (.refused, l.staged id p b .used)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.reveal id b cms sums), l => Game.control k i run (.inr (.reveal id b cms sums)) <| (l.pools id).elim l fun p =>
      if ¬ κ.once ∧ p.stage b = .used then l.staged id p b (.committed (cms i)) else l
  | x, l => Game.control k i run x l
/-- `operate`, where a proof counts as given if the rule on proofs is not kept. -/
def Duties.operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → Vault Γ → Calls Γ (x.Ans × Vault Γ)
  | .check id x, s => if κ.proofs then Game.operate k i (.check id x) s else pure (true, s)
  | x, s => Game.operate k i x s
abbrev Duties.scheme (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) := { Game.scheme Γ with
  step i run x _ s := (fun r => ((r.1.1, []), s.1, r.1.2, r.2)) <$> (κ.control s.1 i run x s.2.1).serve (κ.operate s.1 i) s.2.2 }
/-- The caps of `model`. -/
def Duties.model (Γ : Setting) (Qa Qs : ℕ) : Model (κ.scheme Γ) := { Model.static fun c => c.T - 1 with
  allows w := (Game.model Γ Qa Qs).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
/-- **With all rules kept, these are `scheme` and `model`.** -/
def AllKept : Prop := ∀ Γ, Duties.scheme ⟨True, True, True⟩ Γ = scheme Γ ∧
  ∀ Qa Qs, HEq (Duties.model ⟨True, True, True⟩ Γ Qa Qs) (model Γ Qa Qs)

/-! ## The network -/
/-- The signer set with its honest member `i` and a corrupt member `j`, a message, the names of pools of one block, and the attempt that is used. -/
structure Probe (Γ : Setting) where (S : Finset (Party Γ.ρ)) (i j : Party Γ.ρ) (M : Bytes) (ids : List B32) (n : Fin Γ.ρ.K)
/-- A challenge, and a response less its known parts. -/
abbrev Heard := Chal × Response
namespace Probe
variable (P : Probe Γ)
/-- The corrupt parties. -/
def C : Finset (Party Γ.ρ) := P.S.erase P.i
/-- The set may sign, the names differ, and the pools lie within the caps. The row of the set is `ρ`, and it has `T' = T`, so the set has `T - 1` corrupt members, as many as the model bears. -/
def Fits (Qa Qs : ℕ) : Prop := #P.S = Γ.ρ.T' ∧ Γ.Δ.listed P.S ∧ P.i ∈ P.S ∧ P.j ∈ P.C ∧ P.ids.Nodup ∧
  P.ids.length * Γ.ρ.K ≤ Qa ∧ P.ids.length ≤ Qs ∧ Γ.ρ.T' = Γ.ρ.T ∧ Γ.row #P.S = Γ.ρ
abbrev Net (Γ : Setting) := OptionT (Prog (Move (κ.scheme Γ)) Move.Reply)
variable {κ} in
/-- One move of the game, which gives up if the move is refused. -/
def move {α : Type} (x : Move (κ.scheme Γ)) (read : x.Reply → Option α) : Net κ Γ α := .mk (read <$> call x)
variable {κ} in
/-- A step of the honest member, a call of the check, and a call of a typed oracle. -/
def step {α : Type} (x : In Γ) (read : Said Γ → Option α) : Net κ Γ α := move (.step P.i 0 (.inr x)) (·.bind (read ·.1))
def desk (l : Option (Party Γ.ρ)) (x : Ask Γ) : Net κ Γ x.Ans := move (.ideal l x) (·)
def oracle (z : Ora Γ) : Net κ Γ z.Ans := move (.oracle (.inr z)) some
variable (pub : Public × Pair) (st : Captured (κ.scheme Γ)) (mu : Bytes) (id : B32)
/-- A pool of one block, up to Commit. The cheaters enter zeros. -/
def prepare : Net κ Γ (Dig × Block Γ (Pad 11)) := do
  P.step (.join id P.S 1) fun | .done => some () | _ => none
  let _ ← forMembers P.C () fun l => do let _ ← desk κ l (.join id P.S 1); desk κ l (.enter id fun _ => some ⟨0, 0, 0, 0⟩)
  desk κ none (.toss id); P.step (.ready id) fun _ => some ()
  P.step (.commit id 0) fun | .commit cm padded => some (cm, padded) | _ => none
/-- Reveal to Answer, where the cheaters add the cells `δ` and no nonce. They prove the score `-B²/2`. Unless the network is `truthful`, `j` names the score
that takes the sum to the start of the window. By default it lies if proofs are not checked. -/
def hear (δ : Pad 11) (cm : Dig × Block Γ (Pad 11)) (truthful : Prop := κ.proofs) : Net κ Γ Heard := do
  let a := number 0 P.n
  let cms ← forMembers P.C cm.1 fun l => oracle κ (.padCommit id l 0 0)
  let pads ← forMembers P.C 0 fun l => each _ fun n => oracle κ (.cellPad id l 0 0 n)
  let sd ← P.step (.reveal id 0 cms fun n => cm.2 n + ∑ l, pads l n + δ) fun | .seed sd => some sd | _ => none
  let o ← P.step (.score id 0 (update 0 P.i sd)) fun | .scores o => some o | _ => none
  let pad ← oracle κ (.cellPad id P.i 0 sd P.n)
  let p ← (← steered (Γ.rules #P.S) (fun x => move (.oracle (.inl x)) some) pub.1 mu (cm.2 P.n - pad + δ)).getM
  let os ← forMembers P.C (o P.n) fun l => (·.getD 0 - (Γ.ρ.half : Score)) <$> desk κ l (.share id a)
  let os := if truthful then os else update os P.j (os P.j + Γ.ρ.start - ∑ l ∈ P.S, os l)
  let ct ← P.step (.prove id 0 P.n os) fun | .proved ct .. => some ct | _ => none
  let w ← (← desk κ none (.twist id a)).getM
  let _ ← forMembers P.C false fun l => desk κ l (.prove id a ct p.c (os l) (lowEnd (shell (w l).shift (w l).shift')))
  let z ← P.step (.answer id 0) fun | .response z => some z | _ => none
  let known ← forMembers P.C 0 fun l => do
    (·.1) <$> OptionT.mk (Rounds.obey l (operate pub.1 l (.respond id P.S a ct p.c os) (← (st l).getM).2.2))
  pure (p.c, z + ∑ l, known l - scale p.c (modq pub.2.1))
/-- One answer from a pool. -/
def ask : Net κ Γ Heard := do P.hear κ pub st mu id 0 (← P.prepare κ id)
/-- The same, where `j` names a false score under all rules. -/
def lie : Net κ Γ Heard := do P.hear κ pub st mu id 0 (← P.prepare κ id) False
/-- Two answers on one nonce, and their difference. -/
def askTwice (δ : Pad 11) : Net κ Γ Heard := do
  let cm ← P.prepare κ id
  pure ((← P.hear κ pub st mu id 0 cm) - (← P.hear κ pub st mu id δ cm))
/-- The honest member approves the message. Then the pools run in turn, and the results are listed. -/
def network (pool : Public × Pair → Captured (κ.scheme Γ) → Bytes → B32 → Net κ Γ Heard) :
    Adversary (κ.scheme Γ) (List Heard) := fun (pub, st) => do
  let _ ← call (Q := Move (κ.scheme Γ)) (.step P.i 0 (.inl (.sign ⟨holding pub.1, P.S, P.M, ()⟩)))
  let mu ← digest (fun x => call (Q := Move (κ.scheme Γ)) (.oracle (.inl x))) pub.1.pk P.M
  P.ids.filterMapM fun id => (pool pub st mu id).run

/-! ## The same draws with no messages -/
/-- One pool. No coin is drawn, and the score is read only by the proof of the honest member. -/
def bare (k : Public) (d : Deal Γ.ρ) (mu : Bytes) : (world Γ).Prog (Option Heard) := do
  let x := Γ.Δ.rest d P.S P.i
  let e ← sample (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)); let w ← sample Γ.R.twist
  let y ← sample (committed Γ.ρ k.1.2 x (e P.n) w)
  let some p ← steered (Γ.rules #P.S) (world Γ).hash k mu (cells (image k.1.2 y.2)) | pure none
  let θ ← sample (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c)
  pure (if (∀ n, (e n).1.Fits) ∧ (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ then some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none)
/-- The public key, the parts of the deal that the parties hold, and the answers. -/
def plain : (world Γ).Prog (Public × (Party Γ.ρ → Deal Γ.ρ) × List Heard) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let mu ← digest (world Γ).hash k.pk P.M
  pure (k, d.heldBy, ← P.ids.filterMapM fun _ => P.bare k d mu)
end Probe
/-- A claim for each scheme that drops one of the two tests, or both. -/
def EachDrop (claim : ∀ (κ : Duties) (Γ : Setting) (_ _ : ℕ) (_ : Probe Γ), Prop) : Prop :=
  ∀ κ Γ Qa Qs P, ¬ (κ.window ∧ κ.proofs) → Γ.ρ ∈ rows → P.Fits Qa Qs → claim κ Γ Qa Qs P
/-- **The network can be played** on each row with `T' = T` and each listed set of `T` members that reads this row, with up to `2⁶³` pools within the caps of the bound on forgery. -/
def Playable : Prop := ∀ Γ : Setting, Γ.ρ ∈ rows → Γ.ρ.T' = Γ.ρ.T → ∀ S, #S = Γ.ρ.T' → Γ.row #S = Γ.ρ → Γ.Δ.listed S → ∀ n ≤ 2 ^ 63,
  ∃ P : Probe Γ, P.S = S ∧ P.ids.length = n ∧ P.Fits (2 ^ 72) (2 ^ 64)
/-- **The honest member answers whatever its score is.** -/
def Probes : Prop := EachDrop fun κ Γ Qa Qs P => AllTables fun E =>
  E.law ((fun r => (r.2.log.pub.1, fun l => (r.2.state l).2.2.key, r.1)) <$> (κ.model Γ Qa Qs).play P.C (P.network κ (P.ask κ))) = E.law P.plain
/-- **It answers as often as steering finds a challenge**, but for `2⁻⁶⁵`, on each table and under each good key, for a set that reads the row `ρ`. With honest members and the window,
an attempt passes about `e^(-Λ)` times as often (`PassRate`). -/
def Answers : Prop := ∀ (Γ : Setting) (P : Probe Γ) r (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → #P.S = Γ.ρ.T' → Γ.row #P.S = Γ.ρ →
  Γ.Δ.listed P.S → P.i ∈ P.S → Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  (Env.fixed g).Pr (do pure ((← steered (Γ.rules #P.S) (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)) - 2⁻¹ ^ 65 ≤
    (Env.fixed g).Pr ((· ≠ none) <$> P.bare k d mu)

/-! ## One answer -/
section One
variable (ρ : Row) {R : Rotation} (A : Mat) (x : Pair) (shape : Fin 128 → ℤ) (w : Twist R) (c : Common.Vec 8 Fq → Chal)
/-- The nonce of `Probe.bare`, for the rest `x/D`. -/
def unrejected : PMF Pair := do let e ← listed shape; (·.2) <$> committed ρ A x e w
/-- `c x/D`, for a challenge that is read off the image of the nonce. -/
def shiftAt (t : Common.Vec 8 Fq) : RealPair := shifted (c t) ((ρ.D : ℝ)⁻¹ • real x)
/-- The nonce that the simulator's response stands for: a uniform image, and on its coset the weights `φ_Σ(y + c x/D)`. -/
def feigned : PMF Pair := do let t ← inside; given (around ρ.dev (-shiftAt ρ x c t)) (image A · = t)
end One
/-- A claim for each row, matrix with even cosets, rest that passes the key check, twist, and rule that reads a challenge off each image. A fixed
challenge is one such rule, as in `Test.Meets.release`. -/
def EachNonce (claim : ∀ (_ : Row) (_ : Mat) (_ : Pair) (_ : Common.Vec 8 Fq → Chal) (_ : PMF Pair), Prop) : Prop :=
  ∀ ρ ∈ rows, ∀ (R : Rotation) A x shape (w : Twist R) c, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A →
    (ρ.checked x shape).Passes 60 54.9 0.0159925 → claim ρ A x c (unrejected ρ A x shape w)
/-- **The nonce is a centred Gaussian**, up to the factor `1 + 2⁻⁶⁷`. -/
def Unrejected : Prop := EachNonce fun ρ A _ _ p => RatioLe (1 + 2⁻¹ ^ 67) p (given (around ρ.dev 0) fun y => Inside (image A y))
/-- **The mean shows `c x/D`.** In each direction `v` that is read off the image, `y₁ + c x₁/D` has the mean of `c x₁/D`, and the mean zero in the simulation.
The claim gives no lower bound on this mean, which needs `Wide` and the direction of the shift. -/
def MeanShows : Prop := EachNonce fun ρ A x c p => ∀ v : Common.Vec 8 Fq → Common.Vec 7 ℝ, (∀ t, ∑ i, v t i ^ 2 ≤ 1) →
  let along (q : PMF Pair) (f : Pair → Common.Vec 7 ℝ) (y : Pair) := (q y).toReal * ∑ i, v (image A y) i * f y i
  let shift (y : Pair) := (shiftAt ρ x c (image A y)).1
  ∃ m m' m₀, HasSum (along p fun y => (real y).1 + shift y) m ∧ HasSum (along p shift) m' ∧
    HasSum (along (feigned ρ A x c) fun y => (real y).1 + shift y) m₀ ∧ |m - m'| ≤ 2⁻¹ ^ 16 ∧ |m₀| ≤ 2⁻¹ ^ 16
/-- The moment of order `α` of challenge and first part, against the simulation. -/
def momentOf (ρ : Row) (A : Mat) (x : Pair) (c : Common.Vec 8 Fq → Chal) (p : PMF Pair) (α : ℝ) : ENNReal :=
  let shown (y : Pair) := (c (image A y), y.1)
  renyi α (p.map shown) ((feigned ρ A x c).map shown)
/-- The shift has at least the squared length `b`, in deviations of the first part. -/
def Wide (ρ : Row) (x : Pair) (c : Common.Vec 8 Fq → Chal) (b : ℝ) : Prop := ∀ t, b * ρ.dev.1 ^ 2 ≤ ∑ i, (shiftAt ρ x c t).1 i ^ 2
/-- **The moment grows with the shift.** -/
def MomentExceeds : Prop := EachNonce fun ρ A x c p => ∀ α b, 2 ≤ α → Wide ρ x c b →
  .ofReal (exp ((α - 1) * b / 4 - α / 2 ^ 65)) ≤ momentOf ρ A x c p α ∧ momentOf ρ A x c p α ≠ ⊤
/-- **The price of a release is passed.** The bound on forgery allows the moment `exp(α price)` for a release (`Test.Meets.release`). At its order 5,975 the exponent here is `2⁶⁷ b`
times as large. Each rest with `x₁ ≠ 0` has `b ≥ 2⁻⁵³`, which gives `2¹⁴`, and dealt rests have `x₁ ≠ 0` on the rows with `T' = T` (`RestPasses`). By an estimate from the deviations of the key,
`b` lies between `2⁻¹⁵` and `2⁻¹¹`, which is not shown. At the proved `b` alone, a loss of `b/4` nat for each release sums to 192 bits only after more than `2⁶²` of the `2⁶⁴` releases.
The premise `release` reads no test and stays true without one. The claim compares with this one payment, and at the caps the bound pays over 8.5 times as much for `Z`
(0.23 nat, against 0.024 to 0.027). -/
def PriceExceeded : Prop := EachNonce fun ρ A x c p => (x.1 ≠ 0 → (∀ t, c t ≠ 0) → Wide ρ x c (2⁻¹ ^ 53)) ∧
  ∀ (n : Numbers) b, n.α = 5975 → 2⁻¹ ^ 53 ≤ b → Wide ρ x c b →
    .ofReal (exp (2 ^ 67 * b * (n.α * n.price ρ.m))) ≤ momentOf ρ A x c p n.α

/-! ## Many answers -/
/-- Least squares for each of the seven polynomials, rounded to integers. -/
def leastSquares (l : List Heard) : Common.Vec 7 ℤ := fun i =>
  let C (a : Heard) := times fun k => (a.1 k : ℝ)
  round (((l.map fun a => (C a)ᵀ * C a).sum⁻¹ *ᵥ (l.map fun a => (C a)ᵀ *ᵥ fun k => (centred a.2 (finProdFinEquiv (i.divNat, k)) : ℝ)).sum) i.modNat)
/-- The challenges have the energy `2⁴⁰` at each root. The network can test this. -/
def Varied (l : List Heard) : Prop := ∀ j, 2 ^ 40 ≤ (l.map fun a => ‖value (fun k => a.1 k) j‖ ^ 2).sum
/-- The value is the first part of the dealt key. -/
def FirstPart (g : Config (κ.scheme Γ)) (s : Common.Vec 7 ℤ) : Prop := ∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ s = d.secret.1
/-- The share of admissible challenges. It is the number `fitShare` of `Statement/Signing`. -/
def admissible : ℝ := ((Common.unif Out).toOuterMeasure {o | Fit (sampleInBall o)}).toReal
/-- The chance that one of 64 independent challenges is admissible. -/
def steers : ℝ := 1 - (1 - admissible) ^ 64
/-- **Steering finds a challenge often enough**, so the premises on `n * steers` hold from `2⁴⁶`, `2⁵⁷` and `2⁶²` pools on. -/
def SteersOften : Prop := 1 / 3401 ≤ admissible ∧ 1 / 54 ≤ steers ∧ ∀ k n : ℕ, 2 ^ (k + 6) ≤ n → 2 ^ k ≤ n * steers
/-- **Varied answers give the first part of the key**, on random oracles and on each table. -/
def VariedShow : Prop := EachDrop fun κ Γ Qa Qs P => ∀ r, Γ.R.NearHaar → Γ.Δ.Sound r → Qs ≤ 2 ^ 64 → AllTables fun E =>
  (κ.model Γ Qa Qs).adv E P.C (fun l g => pure (Varied l ∧ ¬ FirstPart κ g (leastSquares l))) (P.network κ (P.ask κ)) ≤ 2⁻¹ ^ 61 + r / 2 ^ 700
/-- **The network finds the first part of the key**, in the sense of key secrecy in `Common/Threshold`. -/
def KeyShown : Prop := EachDrop fun κ Γ Qa Qs P => ∀ r, Γ.R.NearHaar → Γ.Δ.Sound r → Qs ≤ 2 ^ 64 → 2 ^ 40 ≤ P.ids.length * steers →
  let M := κ.model Γ Qa Qs
  1 - 2⁻¹ ^ 60 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart κ g)
    fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network κ (P.ask κ) x

/-! ## A block that serves twice -/
/-- Steering finds two different challenges, at a uniform sum of cells and at this sum plus `δ`. -/
def Probe.differs (P : Probe Γ) (δ : Pad 11) : (world Γ).Prog Prop := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let mu ← digest (world Γ).hash k.pk P.M; let x ← sample (Common.unif (Pad 11))
  pure (∃ p ∈ ← steered (Γ.rules #P.S) (world Γ).hash k mu x, ∃ p' ∈ ← steered (Γ.rules #P.S) (world Γ).hash k mu (x + δ), p.c ≠ p'.c)
/-- **Single use is needed.** Both tests are kept. One pool then gives `s₁` with `0.18 e^(-Λ)` times the chance of two challenges, which is zero at
`δ = 0`. As in `operate`, each score is drawn anew from the distribution of the latent given the nonce, where a party with one
latent gives two tied scores. -/
def ReuseShows : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) δ r, Γ.ρ ∈ rows → P.Fits Qa Qs → P.ids.length = 1 → Γ.R.NearHaar → Γ.Δ.Sound r →
  let κ : Duties := ⟨True, True, False⟩; let M := κ.model Γ Qa Qs
  AllTables fun E => 0.18 * exp (-(Γ.ρ.level / 1000)) * E.Pr (P.differs δ) - 2⁻¹ ^ 100 - r / 2 ^ 700 ≤
    M.adv E P.C (M.recovered fun g _ => FirstPart κ g) fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network κ (P.askTwice κ · · · · δ) x
/-- **Two picks differ**, on random oracles and for all rules of steering, if `δ` adds half the range to each cell. -/
def Differs : Prop := ∀ (Γ : Setting) (P : Probe Γ), steers ^ 2 - 2⁻¹ ^ 200 ≤ (world Γ).env.Pr (P.differs fun _ => 1024)
/-- **One block that serves twice gives the key**, with a chance that reads the start of the window and `steers` alone. -/
def ReuseFinds : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) r, Γ.ρ ∈ rows → P.Fits Qa Qs → P.ids.length = 1 → Γ.R.NearHaar → Γ.Δ.Sound r →
  let κ : Duties := ⟨True, True, False⟩; let M := κ.model Γ Qa Qs
  0.18 * exp (-(Γ.ρ.level / 1000)) * steers ^ 2 - 2⁻¹ ^ 99 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart κ g)
    fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network κ (P.askTwice κ · · · · fun _ => 1024) x

end Glaze.Game.Untested
