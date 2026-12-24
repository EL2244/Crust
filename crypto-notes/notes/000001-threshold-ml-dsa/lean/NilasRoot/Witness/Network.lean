import NilasRoot.Statement.Bounds
import Nilas.Witness.Network
/-! # Nilas under a stock root: an honest run ends in an accepted signature

`rooted` is the honest coordinator of `Nilas.Witness.Network`, played in the composed game. It makes a key with `T` honest
parties, shows their vouches to the root's approver, gets the root's signature on the certificate string and runs one session.
`Signs` fixes any hash functions and any draws with a `Quiet` session. Then the run can end on these draws with a certificate and
a signature that the verifier under the root accepts, and that the game does not count as a break. The key is that of the shares,
and `z` is the sum of the responses and the shift. The root and the identity keys are ML-DSA-65 signers, the format is the plain one, and the
run is within the premises of `NilasRoot.AtRows`. The clause for fixed functions carries the claim, and the one for random oracles follows.

**Limits.** Those of `Nilas.Witness.Network`: no rate, one key, one session and nobody corrupt. In the proof the root signs with
the nonce 0 too. No threshold root and no X.509 string is played. `Nilas.Network.Met` shows that the premises on jobs, keys and draws
can be met, by nonces that are far from typical. The proofs are in `NilasRoot.Witness.NetworkSigns`. -/
noncomputable section
namespace NilasRoot.Network
open Classical Function Common
open Nilas (Params rowParams stock)
open Nilas.Network (Job makeKey session Draws Values values Quiet Drew stockKey Identities)
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {n : ℕ} {Z₀ : Oracles}
  {Γ : SigScheme (sharedH.sum Z₀).Z (sharedH.sum Z₀).V} {holds : Γ.PK × (nilasLeaf P I n).I → Bytes → Vouched I → Prop}

variable (holds) in
/-- Nilas under a single signer. -/
abbrev join : Join := nilasUnder P I n Z₀ (.single Γ) holds
/-- A move of Nilas's game, as a call of an oracle or a move of the composed game. -/
def up (x : Nilas.Move P I) : Prog _ (Two (join holds).all.V (join holds).game.R) x.Reply :=
  if h : x.isOracle then match x, h with
    | .point z, _ => (onLeaf (Y := join holds) (place z)).via fun y => call (Sum.inl y)
  else call (R := Two (join holds).all.V (join holds).game.R) (.inr (.leaf ⟨x, h⟩))
/-- The string that the root signs for a certificate on the committee with the hash `h`. -/
def certString (h : Dig) (c : Nilas.Certificate I.Sig) : Bytes :=
  formatted certContext (List.ofFn h ++ PK.encode ⟨c.rho, 0, c.t1⟩ ++ c.terms.bytes)
/-- The network makes a key, shows its certificate to the root's approver, and then runs a session. If a step fails, it outputs
no signature. -/
def rooted [Inhabited Γ.Sig] (j : Job) : (join holds).Breaker := fun i => do
  let a := i.2.1; let L := j.list P.T i.2.2
  let failed := (⟨(), [], (default : Γ.Sig), ⟨a.2, j.now, j.ctx, j.M, []⟩⟩, ⟨L, [], 0, 0, j.terms, []⟩)
  let some (k, c) ← (makeKey j a L).via up | pure failed
  let m := certString (← up (.point (.list L))) c
  let v : Vouched I := ⟨L, c.S, c.rho, c.t1, c.terms, c.vouches⟩
  let some (some τ) ← call (R := Two (join holds).all.V (join holds).game.R) (.inr (.approve m v)) | pure failed
  let some σ ← (session j a k).via up | pure failed
  pure (⟨(), m, τ, ⟨a.2, j.now, j.ctx, j.M, [σ]⟩⟩, v)
/-- The end is no break. The one pass of the approver is for the string shown and for a certificate of the job's signers, and one
signature on the job's message is shown. The draws were the root's key `κ`, `a`, `keys` and `d`, and the key that the verifier reads
and the response are those of `x`. -/
def Served (j : Job) (κ : Γ.PK × Γ.SK) (a : Rho × Mat) (keys : List (I.PK × I.SK)) (d : Draws) (x : Values) (v : Vouched I)
    (o : Output (join holds)) (g : (join holds).game.σ) : Prop :=
  (Certified o g ∧ ¬ Forged v o g) ∧ (v.L = j.list P.T (keys.map (·.1)) ∧ v.S = j.S) ∧
  (∃ σ, o.signed = ⟨a.2, j.now, j.ctx, j.M, [σ]⟩ ∧ σ.z = x.z) ∧
  (∃ f, (join holds).read o.m = some f ∧ g.1.passes = [⟨o.m, v, f⟩] ∧ f.terms = j.terms ∧ f.key a o.signed = x.pk) ∧
  g.2.1 = κ ∧ g.2.2.1 = (a, keys) ∧ Drew j keys d g.2.2.2
/-- The program of a game, whose chance under random oracles is the advantage. -/
def run {O : Oracles} {α : Type} (G : Challenger O) (win : α → G.σ → O.Code Prop) (A : G.Adversary α) : O.Code Prop :=
  G.first >>= fun y => (A y.1).serve G.answer y.2 >>= fun r => win r.1 r.2
theorem adv_run {O : Oracles} {α : Type} (G : Challenger O) (win) (A : G.Adversary α) :
    G.adv win A = (Env.random O.ν).Pr (run G win A) := rfl
variable (holds) in
/-- Fixed functions for all oracles: `O` for `H` and Nilas's hashes, and `O₀` for the root's own. -/
def spread (O : Nilas.Oracles I.PK P.b) (O₀ : (z : Z₀.Z) → Z₀.V z) : (z : (join holds).all.Z) → (join holds).all.V z
  | .inl y => O (.h y) | .inr (.inl z) => O₀ z | .inr (.inr x) => O x.1
/-- The signer of `stockRoot`: ML-DSA-65 with at most `L₀` passes. -/
abbrev stockSigner (Z₀ : Oracles) (L₀ : ℕ) : SigScheme (sharedH.sum Z₀).Z (sharedH.sum Z₀).V :=
  (World.romWith Z₀.ν).mldsa false Stock.key L₀ 55
theorem single_stock (L₀ : ℕ) : Root.single (stockSigner Z₀ L₀) = stockRoot Z₀ L₀ := rfl
instance (L₀ : ℕ) : Inhabited (stockSigner Z₀ L₀).Sig := ⟨(⟨[], 0, fun _ => false⟩ : Sig)⟩

/-- **The network signs under the root.** At each row, for each threshold, committee and job, and each policy that accepts the job's
committee, signers and terms, the network meets the premises of `NilasRoot.AtRows`. On each choice of draws and hash functions with a
quiet session, the verifier accepts and the end is `Served` with positive chance. -/
def Signs : Prop := ∀ w ∈ ShortLived.rows, ∀ (T L L₀ n : ℕ) (Z₀ : Oracles) (j : Job)
  (holds : (stockSigner Z₀ L₀).PK × (nilasLeaf (rowParams w T) (stock L) n).I → Bytes → Vouched (stock L) → Prop),
  j.Ok T n → 0 < L → L ≤ 2 ^ 64 → 0 < L₀ → L₀ ≤ 2 ^ 64 →
  (∀ i m c, c.L = j.list T i.2.2 → c.S = j.S → c.terms = j.terms → holds i m c) →
  let Y := join holds; let A : Y.Breaker := rooted j; let q := 2 * T + 9; let N := 6 * T + 1
  (Y.Ok ∧ Y.root.toChallenger.Works true Sum.isLeft (2 * L₀ + 4) ∧
    (∀ i, (A i).Calls Sum.isLeft q ∧ (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) T ∧
      Leaves (·.1.signed.sigs.length ≤ 1) (A i)) ∧
    Nilas.calls (rowParams w T) n (q + (2 * L₀ + 4 + (1 + T * (2 * L + 4))) * (N + 1)) N 1 (2 * L + 4) ≤ 2 ^ 128 ∧ T ≤ 2 ^ 40) ∧
  ∀ (κ : (Rho × Mat) × Pair) (a : Rho × Mat) (ids : Fin n → (Rho × Mat) × Pair) (d : Draws)
    (O : Nilas.Oracles (stock L).PK (rowParams w T).b), κ.2 ∈ Stock.key.support → Identities L ids →
    (∀ i ∈ j.S, d.s i ∈ w.share.support ∧ d.y i ∈ w.nonce.support) →
    let keys := List.ofFn fun i => stockKey (ids i); let x := values j a O w.R (j.list T (keys.map (·.1))) d
    let win (o : Output Y × Vouched (stock L)) := accepted (Served j (stockKey (L := L₀) κ) a keys d x o.2) o.1
    Quiet j a w.R d x → (∀ O₀, 0 < fixed (spread holds O O₀) (run Y.game win A) True) ∧ 0 < Y.game.adv win A
/-- **Control.** If the approver's policy accepts no committee, nothing is accepted. The network gives up at the approver. -/
def NeedsApproval : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (Z₀ : Oracles)
  (Γ : SigScheme (sharedH.sum Z₀).Z (sharedH.sum Z₀).V) [Inhabited Γ.Sig] (j : Job),
  (join (P := P) (I := I) (n := n) (Γ := Γ) fun _ _ _ => False).game.adv (fun o => accepted (fun _ _ => True) o.1) (rooted j) = 0
/-- **Control.** The verifier refuses each output in which the root's signature has an empty commitment hash. -/
def TestsRoot : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n L₀ : ℕ) (Z₀ : Oracles)
  (holds : (stockSigner Z₀ L₀).PK × (nilasLeaf P I n).I → Bytes → Vouched I → Prop) (E) (o : Output (join holds)) (g),
  Sig.ct o.w = [] → Leaves Not (accepted E o g)
end NilasRoot.Network
