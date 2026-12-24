import HelpedWhiteout.Statement.Game
import HelpedWhiteout.Statement.Nonces
/-! # The honest parties' sessions, the simulator and the reductions

This game has the secret parts of the honest parties alone. Pieces, pads and masks between honest parties come from random functions
that nobody else reads. A caller plays all the rest: ledgers, tags, and the pads and masks that corrupt parties know. The game refuses
calls that break the order of the protocol. The caller wins with signatures at more points than there are complete requests on their
`μ`, if the loads of all complete requests stay within `(m - f) B`.

`step` holds the tests and the record, and `Code` the parts that touch a secret. `real` is the parties' code, and `sim` the simulator.
It sends uniform digests and bodies, and draws an opening when it is shown. Each helper and each signer but the last to bind a request
shows an early image. The last one draws the answer of `H` first, takes a hint `c s + r`, shows the vector that fits it, and sets `H` at the
point `μ ‖ w₁`. Corrections and responses are uniform, but for the last response, which completes the sum. -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
variable {G : Setting} {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} {w : ℕ}

/-! ## The game -/
/-- `ρ`, `A`, `t` and the shares of corrupt parties. -/
structure Given (G : Setting) where (a : Rho × Mat) (t : Vec 6 Fq) (share : Party G → Share G)
inductive Call (G : Setting)
  | h (y : Bytes) | com (x : Label G) (sd : Seed) | lend (j : Party G) (β : Shape G) (k : ℕ) | commit (i : Party G) (β : Shape G) (k : ℕ)
  | bind (i : Party G) (β : Shape G) (rq : Request G) | answer (i : Party G) (β : Shape G) (k : ℕ) (sd : Party G → Seed)
/-- An Answer gives `c~`, `c` and the response without the terms that corrupt parties know, or none if an opening is false. -/
abbrev Answer (G : Setting) := Option (Bytes × Challenge × Share G)
abbrev Call.Reply : Call G → Type
  | h _ => Out | com .. => Dig × Pad G.b | lend .. => Option (Pad G.b × Share G) | commit .. => Option (Dig × Pad G.b)
  | bind .. => Option Seed | answer .. => Option (Answer G)
def Call.isAsk : Call G → Bool | h _ | com .. => true | _ => false
structure Token (G : Setting) where (sent : Dig × Pad G.b) (bound : Option (Request G)) (spent : Bool)
/-- The batches that were named, the helpers' pieces, the tokens, the requests that signers bound, and the challenges of Answers. -/
structure Log (G : Setting) where
  (shapes : List (Shape G)) (lent : List (Label G)) (token : Label G → Option (Token G))
  (bound : List (Party G × Shape G × Request G)) (charged : List (Request G × Challenge))
def Log.empty : Log G := ⟨[], [], fun _ => none, [], []⟩
/-- The batch has `m` makers and `T` or more signers among them, and no other batch has its name. -/
def Log.Fits (L : Log G) (β : Shape G) : Prop := #β.M = G.m ∧ G.T ≤ #β.S ∧ β.S ⊆ β.M ∧ ∀ β' ∈ L.shapes, β'.rid = β.rid → β' = β
def Log.put (L : Log G) (x : Label G) (t : Token G) : Log G := { L with token := update L.token x (some t) }
/-- The parts that touch a secret, with the state `σ` that holds the secrets. -/
structure Code (G : Setting) (σ : Type) (R : Q → Type) where
  (h : Bytes → σ → Prog Q R Out) (com : Label G → Seed → σ → Prog Q R (Dig × Pad G.b))
  (lend : Party G → Shape G → ℕ → StateT σ (Prog Q R) (Pad G.b × Share G))
  (commit : Label G → StateT σ (Prog Q R) (Dig × Pad G.b))
  (bind : Log G → Party G → Shape G → Request G → Dig × Pad G.b → StateT σ (Prog Q R) Seed)
  (answer : Party G → Shape G → Request G → (Party G → Seed) → StateT σ (Prog Q R) (Answer G))
/-- A helper lends once at a place, and a signer has one token there. A token binds once, after all honest helpers have lent, and
answers once. -/
def step (c : Code G σ R) : (x : Call G) → Log G × σ → Prog Q R (x.Reply × Log G × σ)
  | .h y, s => (·, s) <$> c.h y s.2
  | .com x sd, s => (·, s) <$> c.com x sd s.2
  | .lend j β k, (L, s) => if L.Fits β ∧ j ∈ (β.M \ β.S) \ G.C ∧ (β.rid, k, j) ∉ L.lent then
      (fun r => (some r.1, { L with shapes := β :: L.shapes, lent := (β.rid, k, j) :: L.lent }, r.2)) <$> (c.lend j β k).run s
    else pure (none, L, s)
  | .commit i β k, (L, s) => if L.Fits β ∧ i ∈ β.S \ G.C ∧ L.token (β.rid, k, i) = none then
      (fun r => (some r.1, { L.put (β.rid, k, i) ⟨r.1, none, false⟩ with shapes := β :: L.shapes }, r.2)) <$> (c.commit (β.rid, k, i)).run s
    else pure (none, L, s)
  | .bind i β rq, (L, s) => (L.token (rq.rid, rq.k, i)).elim (pure (none, L, s)) fun t =>
      if L.Fits β ∧ β.rid = rq.rid ∧ t.bound = none ∧ t.sent.1 = rq.L i ∧ ∀ j ∈ (β.M \ β.S) \ G.C, (rq.rid, rq.k, j) ∈ L.lent then
        (fun r => (some r.1, { L.put (rq.rid, rq.k, i) { t with bound := rq } with bound := (i, β, rq) :: L.bound }, r.2)) <$>
          (c.bind L i β rq t.sent).run s
      else pure (none, L, s)
  | .answer i β k sd, (L, s) => (L.token (β.rid, k, i)).elim (pure (none, L, s)) fun t => t.bound.elim (pure (none, L, s)) fun rq =>
      if L.Fits β ∧ ¬ t.spent then
        (fun r => (some r.1, { L.put (β.rid, k, i) { t with spent := true } with
          charged := (r.1.toList.map fun o => (rq, o.2.1)) ++ L.charged }, r.2)) <$> (c.answer i β rq sd).run s
      else pure (none, L, s)
/-- The oracles: `H`, the hash of commitments, and the functions of honest pairs. -/
inductive Point (G : Setting) | h (y : Bytes) | com (x : Label G) (sd : Seed) | cell (x : Cell G)
abbrev Point.Ans : Point G → Type | h _ => Out | com .. => Dig × Pad G.b | cell x => x.Ans
def Point.law : (x : Point G) → PMF x.Ans | h _ => unif _ | com .. => unif _ | cell x => x.law
/-- The parties' code, which keeps the nonce and the opening of each token. -/
def real (A : Mat) (share : Party G → Share G) : Code G (Label G → Share G × Seed) (Point.Ans (G := G)) where
  h y _ := call (Point.h y)
  com x sd _ := call (Point.com x sd)
  lend j β k s := (·, s) <$> lent A (fun x => call (Point.cell x)) (β.rid, k, j) (β.S \ G.C)
  commit x s := do
    let y ← sample G.piece; let sd ← sample (unif Seed); let o ← call (Point.com x sd)
    pure ((o.1, enc G.b (image A y) + o.2), update s x (modp y.1, sd))
  bind _ i _ rq _ s := pure ((s (rq.rid, rq.k, i)).2, s)
  answer i β rq sd s := (·, s) <$> do
    let some (ct, c) ← challenged A (fun y => call (Point.h y)) (fun x o => call (Point.com x o)) β.S rq sd | pure none
    if G.Peak c then
      let u ← handsIn (fun x => call (Point.cell x)) ((β.M \ β.S) \ G.C) (β.S \ G.C) i rq ct
      pure (some (ct, c, (s (rq.rid, rq.k, i)).1 + scale c (lagrange β.S i • share i) + u))
    else pure (some (ct, c, 0))
abbrev Caller (G : Setting) (w : ℕ) := Given G → Prog (Call G) Call.Reply (Output w)
/-- All honest signers of a batch have bound the request. -/
def Log.Complete (L : Log G) (rq : Request G) : Prop := ∃ β : Shape G, (β.S \ G.C).Nonempty ∧ ∀ i ∈ β.S \ G.C, (i, β, rq) ∈ L.bound
/-- At each root the loads of all complete requests stay within `(m - f) B`, as in `Book.Within`. -/
def Log.Within (L : Log G) : Prop := ∀ (j : Fin 128) (F : Finset (Request G)) (ℓ : Request G → ℕ), (∀ rq ∈ F, L.Complete rq) →
  (∀ rq, ℓ rq ≤ G.board.E) → (∀ x ∈ L.charged, ℓ x.1 ≤ G.load x.2 j) → ∑ rq ∈ F, ℓ rq ≤ G.board.cap
/-- The signatures pass at distinct points, which outnumber the complete requests on their `μ`, and the count was kept. -/
def Wins (f : Output w) (ok : Prop) (x : Fin f.n → Read) (L : Log G) : Prop :=
  ok ∧ Injective (fun i => (x i).2.1) ∧ {rq | L.Complete rq ∧ ∃ i, rq.rest.1 = (x i).1}.encard < f.n ∧ L.Within
def game (G : Setting) (w : ℕ) : Game (Given G) (Call.Reply (G := G)) (Output w) :=
  .on (σ := ((Rho × Mat) × Vec 6 Fq × (Party G → Share G)) × Log G × (Label G → Share G × Seed)) Point.law
    (do let a ← sample (unif (Rho × Mat)); let s ← sample G.key; let F := shares (modp s.1) (← sample (unif _))
        pure (⟨a, image a.2 s, fun i => if i ∈ G.C then F i else 0⟩, (a, image a.2 s, F), .empty, 0))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> step (real s.1.1.2 s.1.2.2) x s.2)
    fun f s => (fun r => decide (Wins f r.1 r.2 s.2.1)) <$> verified (fun y => call (Point.h y)) (.of s.1.1 s.1.2.1) f

/-! ## The simulator -/
/-- A place of a batch. -/
abbrev Place := Dig × ℕ
/-- The simulator's own oracles: the digest of an opening, and the pad of a digest, in each context. -/
abbrev Own (G : Setting) := Label G × Seed ⊕ Label G × Dig
abbrev Own.Ans : Own G → Type | .inl _ => Dig | .inr _ => Pad G.b
def Own.law : (z : Own G) → PMF z.Ans | .inl _ => unif _ | .inr _ => unif _
/-- What the simulator keeps: the written cells of commitments, the set points of `H`, the pad of each shown token, for each place the sum
of the early images and the sum of corrections and responses so far, for a complete request its challenge and the first part of its
hint, the signers that have answered, and whether a hint was refused. -/
structure Kept (G : Setting) where
  (cells : Label G × Seed → Option (Dig × Pad G.b)) (set : Bytes → Option Out) (pad : Label G → Pad G.b) (early : Place → Vec 6 Fq)
  (shown : Place → Share G) (hint : Request G → Option (Challenge × Share G)) (said : List (Party G × Request G)) (dead : Prop)
def Kept.empty : Kept G := ⟨fun _ => none, fun _ => none, 0, 0, 0, fun _ => none, [], False⟩
/-- The opening `sd` is shown, and fits the body that was sent to the vector `v`. -/
def Kept.write (K : Kept G) (x : Label G) (sd : Seed) (sent : Dig × Pad G.b) (v : Vec 6 Fq) : Kept G :=
  { K with cells := update K.cells (x, sd) (some (sent.1, sent.2 - enc G.b v)), pad := update K.pad x (sent.2 - enc G.b v) }
/-- Below the simulator lie `H`, the game on nonces, and its own oracles. -/
abbrev Below (G : Setting) := Two (Two (fun _ : Bytes => Out) (Nonces.Call.Reply (I := Place))) (Own.Ans (G := G))
abbrev Low (G : Setting) := Prog ((Bytes ⊕ Nonces.Call Place) ⊕ Own G) (Below G)
def lowH (y : Bytes) : Low G Out := call (Sum.inl (Sum.inl y))
def nonces (x : Nonces.Call Place) : Low G x.Reply := call (Sum.inl (Sum.inr x))
def padOf (x : Label G) (d : Dig) : Low G (Pad G.b) := call (Sum.inr (Sum.inr (x, d)))
def readH (y : Bytes) (K : Kept G) : Low G Out := (K.set y).elim (lowH y) pure
/-- A written cell, or else the digest and the pad of that digest. -/
def readCom (x : Label G) (sd : Seed) (K : Kept G) : Low G (Dig × Pad G.b) :=
  (K.cells (x, sd)).elim (do let d : Dig ← call (Sum.inr (Sum.inl (x, sd))); pure (d, ← padOf x d)) pure
/-- A challenge above the peak counts as 0. -/
def clip (c : Challenge) : Challenge := if G.Peak c then c else 0
def sim (i₀ : Given G) : Code G (Kept G) (Below G) where
  h := readH
  com := readCom
  lend _ β k K := do
    let v ← nonces (.early (β.rid, k)); let δ ← sample (unif (Share G)); let π := (β.rid, k)
    pure ((enc G.b v, δ), { K with early := update K.early π (K.early π + v), shown := update K.shown π (K.shown π + δ) })
  commit _ K := (·, K) <$> sample (unif _)
  bind L i β rq sent K := do
    let sd ← sample (unif Seed); let π := (rq.rid, rq.k); let x := (rq.rid, rq.k, i)
    if ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound then
      let pad ← row β.S fun j => if j ∈ G.C then padOf (rq.rid, rq.k, j) (rq.L j) else pure (K.pad (rq.rid, rq.k, j))
      let out ← sample (unif Out); let c := clip (G := G) (sampleInBall (← lowH (take 48 out)))
      let h ← nonces (.last π c); let z := h.getD 0
      let K' := K.write x sd sent (image i₀.a.2 z - scale c i₀.t - K.early π)
      pure (sd, { K' with
        set := update K.set (rq.rest.1 ++ w1Encode (w1Of i₀.a.2 β.S rq (update pad i (K'.pad x)))) out
        hint := update K.hint rq (some (c, modp z.1)), dead := K.dead ∨ h = none })
    else
      let v ← nonces (.early π); pure (sd, { K.write x sd sent v with early := update K.early π (K.early π + v) })
  answer i β rq sd K := do
    let some (ct, c) ← challenged i₀.a.2 (readH · K) (readCom · · K) β.S rq sd | pure (none, K)
    let π := (rq.rid, rq.k)
    if ¬ G.Peak c then pure (some (ct, c, 0), K)
    else if ∀ j ∈ (β.S \ G.C).erase i, (j, rq) ∈ K.said then
      pure (some (ct, c, (K.hint rq).elim 0 (·.2) - scale c (∑ j ∈ β.S ∩ G.C, lagrange β.S j • i₀.share j) - K.shown π), K)
    else
      let z ← sample (unif (Share G))
      pure (some (ct, c, z), { K with shown := update K.shown π (K.shown π + z), said := (i, rq) :: K.said })
/-- The simulator as a layer. It gets `A` and `t`, draws `ρ` and the shares of corrupt parties, runs the caller and the verifier, and reads
the end by `E`. -/
def simulator (E : (f : Output w) → Prop → (Fin f.n → Read) → Kept G → α) :
    Layer (Given G) (Call.Reply (G := G)) (Output w) (Mat × Vec 6 Fq) (Two (fun _ : Bytes => Out) (Nonces.Call.Reply (I := Place))) α where
  σ := Given G × Log G × Kept G
  Z := Own G
  V := Own.Ans
  ν := Own.law
  first a := do
    let rho ← sample (unif Rho); let v ← sample (unif (Party G → Share G))
    let i : Given G := ⟨(rho, a.1), a.2, fun j => if j ∈ G.C then v j else 0⟩
    pure (i, i, .empty, .empty)
  host x s := (fun r => (r.1, s.1, r.2)) <$> step (sim s.1) x s.2
  last f s := (fun r => E f r.1 r.2 s.2.2) <$> verified (readH · s.2.2) (.of s.1.a s.1.t) f

/-! ## The reductions -/
/-- The widths, the budget and the sampler of a piece, as a row of the leak machine. -/
def _root_.HelpedWhiteout.Setting.row (G : Setting) : Flurry.Row := ⟨G.b, G.B, 0, G.σ1, G.σ2, G.piece⟩
/-- The signatures pass, no hint was refused, and one of the points was not set. -/
def won (f : Output w) (ok : Prop) (x : Fin f.n → Read) (K : Kept G) : Prop :=
  ok ∧ ¬ K.dead ∧ ∃ i, K.set ((x i).1 ++ w1Encode (x i).2.1) = none
/-- A signature whose point was not set. -/
def solution (f : Output w) (_ : Prop) (x : Fin f.n → Read) (K : Kept G) : World.Target :=
  ((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0)
def player (E : (f : Output w) → Prop → (Fin f.n → Read) → Kept G → α) (B : Caller G w) : Nonces.Player Place α :=
  fun A t => (simulator E).run B (A, t)
/-- **To MLWE.** The key's vector is the sample plus an image that the reduction draws, and hints come from one noisy copy. -/
def toKey (a1 a2 : ℝ) (B : Caller G w) : World.rom.Distinguisher (Vec 6 Fq) :=
  (Nonces.machine G.row G.π1 G.π2 a1 a2).toMlwe (Nonces.deferred G.row (player won B))
/-- **To SelfTargetMSIS.** The key's vector is the target, and hints read a secret that no vector shows. -/
def toSis (B : Caller G w) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target := do
  Nonces.apart G.row (player solution B) (← sample (gauss₂ G.π1 G.π2)) a.2 t
end HelpedWhiteout.Sessions
