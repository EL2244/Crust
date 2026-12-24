import HelpedWhiteout.Statement.Rows
import HelpedWhiteout.Statement.Sums
import HelpedWhiteout.Proof.Boxes
/-! # The plan, second part: the games between the sessions and the reductions

All games run `Sessions.step` on one family of oracles, and differ in the code, the start and the last test. -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {σ τ α : Type}

/-! ## Oracles and games -/
/-- `H`, the tables of digests and pads, and the functions of honest pairs. -/
abbrev Pt (G : Setting) := (Bytes ⊕ Cell G) ⊕ Own G
abbrev Pt.Ans : Pt G → Type := Two (Two (fun _ : Bytes => Out) Cell.Ans) Own.Ans
def Pt.law : (z : Pt G) → PMF (Pt.Ans z) := laws (laws (fun _ => unif Out) Cell.law) Own.law
abbrev On (G : Setting) := Prog (Pt G) Pt.Ans
abbrev CodeOn (G : Setting) (σ : Type) := Code G σ (Pt.Ans (G := G))
def onH (y : Bytes) : On G Out := call (Sum.inl (Sum.inl y))
def onCell (x : Cell G) : On G x.Ans := call (Sum.inl (Sum.inr x))
def onPad (x : Label G) (d : Dig) : On G (Pad G.b) := call (Sum.inr (Sum.inr (x, d)))
def onCom (cells : Label G × Seed → Option (Dig × Pad G.b)) (x : Label G) (sd : Seed) : On G (Dig × Pad G.b) :=
  (cells (x, sd)).elim (do let d : Dig ← call (Sum.inr (Sum.inl (x, sd))); pure (d, ← onPad x d)) pure
/-- A game from a start that draws what the caller gets and a secret, a code with its first state, and a last test. -/
def gameOf (start : PMF (Given G × τ)) (c : Given G → τ → CodeOn G σ) (s₀ : σ)
    (E : (f : Output w) → Prop → (Fin f.n → Read) → Given G → Log G → σ → Prop) : Game (Given G) (Call.Reply (G := G)) (Output w) :=
  .on (σ := (Given G × τ) × Log G × σ) Pt.law ((fun x => (x.1, x, .empty, s₀)) <$> sample start)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> step (c s.1.1 s.1.2) x s.2)
    fun f s => (fun r => decide (E f r.1 r.2 s.1.1 s.2.1 s.2.2)) <$> verified ((c s.1.1 s.1.2).h · s.2.2) (.of s.1.1.a s.1.1.t) f
/-- The dealer, whose secret is the list of all shares. -/
def dealt : PMF (Given G × (Party G → Share G)) := do
  let a ← unif (Rho × Mat); let s ← G.key; let F := shares (modp s.1) (← unif _)
  pure (⟨a, image a.2 s, fun i => if i ∈ G.C then F i else 0⟩, F)
/-- The key from the distribution `key`, beside uniform shares of corrupt parties. -/
def keyed (key : PMF Pair) : PMF (Given G × Pair) := do
  let a ← unif (Rho × Mat); let s ← key; let v ← unif (Party G → Share G)
  pure (⟨a, image a.2 s, fun i => if i ∈ G.C then v i else 0⟩, s)

/-! ## Openings drawn late -/
/-- The state of the box of commitments, without distributions and maps: `shut` has the digests that are not shown. Beside it, the nonce
of each shown token; the Answers that gave a response, with their labels; value less shown value, the sum of shown values and the sum of
nonces at each place. -/
structure Mid (G : Setting) where
  (shut : Label G → Option Dig) (known : Label G → Option (Dig × Pad G.b)) (seen : List (Label G × Dig))
  (cells : Label G × Seed → Option (Dig × Pad G.b)) (lost : Prop) (y : Label G → Pair)
  (said : List (Place × Party G × Request G × Bytes)) (owed shown : Place → Share G) (sum : Place → Pair)
def Mid.empty : Mid G := ⟨fun _ => none, fun _ => none, [], fun _ => none, False, 0, [], 0, 0, 0⟩
/-- A party's own call at an opening, with the tests of `Sealed.Late.looked`. -/
def look (x : Label G) (sd : Seed) : StateT (Mid G) (On G) (Dig × Pad G.b) := fun K => (fun v => (v, { K with
  seen := (x, v.1) :: K.seen, lost := K.lost ∨ K.shut x = some v.1 ∨ ∃ e ∈ K.known x, e.1 = v.1 ∧ e.2 ≠ v.2 })) <$> onCom K.cells x sd
def looked (A : Mat) (β : Shape G) (rq : Request G) (sd : Party G → Seed) : StateT (Mid G) (On G) (Option (Bytes × Challenge)) :=
  challenged A (fun y K => (·, K) <$> onH y) look β.S rq sd
def shutting (x : Label G) : StateT (Mid G) (On G) (Dig × Pad G.b) := fun K => (fun v : Dig × Pad G.b =>
  (v, { K with shut := update K.shut x (some v.1), lost := K.lost ∨ (x, v.1) ∈ K.seen })) <$> sample (unif _)
/-- The nonce is drawn from `piece` when the opening is shown. -/
def showing (A : Mat) (piece : PMF Pair) (i : Party G) (rq : Request G) (sent : Dig × Pad G.b) : StateT (Mid G) (On G) Seed := fun K => do
  let y ← sample piece; let sd ← sample (unif Seed); let x := (rq.rid, rq.k, i); let π := (rq.rid, rq.k)
  let v := (sent.1, sent.2 - enc G.b (image A y))
  pure (sd, { K with
    shut := update K.shut x none, known := update K.known x (some v), cells := update K.cells (x, sd) (some v)
    y := update K.y x y, sum := update K.sum π (K.sum π + y) })
/-- Tokens are uniform, and nonces and openings are drawn when they are shown. -/
def veiled (i₀ : Given G) (F : Party G → Share G) : CodeOn G (Mid G) where
  h y _ := onH y
  com x sd K := onCom K.cells x sd
  lend j β k K := (·, K) <$> lent i₀.a.2 onCell (β.rid, k, j) (β.S \ G.C)
  commit := shutting
  bind _ i _ := showing i₀.a.2 G.piece i
  answer i β rq sd K₀ := do
    let (o, K) ← (looked i₀.a.2 β rq sd).run K₀
    let some (ct, c) := o | pure (none, K)
    if G.Peak c then
      let u ← handsIn onCell ((β.M \ β.S) \ G.C) (β.S \ G.C) i rq ct
      pure (some (ct, c, modp (K.y (rq.rid, rq.k, i)).1 + scale c (lagrange β.S i • F i) + u), K)
    else pure (some (ct, c, 0), K)

/-! ## Corrections and responses -/
/-- A helper shows the image of `y` and a uniform correction. -/
def lending (A : Mat) (piece : Label G → On G Pair) (j : Party G) (β : Shape G) (k : ℕ) : StateT (Mid G) (On G) (Pad G.b × Share G) :=
  fun K => do
    let y ← piece (β.rid, k, j); let δ ← sample (unif (Share G)); let π := (β.rid, k)
    pure ((enc G.b (image A y), δ), { K with
      owed := update K.owed π (K.owed π + modp y.1 - δ), shown := update K.shown π (K.shown π + δ), sum := update K.sum π (K.sum π + y) })
/-- A response is uniform, but for the last one under one request and `c~`, which is `last`. `x` is the part without pads and masks. -/
def settling (A : Mat) (x last : Challenge → Mid G → Share G) (i : Party G) (β : Shape G) (rq : Request G) (sd : Party G → Seed) :
    StateT (Mid G) (On G) (Answer G) := fun K₀ => do
  let (o, K) ← (looked A β rq sd).run K₀
  let some (ct, c) := o | pure (none, K)
  let π := (rq.rid, rq.k)
  if ¬ G.Peak c then pure (some (ct, c, 0), K) else
    let z ← (if ∀ j ∈ (β.S \ G.C).erase i, (π, j, rq, ct) ∈ K.said then pure (last c K) else sample (unif (Share G)) : On G _)
    pure (some (ct, c, z), { K with
      said := (π, i, rq, ct) :: K.said, owed := update K.owed π (K.owed π + x c K - z), shown := update K.shown π (K.shown π + z) })
def cellPiece (x : Label G) : On G Pair := G.draw <$> onCell (.piece x)
/-- The ideal box of sums in place of pads and masks. -/
def summed (i₀ : Given G) (F : Party G → Share G) : CodeOn G (Mid G) := { veiled i₀ F with
  lend := lending i₀.a.2 cellPiece
  answer := fun i β rq =>
    let x (c : Challenge) (K : Mid G) := modp (K.y (rq.rid, rq.k, i)).1 + scale c (lagrange β.S i • F i)
    settling i₀.a.2 x (fun c K => x c K + K.owed (rq.rid, rq.k)) i β rq }
/-- The weighted shares of the corrupt signers. -/
def theirs (i₀ : Given G) (β : Shape G) : Share G := ∑ j ∈ β.S ∩ G.C, lagrange β.S j • i₀.share j
/-- The last response reads the key and the sum of all nonces of its place. Helpers draw by `lend` and signers from `piece`. -/
def totalled (lend : Label G → On G Pair) (piece : PMF Pair) (i₀ : Given G) (s : Pair) : CodeOn G (Mid G) := { veiled i₀ 0 with
  lend := lending i₀.a.2 lend
  bind := fun _ i _ => showing i₀.a.2 piece i
  answer := fun i β rq => settling i₀.a.2 0 (fun c K =>
    modp (Flurry.scale₂ c s + K.sum (rq.rid, rq.k)).1 - scale c (theirs i₀ β) - K.shown (rq.rid, rq.k)) i β rq }
def Setting.gauss (G : Setting) : PMF Pair := gauss₂ G.σ1 G.σ2
/-- A win on a run that is not lost. -/
def unlost (f : Output w) (ok : Prop) (x : Fin f.n → Read) (_ : Given G) (L : Log G) (K : Mid G) : Prop := Wins f ok x L ∧ ¬ K.lost
def veiledGame (G : Setting) (w : ℕ) := gameOf (G := G) (w := w) dealt veiled .empty unlost
def summedGame (G : Setting) (w : ℕ) := gameOf (G := G) (w := w) dealt summed .empty unlost
def sampledGame (G : Setting) (w : ℕ) := gameOf (G := G) (w := w) (keyed G.key) (totalled cellPiece G.piece) .empty unlost
def gaussGame (G : Setting) (w : ℕ) :=
  gameOf (G := G) (w := w) (keyed (gauss₂ G.π1 G.π2)) (totalled (fun _ => sample (Setting.gauss G)) (Setting.gauss G)) .empty unlost

/-! ## The challenge at the last binding -/
def aheadH (new : Bool) (y : Bytes) (K : Kept G) : On G Out := if new then (K.set y).elim (onH y) pure else onH y
/-- The simulator's code on true nonces, whose sums it keeps. The last binder finds the point, the challenge and the hint ahead. If `new`
holds, it draws the value of `H` at the point and sets it. -/
def ahead (new : Bool) (i₀ : Given G) (s : Pair) : CodeOn G (Kept G × (Place → Pair)) where
  h y K := aheadH new y K.1
  com x sd K := onCom K.1.cells x sd
  lend _ β k := fun (K, Y) => do
    let y ← sample (Setting.gauss G); let δ ← sample (unif (Share G)); let π := (β.rid, k)
    pure ((enc G.b (image i₀.a.2 y), δ), { K with
      early := update K.early π (K.early π + image i₀.a.2 y), shown := update K.shown π (K.shown π + δ) }, update Y π (Y π + y))
  commit _ K := (·, K) <$> sample (unif _)
  bind L i β rq sent := fun (K, Y) => do
    let sd ← sample (unif Seed); let π := (rq.rid, rq.k); let x := (rq.rid, rq.k, i)
    if ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound then
      let pad ← row β.S fun j => if j ∈ G.C then onPad (rq.rid, rq.k, j) (rq.L j) else pure (K.pad (rq.rid, rq.k, j))
      let y ← sample (Setting.gauss G); let K' := K.write x sd sent (image i₀.a.2 y)
      let pt := rq.rest.1 ++ w1Encode (w1Of i₀.a.2 β.S rq (update pad i (K'.pad x)))
      let out ← (if new then sample (unif Out) else onH pt : On G Out)
      let c := clip (G := G) (sampleInBall (← onH (take 48 out)))
      pure (sd, { K' with set := update K.set pt out, hint := update K.hint rq (some (c, modp (Flurry.scale₂ c s + (y + Y π)).1)) }, update Y π 0)
    else
      let y ← sample (Setting.gauss G)
      pure (sd, { K.write x sd sent (image i₀.a.2 y) with early := update K.early π (K.early π + image i₀.a.2 y) }, update Y π (Y π + y))
  answer i β rq sd := fun (K, Y) => do
    let some (ct, c) ← challenged i₀.a.2 (aheadH new · K) (onCom K.cells) β.S rq sd | pure (none, K, Y)
    let π := (rq.rid, rq.k)
    if ¬ G.Peak c then pure (some (ct, c, 0), K, Y)
    else if ∀ j ∈ (β.S \ G.C).erase i, (j, rq) ∈ K.said then
      pure (some (ct, c, (K.hint rq).elim 0 (·.2) - scale c (theirs i₀ β) - K.shown π), K, Y)
    else
      let z ← sample (unif (Share G))
      pure (some (ct, c, z), { K with shown := update K.shown π (K.shown π + z), said := (i, rq) :: K.said }, Y)
/-- The charges of all hints stay within the limit. -/
def Kept.Spent (K : Kept G) : Prop := ∀ (j : Fin 128) (F : Finset (Request G)),
  ∑ rq ∈ F, (K.hint rq).elim 0 (fun h => if h.1 = 0 then 0 else ShortLived.charge h.1 j) ≤ G.board.cap
def unset (f : Output w) (ok : Prop) (x : Fin f.n → Read) (_ : Given G) (_ : Log G) (K : Kept G × (Place → Pair)) : Prop :=
  ok ∧ (∃ i, K.1.set ((x i).1 ++ w1Encode (x i).2.1) = none) ∧ K.1.Spent
def aheadGame (G : Setting) (w : ℕ) (new : Bool) := gameOf (G := G) (w := w) (keyed (gauss₂ G.π1 G.π2)) (ahead new) (.empty, 0) unset

/-! ## The steps -/
namespace Plan
/-- Modules Veil. -/
def Veils : Prop := ∀ (G : Setting), 1 ≤ G.b → ∀ (w n : ℕ) (B : Caller G w) (v : Gains), Sends Call.isAsk B n → v.Bounds Call.isAsk B →
  let k := mine G n w; let μ : ℝ := n / 2 ^ 384
  let root := √((veiledGame G w).chance B + v.hideE 1 k μ + v.factor 1 k (2 ^ 512) + (k + 1) * n / 2 ^ 512) + v.hideX 1 k μ
  (game G w).chance B ≤ v.collide 1 k (1 / 2 ^ 512) + n ^ 2 / 2 ^ 385 + root ^ 2 ∧ 0 ≤ root
/-- Modules Mask. -/
def Masks : Prop := ∀ (G : Setting), #G.C < G.T → ∀ (w : ℕ) (B : Caller G w), (veiledGame G w).chance B ≤ (summedGame G w).chance B
/-- Modules Total. -/
def Totals : Prop := ∀ (G : Setting), #G.C < G.T → G.N < G.p → ∀ (w : ℕ) (B : Caller G w),
  (summedGame G w).chance B ≤ (sampledGame G w).chance B
/-- Modules Law. -/
def Laws : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (w n : ℕ) (B : Caller G w), Sends Call.isAsk B n →
  (sampledGame G w).chance B ≤ (1 + eS) ^ (n + 1) * (gaussGame G w).chance B
/-- Modules Store. -/
def Stores : Prop := ∀ (G : Setting), #G.C < G.T → ∀ (w : ℕ) (B : Caller G w), (gaussGame G w).chance B ≤ (aheadGame G w false).chance B
/-- Modules Set. -/
def Sets : Prop := ∀ (G : Setting), #G.C < G.T → 7 ≤ G.b → 64 ≤ G.σ1 → ∀ (w n : ℕ) (B : Caller G w) (v : Gains), Sends Call.isAsk B n →
  v.Bounds Call.isAsk B → let k := mine G n w
  let root := √((aheadGame G w true).chance B + v.freshE 2 k n (1 / 2 ^ 487)) + v.freshX 2 k n (1 / 2 ^ 487)
  (aheadGame G w false).chance B ≤ 1 / 2 ^ 500 + root ^ 2 ∧ 0 ≤ root
/-- Modules Pool. -/
def Pools : Prop := ∀ (G : Setting), #G.C ≤ G.f → G.f < G.T → ∀ (w : ℕ) (B : Caller G w),
  (aheadGame G w true).chance B ≤ Nonces.chance G.row G.π1 G.π2 (player won B)
/-- Modules End. -/
def Ends : Prop := ∀ (G : Setting) (w : ℕ) (B : Caller G w), Nonces.ideal G.row G.π1 G.π2 (player won B) ≤ World.rom.stmsis65 (toSis B)
/-- Modules Counts. -/
def Asks : Prop := ∀ (G : Setting) (w n : ℕ) (B : Caller G w), Sends Call.isAsk B n → ∀ (α : Type) E A t,
  Law.Calls Sum.isRight (player (α := α) E B A t) n
end Plan
end HelpedWhiteout.Sessions
