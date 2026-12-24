import Flurry.Statement.Rows
/-! # Witnesses and controls for the game with ideal set-up

`Sums` and `Joins` say that true sums give the right key, the right commitment and the right sum of responses, and `Signs` that
these make a signature. In the plays below the makers and the signers are one set of two. No run, here or in the budget
machine, has a signer set inside a larger set of makers, which only the algebra of `Joins` and `Signs` covers. `Honest` plays an honest coordinator against the
game's own steps, up to a signature that passes. `Lives` shows that the premises can be met, and that the history that `Forged`
reads is reached. `Controls` shows that `Sure` needs three tests. -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function

/-- On the true sum of the bodies, Finish reads the sum of the turned images, and Answer the sum of the turned values. -/
def Sums : Prop := ∀ (G : Setting) (D : Finset (Party G)) (r : Party G → ZMod 512) (pad : Party G → Cover),
  (∀ t : Party G → Vec 6 Fq, plain (∑ j ∈ D, rot (r j) (ofPlain (t j) + pad j) - ∑ j ∈ D, rot (r j) (pad j)) = ∑ j ∈ D, rot (r j) (t j)) ∧
  ∀ b ≤ 23, ∀ x : Party G → Pad b,
    lowPart b (∑ j ∈ D, rot (r j) (full (x j) + pad j) - ∑ j ∈ D, rot (r j) (pad j)) = ∑ j ∈ D, rot (r j) (x j)
/-- For true sums and equal pair keys, the responses of the parties of `S` add up to the sum of the turned nonces plus `c` times
the sum of the turned pieces. `F i` is the share of a Finish on the true sum, and a response is the one of `real`, with one mask
for each pair of parties. -/
def Joins : Prop := ∀ (G : Setting) (D S : Finset (Party G)) (s : Party G → Share) (u : Party G → Party G → Share)
  (r g : Party G → ZMod 512) (y : Party G → Share) (c : Fin 256 → ℤ) (M : Party G → Party G → Share),
  G.N < q → 0 < G.T → G.T ≤ G.N → G.T ≤ #S →
  let F (i : Party G) := (∑ j ∈ D, rot (r j) (padded G.T j (s j) (u j) i)) + ∑ j ∈ D, rot (r j) (u j i)
  let v (i j : Party G) := if j ∈ S.erase i then M (min i j) (max i j) else 0
  ∑ i ∈ S, (rot (g i) (y i) + scale c (weight S i • F i) + signed S i (v i)) =
    ∑ i ∈ S, rot (g i) (y i) + scale c (∑ j ∈ D, rot (r j) (s j))
/-- **An honest session signs.** Let the function `H` answer the hash. Take the key of a Finish on the true sum, a request on the
true sum of the nonces' bodies, and the responses of `Joins` at the challenge that Answer computes. The coordinator adds the
steering shift `X^κ`. If `z` is short and the gap (rounding error, second parts of the nonces, and `c` times the second part of
the key less its low bits) is under `γ₂`, `verify` accepts with the hints for that gap. The limit of 55 hints is no part of `verify`,
and the chance of these bounds is not stated. -/
def Signs : Prop := ∀ (G : Setting) (H : Bytes → Out) (rho : Rho) (A : Mat) (ρ : Row) (D : Finset (Party G)) (s y : Party G → Pair)
  (u M : Party G → Party G → Share) (r g : Party G → ZMod 512) (pad : Party G → Cover) (msg : Bytes) (ct : Request G),
  G.N < q → 0 < G.T → G.T ≤ G.N → G.T ≤ #ct.S → ρ.b ≤ 23 →
  let t := ∑ j ∈ D, rot (r j) (image A (s j)); let pk : PK := ⟨rho, A, high t⟩
  ct.mu = take 64 (H (take 64 (H pk.encode) ++ msg)) →
  ct.sum = ∑ j ∈ ct.S, rot (g j) (full (enc ρ.b (image A (y j))) + pad j) →
  let c' := take 48 (H (point A ρ ct g pad)); let c := sampleInBall (H c')
  let F (i : Party G) := (∑ j ∈ D, rot (r j) (padded G.T j (modq (s j).1) (u j) i)) + ∑ j ∈ D, rot (r j) (u j i)
  let v (i j : Party G) := if j ∈ ct.S.erase i then M (min i j) (max i j) else 0
  let W := dec (∑ j ∈ ct.S, rot (g j) (enc ρ.b (image A (y j))))
  let z := ∑ i ∈ ct.S, (rot (g i) (modq (y i).1) + scale c (weight ct.S i • F i) + signed ct.S i (v i)) +
    rot (ShortLived.pick ρ.R A W).val (Pi.single 0 1)
  let gap := W - ∑ j ∈ ct.S, rot (g j) (image A (y j)) + ∑ j ∈ ct.S, rot (g j) (modq (y j).2) +
    scale c (∑ j ∈ D, rot (r j) (modq (s j).2) - (t - scaleUp (high t)))
  size (centred z) < 524288 - 196 → size (centred gap) < 261888 →
  fixed (V := fun _ => Out) H (verify call pk msg ⟨c', z, makeHint gap (A.app z - scale c (scaleUp (high t)))⟩) True = 1

/-! ## An honest coordinator at 2 of 3 -/
/-- Two of three, with the third party corrupt. -/
abbrev group (P : ℕ) (π1 π2 : ℝ) (piece : PMF Pair) (row : ℕ → Row) : Setting := ⟨3, 2, 2, P, {2}, π1, π2, piece, row⟩
section
variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row} {M : Type → Type 1} [Monad M]
  (ask : (x : Call (group P π1 π2 piece row)) → M x.Value) (rho : Rho) (A : Mat)
/-- What the coordinator keeps of a key: the string to vouch for, the whole vector `t`, the digests, and for a restart of the
first party its sum of dealings and its tag. -/
structure Made (G : Setting) where (r : Vouch G) (t : Vec 6 Fq) (ds : Party G → Dig) (dealt : Share) (v : Tag)
/-- The first two parties offer, open, agree, finish and check. The coordinator sends the sums of the turned bodies and of the
turned dealings, and reads `t` off the openings. -/
def keyRun : M (Made (group P π1 π2 piece row)) := do
  let a ← ask (.offer [] 0); let b ← ask (.offer [] 1)
  let e : Opening (group P π1 π2 piece row) := ⟨[], {0, 1}, ![a.1.1, b.1.1, 0], [], []⟩
  let kid ← ask (.g (.key e)); let r := byPlace e.D (← ask (.g (.turn kid)))
  let sum := rot (r 0) a.1.2 + rot (r 1) b.1.2
  let sp := ![← ask (.open 0 e sum), ← ask (.open 1 e sum), 0]
  let t0 ← ask (.agree 0 1); let t1 ← ask (.agree 1 0)
  let dealt (i : Fin 3) := rot (r 0) (a.2 i) + rot (r 1) (b.2 i)
  let v ← ask (.finish 0 sp (dealt 0)); let _ ← ask (.finish 1 sp (dealt 1))
  ask (.check 0 fun _ => t1); ask (.check 1 fun _ => t0)
  let p0 ← ask (.g (.commit (.piece [] 0) (sp 0))); let p1 ← ask (.g (.commit (.piece [] 1) (sp 1)))
  let t := plain (sum - (rot (r 0) p0.2 + rot (r 1) p1.2))
  pure ⟨⟨e.D, kid, PK.encode ⟨rho, A, high t⟩, []⟩, t, e.ds, dealt 0, v⟩
/-- A new process of the first party enters and takes a gift from the old one. It and the second party commit, reveal on the sum
of the turned bodies and answer. The coordinator adds the responses and the steering shift, and makes the hints from public
values. A missing response, as after a challenge above the peak, is read as 0. -/
def signRun (k : Made (group P π1 π2 piece row)) (msg : Bytes) : M Sig := do
  let nu ← ask (.enter [] 0 k.r k.ds k.dealt k.v)
  let tag ← ask (.give 0 0 nu (P * 2 ^ 32)); let _ ← ask (.take 2 {0} (fun _ => P * 2 ^ 32) fun _ => tag)
  let a ← ask (.commit 2); let b ← ask (.commit 1)
  let mu ← muOf (fun y => ask (.h y)) k.r.pk msg
  let L := ![a.1, b.1, 0]
  let g := byPlace (G := group P π1 π2 piece row) {0, 1} (← ask (.g (.spin k.r.kid mu [] {0, 1} L)))
  let sum := rot (g 0) a.2 + rot (g 1) b.2
  let sd := ![← ask (.reveal 2 3 [] {0, 1} L sum msg), ← ask (.reveal 1 4 [] {0, 1} L sum msg), 0]
  let z0 ← ask (.answer 3 sd); let z1 ← ask (.answer 4 sd)
  let p0 ← ask (.g (.commit (.token k.r.kid 0) (sd 0))); let p1 ← ask (.g (.commit (.token k.r.kid 1) (sd 1)))
  let W := dec (lowPart (row 2).b (sum - (rot (g 0) p0.2 + rot (g 1) p1.2)))
  let κ : ZMod 512 := (ShortLived.pick (row 2).R A W).val
  let V := W + rot κ (ShortLived.column A)
  let ch ← challengeOf (fun y => ask (.h y)) mu (highBits V)
  let z := z0.1.getD 0 + z1.1.getD 0 + rot κ (Pi.single 0 1)
  let u := A.app z - scale ch.2 (scaleUp (high k.t))
  pure ⟨ch.1, z, makeHint (V - u) u⟩
end
/-- All values of the distribution are short. -/
def Short (χ : PMF Pair) (b1 b2 : ℕ) : Prop := ∀ x ∈ χ.support, size x.1 ≤ b1 ∧ size x.2 ≤ b2
/-- The group with the given pieces and nonces, 11 bits for a commitment, and a peak that no challenge passes. Its widths are 0, so
it meets neither `Fit` nor `Keeps`, and the specification's sampler of pieces is not `Short` at the bounds below. -/
abbrev brief (piece nonce : PMF Pair) : Setting := group 2402 0 0 piece fun _ => ⟨11, 2402, 50205, 0, 0, nonce⟩
/-- The coordinator makes a key, collects both vouches, runs one session on the message 0 and hands in its signature. -/
def honest (piece nonce : PMF Pair) : Player (brief piece nonce) (Forgery (brief piece nonce)) := fun rho A =>
  let ask (x : Call (brief piece nonce)) : OptionT (Prog _ Call.Reply) x.Value := OptionT.mk (call x)
  (·.getD ⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], [], 0, fun _ => false⟩) <$> OptionT.run do
    let k ← keyRun ask rho A; ask (.vouch 0); ask (.vouch 1)
    pure ⟨k.r, ⟨rho, A, high k.t⟩, [0], ← signRun ask A k [0]⟩
/-- The signature passes under a vouched key, and both signers bound and answered its request. -/
def Signed {G : Setting} (f : Forgery G) (ok : Prop) (m : Mem G) : Prop :=
  ok ∧ m.Backs f.r ∧ ∃ ct ∈ complete m f.r f.msg, ∀ i ∈ ct.S, (i, ct) ∈ m.answered
/-- **An honest run signs.** For any distributions of short pieces and nonces, the game's own steps give a signature that passes
`verify`, with certainty over the matrix, the draws and the oracles. The limit of 55 hints is no part of `verify`. The rows of the
specification are outside this claim, and no rate of success is proved for them. -/
def Honest : Prop := ∀ piece nonce, Short piece 1000 150 → Short nonce 200000 20000 → odds (honest piece nonce) Signed = 1

/-! ## Plays on the rows of the specification -/
/-- Two of three, with the third party corrupt, on the rows of the specification with the budget `B`. -/
abbrev small (B : ℕ) : Setting :=
  group 640 (ShortLived.Draw.spread [1, 7]) (ShortLived.Draw.spread [1, 3]) (ShortLived.Draw.pair [1, 7] [1, 3])
    fun D => { Rows.row true D with B := B }
variable {B : ℕ}
/-- The reserve of one signer in a set of two. -/
abbrev peak : ℕ := 640 * 2 ^ 32
/-- An adversary that stops at the first call with no reply. An Answer above the peak has a reply, which holds no response. -/
abbrev Script (B : ℕ) := OptionT (Prog (Call (small B)) Call.Reply)
def send (x : Call (small B)) : Script B x.Value := OptionT.mk (call x)
def nothing : Forgery (small B) := ⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], [], 0, fun _ => false⟩
def player (p : (Fin 32 → Fin 256) → Mat → Script B (Forgery (small B))) : Player (small B) (Forgery (small B)) :=
  fun rho A => (·.getD nothing) <$> (p rho A).run
/-- The string of the last Finish. -/
def finishedLast : Script B (Vouch (small B)) := do pure ((← send .peek).finished.headD (0, [], nothing.r, 0)).2.2.1
/-- The honest coordinator makes a key, collects both vouches and runs one session on the message 0. The output is a guess: a
signature with `z = 0` on the message 1. -/
def live := player (B := 1280) fun rho A => do
  let k ← keyRun send rho A; send (.vouch 0); send (.vouch 1)
  let _ ← signRun send A k [0]
  pure ⟨k.r, ⟨rho, A, high k.t⟩, [1], take 48 0, 0, fun _ => false⟩
/-- The key is vouched for, the entered process has spent its invitation, and both honest parties bound one request, which is
complete, and ran Answer on it. An Answer above the peak counts here, though it gives no response. -/
def Met (f : Forgery (small 1280)) (_ : Prop) (m : Mem (small 1280)) : Prop :=
  m.Backs f.r ∧ (∃ k, m.keys 2 = some k ∧ k.nu = none) ∧
  ∃ ct ∈ complete m f.r [0], ct.S = {0, 1} ∧ ∀ i ∈ ct.S, (i, ct) ∈ m.answered
/-- The setting meets the premises. The play runs to its end with certainty, and its output is a forgery with a positive
probability. -/
def Lives : Prop := (∀ B ≤ 29700, (small B).Fit (1 / 2 ^ 77) ∧ (small B).Keeps 25 6) ∧ odds live Met = 1 ∧ 0 < odds live Forged

/-! ## Controls -/
/-- The probability of `Broken` when the parties run the code `c`. -/
def breaks {G : Setting} (c : Mat → Code G (Secrets G) (Low G)) (𝒜 : Player G (Forgery G)) : ℝ := Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _)
  play (c A) A ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (reading (real A) A fun _ _ _ m _ => Broken m))
/-- With the parties' own code it is the probability in `Sure`. -/
def Same : Prop := ∀ (G : Setting) (𝒜 : Player G (Forgery G)), breaks real 𝒜 = odds 𝒜 fun _ _ s => Broken s
/-- The code with no test of the tags of Agree. -/
def noAgree (A : Mat) : Code (small B) (Secrets (small B)) (Low (small B)) :=
  { real A with take := fun m k j x tag => match x with | .agree _ => pure True | x => (real A).take m k j x tag }
/-- The code with no test of the tag for a restart. -/
def noKeep (A : Mat) : Code (small B) (Secrets (small B)) (Low (small B)) :=
  { real A with enter := fun m κ k r g sum _ => do let _ ← share m κ k r g sum; up (sample (unif Dig)) }
/-- The code with no test of the tags of gifts. -/
def noGift (A : Mat) : Code (small B) (Secrets (small B)) (Low (small B)) :=
  { real A with take := fun m k j x tag => match x with | .gift .. => pure True | x => (real A).take m k j x tag }
/-- The first party opens and finishes a key with party `j`, whose offer the adversary makes. The result is the digests, the
tag for a restart and the string. -/
def birth (j : Fin 3) : Script B ((Fin 3 → Dig) × Tag × Vouch (small B)) := do
  let a ← send (.offer [] 0); let b ← send (.g (.commit (.piece [] j) 0))
  let e : Opening (small B) := ⟨[], {0, j}, fun i => if i = 0 then a.1.1 else b.1, [], []⟩
  let sp ← send (.open 0 e 0)
  let v ← send (.finish 0 (fun i => if i = 0 then sp else 0) 0)
  pure (e.ds, v, ← finishedLast)
/-- The tag of the corrupt party for party `i`, on the key 0 that `i` holds for it. -/
def corruptTag (kid : Dig) (i : Fin 3) (x : Note) : Script B Tag := send (.g (.pair 0 (.tag kid 2 i x)))
/-- The key `κ` makes the token `τ` and reveals on the set `S`. -/
def spend (κ τ : ℕ) (S : Finset (Fin 3)) (salt : Bytes) : Script B Unit := do
  let a ← send (.commit κ); let _ ← send (.reveal κ τ salt S (fun _ => a.1) 0 [])
/-- The first party reveals under a key that the honest second party never opened. -/
def unagreed := player (B := 640) fun _ _ => do let _ ← birth 1; send (.check 0 0); spend 0 1 {0, 1} []; pure nothing
/-- The first party makes a key with the corrupt one. The second party enters it on a false tag, as if it were a maker, takes a
gift of the first beside one of the corrupt party, and reveals. -/
def entered := player (B := 640) fun _ _ => do
  let (ds, _, r) ← birth 2; let t ← corruptTag r.kid 0 (.agree 0); send (.check 0 fun _ => t)
  let nu ← send (.enter [] 1 { r with D := {1, 2} } ds 0 0)
  let t0 ← send (.give 0 1 nu peak); let t2 ← corruptTag r.kid 1 (.gift nu peak)
  let _ ← send (.take 1 {0, 2} (fun _ => peak) ![t0, 0, t2]); spend 1 2 {1, 2} []; pure nothing
/-- Beside the corrupt party, the first party spends its budget, enters anew, takes a gift that nobody gave and signs again. -/
def gifted := player (B := 640) fun _ _ => do
  let (ds, v, r) ← birth 2; let t ← corruptTag r.kid 0 (.agree 0); send (.check 0 fun _ => t); spend 0 1 {0, 2} [0]
  let _ ← send (.enter [] 0 r ds 0 v); let _ ← send (.take 2 {0} (fun _ => peak) 0); spend 2 3 {0, 2} [1]
  pure nothing
/-- With one test left out, the named adversary breaks the key with certainty. It keeps to counts at which the bound of
`Sure` is under `2^-200`. -/
def Controls : Prop := breaks noAgree unagreed = 1 ∧ breaks noKeep entered = 1 ∧ breaks noGift gifted = 1 ∧
  (∀ 𝒜 ∈ [unagreed, entered, gifted], (∀ rho A, (𝒜 rho A).Calls Call.isHash 3) ∧ Sends 𝒜 12 4 2) ∧
  guarded (small 640) 12 4 (.of (.counted 3) (mine (small 640) 12) 3 4 2) 0 0 < 1 / 2 ^ 200
end Flurry.Wit
