import Block.Statement.Wide
import Block.Statement.Claims
import Common.Threshold.Abort
/-! # A relay that delivers, and controls, with blocks

Each committee has two parties at `T = 2`, and one of them is corrupt. A printed relay plays the corrupt parties 1 and 3 and the
network. Parties 0 and 1 generate a key and may move it to parties 2 and 3. A join, a coin, a block and its attempt 0 follow.

* *Witnesses.* The resharing ends in a stored share at the honest new party whenever the key is kept and the wide masks are
  short. The new committee then delivers a signature whenever a pick exists, the test accepts and three public bounds hold.
  These events are read on the true values of the run, with no shares, MACs or board, and for all keys.
* *Controls.* Without the cover, or without the check at loading, the relay learns the response `z = y + c s₁` of an attempt
  that the rejection test rejects, where `c` is the pick on the true `W`. The ideal signer never shows such a response, since it depends on the key. Against
  the scheme itself the same relays fail.

The oracles are random. The chance that the three bounds hold is not treated, and no step from learned responses to the
key is stated. -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

/-! ## The weakened schemes -/
abbrev Resource := (ℕ → Prop) → Option ℕ → (x : Ask) → Prep × Pair → Prog Oracle Oracle.Answer (x.Ans × Prep × Pair)
/-- The parties and the board of the scheme, over another resource for preprocessing. -/
abbrev upon (Q : Caps) (R : Resource) : Scheme τ Oracle Oracle.Answer := Protocol.onBoard { protocol Q with ideal := R }
/-- The resource of the scheme, where each part that a party fetches passes through `e`. -/
def edited (Q : Caps) (e : Fetched → Fetched) : Resource
  | bad, i, .fetch sid t new, z => (fun r => (r.1.map e, r.2)) <$> (protocol Q).ideal bad i (.fetch sid t new) z
  | bad, i, .name sid t N, z => (protocol Q).ideal bad i (.name sid t N) z
  | bad, i, .join sid, z => (protocol Q).ideal bad i (.join sid) z
  | bad, i, .coin sid, z => (protocol Q).ideal bad i (.coin sid) z
/-- No cover: the shares of the cover rows are 0, so a party sends its share of `z` bare. -/
def noCover (f : Fetched) : Fetched :=
  { f with batch := (f.batch.1, f.batch.2.1, fun a => let y := f.batch.2.2 a; ((y.1.1, y.1.2.1, 0), y.2)) }
/-- No check at loading: the shares of the key rows of a batch are 0, so any returned sum passes. -/
def noLoadCheck (f : Fetched) : Fetched := { f with batch := (f.batch.1, 0, f.batch.2.2) }

/-! ## The goal -/
/-- For the sum `x` of all shares of a batch, the claim `b = 1` of attempt `a` fails its check at the value `v` that the key `s` and the
challenge `c` give. -/
def Rejects (ρ : Moulin.Row) (s : Pair) (x : BatchShare) (a : Slot) (c : Poly) : Prop :=
  let d := keyVec s - x.1.1; let v := vConst ρ c d + ∑ k, vCoef ρ c d k * (x.2.2 a).2.1 k
  (attemptClaims ρ d c 0 v .cell).check ((x.2.2 a).1.1 .cell) ≠ 0
/-- On the true values this says that the test rejects, under a row key other than 0. -/
def Meaning : Prop := ∀ s (x : Batch) a c, let y := x.tries a
  Rejects row s (x.total row) a c ↔ y.Δ.1 .cell ≠ 0 ∧
    ¬ Accepts row ((linearForm c (cross row y.x s) (gram row s) : ℤ) + y.E + y.r) y.r
/-- **The adversary learns the response of a rejected attempt** of `i₀` on `msg`. The challenge `c` is the pick on the true `W`: the
sum of all masks of `W` and the sum `dw` that `i₀` loaded. The test rejects on `c`, and `z` is the value `y + c s₁` that the ideal signer
releases only if the test accepts. -/
def learns {Q R} : Goal (upon Q R) (ℕ × Slot × Bytes × Vec 5 Fq) := fun (sid, a, msg, z) g =>
  let ((b, s), _) := g.shared
  match b.named sid, b.drawn sid with
  | some (t, N), some f =>
    let i₀ := t.lead g.log.Corrupt; let x := (f i₀).batch + ∑ i ∈ t.S.erase i₀, N.batch i + N.batch none
    match (g.state i₀).loaded sid with
    | some l => do
      let A ← call (Oracle.expandA l.hold.key.1)
      let p ← Core.pickOn call l.hold.key msg (unpack ((x.2.2 a).2.2 + l.dw a) + pubDigits A ((f i₀).pub a))
      pure (∃ q ∈ p, (∃ n h S, g.log.Started i₀ n (.sign ⟨h, S, msg, .attempt sid a⟩) ∧ g.log.Noted i₀ n (.release [])) ∧
        Rejects row s x a q.c ∧ z = ((f i₀).lifted (t.first i₀) a).1 + scale q.c (modq s.1))
    | none => pure False
  | _, _ => pure False

/-! ## The relay -/
def caps : Caps := ⟨1, 1, 1, 1⟩
def com (i : ℕ) : Committee τ := ⟨2, {i, i + 1}, 0⟩
variable {R : Resource}
/-- The relay stops when a sum that it waits for is missing. -/
abbrev Net (R : Resource) := OptionT (Prog (Move (upon caps R)) Move.Reply)
def move (x : Move (upon caps R)) : Net R x.Reply := OptionT.lift (call x)
/-- A step of party `i` in its run `n`, with the values that it lists. -/
def go (i n : ℕ) (x : Command τ ⊕ In) : Net R (Fin 21 → Fq) := do
  pure ((((← move (.step i n x)).bind (·.1)).map (·.2.2)).getD 0)
/-- All named values are 0. -/
def name (sid : ℕ) (t : Task) : Net R Unit := do let _ ← move (.ideal none (.inl (.name sid t ⟨0, 0, 0, 0, 0, 0, 0⟩)))
/-- A step, and the honest sum that it completes. -/
def round (i n : ℕ) (x : Command τ ⊕ In) (p : Place) : Net R ((Fin 21 → Fq) × Val) := do
  let l ← go i n x; let v ← move (.ideal none (.inr (.inr (.sum p.at)))); (l, ·) <$> OptionT.mk (pure v.join)
/-- Party `i` may learn the result of the check at `p`, where the check share of the corrupt party is 0. -/
def offer (i : ℕ) (p : Place) : Net R Unit := do let _ ← move (.ideal none (.inr (.inr (.offer i (some (p.at, 0)) (some p.at)))))
/-- A reply that a check follows, up to the release of the check share. -/
def vow (i n : ℕ) (x : In) (p : Place) : Net R Unit := do let _ ← go i n (.inr x); offer i p; let _ ← go i n (.inr .committed)
/-- Party 0 in key generation or resharing, in the session and run `sid`, with each sum returned as read. The receiver's list
comes from `list` after the first check, or else from party 0. It gives the last view, the public sums and the key. -/
def keying (sid : ℕ) (t : Task) (start : Command τ) (list : List In → Net R (Fin 21 → Fq)) : Net R (List In × Auth × Vec 5 ℤ × Key) := do
  let at' (L : List In) : Place := ⟨sid, t, none, L⟩
  let (_, v) ← round 0 sid (.inl start) (at' [])
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, u) ← round 0 sid (.inr x₁) (at' [x₁]); let sd : LateSeed := ungroup (u .seed)
  vow 0 sid (.seed sd) (at' [.seed sd, x₁]); let l ← list [.seed sd, x₁]
  let (l', o) ← round 0 sid (.inr .go) (at' [.go, .committed, .seed sd, x₁])
  let t' := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t'
  let L := [x₃, .go, .committed, .seed sd, x₁]; let y := In.listed fun j => if j = 0 then l + l' else 0
  vow 0 sid x₃ (at' L); let _ ← go 0 sid (.inr y)
  pure (y :: L, v .load, dqOf (v .load) (v .conv).1, keyOf sd t')
/-- Key generation. It gives the key and `dq`, the share of `s₁` of party 1. -/
def keygen : Net R (Key × Vec 5 ℤ) := do
  name 0 (.keygen (com 0))
  let (_, _, dq, key) ← keying 0 (.keygen (com 0)) (.keygen (com 0) (.keygen 0)) fun _ => pure 0; pure (key, dq)
/-- The key moves to parties 2 and 3. It gives the shares `D` and `dq` of party 3. -/
def reshare (key : Key) : Net R (Auth × Vec 5 ℤ) := do
  let h : Holding τ := ⟨key, com 0⟩; let t := Task.reshare 0 h {0, 1} (com 2)
  let watch (L : List In) (y : List In) := do offer 2 ⟨1, t, none, L⟩; go 2 1 (.inr (.view (y ++ L)))
  name 1 t; let _ ← go 2 1 (.inl (.reshare h (com 2) (.reshare 1 0 {0, 1} true)))
  let (L, D, dq, _) ← keying 1 t (.reshare h (com 2) (.reshare 1 0 {0, 1} false)) (watch · [])
  let _ ← watch L.tail (L.take 1); pure (D, dq)
def request (i : ℕ) (key : Key) (msg : Bytes) : Request τ := ⟨⟨key, com i⟩, {i, i + 1}, msg, .attempt 2 0⟩
/-- The shift of the loaded sums that adds `γ` to coefficient 0 of `Γ'`. -/
def lie (γ : Fp) : Auth := (fun j => group (Pi.single (2816 : Fin 2944) γ) j, 0, 0)
/-- Party `i` joins the session in its run 5, and the relay asks for the coin. -/
def toss (i old : ℕ) : Net R kit.Pub := do
  let _ ← go i 5 (.inl (.other (.coin 2 old))); let k ← move (.ideal none (.inl (.coin 2))); OptionT.mk (pure k.join)
/-- A block of parties `i` and `i + 1` on the coin `κ` and the shares of the session `old`, with the loaded sums shifted by `lie γ`, and one
attempt. The corrupt party adds its shares, whose weight is `-1`. It gives `W`, the challenge and the sum of the responses. -/
def signOn (κ : kit.Pub) (i old : ℕ) (key : Key) (D : Auth) (dq : Vec 5 ℤ) (msg : Bytes) (γ : Fp) : Net R ((Fin 768 → Fp) × Poly × Vec 5 Fp) := do
  let t := Task.batch old ⟨key, com i⟩ {i, i + 1} κ; let at' (L : List In) : Place := ⟨2, t, some (0, msg), L⟩
  name 2 t
  let (_, d) ← round i 2 (.inl (.other (.batch 2 old {i, i + 1} κ))) ⟨2, t, none, []⟩
  let y := In.loaded (d .load - D + lie γ) (d .dw)
  vow i 2 y ⟨2, t, none, [y]⟩; let _ ← go i 2 (.inr .go)
  let (_, w) ← round i 3 (.inl (.sign (request i key msg))) (at' [y])
  let (_, v) ← round i 3 (.inr (.W (w .W))) (at' [.W (w .W), y])
  let (_, u) ← round i 3 (.inr (.v (v .v))) (at' [.v (v .v), .W (w .W), y])
  let (_, z) ← round i 3 (.inr (.sum (u .masked))) (at' [.sum (u .masked), .v (v .v), .W (w .W), y])
  let p ← OptionT.mk ((Core.pickOn call key msg (unpack (w .W))).via fun z => call (Move.oracle (S := upon caps R) z))
  pure (w .W, p.c, z .z + embed (scale p.c (-modq dq)))
/-- The coin, and then the block on it. -/
def sign (i old : ℕ) (key : Key) (D : Auth) (dq : Vec 5 ℤ) (msg : Bytes) (γ : Fp) : Net R ((Fin 768 → Fp) × Poly × Vec 5 Fp) := do
  signOn (← toss i old) i old key D dq msg γ
/-- The relay up to the end of the resharing. -/
def mover : Adversary (upon caps R) Unit := fun _ => (fun _ => ()) <$> OptionT.run do let (key, _) ← keygen; reshare key
/-- The honest relay. Party 2 also coordinates, in its run 4. -/
def relay (msg : Bytes) : Adversary (upon caps R) (Session τ × Request τ) := fun _ =>
  (fun key => let k := key.getD default; (⟨⟨k, com 0⟩, 2, 4⟩, request 2 k msg)) <$> OptionT.run do
    let (key, _) ← keygen; let (D, dq) ← reshare key; let (W, _, Z) ← sign 2 1 key D dq msg 0
    let _ ← go 2 4 (.inl (.coordinate (request 2 key msg))); let _ ← go 2 4 (.inr (.last 0 W Z)); pure key
/-- The relay with no resharing that shifts the load by a draw from `μ`, and hands in the sum of the responses. -/
def reader (μ : PMF Fp) (msg : Bytes) : Adversary (upon caps R) (ℕ × Slot × Bytes × Vec 5 Fq) := fun _ => do
  let γ ← sample μ
  (·.getD (0, 0, [], 0)) <$> OptionT.run do
    let (key, dq) ← keygen; let (_, _, Z) ← sign 0 0 key 0 dq msg γ; pure (2, 0, msg, reduce Z)

/-! ## The run on true values -/
/-- The key, the draws of key generation, of the resharing and of the attempt, the matrix and the pick. -/
structure Trial where (s : Pair) (x x' : Keying) (y : Try) (A : Mat) (pick : Option Pick)
/-- The nonce modulo `q`. -/
def nonce (y : Try) : Vec 5 Fq × Vec 6 Fq := (IdealSigner.Attempt.make kit.size y.x y.E y.r 0 y.e).y
def trial (msg : Bytes) : Prog Oracle Oracle.Answer Trial := do
  let s ← sample Stock.key; let x ← sample (Keying.law (authOf s <$> unif F)); let x' ← sample (Keying.law (unif Auth))
  let κ ← sample (unif kit.Pub); let y := (← sample (Batch.law κ)).tries 0; let A ← call (Oracle.expandA x.sd.rho)
  pure ⟨s, x, x', y, A, ← Core.pickOn call (keyOf x.sd (maskedImage A s x.κ)) msg (phase (A.app (nonce y).1 + (nonce y).2))⟩
def chance (msg : Bytes) (E : Trial → Prop) : ℝ := (Env.random Oracle.law).Pr (E <$> trial msg)
/-- The wide masks stay below `2^42`. -/
def Short (x : Keying) : Prop := (∀ k, |x.wide.1 k| < 2 ^ 42) ∧ ∀ l, |x.wide.2 l| < 2 ^ 42
namespace Trial
variable (r : Trial)
/-- The key passes its test, each coefficient of `t~` is below `2^20 q`, and the wide masks of key generation are short. -/
def Keeps : Prop := Kept (testBits r.s) (maskedImage r.A r.s r.x.κ) ∧ Short r.x
def Moves : Prop := r.Keeps ∧ Short r.x'
def Accepts (c : Poly) : Prop :=
  Moulin.Accepts row ((linearForm c (cross row r.y.x r.s) (gram row r.s) : ℤ) + r.y.E + r.y.r) r.y.r
/-- The three bounds of `Moulin.Correct.Honest`, on `z`, on the gap and on the hints. -/
def Bounds (p : Pick) : Prop :=
  let t := image r.A r.s; let y := nonce r.y; let z := y.1 + offsetVec p.offset + scale p.c (modq r.s.1)
  size (centred z) < 524288 - 196 ∧ size (centred (y.2 + scale p.c (modq r.s.2) - scale p.c (modq (low t)))) ≤ 228350 ∧
  weight (hintsFor (.of (r.x.sd.rho, r.A) t) p.c z (bucket (offsetBy r.A (phase (r.A.app y.1 + y.2)) p.offset))) ≤ 55
def Passes : Prop := r.Moves ∧ ∃ p ∈ r.pick, r.Accepts p.c ∧ r.Bounds p
def Rejected : Prop := r.Keeps ∧ ∃ p ∈ r.pick, p.c ≠ 0 ∧ r.y.Δ.1 .cell ≠ 0 ∧ ¬ r.Accepts p.c
end Trial

/-! ## The claims -/
/-- Party 2 ended its run 1 with the key of a protected holding, and stores a share. -/
def moved : Goal (scheme caps) Unit := fun _ g => pure (∃ key, (model caps).Protects g.log false ⟨key, com 0⟩ ∧
  g.log.Noted 2 1 (.key key) ∧ ∃ x ∈ (g.state 2).stored 1, x.hold = ⟨key, com 2⟩)
/-- **A resharing ends in a stored share** at an honest new party outside the old committee. -/
def Reshares : Prop := chance [] Trial.Moves ≤ (model caps).adv (.random Oracle.law) {1, 3} moved mover
/-- **The relay delivers** a signature unless one of the named events fails. -/
def Delivers : Prop := ∀ msg, (model caps).Reaches (.random Oracle.law) {1, 3} (relay msg) (1 - chance msg Trial.Passes)
/-- The chance that the reader learns a rejected response, over the resource `R`. -/
def learned (R : Resource) (μ : PMF Fp) (msg : Bytes) : ℝ :=
  (capped (upon caps R) caps).adv (.random Oracle.law) {1, 3} learns (reader μ msg)
/-- **Without the cover** the honest relay learns each rejected response. With it, it does not. -/
def CoverNeeded : Prop := ∀ msg, chance msg Trial.Rejected ≤ learned (edited caps noCover) (.pure 0) msg ∧
  learned (protocol caps).ideal (.pure 0) msg ≤ 1 / 2 ^ 1000
/-- **Without the check at loading** a uniform shift of `Γ'` moves `v`, so that at least half of the rejected attempts pass. With
the check, the shift is caught. -/
def LoadCheckNeeded : Prop := ∀ msg, chance msg Trial.Rejected / 2 ≤ learned (edited caps noLoadCheck) (unif Fp) msg ∧
  learned (protocol caps).ideal (unif Fp) msg ≤ 2 / (Moulin.P : ℝ) ^ 3 + 1 / 2 ^ 1000
/-- **In numbers.** Crude lower bounds show that these events are far above the terms `P^-3`, about `2^-131`. A signature can be
delivered. -/
def Often : Prop := 1 / 2 ^ 16 ≤ chance [] Trial.Moves ∧ 1 / 2 ^ 28 ≤ chance [] Trial.Rejected ∧ ∀ msg, 0 < chance msg Trial.Passes

/-! ## The claims at the kits -/
omit kit [NeZero kit.m]
instance : NeZero lines18.m := ⟨by decide⟩
instance : NeZero wide18.m := ⟨by decide⟩
/-- A claim at each kit with at least one attempt in a block. -/
def AnyKit (p : ∀ [kit : Kit] [NeZero kit.m], Prop) : Prop := ∀ [kit : Kit] [NeZero kit.m], p
/-- A claim at both kits on lines, for those that read the window and the thresholds. -/
def OnLines (p : ∀ [kit : Kit] [NeZero kit.m], Prop) : Prop := @p lines18 _ ∧ @p wide18 _
end Block.Controls
