import DealtWrap.Statement
/-! # The dealt wrap: the game can be played and won, and what fails without a condition -/
noncomputable section
namespace DealtWrap.Witness
open Classical Finset Common
open Gyre.Online (masks maskSample)
open LowerBounds.Exact (law fixedHash)

/-! ## Plays -/
/-- In both kinds, under every hash, matrix, short key and `μ`, Sign passes with a positive chance (by one point, which bounds no
rate). -/
def Accepted : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (k : Kind) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  ∃ x σ, (x, some σ) ∈ (law (sign (fixedHash H) A s k mu)).support
/-- At an output of SampleInBall, both kinds pass on the same draws. -/
def BothKinds : Prop := ∀ (A : Mat) (s : Pair) (o : Out) (b : Vec 6 Fq) xi u, size s.1 ≤ 4 →
  let d := Drawn.of A b xi u; let c := sampleInBall o
  Passes .V A (image A s) c (d.view .V s c) ↔ Passes .L A (image A s) c (d.view .L s c)
/-- One query of the game. -/
abbrev ask (x : form.Ask) : Prog (Empty ⊕ form.Ask) (Two (fun _ : Empty => Unit) Form.Ask.Reply) x.Reply :=
  call (R := Two (fun _ : Empty => Unit) Form.Ask.Reply) (Sum.inr x)
/-- Spoils an attempt and names two challenges for it. -/
def twice (k : Kind) (c c' : Fin 256 → ℤ) : Prog (Empty ⊕ form.Ask) (Two (fun _ : Empty => Unit) Form.Ask.Reply)
    (form.Early × Option form.Late × Option form.Late) := do
  let e ← ask (.spoil k); let a ← ask (.name 0 c); let b ← ask (.name 0 c')
  pure (e, a, b)
/-- A spoiled attempt gives the true view at the first challenge that is named, and nothing at the second. -/
def ReadOnce : Prop := ∀ (H : Bytes → Out) (pk : PK) (A : Mat) (s : Pair) (k : Kind) (c c' : Fin 256 → ℤ),
  law (Prod.fst <$> (twice k c c').serve (form.host (fun y => call y) (fixedHash H) pk (real (fixedHash H) A s)) ⟨[], []⟩) =
    (masks.bind fun m => draw A (maskSample A m)).map fun d => (early k (d.view k s c), some (late k (d.view k s c)), none)
/-- For every hash and ExpandA, a forger with no bound on its work wins both games with probability one. It finds its signature by search,
so this tests the condition for a win alone. -/
def Winnable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat), ∃ B : form.Forger (.plain H expandA),
  form.Starts _ B 2 ∧ ¬ form.Starts _ B 1 ∧ ∀ strong, (World.plain H expandA).Pr (game _ strong B) = 1
/-- Control: a forger that makes one Sign query and outputs its message never wins the ordinary game, whatever signature it forms. -/
def Replays : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (k : Kind) (m : Bytes) (out : Gyre.Online.Key → Shown → Sig),
  (World.plain H expandA).Pr (game _ false fun pk => do pure (m, out pk (← ask (.sign k m)))) = 0

/-! ## Controls on Lemma 1 of proofs/dealt-wrap.md: the test cannot be loosened -/
/-- The constants of the test: the two margins of (a), the two ends of (b), and the two margins and the limit of (c). -/
structure Cuts where (below above : ℕ) (least most up down : ℤ) (hints : ℕ)
/-- The constants of the design. -/
def own : Cuts := ⟨196, 196, -261683, 261681, 10, 8, 55⟩
/-- The test with other constants. -/
def PassesWith (κ : Cuts) (k : Kind) (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w : View) : Prop :=
  let low' : Vec 6 Fq := fun j => (raised A w.2.1 - 16 • scale c t) j + 16 * (((stored k A t c w j).val / 16 : ℕ) : Fq)
  let v (j : Fin (6 * 256)) : ℤ := (((low' j).val + (w.1 j).val) / 16 : ℕ) - 261880
  let e := scale c (low t)
  (∀ i, κ.below ≤ (w.2.1 i).val ∧ (w.2.1 i).val < M - κ.above) ∧ (∀ j, κ.least ≤ v j ∧ v j ≤ κ.most) ∧
  #{j | 261888 < v j + κ.up + e j ∨ v j - κ.down + e j ≤ -261888} ≤ κ.hints
/-- Under some hash, matrix and short key, a true draw passes the test with these constants and gives a signature that no pass of
the stock loop gives. -/
def Strays (κ : Cuts) : Prop := ∃ (H : Bytes → Out) (A : Mat) (s : Pair) (k : Kind) (mu : Bytes) (m : Pair)
    (xi : Vec 5 (ZMod M)) (u : Vec 6 (ZMod 16)), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ m ∈ masks.support ∧
  let d := Drawn.of A (maskSample A m) xi u
  let ct := take 48 (H (mu ++ w1Encode d.w1)); let c := sampleInBall (H ct)
  PassesWith κ k A (image A s) c (d.view k s c) ∧
    law (Stock.attempt (fixedHash H) 55 A s mu) (some (signature A (image A s) ct c (d.view k s c) m.1)) = 0
/-- The twin: the design's constants give the design's test, and no draw strays. -/
def NoneStrays : Prop := (∀ k A t c v, PassesWith own k A t c v ↔ Passes k A t c v) ∧ ¬ Strays own
/-- With either window wider by one step at either end, a draw strays. -/
def Wider : Prop := Strays { own with below := 195 } ∧ Strays { own with above := 195 } ∧
  Strays { own with least := -261684 } ∧ Strays { own with most := 261682 }
/-- With either margin of the count smaller by one (9 is the margin of Gyre's test), or with no limit on the count, a draw strays. -/
def Uncounted : Prop := Strays { own with up := 9 } ∧ Strays { own with down := 7 } ∧ Strays { own with hints := 1536 }

/-! ## Controls on Lemma 2 of proofs/dealt-wrap.md -/
/-- `V° - V` is `16 A` times the vector by which `ψ` has wrapped, whose coefficients are multiples of `M`. -/
def Wraps : Prop := ∀ (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (b : Vec 6 Fq) xi u,
  let d := Drawn.of A b xi u; let v := d.view .L s c
  let wrap : Vec 5 ℤ := fun i => (xi i).val + scale c s.1 i - (v.2.1 i).val
  stored .L A (image A s) c v - d.V = 16 • A.app (modq wrap) ∧ ∀ i, (M : ℤ) ∣ wrap i
/-- The four values `w₁`, `ψ`, `ψ'` and `V` together. -/
def four (s : Pair) (c : Fin 256 → ℤ) (d : Drawn) : View × Vec 6 Fq := (d.view .L s c, d.V)
/-- On a uniform `b` the four values together are not uniform, which alone shows no leak. -/
def FourNotUniform : Prop := ∀ (A : Mat) (s : Pair) (c : Fin 256 → ℤ), ((unif (Vec 6 Fq)).bind (draw A)).map (four s c) ≠ unif _
/-- For some matrix and challenge, the four values have different distributions under two short keys with one `t`, whatever the
distribution of `b`. Such a matrix has a second short key, which is rare for a given key (`Protocol.SecondRare`). Nothing follows for a drawn key at a usual matrix. -/
def FourReadKey : Prop := ∃ (A : Mat) (s s' : Pair) (o : Out), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ size s'.1 ≤ 4 ∧ size s'.2 ≤ 4 ∧
  image A s = image A s' ∧ ∀ ν : PMF (Vec 6 Fq),
    (ν.bind (draw A)).map (four s (sampleInBall o)) ≠ (ν.bind (draw A)).map (four s' (sampleInBall o))
/-- With no digit `u`, the view is not uniform in either kind, even on a uniform `b`. -/
def NoDigit : Prop := ∀ (A : Mat) (s : Pair) (k : Kind) (c : Fin 256 → ℤ),
  ((unif (Vec 6 Fq)).bind fun b => (unif (Vec 5 (ZMod M))).map fun xi => (Drawn.of A b xi 0).view k s c) ≠ unif View

/-! ## Controls on the rules of the game -/
/-- The challenge 1. -/
def one : Fin 256 → ℤ := Pi.single 0 1
/-- A short program that reads a key from `t` and two values modulo `M`. -/
def keyFrom (A : Mat) (t : Vec 6 Fq) (a b : Vec 5 (ZMod M)) : Pair :=
  let s₁ : Vec 5 ℤ := fun i => (a i - b i).valMinAbs
  (s₁, centred (t - A.app (modq s₁)))
/-- A host that keeps a spoiled attempt after it was read. -/
def keeping (H : Bytes → Out) (pk : PK) (ans : form.Answers Empty fun _ => Unit) : (x : Empty ⊕ form.Ask) → form.State →
    Prog Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Form.Ask.Reply x × form.State)
  | .inr (.name i c), st => pure ((st.held[i]?.join).map (· c), st)
  | x, st => form.host (fun y => call y) (fixedHash H) pk ans x st
/-- If a spoiled attempt could be read twice, the challenges 1 and 0 would give the whole key, in both kinds. -/
def TwoNames : Prop := ∀ (H : Bytes → Out) (pk : PK) (A : Mat) (s : Pair) (k : Kind), size s.1 ≤ 4 → size s.2 ≤ 4 →
  law ((fun r => r.1.2.1.bind fun a => r.1.2.2.map fun b => keyFrom A (image A s) a.1 b.1) <$>
    (twice k one 0).serve (keeping H pk (real (fixedHash H) A s)) ⟨[], []⟩) = PMF.pure (some s)
/-- Whoever holds `ξ`, as the dealer does, reads `c s₁` from one response at an output of SampleInBall, passing or not, and the whole
key from the response at the challenge 1. -/
def DealerReads : Prop := ∀ (A : Mat) (s : Pair) (k : Kind) (d : Drawn), size s.1 ≤ 4 → size s.2 ≤ 4 →
  (∀ o, (fun i => ((d.view k s (sampleInBall o)).2.1 i - d.xi i).valMinAbs) = scale (sampleInBall o) s.1) ∧
  keyFrom A (image A s) (d.view k s one).2.1 d.xi = s
/-- The view, put together from the two parts that Spoil shows. -/
def rejoin (k : Kind) (e : form.Early) (l : form.Late) : View := (e.1, l.1, match k with | .V => e.2.getD 0 | .L => l.2.getD 0)
/-- The mask of a spoiled attempt that passes at the challenge of a message gives a signature on it that the stock verifier accepts. -/
def SpoiledMaskForges : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (k : Kind) (msg : Bytes) (m : Pair) xi u,
  size s.1 ≤ 4 → size s.2 ≤ 4 → m ∈ masks.support →
  let pk := PK.of a (image a.2 s); let d := Drawn.of a.2 (maskSample a.2 m) xi u; let e := early k (d.view k s 0)
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode e.1)); let c := sampleInBall (H ct)
  let v := rejoin k e (late k (d.view k s c))
  Passes k a.2 (image a.2 s) c v → accepts (fixedHash H) 55 pk msg (signature a.2 (image a.2 s) ct c v m.1) = pure True
/-- In kind V the view and its mask give the digit `u`, and so `x` modulo 16, for every matrix, key and draw, passing or not. This is the
case of `NoDigit`. It holds on a pass too, where the mask opens, so it alone shows no leak of the key. -/
def MaskShowsDigit : Prop := ∀ (A : Mat) (s : Pair) (c : Fin 256 → ℤ), ∀ m ∈ masks.support, ∀ xi u j,
  let d := Drawn.of A (maskSample A m) xi u; let v := d.view .V s c
  let digit : ZMod 16 := ((v.2.2 j + 16 * A.app (modq m.1) j).valMinAbs : ℤ)
  digit = u j ∧ digit - v.1 j = ((d.x j).val : ZMod 16)

/-! ## Rates -/
/-- The product `c t₀` has a mean size of at most 14,000, which is about 41 hints. -/
def Typical (t : Vec 6 Fq) (c : Fin 256 → ℤ) : Prop := ∑ j, |scale c (low t) j| ≤ 1536 * 14000
/-- For each rule that fixes `c` from `w₁`, a uniform view passes tests (a) and (b) with chance at least 0.184, and the whole test with
chance at most 0.19 and at least 0.16 times the share of values `w₁` with a typical challenge. -/
def FlatRate : Prop := ∀ (k : Kind) (A : Mat) (t : Vec 6 Fq) (rule : Vec 6 (ZMod 16) → Fin 256 → ℤ),
  let chance (E : View → Prop) := ((unif View).toOuterMeasure {v | E v}).toReal
  0.184 ≤ chance (fun v => PassesWith { own with hints := 1536 } k A t (rule v.1) v) ∧
  0.16 * chance (fun v => Typical t (rule v.1)) ≤ chance (fun v => Passes k A t (rule v.1) v) ∧
  chance (fun v => Passes k A t (rule v.1) v) ≤ 0.19
/-- At `t = 0` each challenge is typical, so the premise of the bound from below can be met. At a uniform `t` the share is
about 0.995 (computed, no claim). -/
def TypicalMet : Prop := ∀ c, Typical 0 c
/-- A test of ML-DSA-65's MLWE: one attempt on the widened sample under a key of its own, and its verdict. -/
def passTest (W : World) (k : Kind) (msg : Bytes) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key; let e ← sample Gyre.Online.widening
  let (v, _, c) ← view W.hash a.2 s (b + image a.2 e) k (← digest W.hash (.of a (image a.2 s)) msg)
  pure (Passes k a.2 (image a.2 s) c v)
/-- Over the seed and the key, a true Sign passes with chance at least 0.16 times the share of typical challenges, plus the signed
advantage of this test. The share is a premise on the hash and ExpandA. -/
def Often : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (k : Kind) (msg : Bytes),
  let W : World := .plain H expandA
  0.16 * W.Pr (do
    let a ← W.matrix; let s ← sample Stock.key; let w ← sample (unif (Vec 6 (ZMod 16)))
    pure (Typical (image a.2 s) (← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w).2)) +
  W.mlwe65 (passTest W k msg) ≤ W.Pr (do
    let a ← W.matrix; let s ← sample Stock.key
    pure ((← sign W.hash a.2 s k (← digest W.hash (.of a (image a.2 s)) msg)).2 ≠ none))
end DealtWrap.Witness
