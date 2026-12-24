import Gyre.Circuit.Statement
import Gyre.Band.Statement
/-! # The circuit with wide masks, over the arithmetic black box

This is the second setting of `Gyre.Circuit`, for the game of `Gyre.Band`. The box, key generation, the slots and the rounding
are the same. The masks are uniform on 15 and 13 bits, so the preparation needs no trits, and they enter only after the
challenge. After the message there are up to four openings and no product.

This setting leans on exact openings more than the first. The third opening releases masks of attempts that are then
rejected, at places read from earlier openings, and false values of `ψ` could name any places. So an engine must give all
honest parties one true view, and open the band and `m` once each. No claim here joins the circuit to parties, there is
one key generation (a choice among `G` multiplies each bound by `G`), and no rate of acceptance is claimed. -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset Gyre.Circuit
open scoped BigOperators
variable {S S' : Type} [AddCommGroup S] [Module Fq S] [One S]

/-- 110,405 values for bits, 2,830 scales of slots, 5,660 masks of their products, and 24 groups of 1,536 masks. -/
abbrev Tape (S : Type) := Fin 155759 → S
/-- What a prepared attempt keeps for its message. -/
structure Ready (S : Type) where (xi m : Vec 5 S) (m' x e : Vec 6 S) (d : Vec 6 Fq)
/-- The ten rounds before the message. The attempt is void if its 3 spare bits or 14 spare slots run out. The bits are those
of the 2,830 slots (23 each), then 15 for each coefficient of `m` from place 65,090, 13 for each of `m'` from 84,290, and
four for each of `u` from 104,258. -/
def prepare (A : Mat) (τ : Tape S) : Circ S (Option (Ready S)) := do
  let a := nth τ; let scales i := nth τ (110405 + i); let ls i := nth τ (113235 + i); let l i := nth τ (118895 + i)
  let o₁ ← opens 110405 fun i => (a i, a i, 0)
  orVoid (bitsOf 110405 110402 a o₁) fun bit => do
  let o₂ ← opens 5660 fun i => (scales (i / 2), factor bit i, ls i)
  let o₃ ← opens 2830 fun s => (held (o₂ (2 * s)) (ls (2 * s)), held (o₂ (2 * s + 1)) (ls (2 * s + 1)), 0)
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot => do
  let y : Vec 5 S := fun c => number bit (23 * slot c + 3) 20 - const 523776
  let x : Vec 6 S := fun c => 16 • (matAct A y c + const 261880) + number bit (104258 + 4 * c) 4
  let (e, d) ← rounding l (nth x) (fun i c => bit (104258 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)
  pure (some ⟨fun c => number bit (23 * slot c) 23, fun c => number bit (65090 + 15 * c) 15,
    fun c => number bit (84290 + 13 * c) 13, x, fun c => e c, fun c => d c⟩)
/-- The rounds on `μ`: `E - 1`, then `ψ` and `ψ'` under their masks, then the masks on the band in rising order if it has at most
120 members, and all 1,280 values of `m` if the verdict accepts. An opened mask is read modulo its range, in which
true masks lie. -/
def finish (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) : Circ S (Option Sig) := do
  let o ← opens 0 0 308 (pack 5 16 (r.e - 1))
  let w1 : Vec 6 (ZMod 16) := fun k => (unpack 5 16 o k : ℕ) + 1 - (r.d k).val
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let psi := r.xi + 8 • scaleAct c s1 + 8 • r.m
  let psi' := r.x - 16 • scaleAct c ((fun k => t k • (1 : S)) - matAct A s1) + 16 • r.m'
  let o ← opens 0 0 2816 fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)
  let v : Online.View := (w1, fun i => o i, fun k => o (1280 + k))
  let e := scale c (low t)
  let I := (bandZ v).sort (· ≤ ·); let J := (bandR r.d e v).sort (· ≤ ·)
  if I.length + J.length ≤ 120 then
    let o ← opens 0 0 (I.length + J.length) ((I.map r.m ++ J.map r.m').getD · 0)
    let band : Opened := (fun i => if i ∈ I then some (.ofNat _ (o (I.idxOf i)).val) else none,
      fun k => if k ∈ J then some (.ofNat _ (o (I.length + J.idxOf k)).val) else none)
    if Accepts r.d e v band then
      let o ← opens 0 0 1280 (nth r.m)
      pure (signature A t ct c (v, some band, some fun i => .ofNat _ (o i).val))
    else pure none
  else pure none

/-- The hidden values of an attempt: `ξ`, the masks and `u`. -/
abbrev Draw := Vec 5 Fq × Masks × Vec 6 (ZMod 16)
/-- The prepared attempt with the hidden values `δ` and the opened value `D`. -/
def Draw.ready (A : Mat) (d : Vec 6 Fq) (δ : Draw) : Ready Fq :=
  let x := Online.scaled A δ.1 0 δ.2.2
  ⟨δ.1, fun i => (δ.2.1.1 i).val, fun k => (δ.2.1.2 k).val, x,
    fun k => ((Online.rounded d x δ.2.2 k + (d k).val - 1).val + 1 : ℕ), d⟩
/-- The openings of `finish`, from `D` and what the game of `Gyre.Band` shows. -/
def openings (d : Vec 6 Fq) (x : Shown) : List (List Fq) :=
  [(List.range 308).map (pack 5 16 fun k => (((x.1.1 k + (d k).val - 1).val : ℕ) : Fq)),
    List.ofFn x.1.2.1 ++ List.ofFn x.1.2.2] ++
  x.2.1.elim [] (fun o => [((List.ofFn o.1).filterMap id).map (fun m => (m.val : Fq)) ++
    ((List.ofFn o.2).filterMap id).map fun m => (m.val : Fq)]) ++
  x.2.2.elim [] fun m => [List.ofFn fun i => ((m i).val : Fq)]

/-! ## The box game -/
section Game
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The box game of `Gyre.Circuit`, with this preparation and this completion. As there, a message counts as given once a
prepared attempt takes it, and in the strong game so does the signature of each accepted attempt, finished or not. -/
def game (strong : Bool) (𝒜 : Adversary) : (World.plain H E).Prog Prop := do
  let (opened, some k) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure False
  let (rho, t) := (keyFinish E k).run.2
  let pk := PK.of (rho, E rho) t
  let ((m, s), _, log) ← (𝒜 ((rho, E rho), t) opened).serve (respond (σ := Online.Log) (prepare (E rho)) fun r m log => do
    let c := (finish H (E rho) t k.s1 r (← digest (World.plain H E).hash pk m)).run
    pure (c.1, (m, c.2) :: log)) ([], [])
  pure ((← accepts (World.plain H E).hash 55 pk m s) ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
/-- The forger of the game of `Gyre.Band`. It runs every preparation on a tape of its own, and passes `D` and the message on. -/
def toBand (𝒜 : Adversary) : Forger (.plain H E) := fun pk => do
  let (opened, some _) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure ([], ⟨[], 0, fun _ => true⟩)
  Prod.fst <$> (𝒜 pk opened).serve (respond (prepare pk.1.2) fun r m _ =>
    (fun x => (openings r.d x, ())) <$> call (R := Two _ fun _ => Shown) (Sum.inr (r.d, m))) ([], ())
end Game

/-! ## The claims -/
/-- A bijection exchanges the hidden values of a tape with any others and keeps every opening. -/
def Prepares : Prop := ∀ A : Mat, ∃ Φ : Tape Fq × Draw ≃ Tape Fq × Draw, ∀ τ δ,
  (prepare A (Φ (τ, δ)).1).run = ((prepare A τ).run.1, (prepare A τ).run.2.map fun r => δ.ready A r.d)
/-- On a fresh draw, `finish` opens what an attempt of the game shows, and gives its signature. -/
def Finishes : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes),
  (unif Draw).map (fun δ => (finish H A (image A s) (modq s.1) (δ.ready A d) mu).run) =
    Env.closed.law ((fun x => (openings d x.1, x.2)) <$> attempt (fun x => pure (H x)) A s d mu)
/-- Every signature that the circuits give, on any tapes, passes the stock verifier with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) κ τ k r m s, (keyPrepare κ).run.2 = some k →
  let (rho, t) := (keyFinish E k).run.2
  let pk := PK.of (rho, E rho) t
  (prepare (E rho) τ).run.2 = some r →
  (finish H (E rho) t k.s1 r (take 64 (H (take 64 (H pk.encode) ++ m)))).run.2 = some s →
  Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk m s) = 1
def Ready.map (φ : S → S') (r : Ready S) : Ready S' := ⟨φ ∘ r.xi, φ ∘ r.m, φ ∘ r.m', φ ∘ r.x, φ ∘ r.e, r.d⟩
/-- The circuits apply only linear maps to held values. -/
def Natural : Prop := ∀ (S S' : Type) [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  (φ : S →ₗ[Fq] S'), φ 1 = 1 →
  (∀ A τ, prepare A (φ ∘ τ) = (prepare A τ).image φ (Option.map (Ready.map φ))) ∧
  ∀ H A t s1 r mu, finish H A t (φ ∘ s1) (Ready.map φ r) mu = (finish H A t s1 r mu).image φ id
/-- A forger against the box game wins the game of `Gyre.Band` exactly as often, with as many attempts as it gives messages. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (strong : Bool) (𝒜 : Adversary),
  (World.plain H E).Pr (game H E strong 𝒜) = (World.plain H E).Pr (Band.game _ strong (toBand H E 𝒜)) ∧
  ∀ N, (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → Starts _ (toBand H E 𝒜) N
/-- The box game down to the stock signer on ideal draws, with `L ≥ 6` passes and all of `t` public: `Reduces` joined with the
theorem of `Gyre.Band`. No lattice term appears. The loss is a property of the matrix, and for some matrices it is 1.
`Gyre.Band.Small` bounds its mean for a uniform matrix, and for the standard's ExpandA its smallness is a premise. The
reduction's work is that of `Gyre.Online.asks` for each message. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L : ℕ) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  let B := toBand H E 𝒜
  let loss : ℝ := (𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299
  W.Pr (game H E false 𝒜) ≤ W.euf65 true L (toStock W L B) + loss ∧
  W.Pr (game H E true 𝒜) ≤ W.suf65 true L (toStock W L B) + loss + N * L / 2 ^ 25600 ∧
  ∀ pk, (toStock W L B pk).Calls Sum.isRight N
/-- An attempt is void with chance at most `2^-18`. -/
def Seldom : Prop := ∀ A : Mat, (unif (Tape Fq)).toOuterMeasure {τ | (prepare A τ).run.2 = none} ≤ 1 / 2 ^ 18
end Gyre.Band.Circuit
