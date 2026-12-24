import Graupel.Statement.Reductions.RealSums
import Graupel.Statement.Reductions.Verdict
/-! # Graupel's reductions: from sums over honest signers to one ideal signer

The file gives the layer `toSign`, which answers requests for sums over the honest signers (`Call`) by calls to one
ideal signer. A request names a committee and an offset for each party. In the game `held`, honest party `j` of
committee `r` holds `ell r j` times the opening key plus its offset. In the game `signed`, one ideal signer holds the
signing key, Γ, the lock secrets and the generator's seed, and no step reads the opening key. Both games are devices
of the proof. The layer is a part of every lattice reduction and of the key-only forger, and it holds no key and no
share of one.

The claims on signing alone have one committee, allow no list (`H = 0`) and send none. All claims add the error 0
alone to the table. -/
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (weigh added Ends forging)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Public Top Caps Output)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.NoiseDraw (bits)
variable {Q Y α : Type} {V : Q → Type} {E : Engine} {S : Setup E}

/-- The 40 values of a list, modulo Q. -/
abbrev Values := Fin 40 → ZQ
/-- The committees. Committee `r` has the threshold `t r`, the parties below `n r` and the corrupt parties `bad r`, and
`most` bounds the sizes. `zero` reads the table's three encryptions of zero, and `spare` marks the errors that a
caller may add to the rows under ok. -/
structure Rosters (S : Setup E) where
  (t n : ℕ → ℕ) (bad : ℕ → Finset Party) (most : ℕ) (zero : Table E → Fin 3 → S.Ct) (spare : E.sub.R → Prop)
variable (R : Rosters S)
/-- The setup for committee `r`. -/
abbrev Rosters.at (r : ℕ) : Setup E := { S with t := R.t r, n := R.n r, bad := R.bad r }
/-- The 40 blinds of a dealer, from the table sampler. -/
def blind : PMF Values := each 40 fun _ => (NoiseDraw.noise .blind).map Int.cast
/-- The committees as a setting for resharing, with the points `j + 1` and these blinds. -/
def Rosters.targets : Offsets.Setting ZQ Values 128 := ⟨fun i => (i.val + 1 : ℕ), R.n, R.t, R.bad, blind⟩
/-- Each committee meets the conditions of a setup, and all sizes are at most `most`, which is at most 128. Used in the
proof alone. -/
structure Rosters.Fits : Prop where (each : ∀ r, (R.at r).Fits) (most : (∀ r, R.n r ≤ R.most) ∧ R.most ≤ 128)
/-- Forty vectors of 46,080 weights. -/
abbrev Rho := Fin 40 → Vec 180 ℤ
/-- All weights lie in [-128, 128). -/
def Ranged (ρ : Rho) : Prop := ∀ l i, -128 ≤ ρ l i ∧ ρ l i < 128
/-- The 15,360 weights for encryption of zero number `r`. -/
def third (ρ : Vec 180 ℤ) (r : Fin 3) : Vec 60 ℤ := fun i => ρ ⟨15360 * r + i, by omega⟩
/-- The affine map of a share x whose value `l` weighs the coefficients of the three phases c0 + c1 x by vector `l`. -/
def Rosters.weights (T : Table E) (ρ : Rho) : Offsets.Weights ZQ S.Share Values :=
  ⟨fun l => ∑ r, weigh S (third (ρ l) r) (R.zero T r).1,
    .pi fun l => ∑ r, weigh S (third (ρ l) r) ∘ₗ .mulLeft ZQ (R.zero T r).2⟩
/-- The errors of the rows under ok: their phases less their payloads. Used in the proof alone. -/
def error (κ : Keys E) (T : Table E) : E.sub.R := T.sub + T.a' * E.sub.into κ.x' - E.fed κ.x κ.k κ.x'
/-- The three encryptions of zero and the 20 lock rows have errors of norm at most 42,200. Used in the proof alone. -/
def Rosters.Short (κ : Keys E) (T : Table E) : Prop :=
  (∀ r, Within (S.coef (S.phase κ (R.zero T r))) 0 (42200 / realQ)) ∧
  ∀ r, ∑ i, E.locks (error κ T) r i ^ 2 ≤ 42200 ^ 2
/-- The bounds on phases hold on each allowed table whose rows have such short errors. Used in the proof alone. -/
structure Rosters.Exact (κ : Keys E) : Prop where
  table : ∀ e, e = 0 ∨ R.spare e → R.Short κ (added κ.table e) → S.Exact { κ with table := added κ.table e }
/-- The dealer's keys miss these bounds with chance at most `e`. Used in the proof alone. -/
def Rosters.Rare (e : ℝ) : Prop := chance (lazy (Top.dist E) (start E) fun _ => none) (¬ R.Exact ·) ≤ .ofReal e

/-- The requests: add errors to the table, ask for a step `x` on the sums for committee `r` with the offsets `off`, or ask
for a list under the weights `ρ`. -/
inductive Call (S : Setup E) | add (e : E.sub.R) | sum (x : Up.Sums.Call) (r : ℕ) (off : Party → S.Share) | list (ρ : Rho)
/-- The replies. `false` and `none` are refusals. -/
abbrev Call.Reply : Call S → Type | add _ => Bool | sum x .. => x.Reply E | list _ => Option Values
/-- Marks oracle calls. The layers of the claims after a tampered or an ideal key generation read it. -/
def Call.isOra : Call S → Bool | sum x .. => x.isOra | _ => false
/-- A value of the code, with the committee and the offsets or shares of the attempt's first step. -/
abbrev With (S : Setup E) (Y : Type) := Y × ℕ × (Party → S.Share)
/-- The code for committee `r` on the shares or offsets `f`. The later steps of an attempt use those of its first step. -/
def keeping (c : ℕ → (Party → S.Share) → Code V E Y) (r : ℕ) (f : Party → S.Share) : Code V E (With S Y) where
  up := (c r f).up
  piece := (c r f).piece
  shown x b := (fun y => (y.1, y.2, r, f)) <$> (c r f).shown x b
  told h := (c h.y.2.1 h.y.2.2).told ⟨h.x, h.α, h.name, h.c, h.y.1⟩
  closed h := (c h.y.2.1 h.y.2.2).closed ⟨h.x, h.α, h.name, h.c, h.y.1⟩
/-- The added error, whether the table is fixed, the number of lists, and the state of the attempts. -/
structure State (S : Setup E) (Y : Type) where (e : E.sub.R) (fixed : Bool) (lists : ℕ) (t : Tries (With S Y))
/-- The state with no added error. -/
def State.start : State S Y := ⟨0, false, 0, .start⟩
/-- Accepts one allowed error while the table is not fixed, and then fixes the table. -/
def State.add (s : State S Y) (e : E.sub.R) : Bool × State S Y :=
  if ¬ s.fixed ∧ R.spare e then (true, { s with e := e, fixed := true }) else (false, s)
variable (C : Caps) (H : ℕ)
/-- Runs a step on the sums under the rules of `Code.serve`. Any request but an oracle call fixes the table. -/
def State.sum (s : State S Y) (T : Table E) (c : ℕ → (Party → S.Share) → Code V E Y) (x : Up.Sums.Call) (r : ℕ) (f : Party → S.Share) :
    Prog Q V (x.Reply E × State S Y) :=
  (fun y => (y.1, { s with t := y.2, fixed := s.fixed || !x.isOra })) <$> (keeping c r f).serve C (R.at r) T x s.t
/-- The answers on the table with the added error. A list needs weights in range and fewer than `H` earlier lists, and
`listed` gives its values. -/
def serve (T : Table E) (c : Table E → ℕ → (Party → S.Share) → Code V E Y) (listed : Table E → Rho → Prog Q V Values) :
    (x : Call S) → State S Y → Prog Q V (x.Reply × State S Y)
  | .add e, s => pure (s.add R e)
  | .sum x r off, s => s.sum R C (added T s.e) (c (added T s.e)) x r off
  | .list ρ, s => if Ranged ρ ∧ s.lists < H then
      (fun v => (some v, { s with lists := s.lists + 1, fixed := true })) <$> listed (added T s.e) ρ else pure (none, s)
/-- The real code, in which party `j` holds `ell r j` times `X` plus its offset. Used in the proof alone. -/
def holding (X : S.Share) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (draw : (c : Draws) → Prog Q V c.Ans) (T : Table E) (r : ℕ)
    (off : Party → S.Share) : Code V E (Vec 5 Fq) := real (R.at r) T (fun j => R.targets.ell r j • X + off j) up draw
/-- The game on sums. It draws the dealer's keys, answers by the real code on the opening key, and shows for a list the
weights' map of the key plus one draw of blinds. The caller wins if the last step `v` accepts and the rows have short
errors. Used in the proof alone. -/
def held (v : Ends E α) : Game (Public E) (Call.Reply (S := S)) α :=
  .on (Top.dist E) ((fun κ => (κ.table.toPublic, κ, State.start)) <$> start E)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> serve R C H s.1.table (holding R (S.whole s.1) call fun c => sample c.dist)
      (fun T ρ => ((R.weights T ρ).at (S.whole s.1) + ·) <$> sample blind) x s.2)
    fun a s => (· && decide (R.Short s.1 (added s.1.table s.2.e))) <$> v a s.1.table.pk s.2.t.mus
/-- The game with one ideal signer and the last step `v`. Used in the proof alone. -/
def signed (E : Engine) (v : Ends E α) : Game (Public E) (Sign.Reply E) α :=
  .on (Top.dist E) ((fun r => (r.1, r.2, Sign.Tries.start, ())) <$> Sign.start E) (Sign.hosting C (Sign.signing C E) (·.1.pk))
    fun a s => v a s.1.1.pk s.2.1.mus

/-- For each value of step `k`, the amount by which the honest signers' sum falls short of the whole phase: what the
public halves c0 give, less the honest signers' values on the offsets, scaled to the step's modulus, less one fresh
rounding coin for each honest signer. It reads public data and the offsets alone. -/
def known (S : Setup E) (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ) (off : Party → S.Share) :
    PMF (Fin n → ℝ) := each n fun i => (each #(P \ S.bad) fun _ => roundCoin (bits (k.draw i))).map fun e =>
  modulus k * (((∑ j ∈ P, v 0 j - ∑ j ∈ P \ S.bad, v off j) i).val / realQ) - ∑ a, (e a : ℝ) / 2 ^ bits (k.draw i)
/-- The honest signers' summed noise on v or z: a discrete Gaussian at the summed width, centred at minus the amount
`known`. -/
def flood (S : Setup E) (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ) (off : Party → S.Share) :
    PMF (Fin n → ℤ) := (known S P k v off).bind fun u => each n fun i => gauss (NoiseDraw.deviation .two * √(#(P \ S.bad) : ℕ)) (-u i)
/-- The code of `toSign` on the offsets `off`. It keeps the value v that the ideal signer returns, and it runs the
evaluator on the attempt's block at each step. If the summed widths are too small, or no signer is honest, it returns
0. One honest signer is enough to pass both tests, and each set of `t` or more signers holds one. A refusal from below
is read as 0. -/
def calling (S : Setup E) (T : Table E) (off : Party → S.Share) : Code (Two (Sign.Reply E) Nothing) E (Option (Fin P4)) where
  up z := below (.ora z)
  piece x := (·.getD 0) <$> below (.more x)
  shown x b := let d := (NoiseDraw.deviation .wide * √(#(x.set \ S.bad) : ℕ), NoiseDraw.deviation .narrow * √(#(x.set \ S.bad) : ℕ))
    if w : Rejection.WideEnough d then do
      let u ← sample (known S x.set .nonce (S.ofX x.set · (S.eval T b) x.k) off)
      (·.getD (0, none)) <$> below (.use (.moment ⟨x.τ, x.no, x.k, x.m, d, w, halves u, x.uo, x.sh, ⟨0, by decide⟩⟩))
    else pure (0, none)
  told h := (fun y => (2 ^ 8 * (h.y.getD 0).val : ℕ) + y 0) <$> sample (flood S h.x.set .value (S.ofL h.x.set · (h.ctL S T)) off)
  closed h l' := let P := h.x.set
    if w : 0 < #(P \ S.bad) ∧ 0 < restDeviation (NoiseDraw.deviation .place) #(P \ S.bad) ∧ lockPlaces #P ≤ 64 * 256 then do
      let a ← multipliers (fun z => below (.ora z)) h.x.τ h.name l'
      let sd ← sample (each #(P \ S.bad) fun _ => unif Key)
      let u ← sample (known S P .lock (Kept.lock S T h · a l') off)
      let first := S.hon P ⟨0, w.1⟩
      let r ← below (.use (.lock ⟨h.x.τ, first, l', _, _,
        fun sd π => (encodeString P first sd (.ofNat _ π) - u π) / 2 ^ 11, w.2.1, w.2.2⟩))
      let z ← sample (flood S P .response (S.ofZ P · (S.ctZ T h.c)) off)
      let s ← each _ fun i => if i.val = 0 then pure 0 else masking (fun z => below (.ora z)) h.x.τ (S.hon P i) (sd i)
      pure (fun π => spread (r.getD 0).1 π + ∑ i with i.val ≠ 0, encodeString P (S.hon P i) (sd i) π, (r.getD 0).2 + fine z + ∑ i, s i)
    else pure 0
/-- **From sums over honest signers to one ideal signer.** The layer runs a caller of the game `held` on the game
`signed`. It reads `A` and the uniform halves of the table through the oracles below, and it does the public work of
each step. Before noise, the honest signers' values add up to the plaintext, up to the ciphertext's small error, less
an amount that public data and the offsets fix. The layer computes that amount, less one fresh rounding coin for each
honest signer at each coefficient (`known`). For `w` it sends the amount and the widths of the summed noise to the
ideal signer, which draws the noise and returns `w` and, if a challenge is picked, v. For the share of v it sends
nothing: it adds noise of its own, centred at minus the amount, to `2 ^ 8` times that v (`flood`). At the last step it
sends v' and the amount for the lock, on the ciphertexts of the least honest signer, and the ideal signer returns the
noisy lock and the masked z for the unlock string of the honest signer with the lowest index. The layer draws the other honest signers' strings, adds their
encodings and masks, and adds the noise on z by `flood`. The last honest piece of a batch's coin also comes from
below. A request for a list is answered with no call below, by 40 discrete Gaussians centred at 0 at the width of a
blind. They stand for a blind plus the weighted errors of the encryptions of zero, which the blind hides. An added
error changes the layer's own copy of the table alone. Each step sends at most one message below, besides oracle
calls. As written, each step of an attempt runs the evaluator on its block again, where an implementation keeps the
block. The layer has no private oracle, and it returns the caller's output. -/
def _root_.Graupel.Reductions.toSign (α : Type) : Layer (Public E) (Call.Reply (S := S)) α (Public E) (Sign.Reply E) α where
  σ := Table E × State S (Option (Fin P4))
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := do
    let A ← below (.ora (.inr (.a i.rho))); let a ← below (.ora (.inr (.main i.seed))); let a' ← below (.ora (.inr (.sub i.seed)))
    pure (i, ⟨i, A, a, a'⟩, State.start)
  host x s := (fun r => (r.1, s.1, r.2)) <$> serve R C H s.1 (fun T r => calling (R.at r) T)
    (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s.2
  last a _ := pure a
end Graupel.Proof.Two.Up.Held
