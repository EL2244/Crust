import Refine.Glaze.Statement.GameParts
import Refine.Glaze.Statement.Parts.Tables
import Refine.GlazeProof.Statement.Game
import Glaze.Game.Statement.Series
/-! # The game's statements and samplers are those of the code

Glaze.Game.Statement.Fixed prints the samplers as functions of words. Here the words are read from a stream. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Pad Pair Dig)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series

/-- **The statement of a proof has the form that the verifier's bridge reads.** The tables LOW and HIGH are the game's ends of
the shells. -/
def SameForm : Prop :=
  (∀ s < 63, (((nats tables.LOW.val)[s]! : ℕ) : ℤ) = lowEnd s ∧ (((nats tables.HIGH.val)[s]! : ℕ) : ℤ) = highEnd s) ∧
  ∀ (G : Game) (Γ : Setting) (r : Root G) (s : FullClaim G) (d : Common.Seed) more x tree, Γ.low = nats tables.LOW.val →
    Γ.high = nats tables.HIGH.val → Γ.b = G.ρ.b → Γ.m0 = G.ρ.m₀ → Γ.halfB2 = G.ρ.half → Γ.perBlock = G.ρ.K →
    statement Γ r s (.ofFn d ++ more) (Argument.listed x Argument.leafPlaces) =
      { Argument.inputOf ⟨fun i => two i, fun b => context (str b.1) b.2.1 b.2.2, tree⟩ (r.1, r.2.1, s.n / G.ρ.K) s.shown d x with
        block := .ofFn d ++ more }

/-! ## The programs -/

/-- A stream that begins with these bytes. -/
def opening (b : Bytes) : Flow := fun i => b[i]!
/-- Values for kappa^-1 and phi, from a rest and a kappa. This is any function; Statement/GameShape gives that of key::shape. -/
abbrev Shape := Pair → (Fin 128 → ℤ) → R × R
/-- The series of the code: the normal value and the radius at a word, the threshold of the rounder, and the values of keys. -/
def series (t : Shape) : Glaze.Game.Series where
  normal x := ((Normal.standard (opening (le 24 x)) 0).map (·.1)).getD 0
  radius s u := Normal.radius s (opening (le 8 (u / 2 ^ 64) ++ le 8 (u % 2 ^ 64))) 0
  keep c y := let r := c - roundedUp c 64 * 2 ^ 64
    Normal.chebyshev (ints tables.KEEP.val) ((2 * y * r - rounded (r * r) 64) * 2 ^ 40) / 2 ^ 48
  inverse x κ e := (t x κ).1[e]
  phi x κ e := (t x κ).2[e]
/-- The printed programs at these series, with the direction as the code forms it. -/
def routine (ρ : Row) (t : Shape) : Routine ρ .spec :=
  { programs ρ (series t) with fix z e := (Sample.direction (List.ofFn fun j => (series t).normal (z j)))[e.val]! }
/-- The key holds the rest x of the game, on the scale and with the variances of the row. -/
def Holding (ρ : Row) (t : Nonce.Rest) (x : Pair) : Prop :=
  Flat t.x x ∧ t.scale = ρ.D ∧ t.v₁ = Spec.variance ρ false ∧ t.v₂ = Spec.variance ρ true ∧ t.v₀ = t.v₂
def latentOf (g : ℤ × (Fin 257 → ℤ)) (s : ℕ) : Latent := ⟨s, g.1, List.ofFn g.2⟩
def inverseScale (ρ : Row) : ℤ := ln2Wide * ρ.m₀ / (9 ^ 6 * 6)

/-- **The programs of the code are the printed ones.** The direction is the printed one if |z| lies from 2^-6 to 2^16. Each expanded
rotation has kept words. -/
def SamePrograms : Prop :=
  (∀ z : Fin 257 → ℤ, (2 ^ 74) ^ 2 ≤ ∑ j, z j ^ 2 → ∑ j, z j ^ 2 < (2 ^ 96) ^ 2 →
    ∀ e, (Sample.direction (List.ofFn z))[e.val]! = Spec.direction z e) ∧
  (∀ H seed i k, ∀ r ∈ Rotation.expand H seed i k, ∃ ω ∈ Rotation.spec.law.support, Turns r ω) ∧
  (∀ r ω y, Turns r ω → Rotation.apply r (List.ofFn y) = List.ofFn (Spec.turned ω y)) ∧
  (∀ ρ t x g (n : List R) w, Holding ρ t x → Flat n w → ∀ i : Fin (11 * 256),
    ((Nonce.centres 5 6 t ((List.ofFn g).take 256) n)[i.val / 256]!)[i.val % 256]! =
      Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g (Spec.flat w) i) ∧
  (∀ ρ κ g s c, Score.padded (inverseScale ρ) ρ.b (intProduct (.ofFn (selfAdjoint κ)) (chal c)) (latentOf g s) = Spec.padded ρ κ g.2 c) ∧
  ∀ θ z, Score.inUnits θ z = Spec.inUnits θ z
/-- **The series of the code are those that the game prints**, on kept words and in the 63 shells. -/
def SameSeries : Prop := ∀ t, (∀ x : Word 192, x.Kept → (series t).normal x = Spec.normal x) ∧
  (∀ s < 63, ∀ u, (series t).radius s u = Spec.radius s u) ∧ (series t).keep = Spec.keep
/-- **The rounder keeps as the table of precisions asks**, and the routine of the code meets that table if the series are sharp
and the printed programs meet it. -/
def Precise : Prop := (∀ t (c : ℤ), JointTest.Keeps (c / 2 ^ 64) fun v => (series t).keep c v / 2 ^ 64) ∧
  ∀ ρ t e, (series t).Sharp ρ → (programs ρ (series t)).Meets e → (routine ρ t).Meets e

/-! ## The laws -/

/-- The latent, and then the nonce, as Commit draws them. -/
def committing (t : Nonce.Rest) (A : Vector (Vector Rq 5) 6) (x : Fixed) (s : ℕ × ℕ) (r : Rot) (f : Flow) (i : ℕ) :
    Option ((Latent × Nonce) × ℕ) :=
  let l := Sample.latent x s r f i
  (Nonce.build t A 8184 (l.1.g.take 256) f l.2).map fun y => ((l.1, y.1), y.2)
/-- A row of the game, with blocks of any size. -/
def Listed (ρ : Row) : Prop := ∃ r ∈ rows, ρ = { r with K := ρ.K }
/-- **On uniform bytes the three draws of an attempt have the laws of the game**, at the routine, which has the code's direction.
Each law is that of the value of one draw. GameStreams joins the draws of a call and has the counts of tries, which the crate
opens. No claim goes from seeds to uniform streams, or gives a law for the words of a rotation, shifts or masks. -/
def Laws : Prop := ∀ ρ, Listed ρ → ∀ shape, let D := (routine ρ shape).draws
  (∀ κ, HasLaw Sample.fix (fun x => ((⟨κ, fn x.a, x.j, x.j'⟩ : Entry), fn x.direction)) (D.listed κ)) ∧
  (∀ t A (k : Public) x (e : Entry) a (w : Twist .spec) r (fixed : Fixed), Holding ρ t x → shape x e.κ = (t.inverse, t.phi) →
    SameMatrix A k → Turns r w.word →
    fixed.direction = List.ofFn a → fixed.j = e.j.val → fixed.j' = e.j'.val →
    HasLaw (committing t A fixed (w.shift.val, w.shift'.val) r) (fun y => (((y.1.rho + 2 ^ 53) / 2 ^ 54, y.1.rho, fn y.1.g),
      ((fun j => (y.2.y[j.val / 256]!)[j.val % 256]!, fun j => (y.2.y[5 + j.val / 256]!)[j.val % 256]!) : Pair)))
      (D.committed k.1.2 x (e, a) w)) ∧
  ∀ x κ g s c, HasLaw (Score.dithered (Score.padded (inverseScale ρ) ρ.b (intProduct (.ofFn (selfAdjoint κ)) (chal c)) (latentOf g s)))
    id (D.scored x κ g c)

/-! ## The code's samplers in the game -/

/-- The routine as the samplers of a game. A twist turns as a rotation if its words are kept and give the vectors. -/
def kit (ρ : Row) (Δ rules heavy) (shape : Shape) : Kit ⟨ρ, .spec, Δ, rules, heavy⟩ where
  D := (routine ρ shape).draws
  fixed x := fn x.direction
  latent l := (l.rho, fn l.g)
  turns r w := Turns r w.word ∧ w.word ∈ Rotation.spec.law.support
/-- The samplers of O are the programs of Parts, at the row ρ, the key's values t and the matrix A. -/
def Programs (O : Outside) (ρ : Row) (t : Nonce.Rest) (A : Vector (Vector Rq 5) 6) : Prop :=
  O.fix = Sample.fix ∧ (O.latent = fun x s r f i => some (Sample.latent x s r f i)) ∧ O.nonce = Nonce.build t A 8184 ∧
  O.padded = Score.padded (inverseScale ρ) ρ.b ∧ O.dithered = Score.dithered
/-- **The code's samplers are lawful.** Let kappa be the self-adjoint element of the dealer's half, and let the key hold the rest
of the party with the values of shape. On a row of Table 1, own has these programs. -/
def Serves : Prop :=
  (∀ ρ Δ rules heavy shape O t A (κ : Key) i (k : Public) d, Listed ρ → Programs O ρ t A → SameMatrix A k →
    (∀ S, across (G := ⟨ρ, .spec, Δ, rules, heavy⟩) S (·.val) = κ.set → let x := Δ.rest d S i; let h := Δ.shape x
      κ.kappa = .ofFn (selfAdjoint h) ∧ Holding ρ t x ∧ shape x h = (t.inverse, t.phi)) →
    @Lawful _ (kit ρ Δ rules heavy shape) O κ i k d) ∧
  ∀ [glaze.Ext] g A L K Z a, Made g A L → params.ROWS = .ok a → g.row ∈ a.val → (keyOf K).Fits (own g A L K Z) (setting g) →
    ∃ ρ ∈ rows, ∃ A', HEq A A' ∧ ρ.N = g.row.n.val ∧ ρ.T = g.row.signers.val ∧ Programs (own g A L K Z) ρ (Nonce.restOf K.tested) A' ∧
      (Nonce.restOf K.tested).v₁ = Spec.variance ρ false ∧ (Nonce.restOf K.tested).v₂ = Spec.variance ρ true

def Claim : Prop := (Steps ∧ Whole ∧ Besides) ∧ (SameRows ∧ Tables ∧ SameSteer ∧ SameCells) ∧ SameForm ∧ SamePrograms ∧ SameSeries ∧
  Precise ∧ Laws ∧ Serves
/-- Witness: the premises of Whole hold together for the crate's own code and the routine, at a row of the game with blocks of
one attempt, on a history with a reply to Pool1. The history has no Score, so the premise on steering is not tried. -/
def Met : Prop := Words64 → ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (L : Argument.Level) (K : session.Key) (Z : Prover)
  (ρ : Row), ∃ Δ rules heavy shape, let G : Game := ⟨ρ, .spec, Δ, rules, heavy⟩; let _ := kit ρ Δ rules heavy shape
  ∃ (T : Table G) (i : Party G.ρ) (s₀ : St G), let O := own g A L K Z
  Listed ρ ∧ Premises g K O ranges ∧ (∀ z, Reads O z (T z)) ∧ Keyed O (setting g) (keyOf K) i s₀ ∧ (∀ id, s₀.1.2.1.pools id = none) ∧
  ∃ h σ, Tame O g K T s₀.1.1 h σ ∧ (h.filterMap poolIn).Nodup ∧ ∃ e ∈ h, Started e

end Refine.Glaze.Play
