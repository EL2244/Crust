import Common.OracleGames.Statement.Base
import Rime.Mldsa87.Proof.MarkPolySpec
import Rime.Mldsa87.Proof.ToolTvSpec
import Rime.Proof.Lemmas.Gaussian.HintDefs2
/-! # The step to the gadget, over a table

The theorem behind the step from real columns to the gadget, with the game and the adversary folded into a table. A
tape fixes all that a commitment can show: its columns, its cells and one entry for each value of μ. An entry has a
part that hash calls read, the digits and the rest (in the game, the session identifier), and a part that only the one
Sign reads: none for an abort, and else the cores and the hints. A hint here is the mix of the columns plus a free
part, and not a hint of ML-DSA. The table V gives the chance of a win on fixed tapes, split by the entry on which each
commitment is asked. Laws are exact, and no cost of a solver is counted. -/
open Common
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding (Ex ind Scheme)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Hybrids (coin cond wP)
open Rime.Lemmas.GaussianHints (Within)

abbrev unif (α : Type) [Fintype α] [Nonempty α] : PMF α := PMF.uniformOfFintype α
/-- True with the chance p. -/
def bias (p : ℝ) : PMF Bool := coin (ENNReal.ofReal p)
/-- μ with the chance p, and else ν. -/
def mix {α : Type} (p : ℝ) (μ ν : PMF α) : PMF α := (bias p).bind fun b => if b then μ else ν

/-- Digits and a rest, with the hidden answer. -/
abbrev Entry (U Y X Hn : Type) := (U × Y) × Option (X × Hn)
/-- Columns, cells and an entry for each value of μ. -/
abbrev Tape (M U Y X Hn Dm Dt : Type) := Dm × Dt × (M → Entry U Y X Hn)
/-- V ts a is the chance of a win on the tapes ts in which commitment θ is asked on the entry a θ, or never if a θ is
none. -/
abbrev Table (n : ℕ) (M U Y X Hn Dm Dt : Type) := (Fin n → Tape M U Y X Hn Dm Dt) → (Fin n → Option M) → ℝ≥0∞
abbrev Twin (M U Y X Hn Dm Dt : Type) := Tape M U Y X Hn Dm Dt × (M → Entry U Y X Hn)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M]

def tape (D : Dm) (d : Dt) (L : PMF (Entry U Y X Hn)) : PMF (Tape M U Y X Hn Dm Dt) :=
  (piPMF fun _ : M => L).map fun f => (D, d, f)
def hide (j : Option M) (t : Tape M U Y X Hn Dm Dt) : Tape M U Y X Hn Dm Dt :=
  (t.1, t.2.1, fun m => ((t.2.2 m).1, if j = some m then (t.2.2 m).2 else none))
def W (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) : ℝ≥0∞ :=
  Ex (piPMF μ) fun ts => ∑ a, V ts a
def upon (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (asked : Bool) : Table n M U Y X Hn Dm Dt :=
  fun ts a => if (a θ).isSome = asked then V ts a else 0
/-- The chances sum to at most 1, a hidden part is read only at the entry that is asked, and a commitment is asked only on
an entry that passes both checks. -/
structure Sound (ok : U → Prop) (pass : Y → Prop) (V : Table n M U Y X Hn Dm Dt) : Prop where
  mass : ∀ ts, ∑ a, V ts a ≤ 1
  reads : ∀ ts a, V ts a = V (fun θ => hide (a θ) (ts θ)) a
  tests : ∀ ts a θ m, a θ = some m → ¬ (ok ((ts θ).2.2 m).1.1 ∧ pass ((ts θ).2.2 m).1.2) → V ts a = 0
/-- Moving the law of one commitment's entries by at most δ moves the chance by at most the pair (x, e): √left ≤ √(right +
e) + x for the two chances. -/
def Entries (V : Table n M U Y X Hn Dm Dt) (δ : ℝ≥0∞) (x e : ℝ) : Prop :=
  ∀ (ts : Fin n → Tape M U Y X Hn Dm Dt) θ asked (L R : PMF (Entry U Y X Hn)), Rime.tv L R ≤ δ →
    let value := fun P => (Ex (tape (ts θ).1 (ts θ).2.1 P) fun t => ∑ a, upon V θ asked (update ts θ t) a).toReal
    Near (value L) (value R) x e
def pick (w : Fin n → Twin M U Y X Hn Dm Dt) (b : Fin n × M → Bool) : Fin n → Tape M U Y X Hn Dm Dt :=
  fun θ => ((w θ).1.1, (w θ).1.2.1, fun m => if b (θ, m) then (w θ).2 m else (w θ).1.2.2 m)
def oneHit (V : Table n M U Y X Hn Dm Dt) (sh : Fin n → Bool) (w : Fin n → Twin M U Y X Hn Dm Dt)
    (b : Fin n × M → Bool) : ℝ≥0∞ :=
  ∑ a, V (pick w b) a * ind (∃! θ, sh θ = true ∧ ∃ m, a θ = some m ∧ b (θ, m) = true)
/-- The chance of a win with exactly one ask on a marked entry, as a polynomial in the rate z of marks, has a size of at
most exp(c |z|) at each complex z. -/
def Marks (V : Table n M U Y X Hn Dm Dt) (c : ℝ) : Prop := ∀ sh w, Mark.Grows (fun b => (oneHit V sh w b).toReal) c

/-- A density on [0, 1], up to a factor. -/
def weight (C : ℝ) (n : ℕ) (s : ℝ) : ℝ := Real.exp ((C - 1) * n * s) * (1 + (C - 1) * s)
/-- The law of types: s has the density weight, and each commitment has type G with the chance s. -/
def kinds (C : ℝ) (n : ℕ) : PMF (Fin n → Bool) :=
  wP fun κ => ENNReal.ofReal (∫ s in (0 : ℝ)..1, weight C n s * ∏ θ, if κ θ then s else 1 - s)

variable [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
/-- The data of the step: the law of the matrix, the scheme of a commitment, the laws of the two summands of a column, the
test on the rest, the sampler with the cells that it serves, the table, the chance η₁ of type U and the chance η₂ that
a commitment of another type aborts. -/
structure Hop (𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type) (n : ℕ) [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y] where
  ν : PMF 𝒜
  Good : 𝒜 → Prop
  S : 𝒜 → Scheme Rm X Gf U Dm Dt Hn
  (PS PP : 𝒜 → PMF Rm)
  D_add : ∀ A b R R', (S A).D b (R + R') = (S A).D b R + (S A).D false R'
  pass : Y → Prop
  passes : (Finset.univ.filter pass).Nonempty
  op : 𝒜 → Dt → Cn → U × Option (X × Gf)
  serves : 𝒜 → Dt → Prop
  V : 𝒜 → Table n M U Y X Hn Dm Dt
  (η₁ η₂ : ℝ)
/-- A law that gives shared columns and one hint for each commitment, from each commitment's second summand and digits. -/
abbrev Challenge (n : ℕ) (Rm U Dm Hn : Type) := (Fin n → Rm × U) → PMF (Dm × (Fin n → Hn))

namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n) (A : 𝒜)

def blank : PMF (Entry U Y X Hn) := (unif (U × Y)).map (·, none)
def realWith (p : ℝ) (R : Rm) : PMF (Tape M U Y X Hn Dm Dt) := (H.S A).P.bind fun w =>
  mix p (tape ((H.S A).D false R) ((H.S A).rd0 w) blank) (tape ((H.S A).D false R) ((H.S A).rd0 w)
    ((unif (U × Y)).map fun v => (v, some (w.1, (H.S A).hint R v.1 w.2))))
def opened (d : Dt) : PMF (U × Option (X × Gf)) := (unif Cn).map (H.op A d)
def late (d : Dt) : PMF (U × Option (X × Gf)) := (unif U).bind fun u =>
  mix H.η₂ (PMF.pure (u, none)) ((Hybrids.cond (H.S A).P fun w => (H.S A).rd1 w u = d).map fun w => (u, some w))
def gadget (L : Dt → PMF (U × Option (X × Gf))) (R : Rm) : PMF (Tape M U Y X Hn Dm Dt) := (H.S A).mu.bind fun d =>
  tape ((H.S A).D true R) d ((prodPMF (L d) (unif Y)).map fun p =>
    ((p.1.1, p.2), p.1.2.map fun w => (w.1, (H.S A).hint R p.1.1 w.2)))
def kind (b : Bool) (R : Rm) : PMF (Tape M U Y X Hn Dm Dt) := if b then H.gadget A (H.opened A) R else H.realWith A H.η₂ R
def plain (b : Bool) : PMF (Tape M U Y X Hn Dm Dt) := (H.S A).PR.bind (H.kind A b)
def mute (D : Dm) : PMF (Tape M U Y X Hn Dm Dt) := (H.S A).mu.bind fun d => tape D d blank
def typeU : PMF (Tape M U Y X Hn Dm Dt) := (unif Dm).bind (H.mute A)
def typed (κ : Fin n → Bool) (θ : Fin n) : PMF (Tape M U Y X Hn Dm Dt) := mix H.η₁ (H.typeU A) (H.plain A (κ θ))

/-- The chance of a win on a good matrix with real commitments. -/
def before : ℝ := (Ex H.ν fun A => ind (H.Good A) *
  W (H.V A) fun _ => (H.S A).PR.bind (H.realWith A (1 - (1 - H.η₁) * (1 - H.η₂)))).toReal
/-- The same when each commitment has type U or G. -/
def after : ℝ := (Ex H.ν fun A => ind (H.Good A) * W (H.V A) (H.typed A fun _ => true)).toReal

def testU (θ : Fin n) (D : Dm) : ℝ≥0∞ := W (H.V A) (update (fun k => mix H.η₁
  (if k < θ then H.typeU A else (H.S A).PR.bind fun R => H.mute A ((H.S A).D false R)) (H.plain A false)) θ (H.mute A D))
def testN (b : Bool) (θ : Fin n) (κ : Fin n → Bool) (D : Dm) : ℝ≥0∞ :=
  W (upon (H.V A) θ false) (update (H.typed A κ) θ (H.mute A ((H.S A).D b 0 + D)))
def others (κ : Fin n → Bool) (Ds : Dm) (k : ℕ) (θ : Fin n) : PMF (Tape M U Y X Hn Dm Dt) := mix H.η₁
  (if θ.val < k then (H.PP A).bind fun R' => H.mute A (Ds + (H.S A).D false R') else H.typeU A) (H.plain A (κ θ))
def testS (b : Bool) (θ θ' : Fin n) (κ : Fin n → Bool) (D : Dm) : ℝ≥0∞ :=
  Ex (H.PS A) fun R => Ex (H.PP A) fun R' => W (upon (H.V A) θ true) (update (update
    (H.others A κ ((H.S A).D b R) θ') θ' (H.mute A ((H.S A).D b R + D))) θ (H.kind A b (R + R')))
def shadow (Ds : Dm) (q : Rm × U) (h : Hn) : PMF (Twin M U Y X Hn Dm Dt) :=
  let D := Ds + (H.S A).D false q.1
  (H.S A).Px.bind fun x => (bias H.η₂).bind fun stop => (tape D ((H.S A).rdB x h D q.2) blank).bind fun t =>
    (piPMF fun _ : M => PMF.uniformOfFinset _ H.passes).map fun y =>
      (t, fun m => ((q.2, y m), if stop then none else some (x, h)))
def marked (J : Challenge n Rm U Dm Hn) (κ : Fin n → Bool) (b : Fin n × M → Bool) : ℝ≥0∞ :=
  Ex (piPMF fun _ => bias H.η₁) fun sh => Ex (piPMF fun _ => prodPMF (H.PP A) (unif U)) fun q => Ex (J q) fun p =>
    Ex (piPMF fun θ => if sh θ then H.shadow A p.1 (q θ) (p.2 θ) else (H.plain A (κ θ)).map fun t => (t, t.2.2)) fun w =>
      oneHit (H.V A) sh w b
def testA (z : ℝ) (κ : Fin n → Bool) (J : Challenge n Rm U Dm Hn) : ℝ≥0∞ :=
  Ex (piPMF fun _ => bias z) (H.marked A J κ)
def gap (ρ : 𝒜 → PMF Rm) (test : 𝒜 → Dm → ℝ≥0∞) : ℝ :=
  (Ex H.ν fun A => Ex (ρ A) fun R => test A ((H.S A).D false R)).toReal - (Ex H.ν fun A => Ex (unif Dm) (test A)).toReal

def Smooth (b : ℝ≥0) : Prop :=
  ∀ A, H.Good A → ∀ h D u, Within b ((H.S A).Px.map fun x => (H.S A).rdB x h D u) (H.S A).mu
def Splits (cc : ℝ≥0) : Prop := ∀ A, Within cc (H.S A).PR ((H.PS A).bind fun R => (H.PP A).map (R + ·))
def Hinted (J : Bool → 𝒜 → Challenge n Rm U Dm Hn) (ch : ℝ≥0) : Prop := ∀ b A q θ, (H.S A).ok (q θ).2 →
  Within ch ((J b A q).map fun p => (p.1, p.2 θ))
    ((H.PS A).bind fun R => (H.S A).Pg.map fun g => ((H.S A).D b R, (H.S A).hint (R + (q θ).1) (q θ).2 g))

def bad : ℝ := (Ex H.ν fun A => ind (¬ H.Good A)).toReal
def far : ℝ≥0∞ := ⨆ (A) (d) (_ : H.Good A ∧ H.serves A d), Rime.tv (H.late A d) (H.opened A d)
def lost : ℝ := (Ex H.ν fun A => ind (H.Good A) * Ex (H.S A).mu fun d => ind (¬ H.serves A d)).toReal
def share : ℝ := (Finset.univ.filter H.pass).card / Fintype.card Y
def termA {ι : Type} (ρ : PMF (Fin n → Bool)) (J : Bool → 𝒜 → Challenge n Rm U Dm Hn) (I : Finset ι) (z u : ι → ℝ) : ℝ :=
  let chance := fun j b => (Ex H.ν fun A => Ex ρ fun κ => H.testA A (z j) κ (J b A)).toReal
  max 0 (∑ j ∈ I, u j * (chance j false - chance j true))
def termS (ρ : PMF (Fin n → Bool)) : ℝ :=
  let side := fun b => ∑ θ, ∑ θ', H.gap H.PP fun A D => Ex ρ fun κ => H.testS A b θ θ' κ D
  max 0 (-side false) + max 0 (side true)
def termN (ρ : PMF (Fin n → Bool)) : ℝ :=
  let side := fun b => ∑ θ, H.gap (fun A => (H.S A).PR) fun A D => Ex ρ fun κ => H.testN A b θ κ D
  max 0 (side false - side true)
def termU : ℝ := max 0 (∑ θ, H.gap (fun A => (H.S A).PR) fun A => H.testU A θ)
/-- The price of the step, from the terms of the four solvers, the rates, the gains, and a free number y. -/
def tok (a s nv u total err x e y : ℝ) : ℝ := (1 - H.η₁) * (H.share / H.η₁ * (a + total * H.bad + err) + H.η₁ * s + nv +
  3 * n * H.bad + 2 * n * ((1 + 1 / y) * x ^ 2 + e + H.lost)) + H.η₁ * u + H.bad
end Hop
/-- The factor of the step. -/
def grow (b C : ℝ) (n : ℕ) : ℝ := b ^ n * Real.exp ((C - 1) * n) * C

/-- The theorem over a table: before is at most grow times the sum of after and tok, under the lattice premises Smooth,
Splits and Hinted, for a table that meets Sound, Entries and Marks, and for rates that meet Nodes. -/
def JO : Prop := ∀ (𝒜 Rm X Gf U Y Cn Dm Dt Hn M ι : Type) (n : ℕ) [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm]
  [Fintype Y] [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n) (J : Bool → 𝒜 → Challenge n Rm U Dm Hn) (b cc ch : ℝ≥0) (C c x e y err : ℝ)
  (I : Finset ι) (z u : ι → ℝ), 0 < H.η₁ → H.η₁ ≤ 1 → 0 ≤ H.η₂ → H.η₂ ≤ 1 → 1 ≤ b → 1 ≤ cc → 1 ≤ ch → 0 < y → 0 ≤ e →
  ((cc : ℝ) * ch * b ^ (n + 1)) ^ 2 * (1 + y) ≤ C → H.Smooth b → H.Splits cc → H.Hinted J ch →
  (∀ A, Sound (H.S A).ok H.pass (H.V A)) → (∀ A, H.Good A → Entries (H.V A) H.far x e ∧ Marks (H.V A) c) →
  Mark.Nodes c I z u err → (∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1) →
  let ρ := kinds C n
  H.before ≤ grow b C n *
    (H.after + H.tok (H.termA ρ J I z u) (H.termS ρ) (H.termN ρ) H.termU (∑ j ∈ I, |u j|) err x e y)
end Rime.Lemmas.OneRound.Tok
