import Refine.Seed.Statement.Batch
import Refine.Seed.Statement.LockTop
import Seed.Statement.PhaseKeys

/-!
# The law of the keys on the code's layout

Seed.Statement.PhaseKeys and Seed.Statement.KeyLayout index values, digits and tails by view and place. The code
numbers them, the keys of the views that get one follow each other in its list, and the vector t opens in NTT form.
This file says the claims of these two files again for a game on the code's types, with the model's secret, unsign,
unpackLow, keyOf and cbd. Refine.Seed.Statement.KeyEpoch shows that such a game, with its values indexed by view, meets
the premise Keyish. The solver and the cover of the simulator are written out. On true values the opened list holds the bytes of the model's key and its
offset. The values that the simulator's world gives its challenger open to keys whose secrets have FIPS 203's
distribution, view by view, beside uniform digits. The matrix seed of uniform digits is within 2^-261 of uniform for
each view (Seed.Keys.RhoClose).

What is not claimed. The matrix is that of any function H.matrix; that it is SampleNTT is the claim Hash. The challenger
gets no values if more than f parties are left out or exposed when the phase goes on. The keys here are those of the
challenger's values. In the phase itself, the members' squares are theirs up to FalseSquares and a final root is theirs
up to FalseRoot, and no claim here ties the members' digits, list or leaves to them.
-/

noncomputable section
namespace Refine.Seed.KeyForms

open Classical varve Refine.Seed.Batch
open _root_.Seed (share chance)
open _root_.Seed.Keys (Vec Rho Mat app secret cbd rho pack)
open _root_.Seed.Setup (unsign unpackLow)
open _root_.Seed.Phase (Kinds Game Slot)

/-- FIPS 203's inverse NTT (Algorithm 10). -/
@[irreducible] def invNtt (g : Fin 256 → F) : Fin 256 → F := Seal.wrap <| fun m => (Standards.Fips203.NTTinv (.ofFn g))[m]
/-- The matrix whose transforms H.matrix gives on the bytes of the seed. -/
def matrixOf (H : Calls) (r : Rho) : Mat := fun i j => invNtt (block (H.matrix (LockTop.rhoBytes r) i.val j.val) 0)
/-- The n values of rank r in a list that holds n values a rank. -/
def chunk (n : ℕ) (l : List F) (r : ℕ) : Fin n → F := fun i => l.getD (n * r + i.val) 0

variable {st : setup.Setup} (H : Calls) (y : Slot (types st) → F) (ω : Fin (keys st * 44) → F)
/-- The opened list o from the place of rank r on. -/
def entry (o : Slot (types st) → F) (r : ℕ) : List F :=
  (listAt (keysWidth y) ((ranks y).length * 1229) o).drop (1229 * (ranks y).idxOf r)
/-- Values that give the pair z r at each rank r with a key, and the digits ω. -/
def placed (z : ℕ → Fin 2 → Vec) (v : Fin (keys st * 8268)) : F :=
  if v.val < keys st * 8224 then
    if v.val / 8224 ∈ ranks y then unsign (chunk 8224 (squaresList y) (v.val / 8224)) (z (v.val / 8224)) (.ofNat _ v.val) else 0
  else (List.ofFn ω).getD (v.val - keys st * 8224) 0
/-- The solver takes s = 0, e = t and the tail that gives the offset, as Seed.Phase.keySolve does. -/
def solve (o : Slot (types st) → F) : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F) :=
  (placed y ω fun r => ![0, fun i => invNtt (block (entry y o r) i.val)],
    fun g => - (entry y o (g.val / 205)).getD (1024 + g.val % 205) 0)
/-- A change of s whose packing is the change t of the tails, with a change of e that keeps A s + e, as
Seed.Phase.keyCover does. -/
def coverAt (t : Fin (keys st * 205) → F) : Fin (keys st * 8268) → F := placed y 0 fun r =>
  let s := unpackLow (chunk 205 (List.ofFn t) r)
  ![s, - app (matrixOf H (rho (chunk 44 (List.ofFn ω) r))) s]
/-- That change as a linear map, from its values on the unit vectors. -/
def cover : (Fin (keys st * 205) → F) →ₗ[F] (Fin (keys st * 8268) → F) :=
  (Pi.basisFun F _).constr F fun g => coverAt H y ω (Pi.single g 1)

variable (st) in
/-- The games on the code's types. -/
abbrev On (A : Kinds) (K Root : Type) := Game F A K (Fin (keys st * 8268 + 36) → F) (Columns st) (Batch.Places st)
  (Fin (keys st * 8268)) (Fin (keys st * 44)) (Fin (keys st * 205)) Root 36 st.f.val
variable {A : Kinds} {K Root C : Type} (w : On st A K Root) (m : _root_.Seed.Timelock.Kem C)

/-- The game w reads the code's layout and forms, with the written solver and cover. -/
def Coded : Prop := w.base.square = square st ∧ w.base.digit = digit st ∧
  (∀ y ω, w.base.lin y ω = linearPart (keysAt H y ω)) ∧ (∀ y ω, w.base.const y ω = keysAt H y ω 0) ∧
  w.solve = solve ∧ w.cover = cover H
/-- The entry of rank r, in the form of Batch.keyAt, from the pair x: FIPS 203's bytes, and pack(s) less the tail. -/
def published (τ : Fin (keys st * 205) → F) (r : ℕ) (x : Fin 2 → Vec) : List ℕ × List F :=
  (LockTop.ekBytes (m.keyOf (rho (chunk 44 (List.ofFn ω) r)) x).1, List.ofFn (pack (x 0) - chunk 205 (List.ofFn τ) r))
/-- What the list opened on the values a and the tails τ holds at rank r. -/
def openedKey (a : Fin (keys st * 8268) → F) (τ : Fin (keys st * 205) → F) (r : ℕ) : Option (List ℕ × List F) :=
  let y := w.squaresOf a; let ω l := a (w.base.digit l)
  Batch.keyAt y ω (w.base.lin y ω (a, τ) + w.base.const y ω) r
/-- On true values, a rank has an entry exactly if its values give a secret, and the entry is that secret's key. -/
def Gives : Prop := ∀ a τ, ∀ r < keys st, openedKey w a τ r =
  (secret (chunk 8224 (List.ofFn a) r)).map (published (fun l => a (w.base.digit l)) m τ r)
/-- Solver and cover meet the premises of Seed.Phase.Game.Ok. -/
def Solves : Prop := (∀ y t, let ω l := t.1 (w.base.digit l); let u := w.solve y ω (w.base.lin y ω t)
    (∀ l, u.1 (w.base.digit l) = ω l) ∧ w.base.lin y ω u = w.base.lin y ω t) ∧
  ∀ y ω t, (∀ l, w.cover y ω t (w.base.digit l) = 0) ∧ w.base.lin y ω (w.cover y ω t, t) = 0
variable [Fintype K]
/-- The secrets that the values a give, view by view. -/
def secrets (a : Fin (keys st * 8268) → F) (r : Fin (keys st)) : Option (Fin 2 → Vec) := secret (chunk 8224 (List.ofFn a) r)
variable (st) in
/-- Bits for the secret of each view, and digits. -/
abbrev Bits := (Fin (keys st) → Fin 8192 → Bool) × (Fin (keys st * 44) → F)
/-- For each fixed value a of the run's own values, the secrets of the second world have FIPS 203's distribution, view by
view and independently, beside uniform digits, and which views have keys follows from the squares. -/
def FreshKeys : Prop := ∀ a (D : (Fin (keys st) → Option (Fin 2 → Vec)) → (Fin (keys st * 44) → F) → Prop),
  share (fun z : w.Draws => let t := Game.target (w := w) z a; D (secrets t) fun l => t (w.base.digit l)) =
    share fun b : Bits st => D (fun r => (secrets a r).map fun _ => cbd (b.1 r)) b.2
/-- The same in the simulator's world, beside any adversary and the squares: the secrets, digits and keys of the
challenger's values t have the law of FIPS 203's key generation on uniform bits, under the seeds of uniform digits, at
the views with keys. -/
def KeyLaw : Prop := ∀ (α : Type) (𝒜 : w.Adversary α) τ (D : (Slot (types st) → F) →
    (Fin (keys st) → Option (Fin 2 → Vec)) → (Fin (keys st * 44) → F) → (Fin (keys st) → Option (List ℕ × List F)) → Prop),
  w.play false 𝒜 (fun _ _ σ => ∃ t ∈ σ.secret.join,
      D (w.squaresOf t) (secrets t) (fun l => t (w.base.digit l)) (openedKey w t τ ·)) =
    chance (fun (y : w.Draws × Bits st) x σ => (Game.reply y.1 σ false x, Game.step y.1 σ false x)) w.init 𝒜
      fun _ y σ => ∃ t ∈ σ.secret.join, D (w.squaresOf t) (fun r => (secrets t r).map fun _ => cbd (y.2.1 r)) y.2.2
        fun r => (secrets t r).map fun _ => published y.2.2 m τ r (cbd (y.2.1 r))

/-! ## The claims -/

/-- invNtt is the inverse of the NTT, and cover is coverAt. -/
def Written : Prop := (∀ g, nttOne (invNtt g) = g) ∧ (∀ f, invNtt (nttOne f) = f) ∧
  ∀ H st y ω t, cover (st := st) H y ω t = coverAt H y ω t
/-- The matrix of a KEM that the code's calls meet (Refine.Seed.LockTop.KemIs) is matrixOf. For each KEM with this matrix,
some Locks, not tied to the code's calls, meets KemIs. -/
def KemMatrix : Prop := ∀ [varve_keys.Ext] H, CallsAre H → (∀ L kem, LockTop.KemIs L kem → kem.Ex = matrixOf H) ∧
  ∀ kem, kem.Ex = matrixOf H → ∃ L, LockTop.KemIs L kem
/-- A game on the code's layout: solver and cover meet the premises of Seed.Phase.Game.Ok, and its keys are those of
each KEM with this matrix. -/
def Keys : Prop := ∀ H st (A : Kinds) (K Root : Type) [Fintype K] (w : On st A K Root), Coded H w →
  Solves w ∧ FreshKeys w ∧
    ∀ (C : Type) (m : _root_.Seed.Timelock.Kem C), m.Ex = matrixOf H → Gives w m ∧ KeyLaw w m

def Claim : Prop := Written ∧ KemMatrix ∧ Keys

end Refine.Seed.KeyForms
