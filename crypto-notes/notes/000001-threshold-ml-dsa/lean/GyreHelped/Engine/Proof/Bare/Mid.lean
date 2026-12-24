import GyreHelped.Engine.Statement.Bare
import GyreHelped.Proof.Layer.TopOuter
/-! # The middle run of the bare layer's reduction

After the forger of the bare layer names the keys, `toLayer` runs it above the signing layer. This file names that joint run
one ask at a time (`compHost`, on the joint state of `toLayer` and the signing layer), and a *middle* run (`midHost`) that
differs from it in one place: at round 3 an honest signer reads `G` at its seed first from `toLayer`'s own table, where a
call made before the nonce had a number put a value. The map `toBare` reads a joint state as a state of the bare layer: the
shares of each nonce collect at the honest signer of lowest index, each pad takes the difference between the two layers' messages,
and the two tables of `G` join, `toLayer`'s first. The proof shows that the bare layer's run is the middle run read through
`toBare`, that the middle run and the joint run agree until a seed of an honest signer meets `toLayer`'s table (`Bad`), and
that this happens with chance at most `Q/|F|`. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf muOf dot packE packMask)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

/-- The joint state: `toLayer`'s and the signing layer's. -/
abbrev Joint (ν : Type) (L : LockField) (N : ℕ) := Late ν L N × Layer.State L N
/-- `toLayer`'s own table read by numbers: its value at the name of nonce `n`. -/
def Late.byNumber {L : LockField} {N : ℕ} (lt : Late ν L N) : Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq) := fun k =>
  match lt.handed[k.1.1]? with
  | some h => lt.table ((h.name, k.1.2), k.2.1, k.2.2)
  | none => none
/-- The number and the signing layer's record of a name's nonce. -/
def Joint.at {L : LockField} {N : ℕ} (u : Joint ν L N) (name : ν) : Option (ℕ × NonceRec L N) :=
  (u.1.find name).bind fun f => (u.2.nonces[f.1]?).map (f.1, ·)

section Hosts
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C P : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The honest holders of the bare layer with the draws made when they are needed: the honest keys at the ask `keys`, and
each hand-off's values at the hand-off, with no cap on their count. The rounds are those of `parties`. -/
def inlineParties : (x : (W H expandA).Q ⊕ Ask ν L N) → State ν L N →
    (W H expandA).Prog (Two (W H expandA).R Ask.Reply x × State ν L N)
  | .inr (.keys named), st =>
    match st.K with
    | some _ => pure ((), st)
    | none => do
      let K₀ ← sample (unif (Fin N → Fin L.ℓ → L.F))
      pure ((), { st with K := some fun i => if i ∈ C then named i else K₀ i })
  | .inr (.handoff name d S named coord), st =>
    match st.K with
    | none => pure (false, st)
    | some K => if S.card ≠ T ∨ st.nonces name ≠ none then pure (false, st) else do
      let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16))); let e ← sample maskKey
      let x := scaled a.2 xi (image a.2 e) u
      let E := packE (digits d (rounded d x u))
      let total : Share L N := (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x)))
      let r : NonceRec L N := ⟨d, S, handShares S C total named coord, fun _ => none, fun _ => none, fun _ => none⟩
      pure (true, { st with count := st.count + 1, nonces := update st.nonces name (some r) })
  | x, st => parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s (PK.of a (image a.2 s)) C P 0
      (fun i : Fin 0 => i.elim0) x st

/-- The honest holders of the bare layer with the draws inline, one ask at a time, as laws. -/
def bareHost (x : (W H expandA).Q ⊕ Ask ν L N) (st : State ν L N) : PMF (Two (W H expandA).R Ask.Reply x × State ν L N) :=
  law (inlineParties H expandA L T a s C P x st)

/-- The signing layer's honest holders with one change: at round 3 an honest signer reads `G` at its seed first from
`own`, and writes that value into the table. -/
def partiesMid (own : Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) :
    (y : (W H expandA).Q ⊕ Layer.Ask L N) → Layer.State L N →
      (W H expandA).Prog (Two (W H expandA).R Layer.Ask.Reply y × Layer.State L N)
  | .inr (.round3 n j psi psi'), st =>
    match st.nonces[n]? with
    | some r =>
      match r.msg1 j, r.e2 j with
      | some msg, some e => if r.v3 j = none then do
          let mu ← digest (fun x => (pure (H x) : (W H expandA).Prog Out)) (PK.of a (image a.2 s)) msg
          let w1 := highOfPacked r.d e
          let c := Wrapped.chal H mu w1
          let st := { st with nonces := st.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) } }
          if Passes r.d (image a.2 s) c (w1, psi, psi') then do
            let g ← sample (unif L.F)
            let (mask, table) ← match own ((n, msg, e, psi, psi'), j, g) with
              | some v => pure (v, update st.table ((n, msg, e, psi, psi'), j, g) (some v))
              | none => oracleAt st.table ((n, msg, e, psi, psi'), j, g)
            let (p, pads) ← padAt (r.S \ C) st.pads3 (n, msg, e, psi, psi')
            let lock := lockOf L r.S j (r.share j) (key j) (K j) g c (image a.2 s) (L.pack (e, psi, psi'))
            pure (some (((r.share j).2.2.2.1 + mask, lock) + p j), { st with pads3 := pads, table := table })
          else pure (none, st)
        else pure (none, st)
      | _, _ => pure (none, st)
    | none => pure (none, st)
  | y, st => Layer.parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s (PK.of a (image a.2 s)) C K key y st

/-- `toLayer` above a version of the signing layer whose round 3 reads `own lt` first, one ask at a time. -/
def jointHost (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) (x : (W H expandA).Q ⊕ Ask ν L N)
    (u : Joint ν L N) : PMF (Two (W H expandA).R Ask.Reply x × Joint ν L N) :=
  (lawWith (fun y st => law (partiesMid H expandA L T a s C K key (own u.1) y st))
    (late H expandA L (a, image a.2 s) C (viewOf C key) x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
/-- `toLayer` above the signing layer. -/
abbrev compHost := jointHost H expandA L T a s C K key (ν := ν) fun _ _ => none
/-- The middle run: round 3 reads `toLayer`'s own table first. -/
abbrev midHost := jointHost H expandA L T a s C K key (ν := ν) Late.byNumber
end Hosts

/-! ## Reading a joint state as a state of the bare layer -/

section ToBare
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The shares of a nonce with the honest total at the honest signer of lowest index. -/
def barShares (r : NonceRec L N) : Fin N → Share L N := fun j =>
  if (r.S \ C).min = (j : WithTop (Fin N)) then ∑ i ∈ r.S \ C, r.share i else 0
/-- The challenge of a digest of rounds 2 and 3. -/
def chalAt (r : NonceRec L N) (msg : Bytes) (e : Fin 308 → Fq) : Fin 256 → ℤ :=
  Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e)
/-- Round 1: the signing layer's message less the bare layer's, at each honest signer. -/
def shift1 (r : NonceRec L N) : Fin N → Fin 308 → Fq := fun j =>
  if j ∈ r.S \ C then (r.share j).2.2.1 - (barShares L C r j).2.2.1 else 0
/-- Round 2 at the challenge `c`: the signing layer's message, with what `toLayer` adds at the honest signer of lowest index, less
the
bare layer's message, at each honest signer. -/
def shift2 (r : NonceRec L N) (c : Fin 256 → ℤ) : Fin N → Vec 5 Fq × Vec 6 Fq := fun j =>
  if j ∈ r.S \ C then
    ((r.share j).1 - (barShares L C r j).1 + 8 • scale c (weight r.S j • ((key j).1 - (keyOf L a.2 s P K j).1)),
      (r.share j).2.1 - (barShares L C r j).2.1 +
        16 • a.2.app (scale c (weight r.S j • ((key j).1 - (keyOf L a.2 s P K j).1)))) +
    (if (r.S \ C).min = (j : WithTop (Fin N)) then added2 a.2 C r.S (viewOf C key) c else 0)
  else 0
/-- Round 3 at the challenge `c`, the same: the seed and `G` cancel. -/
def shift3 (r : NonceRec L N) (c : Fin 256 → ℤ) : Fin N → Third L N := fun j =>
  if j ∈ r.S \ C then
    ((r.share j).2.2.2.1 - (barShares L C r j).2.2.2.1, fun i => if i ∈ r.S then
      (r.share j).2.2.2.2 i - (barShares L C r j).2.2.2.2 i +
        ∑ k, c k • (weight r.S j • ((key j).2 i k - (keyOf L a.2 s P K j).2 i k)) else 0) +
    (if (r.S \ C).min = (j : WithTop (Fin N)) then ((0 : Fin 640 → Fq), added3 C r.S (viewOf C key) c) else 0)
  else 0
/-- **A joint state read as a state of the bare layer.** -/
def toBare (u : Joint ν L N) : State ν L N where
  K := some K
  count := u.2.nonces.length
  nonces name := (u.at name).map fun f => { f.2 with share := barShares L C f.2 }
  pads1 d := (u.at d.1).bind fun f => (u.2.pads1 (f.1, d.2)).map (· + shift1 L C f.2)
  pads2 d := (u.at d.1).bind fun f =>
    (u.2.pads2 (f.1, d.2)).map (· + shift2 L a s C P K key f.2 (chalAt H L a s f.2 d.2.1 d.2.2))
  pads3 d := (u.at d.1).bind fun f =>
    (u.2.pads3 (f.1, d.2)).map (· + shift3 L a s C P K key f.2 (chalAt H L a s f.2 d.2.1 d.2.2.1))
  table k := match u.1.table k with
    | some v => some v
    | none => (u.1.find k.1.1).bind fun f => u.2.table ((f.1, k.1.2), k.2.1, k.2.2)
end ToBare

/-! ## Invariants, the bad event and the potential -/

section Inv
variable {L : LockField} {N : ℕ} (T : ℕ)
/-- What the joint run keeps: one record of `toLayer` for each nonce of the signing layer, with the same `D`, signers and
progress of rounds 1 and 2; signers of `T` holders; and pads and values of `G` only at numbers that exist. -/
structure Inv (u : Joint ν L N) : Prop where
  (len : u.1.handed.length = u.2.nonces.length)
  (same : ∀ (n : ℕ) (h : Handed ν N) (r : NonceRec L N), u.1.handed[n]? = some h → u.2.nonces[n]? = some r →
    h.d = r.d ∧ h.S = r.S ∧ h.msg1 = r.msg1 ∧ h.e2 = r.e2 ∧ r.S.card = T)
  (pads1 : ∀ d, u.2.pads1 d ≠ none → d.1 < u.2.nonces.length)
  (pads2 : ∀ d, u.2.pads2 d ≠ none → d.1 < u.2.nonces.length)
  (pads3 : ∀ d, u.2.pads3 d ≠ none → d.1 < u.2.nonces.length)
  (table : ∀ k, u.2.table k ≠ none → k.1.1 < u.2.nonces.length)
/-- An honest signer has answered round 3 of the nonce of a name. -/
def Drawn (u : Joint ν L N) (name : ν) (j : Fin N) : Prop := ∃ f, u.at name = some f ∧ f.2.v3 j ≠ none
/-- **Bad**: the two tables of `G` both hold a value at one point of a nonce with a number. -/
def Bad (u : Joint ν L N) : Prop :=
  ∃ k f, u.1.table k ≠ none ∧ u.1.find k.1.1 = some f ∧ u.2.table ((f.1, k.1.2), k.2.1, k.2.2) ≠ none
/-- The points of `toLayer`'s table at which an honest seed may still fall. -/
def pending (u : Joint ν L N) : Set (D3 ν × Fin N × L.F) := {k | u.1.table k ≠ none ∧ ¬ Drawn u k.1.1 k.2.1}
/-- The potential: the bad event, and `1/|F|` for each pending point. -/
def Psi (u : Joint ν L N) : ℝ≥0∞ := ind (Bad u) + (pending u).encard * (Fintype.card L.F : ℝ≥0∞)⁻¹
end Inv
end GyreHelped.Engine.Bare
