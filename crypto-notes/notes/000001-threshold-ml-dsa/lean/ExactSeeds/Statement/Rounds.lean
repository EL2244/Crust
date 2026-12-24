import ExactSeeds.Statement.Batch
import ExactSeeds.Statement.Simulator
/-! # The batch in rounds, in place of the ideal preparation

The game of `Statement.Protocol` takes the preparation as ideal. Here the circuits of `Statement.Batch` run in its place, on values
and in the steps of the engine's functionality. The adversary names the known pieces as a batch begins. It then enters the
numbers of corrupt dealers, one family of lines at a time and in any order that the circuits allow, and it sees each value as
it opens. With each step it gives the public values that honest parties get. A false tie or a false value spoils the batch,
which shows all residues, all coins of the dealers and the carried parts. A simulator that sees the ideal preparation alone
gives the same game exactly.

**Where the model gives the adversary more than the design does.** A batch may begin and open values before all parties have
joined. It goes on, and counts its attempts, when it ends or is spoiled. Both need a request with `M` preparers, the Join of all honest ones and room under the
cap. If one of these is missing, the step is refused and changes nothing, also with a false tie or value. A party that passes closes the parts and attempts that
gave no output, which are asks of the adversary here. No wires exist under their names, and the model fills them with spare
draws.

**The order that the model fixes.** Six kinds of move stand for the 92 to 155 rounds of a batch. A family of lines enters whole, and all
honest parties get the same public values or the batch is spoiled. No claim in this file ties these moves to the engine or to its
rules (W1) to (W3). `ExactSeeds/Prep` treats the engine's functionality itself, for lines on codes.

**What the model takes as given.** Residues of lines and hidden summands of gates are drawn uniform, whatever the corrupt set is.
That honest dealers give such residues beside `f` corrupt ones is the matter of `Dealt` and `Statement.Dealings`, and `Statement.RealDealers`
joins real dealers to this game. The known summands of gates are fixed as a batch begins. A request may have any size, and the counts of
lines, the rest and the ties may be any functions of it. The bound says nothing for a program or dealing that solves a hard problem. The
reduction runs its test of ties, compares public values whole, and makes a conditional draw at a spoil, with no claim on the cost.
`Statement.Redraw` writes this draw out line by line, and has the same claims for a reduction that runs it. The game is for one key.
`Statement.RoundsViews` treats views, approvals and many keys, and `Statement.RoundsViewsRuns` output and honest runs. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Function Common Common.Regularity Lines Protocol Matrix
open scoped BigOperators

variable {N : ℕ} {G : Program N}
/-- How the entries of lines come from dealers. The hidden pieces of honest dealers are given by the residues and by a *rest*
that is independent of them (`Dealt`). A tie reads known pieces, named numbers and, for the rounding, the differences. True ties give true lines (`sound`). -/
structure Dealing (G : Program N) where
  (Pieces Rest Named : Type)
  rest : BatchReq N → PMF Rest
  known : Pieces → Known G.f
  Tie : BatchReq N → Pieces → Family → Named → (ℕ → Vec 6 Fq) → Prop
  entries : BatchReq N → Pieces → Rest → Residues → (Family → Option Named) → (ℕ → Vec 6 Fq) → Entries G
  sound : ∀ r p κ ξ e D F y, e F = some y → Tie r p F y (if F = .round then D else 0) → (entries r p κ ξ e D).True r ξ D F
/-- What the adversary knows of a batch: matrix, index, request, known pieces, named numbers, and what has opened. -/
structure Note (Δ : Dealing G) where
  (A : Mat) (b : ℕ) (r : BatchReq N) (pieces : Δ.Pieces) (named : Family → Option Δ.Named) (seen : Opened)
def Opened.blank : Opened := ⟨0, 0, fun _ _ => none, fun _ _ _ => none, 0⟩
/-- The coefficients of `y` on carried parts, and zeros elsewhere. -/
def carried (b : ℕ) (r : BatchReq N) (y : ℕ → Vec 5 ℤ) (a : ℕ) : Vec 5 ℤ := fun t =>
  let p := r.attempts.getD a default
  if a < r.attempts.length ∧ (if t.val < 768 then p.1.1 else p.2.1) ≠ b then y a t else 0
variable {Δ : Dealing G}
def Note.Has (z : Note Δ) (F : Family) : Prop := z.named F ≠ none
def Note.start (z : Note Δ) (y : ℕ → Vec 5 ℤ) : Start G := ⟨z.A, z.b, z.r, carried z.b z.r y, Δ.known z.pieces⟩
def Note.run (z : Note Δ) (y : ℕ → Vec 5 ℤ) (ξ : Residues) (κ : Δ.Rest) : Run G :=
  ⟨z.start y, ξ, Δ.entries z.r z.pieces κ ξ z.named z.seen.diff⟩
/-- All families are entered, and the part gives output. -/
def Note.Gives (z : Note Δ) (P : Part) (i : ℕ) : Prop := (∀ F, z.Has F) ∧ z.seen.Gives G z.b z.r P i
/-- The rule of the simulation. The adversary's values are a note and all openings. The coins are the note, the values of the
batch, the residues of all lines but masks, drawn given all this, and the rest. If a family of lines is not entered, the new parts were
never made, and the residues are drawn for spare parts. -/
def Dealing.rule (Δ : Dealing G) : Rule where
  Z := Note Δ × Opened
  Coins := Note Δ × Made × Residues × Δ.Rest
  coins := fun (z, o) m => do
    let (k, f, _) ← ideal G z.r
    let ξ ← redraw G (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates)
    pure (z, m, { ξ with mask := 0 }, ← Δ.rest z.r)
  place := fun (z, m, _) i => fun
    | .low => places G .low {t | kindW (z.A.app (modq (m.nonces i)) t) ≠ .far}
    | .kept => places G .kept {t | kindY (m.kept i t) ≠ .far}
    | .fresh => places G .fresh {t | kindY (m.fresh i t) ≠ .far}
  number := fun (z, m, ξ, κ) ζ i P j => .ofNat _ ((z.run m.nonces { ξ with mask := ζ } κ).number P i j)

/-! ## The steps of a batch -/

/-- An ask of `Statement.Protocol`, or a step of batch `b`. `given` is what honest parties got as the public values so far. -/
inductive Move (Δ : Dealing G)
  | outer (x : Ask N Δ.rule)
  | begin (b : ℕ) (p : Δ.Pieces)
  | enter (b : ℕ) (F : Family) (y : Δ.Named) (given : Opened)
  | finish (b : ℕ) (given : Opened)
abbrev Shown (Δ : Dealing G) := Answer Δ.rule ⊕ Opened
/-- The requests in order, the batches that have gone on, and the notes of those that have begun. -/
structure Desk (Δ : Dealing G) where (reqs : List (BatchReq N)) (gone : ℕ → Bool) (note : ℕ → Option (Note Δ))
section Steps
variable {Q₀ Q σ τ : Type} {R₀ : Q₀ → Type} {R : Q → Type}
/-- What stands behind the steps: the parties with their functionalities, the draw of a batch, and what it opens. -/
structure Back (Δ : Dealing G) (R₀ : Q₀ → Type) (R : Q → Type) (σ : Type) where
  base : (x : Q₀ ⊕ Ask N Δ.rule) → σ → Prog Q R (Two R₀ (fun _ => Answer Δ.rule) x × σ)
  start : ℕ → BatchReq N → σ → Prog Q R σ
  opened : Note Δ → σ → Opened
/-- The steps, which are the same in the game and in the simulation. -/
def steps (A : Mat) (back : Back Δ R₀ R σ) :
    (x : Q₀ ⊕ Move Δ) → Desk Δ × σ → Prog Q R (Two R₀ (fun _ => Shown Δ) x × Desk Δ × σ)
  | .inl y, (d, s) => (fun a => (a.1, d, a.2)) <$> back.base (.inl y) s
  | .inr move, (d, s) =>
    let no : Prog Q R (Shown Δ × Desk Δ × σ) := pure (.inl .refused, d, s)
    let pass (x : Ask N Δ.rule) (d : Desk Δ) (s : σ) : Prog Q R (Shown Δ × Desk Δ × σ) :=
      (fun a => (.inl a.1, d, a.2)) <$> back.base (.inr x) s
    let opens (z : Note Δ) (s : σ) : Prog Q R (Shown Δ × Desk Δ × σ) :=
      let o := (back.opened z s).upTo z.Has
      pure (.inr o, { d with note := update d.note z.b (some { z with seen := o }) }, s)
    let go (z : Note Δ) (spoil : Bool) : Prog Q R (Shown Δ × Desk Δ × σ) := do
      match ← back.base (.inr (.go z.b (z, z.seen) (Δ.known z.pieces).named)) s with
      | (.done, s) =>
        let d := { d with gone := update d.gone z.b true }
        if spoil then pass (.spoil z.b) d s else pure (.inl .done, d, s)
      | (a, s) => pure (.inl a, d, s)
    let live (b : ℕ) (k : Note Δ → Prog Q R (Shown Δ × Desk Δ × σ)) := if d.gone b then no else (d.note b).elim no k
    match move with
    | .outer (.go ..) => no
    | .outer (.name r) => pass (.name r) { d with reqs := d.reqs ++ [r] } s
    | .outer (.spoil b) => if d.gone b then pass (.spoil b) d s else live b (go · true)
    | .outer x => pass x d s
    | .begin b p => d.reqs[b]?.elim no fun r =>
      if d.note b = none ∧ ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b → d.gone x.1 then do
        opens ⟨A, b, r, p, fun _ => none, .blank⟩ (← back.start b r s)
      else no
    | .enter b F y given => live b fun z =>
      if z.Has F ∨ (F = .round ∧ ¬ z.Has .nonce) then no
      else if given = z.seen ∧ Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0) then
        opens { z with named := update z.named F (some y) } s
      else go z true
    | .finish b given => live b fun z => if given ≠ z.seen then go z true else if ∀ F, z.Has F then go z false else no

/-- The wires that are held, the bits of `w₁` of attempts that gave output, and the hidden values of each batch. -/
abbrev Store (Δ : Dealing G) := Held Δ.rule × (Name → Option Tops) × (ℕ → Option (Residues × Δ.Rest))
/-- The nonces of the attempts of a request, from the parts that are held. -/
def heldParts {ρ : Rule} (h : Held ρ) (r : BatchReq N) (a : ℕ) : Vec 5 ℤ :=
  join (h.kept (r.attempts.getD a default).1) (h.fresh (r.attempts.getD a default).2)
/-- The values with the wires from the circuits. The forms of a run are those of `trueValues`, but Top opens the bits. -/
def circuitValues (Δ : Dealing G) (A : Mat) (s : Pair) : Values Q R N Δ.rule (Store Δ) :=
  let t : Values Q R N Δ.rule (Held Δ.rule) := trueValues N Δ.rule G.slots A s
  { go := fun b r (z, _) named (h, w1, hid) => (hid b).elim (pure (h, w1, hid)) fun (ξ, κ) => do
      let k' ← several r.kept (nonce 3) 0; let f' ← several r.fresh (nonce 2) 0
      let x := z.run (heldParts h r) ξ κ
      let k (i : ℕ) : Vec 3 ℤ := if z.Gives .kept i then centred fun t => x.part x.wire .kept i t else k' i
      let f (i : ℕ) : Vec 2 ℤ := if z.Gives .fresh i then centred fun t => x.part x.wire .fresh i t else f' i
      let here {α : Type} (new : ℕ → α) (old : Name → α) : Name → α := fun y => if y.1 = b then new y.2 else old y
      let h := { h with
        kept := here k h.kept, fresh := here f h.fresh, parts := here (r.attempts.getD · default) h.parts
        gate := here (fun i p => if i < r.gates then (x.gate i p).val else named i p) h.gate }
      let m : Made := ⟨k, f, fun i => if i < r.attempts.length then h.nonce (b, i) else 0, ξ.hidden⟩
      let ω : Δ.rule.Coins := (z, m, { ξ with mask := 0 }, κ)
      let o (i : ℕ) (P : Part) (j : ℕ) : Choice := (Δ.rule.place ω i P j, Δ.rule.number ω ξ.mask i P j)
      let spare (i : ℕ) : PerSlot Slot
        | .low, j => slotOf G.slots.low 64 (spotsW (A.app (modq (m.nonces i)))) j (ξ.mask i .low j) (o i .low j)
        | .kept, j => slotOf G.slots.kept 32 (spotsY (k i)) j (ξ.mask i .kept j) (o i .kept j)
        | .fresh, j => slotOf G.slots.fresh 32 (spotsY (f i)) j (ξ.mask i .fresh j) (o i .fresh j)
      let slot (i : ℕ) (P : Part) (j : ℕ) := if z.Gives P i ∧ j < (G.lay P).slots then x.slot P i j else spare i P j
      pure ({ h with slot := here slot h.slot, spoils := update h.spoils b (some (m, ξ.mask, ω)) },
        here (fun a => if z.Gives .low a then some (x.w1 a) else none) w1, hid)
    spoil := fun b r x => (fun y => (y.1, y.2, x.2)) <$> t.spoil b r x.1
    settle := fun a m x => (·, x.2) <$> t.settle a m x.1
    top := fun a x => (x.2.1 a).getD (t.top a x.1)
    shift := fun a side c δ x => (fun y => (y.1, y.2, x.2)) <$> t.shift a side c δ x.1
    mark := fun a side w c v x => (fun y => (y.1, y.2, x.2)) <$> t.mark a side w c v x.1
    low := fun a g w c x => (fun y => (y.1, y.2, x.2)) <$> t.low a g w c x.1
    band := fun a g D x => t.band a g D x.1
    release := fun a c x => (fun y => (y.1, y.2, x.2)) <$> t.release a c x.1 }
end Steps

/-! ## The game and the simulator -/

section Game
variable (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G)
abbrev Forger := Online.Key → Prog (W.Q ⊕ Move Δ) (Two W.R fun _ => Shown Δ) (Bytes × Sig)
/-- The parties over the circuits. A batch draws uniform residues and a rest as it begins, and its circuits give what opens. -/
def circuits (C : Finset (Fin Γ.N)) (cap : ℕ) (pk : Online.Key) (s : Pair) : Back Δ W.R W.R (State Γ.N (Store Δ)) where
  base := host Γ Δ.rule C cap (fun y => call y) W.hash pk (circuitValues Δ pk.1.2 s)
  start b r st := do
    let x := (← sample (draw G r), ← sample (Δ.rest r))
    pure { st with values := (st.values.1, st.values.2.1, update st.values.2.2 b (some x)) }
  opened z st := (st.values.2.2 z.b).elim .blank fun x => (z.run (heldParts st.values.1 z.r) x.1 x.2).opened
/-- The game of `Statement.Protocol` with batches in rounds. -/
def game (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (B : Forger W Γ Δ) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk : Online.Key := (a, image a.2 s)
  let ((m, σ), _, st) ← (B pk).serve (steps a.2 (circuits W Γ Δ C cap pk s))
    (⟨[], fun _ => false, fun _ => none⟩, State.start (Held.empty _, fun _ => none, fun _ => none))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ st.given else m ∉ st.signed)
/-- The simulator draws all openings of a batch as it begins, and hands them to the rule when the batch goes on. -/
def simulator : Back Δ W.R (Two W.R fun _ : Ask Γ.N Δ.rule => Answer Δ.rule) (ℕ → Option Opened) where
  base
    | .inr (.go b z named), os => (·, os) <$>
      call (R := Two W.R fun _ : Ask Γ.N Δ.rule => Answer Δ.rule) (.inr (.go b (z.1, (os b).getD .blank) named))
    | x, os => (·, os) <$> call x
  start b r os := (fun o => update os b (some o)) <$> sample (openings G r)
  opened z os := (os z.b).getD .blank
/-- The forger against the ideal preparation. It runs the forger once. -/
def toIdeal (B : Forger W Γ Δ) : Protocol.Forger W Γ Δ.rule := fun pk =>
  Prod.fst <$> (B pk).serve (steps pk.1.2 (simulator W Γ Δ)) (⟨[], fun _ => false, fun _ => none⟩, fun _ => none)
end Game

/-! ## The claims -/

/-- **Dealers on a code.** Each column of an honest dealer holds a uniform piece. These pieces have the distribution of a function
of uniform residues `ξ` and an independent uniform rest, whose rows are `ξ`. If honest dealers enter their values and corrupt ones
any bits `v` with true ties, each row of the chain is within its bound and absorbs `D`. -/
def Dealt : Prop := ∀ (m n : ℕ) [Fact m.Prime] (P κ ι γ : Type) [Fintype κ] [Fintype ι] [Fintype γ] (c : Code P κ ι) (f : ℕ)
    (C : Finset P) (known : γ → ι → ZMod m) (chain : κ → Chain ι) (S : κ ↪ ι), c.Hides m f → #C ≤ f → m ≤ 2 ^ n →
  (∀ i, (chain i).row = c.E i) → IsUnit ((c.mod m).submatrix id S).det →
  let value (r : γ → ι → ZMod m) (g : γ) (d : ι) := known g d + if c.dealer d ∈ C then 0 else r g d
  ∃ piece : (γ → κ → ZMod m) → (γ → ι → ZMod m) → γ → ι → ZMod m,
    (unif (γ → ι → ZMod m)).map value = (do pure (value (piece (← unif (γ → κ → ZMod m)) (← unif (γ → ι → ZMod m))))) ∧
    ∀ ξ rest g, c.mod m *ᵥ value (piece ξ rest) g = ξ g ∧ ∀ (D : κ → ZMod m) (v : ι → ℕ → Bit),
      let shift := extend S (((c.mod m).submatrix id S)⁻¹ *ᵥ (D - fun i => ((chain i).off n : ZMod m))) 0
      (∀ d, c.dealer d ∈ C → (num n (v d) : ZMod m) = known g d + shift d) → ∀ i, ∃ T : ℕ,
        (chain i).bits n (fun d => if c.dealer d ∈ C then v d else bit (value (piece ξ rest) g d + shift d).val) = bit T ∧
        T ≤ (chain i).most n ∧ (T : ZMod m) = ξ g i + D i
/-- **On uniform residues the batch gives the game of the preparation exactly,** in each world, for each valid profile, sound program with the slots and the `f`
of the profile, dealing, corrupt set and
forger. -/
def Simulated : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (strong : Bool) (B : Forger W Γ Δ), Γ.Valid → G.Sound → G.slots = Γ.σ → G.f = Γ.f →
  W.Pr (game W Γ Δ C cap strong B) = W.Pr (Protocol.game W Γ Δ.rule C cap strong (toIdeal W Γ Δ B))
/-- **Unforgeability with batches in rounds.** The bound of `Protocol.Unforgeable` holds with the circuits in place of the ideal
preparation. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (Q L : ℕ) (B : Forger (.plain H expandA) Γ Δ), Γ.Valid → G.Sound → G.slots = Γ.σ → G.f = Γ.f →
  #C ≤ Γ.f → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ Δ.rule C Q (toIdeal W Γ Δ B))
  W.Pr (game W Γ Δ C Q false B) ≤ S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game W Γ Δ C Q true B) ≤ S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)
end ExactSeeds.Batch
