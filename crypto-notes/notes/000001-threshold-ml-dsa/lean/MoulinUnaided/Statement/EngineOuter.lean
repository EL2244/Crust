import MoulinUnaided.Statement.EngineCompiled
/-! # The pad of the key step as a zero-share

In `EngineWire` the adversary names the pad that a party adds to the field Ko. Here each party of the set that runs the engine
takes it from a zero-share modulo the modulus of Ko, on the digest after round 1, under the keys that also serve its tags
and ciphertexts. The PRF has one more kind of input, and a stream is read as a tag, as dealt values or as a pad. A layer around
the channel code keeps what each party knows of its own runs, forms the zero-share and lays it where the engine's model reads
the pad. All else is as in `EngineWire`.

Once the PRF is replaced by a random function, nothing else reads the streams of pads. An adversary of `EngineWire` then draws them
itself and names the pads. So the claims cost one term for the PRF on all kinds of input, in place of the earlier one. The bounds
therefore hold for any pad. `Cancels` is what ties this pad to the protocol, and `Witness/EnginePlayed` runs a key generation with it. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G}

instance : NeZero QK := ⟨by norm_num⟩
/-- A value modulo the modulus of Ko for each coefficient. -/
abbrev Pad := Cell → ZMod QK
/-- The digits of a pad in base `P`, in the cells that the engine's model reads. -/
def cells (z : Pad) : Fin 192 → Cell → Fp := fun p c => if p.val < 3 then ((z c).val / Moulin.P ^ p.val : ℕ) else 0
/-- The input of a pad: the pair and the digest. -/
abbrev PadInput (G : Setup) := Party G × Party G × Piece
/-- The PRF on all inputs. On tags and ciphertexts it is that of `Γ`. -/
structure Wider (Γ : Suite G) where
  F : Γ.K → Input G Piece Piece ⊕ PadInput G → (Γ.Tag × Dealt) × Pad
  agrees : ∀ k x, (F k (.inl x)).1 = Γ.F k x
variable (Φ : Wider Γ)
/-- What the parties know of their runs: party and task, and the nonces and own commitments of each run that waits for the reply to
round 1. It also holds the named keys. -/
structure Book (Γ : Suite G) where
  (runs : List (Party G × Task G)) (ready : List (ℕ × (Party G → ℕ ⊕ ℕ) × List ℕ)) (named : Named Γ)
abbrev Padding (F : Face G) (Γ : Suite G) := Prog (Move F Γ ⊕ Handle G × PadInput G) (Two Move.Reply fun _ => Pad)
def pass (x : Move F Γ) : Padding F Γ x.Reply := .ask (.inl x) .ret
/-- The zero-share of party `i` on the view `d`. The lesser party of a pair adds, and the other subtracts. -/
def zeroShare (k : Named Γ) (i : Party G) (d : Digest G) : Padding F Γ Pad :=
  List.sum <$> ((d.1.old.erase i).sort (· ≤ ·)).mapM fun j =>
    let n := keyOf (nameOf d) i j; let x := (min i j, max i j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2)
    (fun y : Pad => if i < j then y else -y) <$>
      if j ∈ G.C then pure (Φ.F (k n i j) (.inr x)).2 else .ask (.inr ((n, min i j, max i j), x)) .ret
/-- The layer that puts the zero-share into the reply to round 1, once that reply has passed the tests of the channels. -/
def padding : (x : Move F Γ) → Book Γ → Padding F Γ (x.Reply × Book Γ)
  | .start j t, b => (fun r => (r, if r then { b with runs := b.runs ++ [(j, t)] } else b)) <$> pass (.start j t)
  | .begin c ns, b => (fun r => (r, r.elim b fun m => { b with ready := (c, ns, m.listed) :: b.ready })) <$> pass (.begin c ns)
  | .key n i j k, b => (·, { b with named := b.named.set n i j k }) <$> pass (.key n i j k)
  | .reply c r held sum tags, b => match b.runs[c]?, b.ready.lookup c with
    | some (i, t), some (ns, x) => if i ∈ t.old ∧ r.aux i = x ∧ #(t.old ∪ t.new) ≤ 256 then do
        let z ← zeroShare Φ b.named i (t, [bare { r with nonces := ns }])
        (·, { b with ready := b.ready.filter (·.1 ≠ c) }) <$> pass (.reply c r (cells z) sum tags)
      else (·, b) <$> pass (.reply c r held sum tags)
    | _, _ => (·, b) <$> pass (.reply c r held sum tags)
  | .base x, b => (·, b) <$> pass (.base x)
  | .pass c v tags, b => (·, b) <$> pass (.pass c v tags)
  | .G x, b => (·, b) <$> pass (.G x)
def padded (A : Attacker F Γ α) (x : F.I × Crs G) : Padding F Γ α :=
  Prod.fst <$> (A x).serve (padding Φ) ⟨[], [], fun _ _ _ => default⟩

/-! ## The real game -/
variable (ρ : Rules G) (L : Limits) (K : After F α)
/-- Programs that leave all streams of honest pairs open, on hashed inputs. -/
abbrev Wide (Γ : Suite G) := Prog (K.Z ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G)) (Two K.V fun _ => (Γ.Tag × Dealt) × Pad)
def widen {β : Type} (p : Open K Γ β) : Wide K Γ β := p.via fun
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1
/-- A move runs the channel code over the parties and the primitives, and a pad reads its stream. -/
def around (s : Crs G) : (x : Move F Γ ⊕ Handle G × PadInput G) → Desk G × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    Wide K Γ (Two Move.Reply (fun _ => Pad) x × Desk G × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> widen K ((wire L s.W x z.1).serve (below ρ s K) z.2)
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
/-- The real game with all streams left open. This is the solver against the PRF. -/
def wideGame (A : Attacker F Γ α) : Wide K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (padded Φ A (i, s)).serve (around ρ L K s)
    (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, (⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.2.1.2).via fun y => .ask (.inl y) .ret
/-- **The chance of a win with real pads.** -/
def paddedChance (A : Attacker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (wideGame Φ ρ L K A).serve (underKeys Φ.F) fun _ => none)
/-- The adversary of `EngineWire` that draws the streams of pads itself. -/
def drawing (A : Attacker F Γ α) : Attacker F Γ α := fun x => aside (fun _ => unif Pad) (padded Φ A x)
def paddedCost (A : Attacker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (wideGame Φ ρ L K A) +
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openGame ρ L K (drawing Φ A))) + guesses Γ n q

/-! ## Claims -/
/-- The engine's model reads the zero-share itself. -/
def Laid : Prop := ∀ z : Pad, padOf (cells z) = poly 1 fun i => if h : i < 16384 then ((z ⟨i, h⟩).val : ℤ) else 0
/-- **The pads cancel.** Under any streams and named keys, the zero-shares of the honest parties on one view sum to the part that
comes from their corrupt peers, which the adversary knows. With no corrupt party in the set they sum to zero. -/
def Cancels : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) g (k : Named Γ) (d : Digest G), ∃ z : Party G → Pad,
  (∀ i, fixed g (zeroShare (F := F) Φ k i d) = .pure (z i)) ∧ ∑ i ∈ d.1.old \ G.C, z i = ∑ i ∈ d.1.old \ G.C, ∑ j ∈ d.1.old ∩ G.C,
    let y := (Φ.F (k (keyOf (nameOf d) i j) i j) (.inr (min i j, max i j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2))).2
    if i < j then y else -y
/-- **Few pads.** The layer reads at most 255 streams for each list of nonces, however many replies the tests refuse. -/
def FewPads : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (A : Attacker F Γ α) b x,
  (A x).Calls (· matches .begin ..) b → (padded Φ A x).Calls Sum.isRight (255 * b)
/-- **Real pads cost one exchange of the term for the PRF**, so each bound on `chance` with `cost` carries over. -/
def Pads : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Attacker F Γ α), (∀ n q, Bounded A n q → Bounded (drawing Φ A) n q) ∧
  paddedChance Φ ρ L K A - prfMany (.random K.ν) Φ.F (wideGame Φ ρ L K A) ≤
    chance ρ L K (drawing Φ A) - prfMany (.random K.ν) Γ.F (toPrf K (openGame ρ L K (drawing Φ A)))
/-- **An adversary on real messages with real pads gives one in the engine's network.** -/
def PaddedCompiles : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → let P := K.after ρ.lay
  paddedChance Φ ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compile L (drawing Φ A)) + paddedCost Φ ρ L P A n q
/-- **And so the engine with real pads realizes ideal preprocessing**, with solvers that run the written draw `D`. -/
def PaddedRealizes : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ)
  (L : Limits) (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → D.Right ρ.lay →
  let P := D.after ρ.lay; let ν := naming L G; let B := compile L (drawing Φ A)
  paddedChance Φ ρ L (K.after ρ.lay) A ≤ Engine.Shared.trapdoorTerms ν ρ P B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTerms ν ρ P B + P.ideal.chance ((Engine.Shared.simulator ν ρ).run B)) +
    paddedCost Φ ρ L (K.after ρ.lay) A n q
end MoulinUnaided.EngineWire
