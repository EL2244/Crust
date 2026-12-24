import Glaze.Finer.Game.Statement.Cuts
-- A copy of `Glaze.Game.Statement.Twists` for cells of 11 bits and more signers.
/-! # Glaze: the key-only forger with twists by parts

`solver` draws a whole twist, of `2^22.5` bits, for each call at a new seed. `solverParts` runs the same reductions, but the simulator of the pools keeps
the twists of such calls part by part. It reads one of them whole only before a call that names it, or before Prove or Answer on its block once that is scored. -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting} {ω : Cut Γ.R.Word} {D : Draws Γ.ρ Γ.R} {α : Type} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

/-- `extracting` after `Draws.recast`, which passes calls for parts on. -/
def overBoard (A : Spinner ω D.scheme α) : Spinner ω (scheme₂ Γ) α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map fun s => ((s, 0, fun _ => none), {}))).serve (fun
    | .inl (.oracle x), g => onOracles (extractor C Qa Qs Qr pub.1 (.oracle x) g)
    | .inl (.step i run x), g => onOracles (extractor C Qa Qs Qr pub.1 (.step i run x) g)
    | .inl (.ideal c x), g => onOracles (extractor C Qa Qs Qr pub.1 (.ideal c x) g)
    | .inl (.corrupt _), g => pure (none, g)
    | .inr y, g => .ask (.inr y) fun v => .ret (v, g))
    ((⟨pub, []⟩, fun _ => ((pub.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {}) : Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Desk Γ)
/-- Block `b` is scored or proved at this party. -/
def Ripe (s : State₂ Γ) (id : B32) (b : ℕ) : Prop := ∃ h ∈ s.1.2.1.pools id, h.stage b matches .scored .. | .proved ..
/-- The twists that a move may read: the one that it names, or those of such a block in Prove and Answer. -/
def mayRead (st : Party Γ.ρ → State₂ Γ) : Move (scheme₂ Γ) → List (Dig × Party Γ.ρ × ℕ)
  | .oracle (.inr (.inr (.tossOut s l n))) => [(s, l, n)]
  | .step i _ (.inr (.prove id b ..)) | .step i _ (.inr (.answer id b _)) => if Ripe (st i) id b then ((st i).2 id).elim [] fun p =>
      (List.finRange Γ.ρ.N).flatMap fun l => (List.finRange Γ.ρ.K).map fun k => (p.seed, l, number b k) else []
  | _ => []
/-- `standing`, which leaves a call for a part open if neither the toss of a pool nor its table holds the twist. The set holds the twists of such
calls. Before a move it reads those of them whole that the move may read, and writes them in its table. -/
def spinning (k : Public) : (x : Move (scheme₂ Γ) ⊕ Spin ω) → (Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ) × Set (Dig × Party Γ.ρ × ℕ) →
    Prog (Move (scheme Γ) ⊕ Spin ω) (Two Move.Reply (Part.Ans _))
      (Two Move.Reply (Part.Ans _) x × (Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ) × Set (Dig × Party Γ.ρ × ℕ))
  | .inr ⟨(s, l, n), i⟩, (g, a) => do
    let w ← onOracles ((g.2.2.tossed s).elim (pure none) fun id => Option.join <$> move (.ideal none (.twist id n)))
    ((w.map (· l)).or (g.2.2.table (.tossOut s l n))).elim (.ask (.inr ⟨(s, l, n), i⟩) fun v => .ret (v, g, insert (s, l, n) a))
      fun v => pure ((twistCut ω).e v i, g, a)
  | .inl x, (g, a) => do
    let z ← (mayRead g.2.1 x).foldlM (fun (z : Stand Γ) y => let t := Ora₂.tossOut y.1 y.2.1 y.2.2
      if y ∈ a ∧ z.table t = none then (fun v => { z with table := update z.table t (some v) }) <$>
        (gather _ y).via fun c : Spin ω => .ask (.inr c) .ret else pure z) g.2.2
    (fun r => (r.1, r.2, a)) <$> onOracles (standing C Qa Qs Qr k x (g.1, g.2.1, z))
/-- `realize`, with a table of its own for the parts of twists. -/
def overCheck (A : Spinner ω (scheme₂ Γ) α) : Adversary (scheme Γ) α := fun (pub, st) =>
  let pair (i l) := if l ∈ C then (st l).elim 0 (·.2.2.pair i) else 0
  aside (Part.law _) (Prod.fst <$> (A (pub, fun i => (st i).map (·, fun _ => none))).serve (spinning C Qa Qs Qr pub.1)
    ((⟨pub, C.toList.map .corrupt⟩, fun i => ((pub.1, {}, { key := ⟨0, 0⟩, pair := pair i }), fun _ => none), {}), ∅))
/-- The key-only forger. -/
def solverParts (n : Numbers) (Qr : ℕ) (U : PieceSet Γ.ρ) (j) (A : Spinner ω D.scheme (Forgery (types Γ))) :=
  forger n.extracted.realized C U j (overCheck C n.Qa n.Qs Qr (overBoard C n.Qa n.Qs Qr A))
/-- **It acts as `solver`** for the adversary that reads whole twists. -/
def SolverAlike : Prop := ∀ (Γ : Setting) (ω : Cut Γ.R.Word) (D : Draws Γ.ρ Γ.R) C n Qr U j (A : Spinner ω D.scheme _) o k, ω.Fair Γ.R.law →
  MoulinUnaided.EngineWire.Indistinct (solverParts C n Qr U j A o k) (solver C n Qr U j (D.recast (wholeTwists A)) o k)
/-- **Controls.** A printed twist is not light at `2¹⁹` bits, and the simulators in `solver` do not answer a call for a part of it by one such draw or one call. -/
def TwistIsHeavy : Prop := ¬ Light (2 ^ 19) Rotation.spec.twist ∧ ∀ (ρ : Row) L (D : Draws (ρ.written L).ρ (ρ.written L).R) C Qa Qs Qr x, 0 < ρ.N →
  ¬ Frugal (R' := Move.Reply) (2 ^ 19) Sum.isRight (fun _ => true) fun A : Spinner (Γ := ρ.written L) vectors D.scheme Bool =>
    realize C Qa Qs Qr (extracting C Qa Qs Qr (D.recast (wholeTwists A))) x

end Glaze.Game.OnParts
