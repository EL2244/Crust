import Adaptive.Tables.Proof.Real
import Common.Tools.OracleTable
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # Across resharing, with calls in superposition: the plan of the step on capsules -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common Common.Threshold Adaptive.Tables
open Adaptive.Tables.Box (Distinct)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z Z' τ α γ : Type} {R : Z → Type} (F : Prims E L kem.CT) {n : L.Place → ℕ}

/-! ## Hosts with a ledger, and their runs -/
abbrev Host (L : Line) (kem : Kem) (R : Z → Type) (τ : Type) := (x : Hatch L kem) → τ → Prog Z R (x.Reply × τ)
/-- A shell with its ledger. -/
abbrev St (kem : Kem) (n : L.Place → ℕ) := Shell kem n × List (Mark L kem.CT)
/-- The host h with the ledger. -/
def booked (h : Host L kem R (Shell kem n)) : Host L kem R (St kem n)
  | .inl x, s => (fun r => (r.1, r.2, ledger F s.2 s.1.v r.2.v x r.1)) <$> h (.inl x) s.1
  | .inr z, s => (fun r => (r.1, r.2, s.2)) <$> h (.inr z) s.1
/-- The host of the game after step i. -/
def leveled (i : ℕ) : Host L kem (Spot.Ans (L := L) (CT := kem.CT)) (Vault L kem × List (Mark L kem.CT))
  | .inl x, s => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (upTo (Shut i) call) x s.1
  | .inr z, s => (·, s) <$> s.1.peek (upTo (Shut i) call) z.1 z.2
/-- The chance of φ at the end of p under the host h, on random tables. -/
def run (ν : (z : Z) → PMF (R z)) (h : Host L kem R τ) (p : Prog (Hatch L kem) Hatch.Reply α) (s : τ) (φ : α → τ → Prop) : ℝ≥0∞ :=
  mean (lawWith (ro ν) (p.serve h s) fun _ => none) fun r => ind (φ r.1.1 r.1.2)
variable (L kem) in
/-- The law of the first keys and stores. -/
def ringsLaw : PMF ((Seat L → kem.EK) × (Seat L → Ring kem)) := fixed (fun _ => ()) (rings L kem)
/-- A shell at the start. -/
def fresh (v : Vault L kem) : St kem n := (⟨v, [], fun _ => none, []⟩, [])

/-! ## Stores whose capsules take the coins of their slots -/
section
variable (i : ℕ) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) (coin : Slot L n → Prog Z R Key)
/-- The means after step i, where the coins of a capsule are those of the slot now, or of its slot once they are shown. -/
def coined (t : Shell kem n) (now : Option (Slot L n)) : Means L kem R :=
  let m := upTo (Shut i) read
  { m with secret := fun v h k x => if Early h then match x with
      | .capsule me fresh j tid => (now.map coin).getD
          (((t.used.find? (·.2.2 = .capsule me fresh j tid)).bind (t.coins ·.1)).elim (m.secret v h k (.capsule me fresh j tid)) pure)
      | x => m.secret v h k x
    else m.secret v h k x }
/-- The stores with real keys on these means. They keep the slots as the stores on the box do. -/
def slotted : Host L kem R (Shell kem n)
  | .inr z, t => (·, t) <$> t.v.peek (coined i read coin t none) z.1 z.2
  | .inl (.key s ek (.send r me fresh k tid d)), t =>
      if h : d ∉ t.v.fallen ∧ t.v.toward d < if d.2.val < L.n d.1 then n d.1 else 0 then
        let e : Slot L n := ⟨d, t.v.toward d, h.2⟩
        (fun y => (y.1, { t with v := y.2, used := (e, s, .capsule me fresh k tid) :: t.used })) <$>
          stores F (coined i read coin t (some e)) (.key s ek (.send r me fresh k tid d)) t.v
      else (fun y => (y.1, { t with v := y.2 })) <$> stores F (coined i read coin t none) (.key s ek (.send r me fresh k tid d)) t.v
  | .inl (.fall s share), t => do
      let c ← t.used.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
        (fun (u : Key) => update c y.1 (some u)) <$> coin y.1 else pure c) t.coins
      (fun y => (y.1, { t with v := y.2, coins := c })) <$> stores F (coined i read coin t none) (.fall s share) t.v
  | .inl x, t => (fun y => (y.1, { t with v := y.2 })) <$> stores F (coined i read coin t none) x t.v
end
variable (σ : Seeded kem) (z : (box L σ n).Coins) (g : Seat L → Ring kem)
/-- The public data of the box, and the first stores with the keys of the box. -/
abbrev shown : (box L σ n).Public := (start z).pub
def keyed : Vault L kem := .first (shown σ z).1 fun s => { g s with dk := (σ.gen (z.1 s)).2 }
/-- The chance of a win after step i on the coins z. -/
def onCoins (i : ℕ) (blind : Bool) (B : Opener' L kem) : ℝ≥0∞ :=
  run Spot.law (booked F (slotted F i call fun e => pure (z.2 e))) (B (shown σ z).1) (fresh (keyed σ z g)) fun b s => Won F blind b s.2
/-- The chance of a win on the box with the coins z, where pt gives the points of its table. -/
def onBox (pt : (box L σ n).State → (Fin 1 → (box L σ n).Place) → Twin kem → Z') (back : Bool) (B : Opener' L kem) : ℝ≥0∞ :=
  run (laws Spot.law fun _ : Z' => unif Key) (Law.nest (booked F (shells (shown σ z) back F)) (Adaptive.Tables.plain pt Spot.Ans))
    (B (shown σ z).1) (fresh (.first (shown σ z).1 g), start z) fun b s => Won F true b s.1.2

/-! ## The player of the proof -/
variable (S : Source) (n) (rel back : Bool) (B : QuantumAdversary F S)
/-- The adversary with the checked players over the stores on the box. It outputs its win, or two equal capsules. -/
def prover : (box L σ n).Player (Beside.Ans (L := L) (kem := kem)) Prop :=
  ⟨B.S, B.start, fun pub =>
    let P := checked F S rel
    let low : (y : Hatch L kem ⊕ Oracles) → St kem n → Wider σ n (Two Hatch.Reply Oracles.Ans y × St kem n)
      | .inl x, t => (booked F (shells pub back F) x t).via (widen σ n) | .inr y, t => (·, t) <$> call (Box.Call.other (Sum.inr y))
    Quantum.after (closed (rings L kem) >>= fun k => (P.first pub.1).serve low (fresh (.first pub.1 k.2))) fun y =>
      (B.tree y.1.1).serve (Law.nest P.host low) (fun a s => (fun r => Won F true r.1 r.2.2 ∨ ¬ Distinct pub) <$> (P.last a s.1).serve low s.2)
        (y.1.2, y.2)⟩
variable (L kem) in
abbrev around : Env (Beside L kem) Beside.Ans := .random (laws Spot.law Oracles.dist)

/-! ## The parts -/
/-- One statement for all callers of the stores that keep the order and the counts. -/
def Every (p : ∀ {E : Evaluator} {L : Line} {kem : Kem} (_ : Prims E L kem.CT) (_ : Seeded kem) (_ : L.Place → ℕ), Opener' L kem → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) σ (B : Opener' L kem) m n u, Tame B m n u → p F σ n B
/-- Keys and the coins of capsules may be drawn at the start. -/
def Eager : Prop := Every fun {_ L kem} F σ n B => ∀ i blind, 2 ≤ i → ENNReal.ofReal ((level F i (Won F blind)).chance B) =
  mean (unif (box L σ n).Coins) fun z => mean (ringsLaw L kem) fun k => onCoins F σ z k.2 i blind B
/-- The two worlds with points against the games before and after the step. -/
def Points : Prop := Every fun {_ L _} F σ n B => ∀ (z : (box L σ n).Coins) g, (∀ i, (g i).sent = fun _ _ => none) → Distinct (shown σ z) →
  onCoins F σ z g 2 true B ≤ onBox F σ z g Box.State.point false B ∧ onBox F σ z g Box.State.point true B ≤ onCoins F σ z g 3 false B
/-- The two worlds with entries. -/
def Entries : Prop := Every fun {_ L _} F σ n B => ∀ (z : (box L σ n).Coins) g, Distinct (shown σ z) →
  onBox F σ z g Box.State.entry false B ≤ onBox F σ z g Box.State.entry true B
/-- The chance of the player in the game of the box. -/
def Flat : Prop := Each fun S _ L kem F B _ _ _ _ n _ => ∀ (σ : Seeded kem) rel back (Z' : Type)
  (pt : (box L σ n).State → (Fin 1 → (box L σ n).Place) → Twin kem → Z'),
  ENNReal.ofReal (Box.chance pt (around L kem) (prover F n σ S rel back B) id) = mean (unif (box L σ n).Coins) fun z =>
    if Distinct (shown σ z) then mean (ringsLaw L kem) fun k => onBox F σ z k.2 pt back ((checked F S rel).run B.shadow) else 1
/-- Its counts. -/
def Counts : Prop := Each fun S _ _ kem F B q d h _ n _ => ∀ (σ : Seeded kem) rel back,
  (prover F n σ S rel back B).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) q d (h + 2 ^ 10 * ∑ r, n r)
/-- The advantages do not read its output. -/
def Unread : Prop := Each fun S _ L kem F B _ _ _ _ n _ => ∀ (σ : Seeded kem) rel back,
  ∑ e, Box.advantage (around L kem) (prover F n σ S rel back B) e = advSlots σ n back F S B
def Joined : Prop := Played → Eager → Points → Entries → Flat → Counts → Unread → Walks
end Graupel.Reshare.Moves.Steady.Walk
