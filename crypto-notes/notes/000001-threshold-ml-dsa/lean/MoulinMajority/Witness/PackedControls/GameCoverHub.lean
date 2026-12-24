import MoulinMajority.Witness.PackedControls.GameCoverRead
import MoulinMajority.Witness.PackedControls.GameCoverWalk
import MoulinMajority.Witness.PackedControls.WalkRun
import MoulinMajority.Witness.PackedControls.WalkText
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member)
open MoulinMajority.Packed.Ablation.Walk (Copy hubC hubBuild hubAt γC oC)

section Copy
variable {G : Setup} (t : Task G)
def bareSent (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) : Outgoing G (PartyState G) :=
  if n = 3 then { echo := echo t i, body := fun o => { covered := showingC t i false {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } }
  else sentAt t γ i n
def bareRead (b : Party G → Message G) (j s : ℕ) : Fp := (through G.point t.parties (fun i => (b i).covered) (slotAt s) j).1
def gives3 (v : ℕ → ℕ → Fp) (d : Bool) (j : Party G) : Vals := ofP fun g =>
  if d then givenPoint t d 1 (fun _ => v (g / t.slots) (g % t.slots)) g j else
    givenPoint t d t.slots (fun s => if g < Packed.roots t then sqrtLow (v g s) else (sqrtLow (v (g - Packed.roots t) s))⁻¹) g j
def bareGives : Walk.Gives G := fun h n b d j => if n = 3 then gives3 t (bareRead t b) d j else h.gives t n b d j

theorem gvAlike_bare : Walk.GvAlike (bareGives t) := fun h h' n b hn hf => by
  unfold bareGives
  funext d j
  split_ifs
  · rfl
  · exact congrFun (congrFun (Walk.gvAlike_text t h h' n b hn hf) d) j
end Copy

def Kc : Party Gc → Party Gc → PairStreams × PairStreams := fun _ _ => (1, 1)
def rc (n : ℕ) : Broadcast Gc :=
  if n ≤ 1 then { nonces := fun j => if j ∈ Walk.hon tc then .inl ((Walk.hon tc).idxOf j) else .inr 0 }
  else if n = 3 then { audited := range tc.audits } else {}
def dRound (δ : Party Gc → ℕ → Pair) : Party Gc → ℕ → Pair := fun j => if j ∈ tc.rounders then δ j else 0
def signsRead (hb : ℕ → Party Gc → Message Gc) (o : PartyState Gc) (n : ℕ) : Fp :=
  let e := aOf tc n; let s := sOf tc n
  let x := (rootOf (fun j => ((hb 3 j).covered e).1) (points tc bad o false (rest tc false + e)).1).eval ((slotAt s : ℕ) : Fp)
  x * (sqrtLow (x * x))⁻¹

def s0 : Party Gc := ⟨0, by decide⟩
def s1 : Party Gc := ⟨1, by decide⟩
def s2 : Party Gc := ⟨2, by decide⟩

section Hub
variable (C : Copy)
def firstTold (ys : List (List Fp)) : ℕ := ((List.range tc.attempts).find? fun τ => decide (toldOf tc.attempts ys τ)).getD 0
def guessC (hb : ℕ → Party Gc → Message Gc) : ℕ × Fp :=
  let b := hubBuild C tc rc Kc 0 0 (bareGives tc) hb 17
  let ys := ysOf tc b.1
  (firstTold ys, guessOf tc.row tc.attempts ys (signsRead hb (b.2 bad)) (firstTold ys))
def finR (rp : Broadcast Gc × (Party Gc → Private Gc)) (g : ℕ × Fp) : Prog (Move Gc) Move.Reply (ℕ × Fp) :=
  .ask (.reply (Walk.num tc s0) rp.1 (rp.2 s0)) fun _ =>
    .ask (.reply (Walk.num tc s1) rp.1 (rp.2 s1)) fun _ =>
      .ask (.reply (Walk.num tc s2) rp.1 (rp.2 s2)) fun _ => .ret g
def finC (hb : ℕ → Party Gc → Message Gc) : Prog (Move Gc) Move.Reply (ℕ × Fp) :=
  finR (hubAt C tc rc Kc 0 0 (bareGives tc) hb 18) (guessC C hb)
def hubCov : Prog (Move Gc) Move.Reply (ℕ × Fp) := hubC C tc rc Kc 0 0 (bareGives tc) (finC C)
def oT (T : Table Gc) (δ : Party Gc → ℕ → Pair) : Party Gc → PartyState Gc := oC tc rc T Kc (dRound δ) 0 (bareGives tc) C
def Bad (T : Table Gc) (δ : Party Gc → ℕ → Pair) : Prop := Unlucky tc (values tc (pointsOf tc (oT C T δ))) ∨
  (∃ e < Packed.roots tc, (points tc bad (oT C T δ bad) false (rest tc false + e)).1 = 0) ∨
  ¬ ∃ τ < tc.attempts, ((outs tc (γC tc rc T Kc (dRound δ) 0 (bareGives tc) C)).revealed τ).isSome

theorem coverHub_from (hs : SplitsC (hubCov C)) (hc : CopyPaysC (hubCov C) (Bad C)) (hr : RedrawnPaysC (hubCov C) (Bad C))
    (hb : BadRareC (Bad C)) : CoverHub := coverHub_of (hubCov C) (Bad C) hs hc hr hb
end Hub
end MoulinMajority.Packed.Ablation.Game.Cover
