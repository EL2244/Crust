import MoulinMajority.Adaptive.OnBytes.Witness.Runs.Tie
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Defs
import MoulinMajority.Witness.SigningOnBytes.Plan
/-! # The machine below the static wire for a key generation, a batch and a signing session -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.ByteMove.Run (Tri Sit Plain namedOf Keys)
open MoulinMajority.ByteMove.Run.Sign (Low2 Marked Batch)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (kit)

/-- The steps with falls stand at a state of the static steps. They keep a log of openings in place of a count of attempts. -/
def Beside (z : MoulinMajority.GameState Tri) (y : Stand three) : Prop := y.falls = [] ∧ y.w = MoulinMajority.World.up (G := three) (C := ∅) z.1 ∧
  y.s = { MoulinMajority.State.up (G := three) (C := ∅) z.2 with attemptsSpent := 0 }
structure Mach (g : MoulinMajority.Oracles) (T₁ T₂ : MoulinMajority.Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig) (σ : Type) (tab : Tab kit)
    (L : Low2 σ g h) (act : ActA three σ) (mover : σ → Sit) (low : σ → Run.Below) : Prop where
  fair : Fair kit tab
  ora : oraTab kit tab = g
  tied : Tied (G := three) L.act act mover (fun _ => 0) fun _ _ => True
  sound : ∀ q m r m', act q m r m' → (r, low m') ∈ (fixed tab (raise (handler kit q (low m)))).support
  core : ∀ m, Beside (L.core m) (low m).1.2
  first : ∃ pk m, (pk, (({ pk := pk }, (low m).1), (low m).2)) ∈ (fixed tab (raise ((Γ kit).first ()))).support ∧ Keys pk ∧ L.core m = .init ∧ 6 ≤ L.room m
  make : ∀ (l : MoulinMajority.Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → l.n ≤ 23 → (l.n = 2 → l.seeds = []) → l.sid = List.ofFn rid₁ →
    (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  batch : ∀ (l : MoulinMajority.Link Tri) r p m e y z, l.runBelow = .inl e → Batch l.task → l.sid = List.ofFn rid₂ → (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none } 0 0).answer
      (L.core m))).support → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : MoulinMajority.Link Tri) r p m e y z, l.runBelow = .inr e → (y, z) ∈ (fixed g ((MoulinMajority.StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
def Machine : Prop := ∀ (g : MoulinMajority.Oracles) (T₁ T₂ : MoulinMajority.Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig), Plain T₁ →
  Plain T₂ → (∀ j, wd j ∈ (fixed g MoulinMajority.drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ σ tab L act mover low, Mach g T₁ T₂ rid₁ rid₂ wd h σ tab L act mover low
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
