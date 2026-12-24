import MoulinMajority.Adaptive.OnBytes.Witness.Runs.Tie
import MoulinMajority.Witness.ResharingOnBytes.BPlan
/-! # The machine for a key generation and a resharing -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Plain namedOf Low2 Marked Keys)

/-- Two committees of three. -/
abbrev six : Setup := ⟨3 * 2, 64, 1, 1, 1, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
/-- Six hosts with one place each, a KEM whose ciphertext holds its secret, all pairs, and 128 ciphertexts for a pair. -/
def kit : Kit six := ⟨MoulinMajority.ByteMove.Wit.plainKem, id, univ, 128⟩
abbrev Below := (Mid six).σ × (Lows kit).σ
def standOf (z : MoulinMajority.GameState Tri) : Stand six := ⟨[], MoulinMajority.World.up (G := six) (C := ∅) z.1, MoulinMajority.State.up (G := six) (C := ∅) z.2, []⟩
/-- 0 until a share is stored, and 1 from then on. -/
def phase (z : MoulinMajority.GameState Tri) : ℕ := if z.2.stored = [] then 0 else 1
/-- The nonce of each run that starts in phase n. -/
def nonceAt (n : ℕ) : Bytes := .replicate 64 (.ofNat 256 n)
structure Mach {σ : Type} (g : MoulinMajority.Oracles) (T : MoulinMajority.Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (tab : Tab kit) (h : Bytes → Dig)
    (L : Low2 σ g h) (act' : ActA six σ) (mover : σ → Sit) (low : σ → Below) : Prop where
  fair : Fair kit tab
  tied : Tied (G := six) L.act act' mover (fun s => phase (L.core s)) fun n y => y = nonceAt n
  sound : ∀ q m r m', act' q m r m' → (r, low m') ∈ (fixed tab (Hop.raise (handler kit q (low m)))).support
  core : ∀ m, (low m).1.2.falls = [] ∧ (low m).1.2.w = (standOf (L.core m)).w ∧ (low m).1.2.s.runs = (standOf (L.core m)).s.runs ∧
    (low m).1.2.s.stored = (standOf (L.core m)).s.stored
  first : ∃ pk m, (pk, (({ pk := pk }, (low m).1), (low m).2)) ∈ (fixed tab (Hop.raise ((Γ kit).first ()))).support ∧ Keys pk ∧
    L.core m = .init ∧ 30 ≤ L.room m
  make : ∀ (l : MoulinMajority.Link Tri) r p m e y z, l.runBelow = .inl e → l.task = tK → l.n ≤ 23 → l.party ∈ MoulinMajority.ByteMove.Hand.act tK → l.seeds = [] → l.sid = List.ofFn rid₁ →
    (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := if l.n = 1 then namedOf tK T l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  hand : ∀ (l : MoulinMajority.Link Tri) key r p m e y z, l.runBelow = .inl e → l.task = tH key → l.seeds = [] → l.sid = List.ofFn rid₂ → (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := if l.n = 1 then namedOf (tH key) 0 l.party else fun _ => none } 0 0).answer
      (L.core m))).support → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : MoulinMajority.Link Tri) r p m e y z, l.runBelow = .inr e → (y, z) ∈ (fixed g ((MoulinMajority.StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
def Machine : Prop := ∀ (g : MoulinMajority.Oracles) (T : MoulinMajority.Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig), Plain tK T →
  (∀ j, wd j ∈ (fixed g MoulinMajority.drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ (σ : Type) (tab : _) (L : Low2 σ g h) (act' : _) (mover : _) (low : _), Mach g T rid₁ rid₂ wd tab h L act' mover low
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
