import MoulinHelped.Adaptive.Counted.Proof.Plan
/-! # The prices of moves and falls, and the credit that pays ahead -/
open Common Cost Moulin Moulin.Proof MoulinMajority MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} (k : Kit G)

/-! ## Moves -/
/-- The move is a reply that its run takes, and the session has no streams yet. -/
def _root_.MoulinHelped.Adaptive.Stand.Draws (z : Stand G) : Move G → Prop
  | .reply c r p => letI := Bad.of z.fallen
    (∃ q, z.w.hears c r (z.names c p) = some (.inr q)) ∧ ¬ (z.w.tables.lookup (Stored.session z.w (.reply c r p))).isSome
  | _ => False
/-- The moves that play a round of four. -/
abbrev InFour (x : Move G) : Prop := x matches .online (.fastSign ..) | .online (.fastNext ..)
/-- The price of a move that draws no streams. -/
def restFee (π : ℕ) (N : Counts) : ℕ := 2 ^ 51 + 2 ^ 15 * π + 2 ^ 11 * N.f + N.W + N.B + N.D + N.F + N.A
def Moves : Prop := ∀ C : Codes, Made (2 ^ 31 + 2 ^ 5 * C.size) fun c => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R)
  (z : Stand G), letI := Bad.of z.fallen; ∀ (Y : Aids G Q R) N, Hooked β E δ J Y C N → ∀ n x wx wz, n < 2 ^ 298 → moveCall β x wx → ¬ x.isOra →
    ¬ InFour x → Few n z → stand β n z wz → Cost.Ex E δ J (pair wx wz) (z.move Y.η (Y.mode (Stored.session z.w x)) Stored.noRounds x)
      (Cost.both (heard β n (z.w, z.s) x) (stand β (n + 4))) c (restFee π N + if z.Draws x then N.T else 0)

/-! ## Falls -/
/-- The round on d closes at the fall of j: j has not spoken on d, and all signers that stay have. -/
def _root_.MoulinHelped.Adaptive.Stored.Closes (j : Party G) (z : Stand G × Stored.Side G) (d : Transcript G) : Prop :=
  Stored.sender z d j = none ∧ ∀ i ∈ d.task.signers \ insert j z.1.fallen, (z.2.spoke d i).isSome
def padFee (π : ℕ) : ℕ := 370 * 2 ^ 38 + 2 ^ 11 * π
def shutFee (π : ℕ) (φ : Fees) : ℕ := closeFee π φ + 84 * 2 ^ 38 + 2 ^ 8 * π
def PatchRounds : Prop := Made (2 ^ 25) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G × Stored.Side G) (j : Party G) d wz wd, n < 2 ^ 299 →
  standing β n z wz → digest β d wd → d ∈ Stored.linked z.1.links j →
  Cost.Ex E δ (notePort β φ) (tuple [code j, wz, wd]) (Stored.patchRound j z d) (standing β n) c (padFee π + if Stored.Closes j z d then shutFee π φ else 0)
def showFee (π : ℕ) : ℕ := 101 * 2 ^ 38 + 129 * 2 ^ 10 * π
/-- What the fall of j costs, where P pays a patch, H a visit, S a part of a history, K a patch of a round of four and Q the calls of a
round that closes. -/
def owed (P H S K Q : ℕ) (z : Stand G × Stored.Side G) (j : Party G) : ℕ := if z.1.May j then
  ((Stored.due z.1.w.committed (G.committee j)).map fun x => P + visits z.1 j x * H).sum + shows z.1 j * S +
    ((Stored.linked z.1.links j).map fun d => K + if Stored.Closes j z d then Q else 0).sum else 0
def Falls : Prop := Made (2 ^ 29) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G × Stored.Side G) (j : Party G) wz, n < 2 ^ 299 → z.1.Tidy →
  Few n z.1 → standing β n z wz → Cost.Ex E δ (notePort β φ) (pair (code j) wz)
    ((fun r => (Counted.Call.shown (Stored.begun z.1) (.fall j) r.1, r.2)) <$> Stored.answer (.fall j) z) (Cost.both (shownIn (replyBits β n)) (standing β n)) c
    (showFee π + owed (patchFee π φ + 2 ^ 10) (handFee π) (showFee π) (padFee π + 2 ^ 10) (shutFee π φ) z j)

/-! ## The credit -/
/-- The falls that committee ρ may still bear. -/
def left (F : Finset (Party G)) (ρ : ℕ) : ℕ := min 63 (G.f ρ) - #(G.members ρ ∩ F)
/-- The starts and replies that the runs have taken. -/
def runMoves (w : World G) : ℕ := (w.runs.map (·.transcript.past.length + 1)).sum
/-- The runs that have taken a reply. -/
def heardRuns (w : World G) : ℕ := w.runs.countP (·.transcript.past ≠ [])
/-- The runs with 16 replies in sessions that have passed their commit point. -/
def cashed (w : World G) : ℕ := w.runs.countP fun a => 16 ≤ a.transcript.past.length ∧ a.transcript.sid ∈ w.committed.map (some ·.1)
/-- The patches that are paid ahead: half a patch for each of U runs until it is cashed, and the patches that each key generation or
batch may still get once it has passed its commit point. -/
def banked (U : ℕ) (F : Finset (Party G)) (w : World G) : ℕ :=
  (U - cashed w) / 2 + (w.committed.map fun y => if y.1.1.receivers = ∅ then left F y.1.1.committee else 0).sum
/-- A signer outside F has not spoken on d, so the round on d may still close at a fall. -/
def Awaits (F : Finset (Party G)) (m : Stored.Side G) (d : Transcript G) : Prop := ∃ i ∈ d.task.signers \ F, m.spoke d i = none
/-- T pays the draws for a session. R bounds the runs with a reply, U those with 16 replies, and n the shares. -/
def credit (P H S K Q T R U n : ℕ) (z : Stand G) (m : Stored.Side G) : ℕ := banked U z.fallen z.w * P + ((R - heardRuns z.w) * (256 * S + T) +
  (z.w.runs.map fun a => if a.party ∈ z.fallen then 0 else S).sum + (z.w.tables.map fun y => (seats y.1.1).countP (· ∉ z.fallen) * S).sum) +
  (z.s.runs.map fun b => left z.fallen (G.committee b.party) * H + if b.party ∈ z.fallen then 0 else S).sum +
  (n - z.s.stored.countP (·.1 ∈ z.fallen)) * S +
  (z.links.map fun y => left z.fallen y.1.task.committee * (S + K) + if Awaits z.fallen m y.1 then Q else 0).sum +
  z.s.fast.marks.countP (·.1.1 ∉ z.fallen) * S
/-- Each message of a round of four names a run that exists. -/
def Named (z : Stand G) (m : Stored.Side G) : Prop := ∀ d i y, m.spoke d i = some y → y.1 < z.s.runs.length
def Banks : Prop := ∀ [Fair G] (P H S K Q T N n : ℕ) (z : Stand G) (m : Stored.Side G), z.Tidy → Few n z → Named z m → runMoves z.w < N →
  z.s.stored.length ≤ n → (∀ j, ∀ d ∈ Stored.linked z.links j, d.task.committee = G.committee j) →
  let φ := credit P H S K Q T (min (N / 2) G.maxRuns) (min (N / 16) G.maxRuns)
  (∀ x, Leaves (fun y : _ × Stand G × Stored.Side G => (y.2.1.Tidy ∧ Few (n + 4) y.2.1 ∧ Named y.2.1 y.2.2) ∧ runMoves y.2.1.w ≤ runMoves z.w + 1 ∧
      φ (n + 4) y.2.1 y.2.2 + (if z.Draws x then T else 0) ≤ φ n z m + (63 * H + 7 * S + if InFour x then 63 * (S + K) + Q else 0))
    (Stored.answer (.move x) (z, m))) ∧
  ∀ j, Leaves (fun y => (y.2.1.Tidy ∧ Few n y.2.1 ∧ Named y.2.1 y.2.2) ∧ runMoves y.2.1.w = runMoves z.w ∧
      φ n y.2.1 y.2.2 + owed P H S K Q (z, m) j ≤ φ n z m) (Stored.answer (.fall j) (z, m))
end MoulinHelped.Adaptive.Code
