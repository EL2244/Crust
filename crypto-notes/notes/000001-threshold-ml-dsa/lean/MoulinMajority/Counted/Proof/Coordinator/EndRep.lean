import MoulinMajority.Counted.Proof.Coordinator.FormLow
import MoulinMajority.Counted.Proof.Coordinator.FormRep
import MoulinMajority.Counted.Proof.Programs.EarlyDeal
import MoulinMajority.Counted.Proof.Programs.WireCut
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.ByteBlame (Parts)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a b m m' n s β π ρ : ℕ}

def begun (β : ℕ) (t : Task G) : _root_.Cost.Rep (ByteBlame.RoundLog G) := fun h w => past β t h w ∧ First h
theorem _root_.MoulinMajority.Counted.Cheaters.Runs.call {r : ℕ → _root_.Cost.Rep X} {f : X → Acts G Y} {r' : ℕ → X → _root_.Cost.Rep Y} {P : Programs.Poly} {x : X} [Lends E G k β π]
    (H : Runs k s r f r' P) (h : Ev E v x (r β) c m) :
    _root_.Cost.Ex E δ (wiredPort β φ) v (f x) (r' β x) (.comp (Made.code H) c) (m + P.at β π φ + 1) := by
  obtain ⟨u, j, e, p, q⟩ := h.out
  exact ((Made.spec H E β π δ φ x u p).after e).mono (fun _ _ => id) (by omega)
abbrev foundCode (c c' : Code) : Code := .pair c (.pair c' (.pair (.num 0) (.pair (.num 0) (.num 0))))
theorem evFound {x : List (Party G)} {y : List (Finset (Party G))} (h : Ev E v x (seatsOn ρ 128) c m)
    (h' : Ev E v y (pairsOn ρ (2 ^ 14)) c' m') : Ev E v ({ blamed := x, disputes := y } : Finding G) (found ρ) (foundCode c c') (m + m' + 7) :=
  ((h.two (h'.two (evEnd.two (evEnd.two evEnd)))).as (by
    rintro _ ⟨_, _, rfl, p, _, _, rfl, q, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
    exact ⟨_, _, _, _, rfl, p, q, ⟨many_nil.2 rfl, by simp⟩, List.nodup_nil, rfl⟩)).le (by omega)
theorem evNames {x : List (Party G)} (h : Ev E v x (seatsOn ρ 128) c m) :
    Ev E v ({ blamed := x } : Finding G) (found ρ) (foundCode c (.num 0)) (m + 8) :=
  evFound h (m' := 1) ⟨_, _, rfl, ⟨many_nil.2 rfl, by simp⟩, le_rfl⟩
instance {x : List (Party G)} [h : Ev E v x (seatsOn ρ n) c m] : Ev E v (x = []) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  have : Ev E v x (many cnt n) c m := h.as fun _ p => p.1; inferInstance

abbrev namesFee : Programs.Poly := ⟨2 ^ 37 + 2 ^ 32, 0, 0, 2 ^ 8, 0, 8128, 0, 0⟩
abbrev dithersFee : Programs.Poly := ⟨3 * 2 ^ 45, 0, 0, 2 ^ 17 + 2 ^ 13, 0, 65024, 0, 0⟩
abbrev cutFee : Programs.Poly := ⟨Wire.cutCost.a + Wire.cutCost.b * 2 ^ 28 + 16, 0, 0, Wire.cutCost.p, 0, 0, 0, 0⟩
abbrev tookFee : Programs.Poly := ⟨cutFee.a + 45 * 2 ^ 40 + 2 ^ 8, 0, 0, cutFee.p + 2056, 0, 0, 0, 0⟩
abbrev packedFee : Programs.Poly := ⟨cutFee.a + 5 * 2 ^ 38 + 2 ^ 22, 0, 0, cutFee.p + 8, 0, 0, 0, 0⟩
abbrev memberFee : Programs.Poly := ⟨100 * 2 ^ 42, 0, 0, 2 ^ 9, 0, 0, 0, 0⟩
abbrev sameFee : Programs.Poly := ⟨43 * 2 ^ 40, 0, 0, 48, 0, 0, 0, 0⟩
abbrev offFee : Programs.Poly := ⟨memberFee.a + sameFee.a + 2 ^ 16, 0, 0, memberFee.p + sameFee.p, 0, 0, 0, 0⟩
abbrev closingFee : Programs.Poly := ⟨takenFee.a + 128 * tookFee.a + 160 * 2 ^ 47, takenFee.b, 0, takenFee.p + 128 * tookFee.p + 2 ^ 19, 0, 1466368, 0, 0⟩
abbrev flightFee : Programs.Poly := ⟨128 * (offFee.a + 2 ^ 8 + packedFee.a + 2 ^ 39), 0, 0, 128 * (offFee.p + packedFee.p + 4), 0, 0, 0, 0⟩
end MoulinMajority.Counted.Cheaters.Ending
