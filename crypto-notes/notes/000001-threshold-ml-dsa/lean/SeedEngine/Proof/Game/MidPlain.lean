import SeedEngine.Proof.Game.MidTools
import SeedEngine.Proof.Game.MidStruct
import SeedEngine.Proof.Game.MidWhole
import SeedEngine.Proof.Game.MidPlainIdle
/-! Calls that send nothing. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- The calls that send no message of the engine and test nothing. -/
def Idle : G.Call → Prop
  | .start .. | .join .. | .reply .. | .verdict .. => False
  | _ => True

theorem twin_idle (hX : X.Ok M) (hs : Inv X M m Γ none) {c : G.Call} (hc : Idle c) : Plain.Twin X M m Γ c := by
  cases c with
  | hash z => exact Plain.twin_hash hs z
  | fix k => exact Plain.twin_fix hs k
  | store s l v y => exact Plain.twin_store hX hs s l v y
  | draw i => exact Plain.twin_draw hs i
  | aside i n p y => exact Plain.twin_aside hs i n p y
  | result i n => exact Plain.twin_result hs i n
  | peek i n late => exact Plain.twin_peek hs i n late
  | _ => exact hc.elim

theorem keeps_idle (_ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) {c : G.Call} (hc : Idle c) :
    Keeps X M (mid X M true c m) := (twin_idle hX hs hc).keeps

theorem links_idle (_ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ none) {c : G.Call} (hc : Idle c) :
    Linked X M m Γ (fun u => realHost X c (realOf m Γ u)) (mid X M true c m) 0 :=
  (twin_idle hX hs.1 hc).links hs.2

/-- An entry that is handed in changes nothing else. -/
theorem Inv.give (hs : Inv X M m Γ none) (f : Option (G.Read → G.Entry)) :
    Inv X M (m.1, { m.2.1 with F := { m.2.1.F with entry := put m.2.1.F.entry i n f } }, m.2.2) Γ none := Plain.give hs f

/-- A run that is joining or live ends with a failure. -/
theorem Inv.fails (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hr : m.1.runs i n ≠ .over) :
    lawWith (inner X M true) (plain (fails m.1 i n)) m.2 = .pure ({ m.1 with runs := put m.1.runs i n .over },
      { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) ∧
    Inv X M ({ m.1 with runs := put m.1.runs i n .over },
      { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) Γ none :=
  ⟨Plain.fails_law hs hh hr, Plain.ended hs hh hr⟩

end SeedEngine.Proof.Game
