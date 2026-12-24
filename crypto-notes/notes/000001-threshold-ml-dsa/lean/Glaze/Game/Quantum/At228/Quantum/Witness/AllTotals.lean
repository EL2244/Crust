import Glaze.Game.Quantum.At228.Quantum.Witness.AllOracles
import Glaze.Game.Quantum.Witness.AllTotals
/-! # The premises of the claims with all oracles in superposition are met with a query of `G` at all totals of a toss, at 228 bits -/
namespace Glaze.Game.At228.Quantum.Witness.AllTotals
export Glaze.Game.Quantum.Witness.AllTotals (atTotal flat many_calls mass_flat no_call regs unit_mass)
end Glaze.Game.At228.Quantum.Witness.AllTotals
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.At228.Quantum.Witness.AllTotals
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum At228.OnEngine Tossing
open Moulin.Engine (Piece)
open MoulinUnaided.EngineWire (Suite Bounded)
open Witness.Joined (every_calls)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- A forger that has party `i` approve a message, queries `G` for a toss at all `2⁵¹²` totals in equal superposition, and outputs a fixed signature on another message. -/
def searching (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨regs, flat regs (2⁻¹ ^ 256), fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ =>
    .layer {0} (fun m => .ask (.inl (.G (.toss ((⟨.make 0⟩, fun _ => .inr 0), .four) m))) fun y => .ret y.2)
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Each total has a nonzero amplitude, and the program that the forger plays calls `G` at each total. The forger makes one query and one move. As a control, it meets no counts of
`Statement/Joined`, and its program meets no count of under `2⁵¹²` calls of `G`, so not the cap `2¹⁸⁰` of the claims with classical calls of `G`. -/
def Searches : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k n Qr C R (Φ : Suite (setup Γ C R)) i,
  let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := searching Φ i; let A := 𝒜.plays fun _ => .pure ()
  (∀ x, (searching (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Φ i).start (x, 0, ()) ≠ 0) ∧ (∀ m x, ¬ Law.Calls (atTotal m) (A x) 0) ∧
  AllCounts 𝒜 1 1 0 1 ∧ Mailed A 0 ∧ (∀ q d h l, ¬ 𝒜.Counts q d h l) ∧ ∀ m, ∀ g < 2 ^ 512, ¬ Bounded A m g
/-- The premises of `AllSecure`, `AllInFigures`, their forms on points and `ShortSummed` hold together at the caps for this forger, as in `Witness/AllOracles` and with the limits named there. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∀ L, let Γ := ρ.written L
  ∃ (P : Routine Γ.ρ Γ.R) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ) (Φ : Suite (setup Γ U.1 (2 ^ 72))),
  i ∉ U.1 ∧ P.Meets (2⁻¹ ^ 44) ∧ n.Qa = 2 ^ 72 ∧ n.R ≤ 1.55 ∧ n.spill = 2⁻¹ ^ 272 ∧
  Sized Γ n (Fintype.card Φ.Tag) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 95 + 520 * 2 ^ 72) (2 ^ 72) (2 ^ 72) 0 ∧
  ∀ oneKey, let 𝒜 : Networked (All.model P.draws oneKey 256 n (2 ^ 64)) Φ Nothing := searching Φ i
    AllCounts 𝒜 (2 ^ 128) (2 ^ 64) (2 ^ 95) (2 ^ 72) ∧ Mailed (𝒜.plays fun _ => .pure ()) (2 ^ 72)

/-- The same forger on any finite set of inputs. -/
def probe (X : Type) [Fintype X] (e : X → Piece) (c : ℝ) (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨{ X, V := Moulin.Engine.Coin, W := Unit, K := 1 }, flat _ c, fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ =>
    .layer {0} (fun m => .ask (.inl (.G (.toss ((⟨.make 0⟩, fun _ => .inr 0), .four) (e m)))) fun y => .ret y.2)
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
theorem probes (X : Type) [Fintype X] (x₀ : X) (e : X → Piece) {c : ℝ} (unit : Fintype.card X * c ^ 2 = 1) (Φ : Suite (setup Γ C R)) (i) :
    let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := probe X e c Φ i; let A := 𝒜.plays fun _ => .pure ()
    (∀ m x, ¬ Law.Calls (atTotal (e m)) (A x) 0) ∧ AllCounts 𝒜 1 1 0 1 ∧ Mailed A 0 ∧ (∀ q d h l, ¬ 𝒜.Counts q d h l) ∧ ∀ m, ∀ g < Fintype.card X, ¬ Bounded A m g := by
  intro 𝒜 A
  refine ⟨fun m x h => ?_, ⟨⟨(mass_flat c).trans unit, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨fun x => ?_, Nat.zero_le _⟩, fun q d h l c => ?_, fun m g hg h => ?_⟩
  · have one : Law.Calls _ (Prod.fst <$> (_root_.Quantum.every (S := { X, V := Moulin.Engine.Coin, W := Unit, K := 1 }) _ >>= fun _ => pure _).serve (Common.keeps _) _) 0 := h.2 none
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine no_call _ (fun _ => ⟨_, _, ?_, rfl⟩) _ _ one (Fintype.equivFin X m) _ _ rfl ?_
    exacts [Φ.plan.μ.support_nonempty.some, by simp [atTotal]]
  · exact ⟨le_rfl, fun _ => Prog.Calls.map (every_calls _ (fun _ => ⟨_, _, rfl, rfl⟩) _ _)⟩
  · exact Bool.false_ne_true (((c.1.2 (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).2 none).1 x₀).1
  · have one := (h.hashes (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).law.2 none
    replace one : Law.Calls _ (Prod.fst <$> (_root_.Quantum.every (S := { X, V := Moulin.Engine.Coin, W := Unit, K := 1 }) _ >>= fun _ => pure _).serve (Common.keeps _) _) g := one
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine (hg.trans_le (many_calls _ (fun _ => ⟨_, _, ?_, ?_, rfl⟩) _ _ one)).false
    exacts [Φ.plan.μ.support_nonempty.some, rfl]
theorem searches : Searches := fun Γ D oneKey k n Qr C R Φ i => by
  have r : ((2⁻¹ ^ 256 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have := probes (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Piece 0 id unit_mass Φ i
  rw [MoulinUnaided.EngineWire.card_piece] at this
  exact ⟨fun x e => r ((if_pos (Eq.refl _)).symm.trans e), this⟩
theorem allMet : AllMet := fun ρ h L => by
  obtain ⟨P, n, U, i, Φ, hi, m, a, b, c, z, -⟩ := AllOracles.allMet ρ h L
  refine ⟨P, n, U, i, Φ, hi, m, a, b, c, z, fun oneKey => ?_⟩
  obtain ⟨-, -, c, b, -⟩ := searches (ρ.written L) P.draws oneKey 256 n (2 ^ 64) U.1 (2 ^ 72) Φ i
  exact ⟨⟨⟨c.1.1, fun y => (c.1.2 y).mono (fun _ u => u) (by norm_num) (by norm_num) (by norm_num)⟩, fun y => Law.calls_mono (c.2 y) (by norm_num)⟩,
    fun y => (b.1 y).mono (by norm_num), le_rfl⟩
end Glaze.Game.At228.Quantum.Witness.AllTotals
