import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Lifted
import Glaze.Game.Quantum.At228.Quantum.Witness.Joined
import Glaze.Game.Quantum.Witness.AllOracles
/-! # The premises of the claims with all oracles in superposition are met with a query of `G`, and the game can be won -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked Sized)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (costs_of_counts)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllCounts AllCovered Mailed allCovered isHashed)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Witness.AllOracles
export Glaze.Game.Quantum.Witness.AllOracles (regs)
end Glaze.Game.At228.Quantum.Witness.AllOracles
namespace Glaze.Game.At228.Quantum.Witness.Joined
export Glaze.Game.Quantum.Witness.Joined (every_calls regs two_calls)
end Glaze.Game.At228.Quantum.Witness.Joined
noncomputable section
namespace Glaze.Game.At228.Quantum.Witness.AllOracles
open Common hiding Vec
open Common.Threshold Classical _root_.Quantum OnEngine Tossing
open MoulinUnaided.EngineWire (Suite Bounded)
open Witness.Joined (every_calls two_calls)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- A forger that has party `i` approve a message, queries `G` for commitments at the two secrets 0 and 1 in equal superposition, and outputs a fixed signature on another message. -/
def querying (Φ : Suite (setup Γ C R)) (i : Party Γ.ρ) : Networked (All.model D oneKey k n Qr) Φ Nothing :=
  ⟨regs, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun x =>
    .ask (.inl (.base (.inl (.step i 0 (.inl (.sign ⟨holding x.1.1.1, Finset.univ, [0], default⟩)))))) fun _ =>
    .layer {0} (fun b => .ask (.inl (.G (.commit ((⟨.make 0⟩, fun _ => .inr 0), .one) i ((b.val : ℕ) : Moulin.Engine.Piece)))) fun y => .ret y.1)
      (.ret ⟨holding x.1.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- The two secrets differ and have a nonzero amplitude. The forger makes one query and one move. It meets no counts of `Statement/Joined`, and the program that it plays
does not meet the count of one call of `G`. That program makes two calls of `G`, far under the cap `2¹⁸⁰`, and none for a toss. `Witness/AllTotals` queries all totals of a toss. -/
def Queries : Prop := (((0 : ℕ) : Moulin.Engine.Piece) ≠ (1 : ℕ)) ∧ ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k n Qr C R (Φ : Suite (setup Γ C R)) i,
  let 𝒜 : Networked (All.model D oneKey k n Qr) Φ Nothing := querying Φ i; let A := 𝒜.plays fun _ => .pure ()
  (∀ x, (querying (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) Φ i).start (x, 0, ()) ≠ 0) ∧ AllCounts 𝒜 1 1 0 1 ∧ Mailed A 0 ∧
  (∀ q d h l, ¬ 𝒜.Counts q d h l) ∧ ∀ m, ¬ Bounded A m 1
/-- The premises of `AllSecure` and `AllInFigures` hold together at the caps, with `2⁹⁵` classical calls, for the written setting of each row and each list of signer sets, with
`T - 1` corrupt parties. The suite of the proof has one key and a constant PRF, so it shows no channels with small advantages, and no session of the engine runs. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∀ L, let Γ := ρ.written L
  ∃ (P : Routine Γ.ρ Γ.R) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ) (Φ : Suite (setup Γ U.1 (2 ^ 72))),
  i ∉ U.1 ∧ P.Meets (2⁻¹ ^ 44) ∧ n.Qa = 2 ^ 72 ∧ n.R ≤ 1.55 ∧ n.spill = 2⁻¹ ^ 272 ∧
  Sized Γ n (Fintype.card Φ.Tag) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 95 + 520 * 2 ^ 72) (2 ^ 72) (2 ^ 72) 0 ∧
  ∀ oneKey, let 𝒜 : Networked (All.model P.draws oneKey 256 n (2 ^ 64)) Φ Nothing := querying Φ i
    AllCounts 𝒜 (2 ^ 128) (2 ^ 64) (2 ^ 95) (2 ^ 72) ∧ Mailed (𝒜.plays fun _ => .pure ()) (2 ^ 72)
/-- A control. With no deal, an adversary with three classical calls forges for certain. It makes no query and passes no toss. -/
def Won : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr (Φ : Suite (setup Γ ∅ R)) r, Γ.ρ ∈ rows →
  ∃ 𝒜 : Networked (All.model D oneKey 0 n Qr) Φ Nothing, let A := 𝒜.plays fun _ => .pure ()
    AllCounts 𝒜 0 0 3 0 ∧ Mailed A 0 ∧ OnWire.forgery r A = 1

theorem queries : Queries := by
  refine ⟨fun e => ?_, ?_⟩
  · have := (ZMod.natCast_eq_natCast_iff' 0 1 _).1 e
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by unfold Moulin.Engine.pieces; exact Nat.one_lt_two_pow (by norm_num))] at this
    cases this
  intro Γ D oneKey k n Qr C R Φ i 𝒜 A
  refine ⟨fun x => ?_, ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨fun x => ?_, Nat.zero_le _⟩, fun q d h l c => ?_, fun m h => ?_⟩
  · have r : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
    simp only [querying]
    exact fun e => r ((if_pos (Eq.refl _)).symm.trans e)
  · show ∑ z : regs.Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
    have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → Moulin.Engine.Piece) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
      rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
  · exact ⟨le_rfl, fun _ => Prog.Calls.map (every_calls _ (fun _ => ⟨_, _, rfl, rfl⟩) _ _)⟩
  · exact Bool.false_ne_true (((c.1.2 (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).2 none).1 (0 : Fin 2)).1
  · have one := (h.hashes (((((0, 0), 0), 0), fun _ => none), MoulinUnaided.Engine.Shared.noStr)).law.2 none
    replace one : Law.Calls _ (Prod.fst <$> (_root_.Quantum.every (S := regs) _ >>= fun _ => pure _).serve (Common.keeps _) _) 1 := one
    simp only [_root_.Quantum.every, bind_map_left] at one
    refine two_calls _ (Fintype.card_fin 2) (fun _ => ⟨_, _, ?_, ?_, rfl⟩) _ _ one
    exacts [(0, 0), rfl]
theorem allMet : AllMet := fun ρ h L => by
  obtain ⟨P, n, U, i, Φ, hi, m, a, b, c, z, -⟩ := Witness.Joined.allMet ρ h L
  refine ⟨P, n, U, i, Φ, hi, m, a, b, c, ⟨z.specified, le_rfl, le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, Nat.zero_le _⟩, fun oneKey => ?_⟩
  obtain ⟨-, c, b, -⟩ := queries.2 (ρ.written L) P.draws oneKey 256 n (2 ^ 64) U.1 (2 ^ 72) Φ i
  exact ⟨⟨⟨c.1.1, fun y => (c.1.2 y).mono (fun _ u => u) (by norm_num) (by norm_num) (by norm_num)⟩, fun y => Law.calls_mono (c.2 y) (by norm_num)⟩,
    fun y => (b.1 y).mono (by norm_num), le_rfl⟩
theorem won_of (h : AllCovered) : Won := fun Γ D oneKey R n Qr Φ r row => by
  obtain ⟨w, b, c⟩ := All.Control.noDeal Γ D oneKey R n Qr Φ r row
  obtain ⟨𝒜, e, u⟩ := h Γ _ _ _ R Φ _ 3 0 fun x => ⟨Sess.Costs.calls ((Joining.costs_of_counts (b := 1) (c x).1 (b.hashes x).law
    (w := fun y => (isHashed y).toNat) fun y => by
      rcases y with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact Nat.zero_le _)), (c x).2⟩
  exact ⟨𝒜, u, e ▸ ⟨b.messages, b.tosses⟩, e ▸ w⟩
theorem won : Won := won_of allCovered
end Glaze.Game.At228.Quantum.Witness.AllOracles
