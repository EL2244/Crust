import Graupel.Keygen.Quantum.Proof.Claim.Acting
/-! # The claims on all rounds, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided
open MoulinUnaided.EngineWire (Limits)
open MoulinUnaided.EngineWire.Tosses
open Program (rules Sized everyChance)
open Program.Quantum (calls_of_le)
open _root_.Graupel.Keygen.Quantum.Ideal (Bound)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {B : Cutting J loads F Q} {q d h M : ℕ}

theorem answers : Program.Quantum.Answers (many J.late T N C loads F Q) shared := by
  rintro (z | _ | _) s hx
  exacts [⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, forward rfl⟩, (by cases hx), by cases hx]
theorem root_nonneg (P : Plan) : 0 ≤ Lifted.root P q d h M := by
  simp only [Lifted.root, Lifted.gains, Gains.quantum, smallRange]; positivity
theorem fold {a b b' x e t : ℝ} (u : Near (a - t) b x e) (l : b ≤ b') (x0 : 0 ≤ x) : a ≤ t + (√(b' + e) + x) ^ 2 := by
  rcases le_total (a - t) 0 with c | c
  · nlinarith [sq_nonneg (√(b' + e) + x)]
  · have := chains.2.2.2 _ _ _ _ c (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left l e) le_rfl u)
    linarith
theorem total_mono {x y : ℝ} (l : x ≤ y) : total L n B q d h M x ≤ total L n B q d h M y :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (root_nonneg _))
    (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (Program.Dealerless.step l) _)) _) 2
attribute [local irreducible] Env.Pr sided Cut.chance Cut.guarded Layer.run Program.layout Acts Law.Calls Lifted.root Lifted.extra in
theorem sided_le (hC : Early.Compiles) (s : Sized T N C) (own : ∀ y, Law.Calls foreign (B y) 0) (u : Acts mark q d h (Join.relabelled B))
    (few : ∀ y, Law.Calls told (Join.relabelled B y) M) (cap : M ≤ R) :
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n B))) ≤
      512 * M / 2 ^ 256 + total L n B q d h M (everyChance (many J.late T N C loads F Q) N C (lowered L n B)) := by
  have ok := Program.setup_ok (R := R) s
  have near := hC _ (many J.late T N C loads F Q) shared T N C R n _ J.wider L _ q d h M s answers u few cap
  rw [Join.card_key] at near
  refine (splits T N C R J loads E F Q L n B own).trans (fold near ((engine_realizes_shared_drawn _ _ _ (Program.draw _ T N C R) _ _ _ ok
    (matrix_names _ L ok) (fun t _ => Program.fits _ t) (Program.draw_right Program.gives s.2.2.1)).trans_eq ?_) (root_nonneg _))
  rw [lowered, ← Program.translates]; rfl
attribute [local irreducible] Env.Pr total Game.forgery Game.keyTerms sided lowered Acts Law.Calls in
theorem toEngine (hA : ApartEq) (hC : Early.Compiles) : ToEngine :=
  fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ A q d h M s inj u v cap => by
  have few (y) : Law.Calls told (A y) M := calls_of_le
    (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact fun _ => rfl | nofun) (v y)
  have moves (y) : Law.Calls (Join.wide Own.moveMark) (A y) M := calls_of_le (by
    rintro (((((((_ | _) | _) | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact fun _ => rfl | nofun) (v y)
  have l := Join.lower_kem party G (Own.passed A)
  have a := keys_le L n party G hA Φ s inj few moves
  have b := sided_le L n hC s l.own (acts_left party G u) (told_left l few) cap
  have c : (1024 * M / 2 ^ 256 : ℝ) = 512 * M / 2 ^ 256 + 512 * M / 2 ^ 256 := by ring
  unfold left at a ⊢
  dsimp only
  linarith
attribute [local irreducible] total Game.forgery Game.keyTerms lowered Late.summed Acts Law.Calls in
theorem holds (hT : ToEngine) (hN : Early.Named) (hM : Late.Many) {b : Bound} (hb : Ideal.Holds b) : Holds b :=
  fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ A q d h M ε s inj u v cap h0 blind right =>
    (hT T N C R J loads E F Q L n K₀ κ σ party G Φ A q d h M s inj u v cap).trans (add_le_add_right (total_mono L n
      (hM b hb _ T N C loads E F Q ε _ q d h M s.2.1 s.2.2.1 s.2.2.2 h0 blind right (acts_lowered L n hN (acts_left party G u))
        (moves_lowered L n (Join.lower_kem party G _) v))) _)
theorem secure (hT : ToEngine) (hN : Early.Named) (hM : Late.Many) (hU : Ideal.Unforgeable) : Secure := holds hT hN hM hU.1
theorem fromStandard (hT : ToEngine) (hN : Early.Named) (hM : Late.Many) (hS : Ideal.FromStandard) : FromStandard :=
  fun x hx y hy => holds hT hN hM (hS x hx y hy).1
end Graupel.Keygen.Quantum.Claim
