import Graupel.Keygen.Quantum.Joins.Proof.Carries.Acting
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Front
import Graupel.Keygen.Quantum.Proof.Claim.Top
import Graupel.Keygen.Quantum.Early.Main
/-! # The reduction to the ideal key generation, and the bounds that carry over -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Hop Common.Channels Whole Links MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits naming)
open Program (Sized everyChance)
open Program.Quantum (calls_of_le)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {A : Adversary J loads F ρ Q κ σ} {q d h M : ℕ}

theorem some_output (A : Adversary J loads F ρ Q κ σ) : Nonempty α :=
  Early.nonempty_out (Claim.some_two Claim.some_asking Claim.some_asks) (A ((), ⟨0, 0, 0, 0, 0, 0, 0⟩))
attribute [local irreducible] Acts Law.Calls lowered in
theorem counts_lowered (u : Acts mark q d h A) (s : Sends mark A M) :
    Acts shared q d h (lowered L n (left party G A)) ∧ Law.Calls moves (lowered L n (left party G A) ()) M :=
  have := some_output A
  ⟨acts_lowered L n Early.Main.named (acts_left party G u), moves_lowered L n (Links.Joins.Join.lower_kem party G _) s⟩
attribute [local irreducible] Layer.Profile left Links.Joins.atRun Program.translate Common.Layer.run Cut.guarded Layer.comp Is Layers.compiled Acting Acts in
theorem lowers (named : Named) : Lowers := fun T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G _ g => by
  have s := Quantum.Layers.passes_simulator (H := Links.Joins.many J.late T N C loads (F.over ρ) Q) (o := among) (n := n)
    (naming L (Program.setup T N C R))
  have b := Quantum.Layers.is_translate (H := Links.Joins.many J.late T N C loads (F.over ρ) Q) (o := among) (T := T) (N := N) (C := C) (R := R)
  rw [show Program.Quantum.idealMark (Links.Joins.many J.late T N C loads (F.over ρ) Q) among = shared from
    funext fun | .inl _ => rfl | .inr _ => rfl] at b
  obtain ⟨⟨i, i'⟩, ⟨r, r'⟩, c⟩ := named J.late T N C loads α (F.over ρ)
  refine ⟨((((((is_compiled L party G Early.Main.named).comp s.is).comp b).comp (c Q g).1).comp r.is).comp i.is).mono le_rfl
    (by norm_num) (by norm_num), profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
      (profile_compiled L party G Early.Main.named) s.profile) b.passes.profile) (c Q g).1.passes.profile) r') i')
      fun k => show max (0 + (0 + (0 + max (max k 1) 2))) 2 ≤ max k 2 by omega, fun A q d h M u v => ?_⟩
  obtain ⟨a, m⟩ := counts_lowered L n party G u v
  exact (c Q g).2 _ q d h M a m

theorem total_mono {B : Links.Joins.Cutting J loads (F.over ρ) Q} {x y : ℝ} (l : x ≤ y) : total L n B q d h M x ≤ total L n B q d h M y :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Claim.root_nonneg _))
    (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (Program.Dealerless.step l) _)) _) 2
theorem raised_mono {x y : ℝ} (l : x ≤ y) : raised x q d h M ≤ raised y q d h M := by
  have r : 0 ≤ Late.root q d h M := add_nonneg (by simp only [Late.gains, Gains.quantum]; positivity) (range_nonneg ..)
  exact add_le_add_left (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) r)
    (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left l _)) _) 2) _
variable [Fintype K₀] [Inhabited K₀]
attribute [local irreducible] Env.Pr total forgery keyTerms Links.Joins.sided lowered Acts Law.Calls Links.Cut.chance in
theorem toEngine (hA : ApartEq) (hE : EngineStep) (Φ : Rooted J.late) (a : Answers F ρ) (s : Sized T N C) (inj : Injective party)
    (u : Acts mark q d h A) (v : Sends mark A M) (cap : M ≤ R) : forgery L n party G Φ A ≤ keyTerms L n party G Φ A M + 1024 * M / 2 ^ 256 +
      total L n (left party G A) q d h M (everyChance (Links.Joins.many J.late T N C loads (F.over ρ) Q) N C (lowered L n (left party G A))) := by
  have := some_output A
  have few (y) : Law.Calls told (A y) M := calls_of_le
    (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact fun _ => rfl | nofun) (v y)
  have moved (y) : Law.Calls (Links.Joins.Join.wide Links.Joins.Own.moveMark) (A y) M := calls_of_le (by
    rintro (((((_ | _ | _ | x) | _) | _ | _ | _ | _ | _ | _) | _) | _)
    · rename_i z; rcases z with _ | _ <;> nofun
    iterate 2 exact fun _ => rfl
    · exact fun e => (Bool.and_eq_true_iff.1 e).1
    all_goals first | exact fun _ => rfl | nofun) (v y)
  have l := Links.Joins.Join.lower_kem party G (Links.Joins.Own.passed A)
  have k := keys_le L n party G hA Φ s inj few moved
  have b := (Links.Joins.splits T N C R J loads α (F.over ρ) Q L n _ l.own).trans
    (hE T N C R J loads O α RO F ρ Q L n (left party G A) q d h M a s (acts_left party G u) (told_left l few) cap)
  have c : (1024 * M / 2 ^ 256 : ℝ) = 512 * M / 2 ^ 256 + 512 * M / 2 ^ 256 := by ring
  unfold left at k b ⊢
  linarith
attribute [local irreducible] total forgery keyTerms lowered Acts Law.Calls raised Whole.price left Acting Links.Joins.atRun simulate in
theorem carries (hA : ApartEq) (hE : EngineStep) (hM : Many) (hI : ToIdeal) (hL : Lowers) : Carries :=
  fun T N C R J loads O α RO F ρ b a hb Q L n K₀ κ σ _ _ _ party G Φ A q d h M s inj u v cap => by
  obtain ⟨x, y⟩ := counts_lowered L n party G u v
  refine (toEngine L n party G hA hE Φ a s inj u v cap).trans (add_le_add_right (total_mono L n
    ((hM _ T N C loads O α RO F ρ a Q _ q d h M s.2.1 s.2.2.1 s.2.2.2 x y).trans (Finset.sum_le_sum fun g _ => raised_mono ?_))) _)
  exact (hI T N C loads _ α _ _ s.2.1 s.2.2.1 s.2.2.2).trans (add_le_add_right (Links.Joins.Join.price_le (Env.pr_nonneg ..)
    (hb _ _ _ _ _ ((hL T N C R J loads O α RO F ρ Q L n K₀ κ σ party G Φ g).2.2 A q d h M u v))) _)
end Graupel.Keygen.Quantum.Joins
