import MoulinTables.Statement.Quantum
import MoulinTables.Proof.Keys.Hosts
import MoulinTables.Proof.Whole
import MoulinTables.Proof.Two.Whole
import MoulinCores.Proof.Quantum.Gains

/-! # The bound for any gains -/
noncomputable section
namespace MoulinTables.Keys
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff bits smoothFactor lifted)
open MoulinCores.Join MoulinCores.Gained
open Join (stages stages_ok)

section Wrap
variable {X Z σ : Type} {Y : X → Type} {W : Z → Type} {I : σ → Prop} (no : (x : X) → Y x)
  {h : (x : Bytes ⊕ X) → σ → Prog (Bytes ⊕ Z) (Two (fun _ => Out) W) (Two (fun _ => Out) Y x × σ)} {s₀ : σ}
  {A : Prog (Bytes ⊕ X) (Two (fun _ => Out) Y) (Bytes × Sig)} {m : ℕ} {v : Gains}
include no in
/-- The gains and counts of an adversary inside a host that keeps an invariant. -/
theorem inside {j n : ℕ} (fwd : ∀ x s, h (.inl x) s = .ask (.inl x) fun r => .ret (r, s)) (keep : ∀ x s, I s → Leaves (I ·.2) (h x s)) (i : I s₀)
    (hashes : ∀ x s, I s → Costs (fun y => (Sum.isLeft y).toNat) (h (.inr x) s) j)
    (asks : ∀ x s, I s → Costs (fun y => (!Sum.isLeft y).toNat) (h (.inr x) s) n) (sends : Sends Sum.isLeft (fun _ : Unit => A) m) :
    (v.Bounds Sum.isLeft (fun _ : Unit => A) → (v.under (fun k => k) (j * m + 0)).Bounds Sum.isLeft fun _ : Unit => Prod.fst <$> A.serve h s₀) ∧
    Law.Calls (!Sum.isLeft ·) (A.serve h s₀) (n * m) := by
  have e : Prod.fst <$> A.serve h s₀ = wrapped (pure s₀) (cap I no h) (fun a _ => pure a) A := by rw [serve_cap (no := no) keep A s₀ i]; rfl
  have f : KeyOnly.Forwards (cap I no h) Sum.isLeft Sum.isLeft := by
    rintro (x | c) s hx
    · exact ⟨.inl x, id, rfl, fwd x s⟩
    · cases hx
  have : Nonempty σ := ⟨s₀⟩
  refine ⟨fun b => ?_, ?_⟩
  · rw [e]
    refine bounds_wrapped (p := pure s₀) (e := 0) (last := fun (a : Bytes × Sig) _ => pure a) trivial f sends ?_ (fun _ _ => trivial) b
    rintro (x | x) B hx
    · exact absurd rfl hx
    · exact spends_of_costs (costs_cap hashes x B)
  · refine Law.calls_map.1 (e ▸ sends_wrapped (j := n) (p := pure s₀) (e := 0) (last := fun (a : Bytes × Sig) _ => pure a) trivial f sends ?_
      (fun _ _ => trivial) ())
    rintro (x | x) B hx
    · exact absurd rfl hx
    · exact spends_of_costs (costs_cap asks x B)
end Wrap

/-- The signer's game, for any gains and either form. -/
theorem signer_le (S : Signer) (r : Row) {Q m : ℕ} (hQ : Q ≤ 2 ^ 65) (B : Forger S) {v : Gains} {y : ℝ} (key : S.key = ideal Stock.key)
    (fresh : Fresh S (Counts.caps ⟨Q, 32 * m + 1⟩) (fun _ => True)) (light : Light S 272)
    (close : ∀ ball k, (GoodKey k → GoodBall k.2 ball) →
      Bounded ⟨_, detached S (Counts.caps ⟨Q, 32 * m + 1⟩) ball k, (S.start, 0), fun r => r.1 ∧ S.valid r.2.1⟩
        ⟨_, fun x s => fixed ball (S.sim k.pub x s), S.simStart, fun r => r.1⟩ (chain (⟨smoothFactor ^ Q, 1, 0⟩ :: stages r ⟨Q, 32 * m + 1⟩)))
    (bounds : ((atLeast v (2 ^ 18 * (m + 1))).under (fun k => k) (544 * m + 0)).Bounds Sum.isLeft fun _ : Unit => B)
    (sends : Law.Calls (!Sum.isLeft ·) B (32 * m)) (hy : 0 < y)
    (le : World.rom.nma65 true (toNma S B) + v.collide 1 (2 ^ 18 * (m + 1)) (bits 512) + bits 512 ≤ y) :
    Pr (gameAll S (Counts.caps ⟨Q, 32 * m + 1⟩) B) ≤ lifted (smoothFactor ^ (3 * Q) * Real.exp (Q * r.loss) * y ^ (1 - 1 / 256 : ℝ) +
      2 * Q * bits r.farBits + (m + 1) * bits 333 + bits 300) (v.freshX 1 (2 ^ 18 * (m + 1)) (512 * m + 16) (bits 500))
      (v.freshE 1 (2 ^ 18 * (m + 1)) (512 * m + 16) (bits 500)) := by
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt S (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts S _ _ B fresh).1
  have near := ordinaryBall S (Counts.caps ⟨Q, 32 * m + 1⟩) Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball) _ (bits 300) y B _ (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) key close (bits_pos _).le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using mostBalls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    (bits_pos _).le light (fun _ => sends) bounds hy (by
      simp only [Gains.under, atLeast]
      rw [max_eq_right (by omega), ← bits_ofNat 512]
      exact le)
  rw [none, add_zero] at u
  simp only [Near, stages, chain, Real.rpow_one, add_zero, one_mul, Counts.caps, Gains.under, atLeast] at near
  rw [max_eq_right (by omega)] at near
  refine u.trans ?_
  have z : 0 ≤ Pr (KeyOnly.game S (Counts.caps ⟨Q, 32 * m + 1⟩) B) := ENNReal.toReal_nonneg
  rw [← Real.sq_sqrt z, show 512 * m + 16 = 16 * (32 * m + 1) by ring]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (add_le_add_left ?_ _) _)) _)) 2
  have b340 := bits_pos 340; have b160 := bits_pos r.farBits
  have E := Real.exp_pos (Q * r.loss)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have pw : (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) ≤ smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ) :=
    mul_rpow_le (one_le_pow₀ one_le_smoothFactor) hy.le (by norm_num)
  have k4 : 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤ (m + 1) * bits 333 := by
    have := bits_pos 333
    rw [show (340 : ℝ) = 333 + (7 : ℕ) by norm_num, bits_add]; push_cast
    nlinarith [mul_nonneg hm this.le]
  rw [mul_add, mul_add, show 3 * Q = Q + 2 * Q by ring, pow_add, mul_assoc 2]
  refine add_le_add (add_le_add ?_ (by gcongr)) (le_trans (by gcongr) k4)
  calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * r.loss) * (smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ))) := by gcongr
    _ = _ := by ring

end MoulinTables.Keys

namespace MoulinTables
open Common Common.KeyOnly Keys MoulinCores.Gained
open MoulinCores (costs_iff)

theorem anyGains (table : TableBounds) (shifts : Shifts) (v₃ : Verdict) (e₃ : KnownErrors) (e₂ : Two.KnownErrors) (v₂ : Two.Verdict) : AnyGains := by
  intro s A v m y ok bounds sends hy n le
  cases s with
  | three p C C' Q =>
    obtain ⟨b, c⟩ := inside (I := Counted.Short) Call.refuse (h := fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B)
      (s₀ := {}) (v := atLeast v n) (j := 544) (n := 32) (fun _ _ => rfl)
      (by rintro (x | x) B i
          exacts [fun _ => i, (step_three C C' Q (c := fun _ => 0) (n := 0) (j := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
            (fun _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl x i).2])
      (fun _ _ _ e => nomatch e)
      (fun x B i => (step_three C C' Q (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun _ => Nat.zero_le _) le_rfl x i).1)
      (fun x B i => (step_three C C' Q (j := 0) (a := 1) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun _ => by simp) le_rfl x i).1) sends
    obtain ⟨fr, light⟩ := stepFresh p ⟨Q, 32 * m + 1⟩ ok.1
    refine (Ruled.ruled_le strongUse mostSpread MoulinCores.goodMatrices p C C' Q A m ok.1 ok.2.1 ok.2.2.1 c).trans (add_le_add_right ?_ _)
    exact signer_le (ruled p ⟨Q, 32 * m + 1⟩) .three ok.2.2.2 _ rfl fr light
      (fun ball k gb => close_three stepEarly stepSmall (stepTilt (oneTest table) shifts) stepSwap stepDetach stepFlat stepLate stepThrough stepSame
        (threeOk v₃ e₃) ok.1 ⟨Q, 32 * m + 1⟩ ball k gb) (b (atLeast_bounds bounds _)) (Law.calls_map.2 c) hy (by rw [Join.toNma_ruled]; exact le)
  | two p C C' Q =>
    obtain ⟨b, c⟩ := inside (I := Two.Book.Short) Two.Call.refuse
      (h := fun | .inl x, B => (·, B) <$> Two.hash x | .inr x, B => Two.Book.step C C' Q x B)
      (s₀ := {}) (v := atLeast v n) (j := 544) (n := 16) (fun _ _ => rfl)
      (by rintro (x | x) B i
          exacts [fun _ => i, (step_two C C' Q (c := fun _ => 0) (n := 0) (j := 0) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
            (fun _ => le_rfl) x i).2])
      (fun _ _ _ e => nomatch e)
      (fun x B i => (step_two C C' Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) x i).1)
      (fun x B i => (step_two C C' Q (j := 0) (u := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl (fun _ => by simp) x i).1) sends
    obtain ⟨fr, light⟩ := Two.stepFresh p ⟨Q, 32 * m + 1⟩ ok.1
    refine (Two.Ruled.ruled_le Two.strongUse mostSpread MoulinCores.goodMatrices p C C' Q A m ok.1 ok.2.1 ok.2.2.1 c).trans (add_le_add_right ?_ _)
    exact signer_le (Two.ruled p ⟨Q, 32 * m + 1⟩) p.row ok.2.2.2 _ rfl fr light
      (fun ball k gb => Two.close_two stepEarly stepSmall (stepTilt (oneTest table) shifts) stepSwap Two.stepDetach Two.stepFlat Two.stepLate
        Two.stepThrough Two.stepSame (Two.formOk e₂ v₂) ok.1 ⟨Q, 32 * m + 1⟩ ball k gb) (b (atLeast_bounds bounds _))
      (Law.calls_map.2 (Law.calls_mono c (by omega))) hy (by rw [Two.toNma_ruled]; exact le)

end MoulinTables
