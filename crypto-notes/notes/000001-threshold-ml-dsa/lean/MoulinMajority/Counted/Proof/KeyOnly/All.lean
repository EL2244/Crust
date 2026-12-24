import MoulinMajority.Counted.Proof.Forgery.All
import MoulinMajority.Counted.Proof.KeyOnly.Bound
import MoulinMajority.Counted.Proof.KeyOnly.End
open Cost MoulinMajority.CleanOnBytes MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Numbers
noncomputable section
set_option exponentiation.threshold 6000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.KeyOnly
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Forgery.Laws
variable {G : Setup}

def ways : UpPrices := { upWays with innerEnd := coreLast }
theorem part : Part Numbers.c :=
  forger_of ways (fun _ => wire_cert) (fun _ k => vault_cert k true) (fun _ => relay_cert) (fun _ => Simulator.sim_cert)
    (fun _ => Box.oneCert) (fun _ => coreCert) (fun _ => Route.routes_ora) (fun _ => Route.routes_even_short) (fun _ => handCert)
    (by decide +kernel) (by decide +kernel)
theorem kem (b : Bool) : Forgery.Kem Numbers.c Win fun _ => adversaryWins b :=
  kem_of (r := fun β => sized β) kemWays (fun _ _ h => ⟨rfl, h⟩) (fun _ => wire_cert) (fun _ k => vault_cert k false)
    (fun _ k => core_verdict k b) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora) (fun _ => Route.routes_fun)
    (by decide +kernel) (by decide +kernel)
theorem leaves_plain {A : Forgery.Adversary G Win} (h : Decoded A) (i) : Leaves (KeyOnly.Counts false) ((plain Win).run A i) := by
  rw [plain_run]
  show Leaves _ ((A i).via Call.read)
  have := h i
  generalize A i = p at this ⊢
  induction p with
  | ret a => exact this
  | draw q f ih => exact fun b => ih b (this b)
  | ask z f ih => cases z <;> exact fun r => ih _ (this _)
theorem claims : Claims := by
  intro G k D x ok e s cap home t len
  choose K hK using fun b => kem b G k D x ok e s cap home t len
  have : Nonempty Reduction := ⟨K true⟩
  choose! M hM using part G k D x ok e s cap home t len
  refine ⟨⟨K, M⟩, fun y => ?_⟩
  intro E A hA hD
  have under (b : Bool) {e : ℝ} (e0 : 0 ≤ e) : KeyOnly.bound G false (reduced (k := k) ((plain Win).run A)) e +
      ManyKeys.kemTerms' (k := k) (adversaryWins b) ((plain Win).run A) ≤ loss k x y E Numbers.c ⟨K, M⟩ A b e := by
    refine add_le_add (add_le_add le_rfl (sum_le_sum fun κ h => add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_
      (add_le_add ?_ le_rfl) (by norm_num)) (by norm_num)) le_rfl)) (add_le_add le_rfl (hK b y A hA).2)
    · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (by simp)) e0
    · rw [MoulinMajority.KeyOnly.advantage, if_neg Bool.false_ne_true, add_zero, KeyOnly.inner, trim_same (leaves_plain hD)]
      exact (hM κ (mem_range.1 h) y A hA).2
  refine ⟨fun b => (hK b y A hA).1, fun κ h => (hM κ h y A hA).1, fun hs b => ⟨fun n hn q => ?_, fun Q n d h hn q hQ => ?_⟩⟩
  · intro m
    refine (classical_of ok hs hn (gains hA.1 ((Hop.tools.meets _ _ _ _ _).1 A _ q)) (sends hA.1) (leaves_plain hD) b).trans ?_
    exact add_le_add (add_le_add (under b (by positivity)) le_rfl) le_rfl
  · intro m u
    refine (quantum_decoded ok hs hn (gains hA.1 (hQ ▸ Mix.claim _ _ _ _ _ Q n d h q)) (sends hA.1) (leaves_plain hD) b).trans ?_
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Real.sqrt_le_sqrt (add_le_add (add_le_add (add_le_add
      (under b (sq_nonneg _)) le_rfl) le_rfl) le_rfl))) 2
theorem met : Met := fun G x h => by
  have a := size_blank; have b := Key.size_both blank.1 blank.2
  have c : (Data.code (Win.forged 0 blank.1 blank.2)).size ≤ 2 ^ 17 := by
    have d := Key.size_both (0 : ℕ) ((0 : ℕ), blank.1, blank.2); have e := Key.size_both (0 : ℕ) (blank.1, blank.2)
    have z : (Data.code (0 : ℕ)).size = 1 := rfl
    have u : (Data.code (Win.forged 0 blank.1 blank.2)).size = (Data.code ((0 : ℕ), (0 : ℕ), blank.1, blank.2)).size :=
      congrArg Val.size (show Data.code (Win.forged 0 blank.1 blank.2) = Data.code ((0 : ℕ), (0 : ℕ), blank.1, blank.2) from rfl)
    change (Data.code (blank.1, blank.2)).size ≤ _ at a
    omega
  refine ⟨fun _ => .ret (.forged 0 blank.1 blank.2), ⟨fun _ => trivial, fun _ => ⟨trivial, c.trans h⟩⟩, fun _ => ?_⟩
  show KeyOnly.weight _ ≤ 55
  simp [KeyOnly.weight, blank]
end MoulinMajority.Counted.KeyOnly
