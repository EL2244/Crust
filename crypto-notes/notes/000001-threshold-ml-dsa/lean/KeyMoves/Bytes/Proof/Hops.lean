import KeyMoves.Bytes.Proof.HopsWorld
import KeyMoves.Bytes.Proof.HopsForge

/-! # From the real KEM and real signatures to uniform secrets and strict signatures -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links.Kem (opener)
variable {T : Sorts} {F : Frame T} {code : Public → Prog (Call F) Call.Ans Prop} {calls : ℕ}

theorem opens_hop (hc : Obeying code) (hq : ∀ P, (code P).Calls Call.isOracle calls) (keys coins links opens) :
    game keys coins links true opens code ≤ game keys coins links true (fun _ => none) code +
      (ind (¬ Opens keys coins) + calls * (calls * (2 ^ F.bits : ℝ≥0∞)⁻¹)) := by
  by_cases ok : Opens keys coins
  · refine le_trans ?_ (add_le_add (opens_run keys coins links (opens := opens) _ _ (start F) fun G _ n => ⟨nofun, hc ⟨G, keys, coins, links⟩ ok n⟩)
      ((clash_le keys coins links (strict := true) (opens := opens) (hq (pub keys links))).trans le_add_self))
    exact (mean_ind_mono _ fun r _ h => by tauto).trans (mean_ind_or_le ..)
  · exact (mean_ind_le_one ..).trans ((ind_pos ok).ge.trans (le_self_add.trans le_add_self))
theorem averaged_mono {f g} (h : ∀ a b c, f a b c ≤ g a b c) : averaged F f ≤ averaged F g :=
  mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
theorem real_le_closed (hc : Obeying code) (hq : ∀ P, (code P).Calls Call.isOracle calls) :
    realChance code ≤ GyreHelped.Links.Kem.chance Frame.Slot.host false (client code true fun _ => none) + (Fintype.card F.Slot * F.suite.capsule.failure +
      (calls : ℝ) ^ 2 / 2 ^ F.bits + ∑ p, F.suite.scheme.euf Env.closed (forger code p)) := by
  have f : 0 ≤ F.suite.capsule.failure := ENNReal.toReal_nonneg
  have e (p) : 0 ≤ F.suite.scheme.euf Env.closed (forger code p) := Env.pr_nonneg ..
  have s := sum_nonneg fun p (_ : p ∈ univ) => e p
  rw [real_eq, closed_eq]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (by positivity) ?_
  refine (averaged_mono fun keys coins links => (strict_hop _ keys coins links code).trans
    (add_le_add_left (opens_hop hc hq keys coins links _) _)).trans ?_
  have a := fails_le (F := F)
  have b := sum_le_sum fun p (_ : p ∈ univ) => found_le code p
  simp only [averaged, mean_add, mean_const, mean_sum] at a b ⊢
  rw [add_assoc, ENNReal.ofReal_add (by positivity) s, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg fun p _ => e p,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv, sq, mul_assoc]
  gcongr
/-- The hops to the world with uniform secrets and strict signatures, for code that asks for no coins of a slot. -/
theorem hops (hc : Obeying code) (hq : ∀ P, (code P).Calls Call.isOracle calls) : realChance code ≤ idealChance code +
    (∑ x, F.suite.capsule.kem.cca Env.closed (opener Frame.Slot.host (client code true fun _ => none) x) + 2 * Fintype.card F.Slot * F.suite.capsule.failure +
      ∑ p, F.suite.scheme.euf Env.closed (forger code p) + (calls : ℝ) ^ 2 / 2 ^ F.bits) := by
  have a := real_le_closed hc hq
  have b := GyreHelped.Links.Kem.provides _ _ _ Frame.Slot.host (client code true fun _ => none)
  rw [idealChance]; linarith
theorem obeying_real (C : Public → Picks (On T)) (A : @Network T Prop) : Obeying (realCode (F := F) C A) := obeying_world C A fun _ => Prod.fst
theorem obeying_lost (C : Public → Picks (On T)) (A : @Network T Unit) : Obeying (lostCode (F := F) C A) := obeying_world C A _

end KeyMoves.Bytes
