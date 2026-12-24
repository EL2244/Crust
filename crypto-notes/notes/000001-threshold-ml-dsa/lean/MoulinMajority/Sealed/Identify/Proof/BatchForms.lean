import MoulinMajority.Sealed.Identify.BatchForms
import MoulinMajority.Sealed.Identify.Proof.EndsSign
import MoulinMajority.Sealed.Identify.Proof.Forms
import MoulinMajority.Live.Hints.Main
/-! # The other forms follow -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Common Common.Threshold Common.Hop MoulinMajority.Sealed.Identify.One

theorem batchClassical (h : BatchTrue) : BatchTrueClassical := fun G V α D A n₀ M₀ S₀ M q hG room a hM =>
  add_of_near (h G V α D A n₀ M₀ S₀ M (.counted q) hG room (gainsGrow.1 q) ((tools.meets _ _ _ _ _).1 A q a) hM) (by unfold checkError; positivity)
theorem batchQuantum (h : BatchTrue) : BatchTrueQuantum := fun G V α D A n₀ M₀ S₀ M q d k hG room caps hM =>
  h G V α D A.shadow n₀ M₀ S₀ M (.quantum q d k) hG room (gainsGrow.2 q d k) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A q d k caps) hM
theorem adv_kept {G V} {D : Form G V} (dec n) (A : Rogue D) (W : Goal (layered D) (Logged G)) :
    (model D).adv (.random (Oracle.law G)) G.corrupt W (underKept dec n A) = (model D).adv (.random (Oracle.law G)) G.corrupt W ((cheaters A).kept dec n) := by
  rw [adv_eq', adv_eq', show (cheaters A).kept dec n = _ from funext (One.kept_eq _)]
  exact pads_chance _ _ _ _ (run_pads (H := keptCode dec n) A call fun _ => sample (unif Dig))
theorem followAlone (h : EndsFollow) : EndsFollowAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd cap => by
  obtain ⟨u, s⟩ := One.passed (H := keptCode dec n) (n := n) direct_joined ⟨fun z => owed_kept z (small_code.1 z), fun z => owed_kept z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).kept dec n = _ := funext (One.kept_eq _)
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd (cap.gains.1.under _) (e ▸ u) (e ▸ s)
  intro c
  rw [adv_kept]
  simpa only [c, rootTerm, addedTerm, Gains.under, id, one_mul] using this
theorem progressAlone (h : Progress) : ProgressAlone := fun G V D dec A msg n k j q n₀ M₀ S₀ r m ρ ε ok jk room keys rd rep a b fit calls s => by
  have cap : Capped A m (.counted q) := ⟨s, .inl ⟨q, rfl, calls⟩⟩
  rw [adv_kept]
  exact h G V D dec (cheaters A) msg n k j _ n₀ M₀ S₀ r _ ρ ε ok jk room keys rd rep a b fit (fun z => ((Sure.keptTied G V D dec n z).1 _ _ _).2 (calls_joined calls z))
    fun z => ((Sure.keptTied G V D dec n z).1 _ _ _).2 (cap.joined.2 z)
theorem progressProved (h : Progress) : ProgressProved := fun G V D dec B m n k j q n₀ M₀ S₀ r M ok jk room keys rd rep =>
  h G V D dec B m n k j q n₀ M₀ S₀ r M _ _ ok jk room keys rd rep (by norm_num) (by norm_num) Live.Hints.Main.one_chance
set_option exponentiation.threshold 1100 in
theorem batchFigures : BatchFigures := fun G a b => by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  all_goals simp only [checkError, addedTerm, Gains.counted, own, secrets, *]
  all_goals norm_num
end MoulinMajority.Sealed.Identify
