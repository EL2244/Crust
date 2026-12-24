import MoulinCores.Proof.Honest.Run
import MoulinCores.Proof.Coin.Tail
import MoulinCores.Witness.Keys
import MoulinCores.Witness.Oracle
import Common.Tools.Verify

/-! # An honest run can sign beside the random oracle, from key generation on -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Classical
variable {p : Profile}

/-- Key generation and one honest run, with no corrupt party. The result says that the run gave a signature which the stock verifier accepts,
and that the message is signed. -/
def signing (N : Counts) (v : Choices p) (msg : Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((σ, B), _) ← (around ∅ N (coordinate v msg)).serve (keeper key) {}
  match σ with
  | some σ => pure ((← accepts call 55 key.pub.pk msg σ) ∧ msg ∈ B.signed)
  | none => pure False

theorem signs_of (h : MaySign) (ok : p.Ok) (w : ∀ i, ∃ x, p.Inside i x) (N : Counts) (t : 1 ≤ N.tries) (t' : 1 ≤ N.tests) (v : Choices p)
    (hv : ∑ j ∈ p.signers v.crew, v.points.unit j = 1) (msg : Bytes) : 0 < Pr (signing N v msg) := by
  obtain ⟨key, hkey, g⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra c
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => c ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  obtain ⟨r, hr, σ, e, valid, signed⟩ := h p (fun _ => o) key N v msg ⟨ok, t, t', hv, g.2.1, g.2.2.1, g.2.2.2⟩ w ho
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (mem_law.2 ⟨fun _ => o, ?_⟩)) (PMF.apply_ne_top _ _)
  rw [signing, Threshold.Witness.mem_support_fixed_bind]
  refine ⟨key, (PMF.mem_support_bind_iff _ _ _).2 ⟨key, hkey, (PMF.mem_support_pure_iff _ _).2 rfl⟩, ?_⟩
  rw [Threshold.Witness.mem_support_fixed_bind]
  refine ⟨r, hr, ?_⟩
  simp only [Valid, accepts, verify_fixed, pure_bind] at valid
  simp only [e]
  exact (PMF.mem_support_pure_iff _ _).2 (eq_true ⟨of_eq_true (Prog.ret.inj valid), signed⟩).symm

/-- **On both rows an honest run signs with positive chance,** with a random oracle, a stock key and any values that the model lets the
adversary name. -/
theorem signs_at_random : ∀ p ∈ [alone, inRuns], ∀ (N : Counts), 1 ≤ N.tries → 1 ≤ N.tests → ∀ v : Choices p,
    ∑ j ∈ p.signers v.crew, v.points.unit j = 1 → ∀ msg, 0 < Pr (signing N v msg) := by
  intro p hp
  refine signs_of (maySign (verdict coinTail)) ?_ (room p hp).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [alone_ok, inRuns_ok]

end MoulinCores.Witness
