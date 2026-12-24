import Sylvanite.Proof.Math.Final.Zero
import Sylvanite.Proof.Math.Final.Setting
/-! `ZeroCore` in closed form. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Nizk Consts Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Leak : Type}
  {Y : Parties C N Leak} {Good : P.PkWit → Prop}

theorem zeroErr_le (hp : 2 ^ num(fpBits) ≤ P.p) (T : ℕ) :
    (C.seeding N).zeroErr (wideMax P) (64 * wideMax P) T ≤ 6 * T ^ 2 / 2 ^ num(digestBits) := by
  have h1 : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := KeyCfg.card_digest
  have h2 : (Fintype.card (C.suite N).H.Kid : ℝ≥0∞) = 2 ^ num(digestBits) := KeyCfg.card_digest
  have h3 : (T : ℝ≥0∞) ≤ T * T := by exact_mod_cast Nat.le_mul_self T
  rw [zeroErr, kidErr, h1, h2]
  simp only [div_eq_mul_inv]
  calc _ = 5 * T ^ 2 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + (3 * T + 64 * (T * T)) * wideMax P := by
        push_cast; ring
    _ ≤ 5 * T ^ 2 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + (3 * (T * T) + 64 * (T * T)) * wideMax P := by gcongr
    _ = 5 * T ^ 2 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + T ^ 2 * (67 * wideMax P) := by ring
    _ ≤ 5 * T ^ 2 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ + T ^ 2 * (2 ^ num(digestBits))⁻¹ := by gcongr; exact wideMax_le hp
    _ = _ := by ring

/-- The bound after `qH` hash queries and `n` points. -/
noncomputable def zeroBound (qH _u n : ℕ) : ℝ≥0∞ := 6 * (qH + 6 * n + 3 : ℕ) ^ 2 / 2 ^ num(digestBits)

theorem zeroCore_closed (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)
    {L : (typed W Y Good).Last} {ok} (hM : (romT β).Pointwise ok)
    (h : ∀ H, ok H → ZeroLaws W Y Good L H) (hp : 2 ^ num(fpBits) ≤ P.p) :
    (typed W Y Good).ZeroCore (romT β) L zeroBound := fun A qH u n hA =>
  (zeroCore β hM h C.spread A qH u n hA).trans (zeroErr_le hp _)

theorem Setting.zeroLaws (T : Setting C N) (H) :
    ZeroLaws T.W (attempts T.W) Good (lastT T.W Good) H where
  det := T.costPk.det
  validate pk o h := by
    simp only [May, attempts, Comp.eval_map] at h
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact ha
  permit kid tag x l h := by
    have e : Function.partialInv (kref C) (kref C kid) = some kid :=
      Function.partialInv_left (fun _ _ h => encD_injective (List.cons.inj h).2) kid
    simp only [May, lastT, e] at h
    rcases ht : Function.partialInv T.W.tag tag with _ | t
    · simp [ht] at h
    simp only [ht] at h
    split_ifs at h with hl
    · simp at h
    refine ⟨⟨⟨x, by omega⟩, rfl⟩, t, rfl, ?_⟩
    rw [Comp.eval_map, eval_liftR, Comp.eval_of_val (val_lift ..), PMF.pure_map] at h
    exact (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)).symm

theorem Setting.zeroCore (T : Setting C N) (hp : 2 ^ num(fpBits) ≤ P.p) :
    (typed T.W (attempts T.W) Good).ZeroCore T.model (lastT T.W Good) zeroBound :=
  zeroCore_closed _ T.pointwise (fun H _ => T.zeroLaws H) hp

end Sylvanite.Final
