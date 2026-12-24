import Aggregate.Outer.Proof.Quantum.Heights
import Aggregate.Outer.Proof.Quantum.Schur
import Aggregate.Outer.Proof.Quantum.Tree
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem coreFrame_ok [Nonempty V] {S : System C V} {q n : ℕ} {wt luck : DB C V → C → ℝ}
    {p : Params} (h : Counts S q n wt luck p) : (coreFrame S q n wt luck p).Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h.signs
  have he : 0 ≤ p.e := by linarith
  have hw : 0 ≤ p.w := by unfold Params.w; linarith
  have hlam : 0 ≤ p.lam := by unfold Params.lam; linarith
  refine ⟨fun _ _ _ => rfl, fun i l j v hI _ hj => Reach.step j v hI hj,
    fun i l hI => reach_size hI, ?_, ?_, fun i l j hI hi hj => ht_call h hI hi hj, ?_, ?_, ?_, ?_⟩
  · intro i l D hI hi
    have := (ht_levels h hI hi (Nat.zero_le _)).top D
    simp only [coreFrame, omOf, Params.w]
    split_ifs with hP
    · have := this hP
      constructor <;> linarith
    · constructor <;> linarith
  · intro i l s hI hi hs
    exact rate_of_levels (ht_levels h hI hi hs) h6.le he (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) h2
  · intro D j hj
    refine le_trans ?_ (h.luck D D j (fun _ _ h => h) hj)
    unfold System.lastChance chance
    positivity
  · have := h6.le
    refine ⟨hw, h2, ?_, ?_, fun s => ?_, fun i => ?_⟩ <;> simp only [coreFrame]
    · positivity
    · positivity
    · positivity
    · have := h12 i; have := h13 i; positivity
  · intro ql dl
    have := h6.le
    have := Real.pi_pos
    simp only [coreFrame, ampLeft]
    positivity
  · intro ql dl k a1 a2 a3
    have b1 := mul_le_mul_of_nonneg_left
      (ampLeft_step p.gLo p.lam p.r hlam q n ql dl k a1 a2 a3) (add_nonneg hw he)
    have b2 := mul_le_mul_of_nonneg_left
      (ampLeft_step p.gHi p.lam p.r hlam q n ql dl k a1 a2 a3) h6.le
    simp only [coreFrame]
    linarith

theorem ampLeft_start (g lam r : ℝ) (q d n : ℕ) : ampLeft g lam r q n q d = ampG g lam r q d n := by
  unfold ampLeft ampG
  congr 2
  ring

theorem core [AddCommGroup V] {S : System C V} {q d n : ℕ} {wt luck : DB C V → C → ℝ} {p : Params}
    (h : Counts S q n wt luck p) (F : DB C V → DB C V → ℝ)
    (hF : ∀ Rc D, Rc.Within D → F Rc D ≤ if S.PP D then 1 else 0)
    (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (hP : P.Caps q d n) (hψ : mass ψ = 1) :
    meas F P (fun z _ => ψ z) (fun _ => none) / Fintype.card (C → V) ≤
      coreBound p q d n (P.mean ψ (fun _ => 0) luck) ^ 2 := by
  have : Nonempty V := ⟨0⟩
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have ok := coreFrame_ok h
  have key := tree (coreFrame S q n wt luck p) ok F (fun i l D hI hi hW => by
      refine (hF _ D hW).trans ?_
      have := (ht_levels h hI hi (Nat.zero_le _)).top D
      simp only [coreFrame, omOf, Params.w]
      split_ifs with hP
      · linarith [(this hP).2]
      · exact le_rfl)
    P (fun _ => none, fun _ => 0) 0 q d n (fun z _ => ψ z) hP le_rfl (by simp [coreFrame])
    Reach.start (fun _ _ _ _ _ hc => by simp [coreFrame] at hc)
    (fun D hD => by rw [start_rho ψ D hD]; simp [Loose])
  have hn : nrm (fun z (_ : C → V) => ψ z) = Fintype.card (C → V) := by
    simp only [nrm, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    unfold mass at hψ
    rw [hψ, mul_one]
  have hp : pot (omOf S.PP (ht S p (fun _ => none, fun _ => 0)) p.w) (fun _ => none : DB C V)
      (fun z (_ : C → V) => ψ z) = 0 := by
    refine sum_eq_zero fun D _ => ?_
    by_cases hD : rho (angle (fun _ => none : DB C V)) (fun z _ => ψ z) D = 0
    · simp [hD]
    · have : ¬ S.PP D := by
        rw [start_rho ψ D hD]
        rintro (⟨c, c', u, u', _, hc, _⟩ | ⟨_, ch, hb⟩)
        · simp at hc
        · exact (h.inside _ ch hb).2 _ (h.inside _ ch hb).1 rfl
      simp [omOf, this]
  have hj : jscore P (fun _ => 0) luck (fun z _ => ψ z) (fun _ => none) =
      P.mean ψ (fun _ => 0) luck * Fintype.card (C → V) := by
    unfold Prog.mean jscore
    field_simp
  simp only [Frame.bound, Frame.left, coreFrame, hn, hp, hj, start_occ, ampLeft_start,
    zero_add] at key
  rw [div_le_iff₀ hM]
  refine key.trans (le_of_eq ?_)
  unfold coreBound
  generalize (Fintype.card (C → V) : ℝ) = M at hM
  rw [← mul_assoc (n : ℝ), ← mul_assoc _ _ M, ← add_mul, Real.sqrt_mul' _ hM.le,
    Real.sqrt_mul' _ hM.le]
  conv_rhs => rw [← Real.sq_sqrt hM.le]
  ring

theorem core_prob [AddCommGroup V] {S : System C V} {q d n : ℕ} {wt luck : DB C V → C → ℝ}
    {p : Params} (h : Counts S q n wt luck p) (E : DB C V → Prop)
    (hE : ∀ Rc D, Rc.Within D → E Rc → S.PP D)
    (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (hP : P.Caps q d n) (hψ : mass ψ = 1) :
    P.prob ψ E ≤ coreBound p q d n (P.mean ψ (fun _ => 0) luck) ^ 2 := by
  have key := core h (fun Rc _ => if E Rc then 1 else 0)
    (fun Rc D hW => by
      by_cases h : E Rc
      · simp [h, hE Rc D hW h]
      · simp only [h, if_false]; split_ifs <;> norm_num) P ψ hP hψ
  rw [← jscore_eq_meas] at key
  exact key

end Aggregate.Iop.Oracle.Flow
