import Faest.Proof.MultSim
import Faest.Proof.TreeMu
import Faest.Proof.Euf
import Faest.Proof.Efficiency
import Faest.Proof.OwPrpInst
/-! The bounds with the capped inverter. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}
open Mult

theorem candidates_cons (q : Query) (log : List Query) (ms : List (Masks C)) :
    C.candidates (q :: log) ms = C.candidates [q] ms ++ C.candidates log ms := by
  simp [candidates]

theorem candidates_single_filter (q : Query) (ms : List (Masks C)) :
    C.candidates [q] (ms.filter (·.iv == ofBits 128 q.inp)) = C.candidates [q] ms := by
  simp [candidates, List.filter_filter]

theorem candidatesCapped_eq {ms : List (Masks C)} (h : ∀ v, ms.countP (·.iv == v) ≤ 7) (log : List Query) :
    C.candidatesCapped log ms = C.candidates log ms := by
  induction log with
  | nil => rfl
  | cons q l ih =>
    rw [candidates_cons, ← ih, ← candidates_single_filter]
    have := h (ofBits 128 q.inp)
    rw [List.countP_eq_length_filter] at this
    simp only [candidatesCapped, List.flatMap_cons, List.take_of_length_le this]

theorem candidatesCapped_length (log : List Query) (ms : List (Masks C)) :
    (C.candidatesCapped log ms).length ≤ log.countP (hasTag .H3) + 7 * log.countP (hasTag .H5) := by
  induction log with
  | nil => simp [candidatesCapped]
  | cons q l ih =>
    have h := candidates_length_le [q] ((ms.filter (·.iv == ofBits 128 q.inp)).take 7)
    have h7 : ((ms.filter (·.iv == ofBits 128 q.inp)).take 7).length ≤ 7 := by simp; omega
    simp only [candidatesCapped, List.flatMap_cons, List.length_append, List.countP_cons,
      List.countP_nil] at *
    split at h <;> split at h <;> simp_all <;> omega

theorem count_of_not_many {st : St C} (h : ¬Many st) (m : Masks C) (v) :
    (m :: st.recs.map (·.masks)).countP (·.iv == v) ≤ 7 := by
  have h1 : (ivs st).count v < 7 := Nat.lt_of_not_le fun h' => h ⟨v, h'⟩
  have h2 : (st.recs.map (·.masks)).countP (·.iv == v) = (ivs st).count v := by
    simp [ivs, List.count, List.countP_map, Function.comp_def]
  rw [List.countP_cons, h2]; split <;> omega

/-- The capped inverter evaluates `validKey` at most `1 + q̂₃ + 7 q̂₅` times. -/
theorem testedCapped_length {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    All (fun l => l.length ≤ 1 + C.qhat q qs .H3 + 7 * C.qhat q qs .H5) (C.testedCapped A pk) := by
  unfold testedCapped
  simp only [bind_eq, pure_eq]
  refine ((simGame_log hA pk .H3).and (simGame_log hA pk .H5)).bind fun r ⟨h3, h5⟩ => ?_
  refine all_bind.2 (all_of_forall (fun o => ?_) _)
  have a3 := Nat.le_trans h3.1 (costGame_le q qs .H3)
  have a5 := Nat.le_trans h5.1 (costGame_le q qs .H5)
  refine Nat.le_trans (Nat.succ_le_succ (candidatesCapped_length _ _)) ?_
  omega

/-- It makes the same oracle queries as the simulated game followed by `reopen`. -/
theorem testedCapped_QB {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    C.QB (C.testedCapped A pk) (C.qhat q qs) := fun t => by
  unfold testedCapped
  simp only [bind_eq, pure_eq]
  refine AtMost.mono ?_ (costGame_add_le q qs t)
  exact (atMost_simGame hA pk t).bind fun r => (atMost_reopen pk r.1.1 r.1.2.1).map _

def invOutC (pk : PK C.P) (r : C.SimOut) (o : C.Reop) : C.Key :=
  let d : C.Key := r.1.2.1.d.setWidth _
  let labels := C.labels (C.verifierCols (r.1.2.1.ch3.setWidth _) r.1.2.1.c (C.streams o.2.1 o.2.2))
  let ms := ⟨o.2.1, labels.map (· ^^^ d)⟩ :: r.2.recs.map (·.masks)
  ((d :: C.candidatesCapped r.2.log ms).find? (C.validKey pk)).getD (.allOnes _)

theorem invOutC_eq {pk r o} (h : ¬Many r.2) : invOutC (C := C) pk r o = C.invOut pk r o := by
  simp only [invOutC, invOut, candidatesCapped_eq (count_of_not_many h _)]

theorem advOWC_eq (A : C.Forger) : C.advOW (C.inverterCapped A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (simReopen A kp.2) [] fun r =>
      ind (C.validKey kp.2 (invOutC kp.2 r.1.1 r.1.2) = true) := by
  unfold advOW
  rw [prob_eq]
  simp only [bind_eq, pure_eq, expect_bind]
  congr 1; funext kp
  rw [wp_simReopen]
  unfold inverterCapped testedCapped
  simp only [bind_eq, pure_eq, expect_bind, simulate_bind, simulate_pure, wp]
  rfl

theorem ow_le_capped (hP : ParamsOK C.P) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    C.advOW (C.inverter A) ≤ C.advOW (C.inverterCapped A) + C.epsMult qs := by
  rw [advOW_eq, advOWC_eq, ← expect_const (C.keyGen (S := Sig.empty)) (C.epsMult qs), ← expect_add]
  refine expect_mono _ fun kp => ?_
  have h := many_bound hP hA kp.2
  have e : wp (simReopen A kp.2) [] (fun r => ind (Many r.1.1.2)) =
      wp (C.simGame A kp.2) [] (fun r => ind (Many r.1.2)) := by
    rw [wp_simReopen]; simp only [wp_const]
  refine Rat.le_trans ?_ (SimBad.add_le_add' Rat.le_refl (e ▸ h))
  rw [← wp_add]
  refine wp_mono _ _ fun r => Rat.le_trans (ind_mono fun hv => ?_) (ind_or_le _ _)
  by_cases hm : Many r.1.1.2
  · exact .inr hm
  · exact .inl (by rw [invOutC_eq hm]; exact hv)

theorem ideal_le_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    probROM ((C.treeAdv A).lift C.treeIdeal) ≤ C.advOW (C.inverterCapped A) + C.restBound A q qs := by
  have h1 := ideal_le hC hA
  have h2 := ow_le_capped hC.params hA
  unfold restBound; dsimp only; grind

theorem euf_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat} (hη : 0 ≤ η) :
    C.advEUF A ≤ C.eufBoundCapped A q qs η := by
  have h1 := real_le_tree hC A
  have h3 : (1 + η) * probROM ((C.treeAdv A).lift C.treeIdeal) ≤ _ :=
    Rat.mul_le_mul_of_nonneg_left (ideal_le_capped hC hA) (by grind)
  unfold eufBoundCapped advTree
  grind

theorem euf_from_mu_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat}
    (hη : 0 ≤ η) : C.advEUF A ≤ C.eufBoundMUCapped A q qs η := by
  refine Rat.le_trans (real_le_tree hC A) (Rat.le_trans (tree_le_mu hC.params _ hη) ?_)
  exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (ideal_le_capped hC hA))
    (Rat.pow_nonneg (by grind))

theorem euf_from_prp_with (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η ow : Rat}
    (hη : 0 ≤ η) (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) (how : C.advOW (C.inverterCapped A) ≤ ow) :
    C.advEUF A ≤ C.eufBoundPRPWith ow A q qs η := by
  refine Rat.le_trans (real_le_tree hC A)
    (Rat.le_trans (tree_le_prp hC.params (treeAdv_trees hA) hη hq) ?_)
  refine Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2
    (Rat.le_trans (ideal_le_capped hC hA) (Rat.add_le_add_right.2 how)))
    (Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by grind)) ?_))
  have := one_le_renyi hq hC.params; grind

theorem euf_from_prp_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat}
    (hη : 0 ≤ η) (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) :
    C.advEUF A ≤ C.eufBoundPRPCapped A q qs η := euf_from_prp_with hC hA hη hq Rat.le_refl

end Ctx

/-- FAEST (not FAEST-EM) from single-key PRP security of AES alone. -/
theorem euf_from_aes_prp (s : ParamSet) (hs : s.params.em = false) (T : Tables s.params) (b : Bool)
    (hC : (faest s T b).OK) {A : (faest s T b).Forger} {q qs} (hA : (faest s T b).Bounded A q qs)
    {η η' : Rat} (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hq : (faest s T b).P.tau * qs * (faest s T b).muBlocks ^ 2 < 2 ^ 128) :
    (faest s T b).advEUF A ≤ (faest s T b).eufBoundAES s.owf.beta A q qs η η' :=
  Ctx.euf_from_prp_with hC hA hη hq (faest_ow_le_prp s hs T b _ hη')

end Faest
