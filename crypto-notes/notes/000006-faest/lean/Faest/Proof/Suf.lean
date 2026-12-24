import Faest.Proof.AuxDefs
import Faest.Proof.SufFinal
import Faest.Proof.SufMisc
import Faest.Proof.SufHop
import Faest.Proof.AmbH0
import Faest.Proof.G2Sim
import Faest.Proof.Sound
import Faest.Proof.RealG1
import Faest.Proof.SimBad
/-! The SUF-CMA theorem for an abstract context. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

/-- The simulated run with the list of `new` calls. -/
abbrev sufG (A : C.Forger) (pk : PK C.P) : Prog C.O (C.SufOut × List (SprCall C)) :=
  (C.sufRun A pk).simulate C.sprOracles []

theorem wp_sufG (A : C.Forger) (pk f) :
    wp ((C.sufRun A pk).lift C.sprAnswer) [] f = wp (sufG A pk) [] fun r => f (r.1.1, r.2) := by
  rw [forget_calls _ [], wp_bind]; rfl

theorem sufG_QB {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk) {P : Cache C.P.M → Prop} {ε : Rat}
    (h : ∀ {α : Type} {p : Prog C.O α}, C.QB p (C.qhatS q qs) → wp p [] (fun r => ind (P r.2)) ≤ ε) :
    wp (sufG A pk) [] (fun r => ind (P r.2)) ≤ ε := by
  have := h (suf_count hA pk)
  rwa [wp_sufG] at this

theorem sufOW_eq (A : C.Forger) : C.advOW (C.sufInverter A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (sufG A kp.2) [] fun r =>
      ind (C.validKey kp.2 (C.invOut kp.2 (r.1.1.1, r.1.1.2.1) r.1.1.2.2) = true) := by
  unfold advOW
  rw [prob_eq]
  simp only [bind_eq, pure_eq, expect_bind]
  congr 1; funext kp
  rw [← wp_sufG A kp.2 fun r => ind (C.validKey kp.2 (C.invOut kp.2 (r.1.1, r.1.2.1) r.1.2.2) = true)]
  unfold sufInverter
  simp only [bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, simulate_bind, simulate_pure, wp]
  rfl

theorem sufInj_eq (A : C.Forger) : C.advInj (C.sufInjAdv A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (sufG A kp.2) [] fun r =>
      wp (C.hash .H4 (C.zH4 r.1.1.1.2.1.ivpre r.1.1.2.2.1) 128) r.2 fun iv =>
        ind (C.InjWin iv.1 (if r.1.1.1.2.2 then C.injList r.1.1.1.2.1 r.1.1.2.2.2.2 else [])) := by
  unfold advInj sufInjAdv
  rw [probROM_eq]
  simp only [bind_eq, pure_eq, bind_assoc', pure_bind', wp_bind, wp_keyGen, wp_sufG, wp_pure,
    decide_eq_true_eq]
  rfl

theorem keyGen_spr (s : List (SprCall C)) :
    (C.keyGen (S := C.SprSig)).simulate C.sprOracles s =
      (C.keyGen (S := C.O)).bind fun kp => .pure (kp, s) := rfl

theorem sufSpr_ge (A : C.Forger) :
    ((C.keyGen (S := Sig.empty)).expect fun kp => wp (sufG A kp.2) [] fun r =>
      ind (C.SprWin r.1.2 r.2 (C.sprOut r.1.1))) ≤ C.advSPR (C.sprAdv A) := by
  have e : C.sprAdv A = C.keyGen.bind fun kp => (C.sufRun A kp.2).bind fun r => .pure (C.sprOut r) := rfl
  unfold advSPR
  rw [probROM_eq, e]
  simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, keyGen_spr, bind_assoc', pure_bind',
    wp_bind, wp_keyGen, wp_pure]
  refine expect_mono _ fun kp => wp_mono _ _ fun r => ind_le_of
    (wp_nonneg _ _ fun _ => ind_nonneg _) fun ⟨iv, h1, h2, h3, h4⟩ => ?_
  rw [wp_of_evalIn h1, ind_true (by simp [h2, h3, h4])]
  exact Rat.le_refl

theorem suf_split (hC : C.OK) (A : C.Forger) {k pk} (hk : C.validKey pk k = true) :
    wp (sufG A pk) [] (fun r => ind (r.1.1.1.2.2 = true ∨
        k ∈ C.candidates r.1.1.2.1.log (r.1.1.2.1.recs.map (·.masks)))) ≤
      wp (sufG A pk) [] (fun r =>
        ind (C.validKey pk (C.invOut pk (r.1.1.1, r.1.1.2.1) r.1.1.2.2) = true))
      + wp (sufG A pk) [] (fun r => ind (C.SprWin r.1.2 r.2 (C.sprOut r.1.1)))
      + wp (sufG A pk) [] (fun r => ind (if C.P.em then
          evalIn r.2 (C.reopen pk r.1.1.1.1 r.1.1.1.2.1) = some r.1.1.2.2 ∧
            C.Amb r.2 pk r.1.1.1.1 r.1.1.1.2.1 ∧ r.1.1.1.2.2 = true else C.AmbH0 r.2))
      + wp (sufG A pk) [] (fun r => ind (C.Unsound pk r.2))
      + wp (sufG A pk) [] (fun r => ind (C.ColS r.2)) := by
  rw [← wp_add, ← wp_add, ← wp_add, ← wp_add]
  refine wp_mono_on (suf_final hC.params A pk) ?_
  rintro r ⟨he, hlog, hfin⟩
  have n1 := ind_nonneg (C.validKey pk (C.invOut pk (r.1.1.1, r.1.1.2.1) r.1.1.2.2) = true)
  have n2 := ind_nonneg (C.SprWin r.1.2 r.2 (C.sprOut r.1.1))
  have n3 := ind_nonneg (if C.P.em then
    evalIn r.2 (C.reopen pk r.1.1.1.1 r.1.1.1.2.1) = some r.1.1.2.2 ∧
      C.Amb r.2 pk r.1.1.1.1 r.1.1.1.2.1 ∧ r.1.1.1.2.2 = true else C.AmbH0 r.2)
  have n4 := ind_nonneg (C.Unsound pk r.2)
  have n5 := ind_nonneg (C.ColS r.2)
  refine ind_le_of (by grind) ?_
  rintro (hok | hc)
  · by_cases hcol : C.ColS r.2
    · rw [ind_true hcol]; grind
    rcases hfin hok hcol with hv | ⟨hem, ha⟩ | hs
    · by_cases ha : C.Amb r.2 pk r.1.1.1.1 r.1.1.1.2.1
      · rw [ind_true (p := if C.P.em then _ else _) ?_]
        · grind
        · cases hem : C.P.em
          · exact ambH0_of_amb hem ha
          · exact ⟨he, ha, hok⟩
      by_cases hx : C.Extracts r.2 pk r.1.1.1.1 r.1.1.1.2.1
      · rw [ind_true (invOut_of_extracts hC.params (r := (r.1.1.1, r.1.1.2.1)) he hlog hx)]; grind
      · rw [ind_true (p := C.Unsound pk r.2) ⟨_, _, hv, ha, hx⟩]; grind
    · rw [ind_true (p := if C.P.em then _ else _) (by rw [hem]; exact ha)]; grind
    · rw [ind_true hs]; grind
  · rw [ind_true (invOut_of_cand (r := (r.1.1.1, r.1.1.2.1)) hk hc)]; grind

theorem suf_amb_le (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    (C.keyGen (S := Sig.empty)).expect (fun kp => wp (sufG A kp.2) [] fun r => ind (if C.P.em then
        evalIn r.2 (C.reopen kp.2 r.1.1.1.1 r.1.1.1.2.1) = some r.1.1.2.2 ∧
          C.Amb r.2 kp.2 r.1.1.1.1 r.1.1.1.2.1 ∧ r.1.1.1.2.2 = true else C.AmbH0 r.2)) ≤
      if C.P.em then C.advInj (C.sufInjAdv A)
      else (C.P.tau * min (C.qhatS q qs .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1) := by
  cases hem : C.P.em
  · simp only [Bool.false_eq_true, ite_false]
    exact expect_le _ fun kp => sufG_QB hA kp.2 fun hp => ambH0_bound hC hem hp
  · simp only [ite_true]
    rw [sufInj_eq]
    refine expect_mono _ fun kp => wp_mono _ _ fun r => ind_le_of
      (wp_nonneg _ _ fun _ => ind_nonneg _) fun h => ?_
    obtain ⟨uh, -, h2, -⟩ := evalIn_reopen h.1
    rw [wp_of_evalIn h2, ite_eq_left h.2.2, ind_true (injWin_of_amb hC.params hem h.1 h.2.1)]
    exact Rat.le_refl

theorem suf_real_le (hC : C.OK) (A : C.Forger) :
    C.advSUF A ≤ probROM ((C.sufTreeAdv A).lift C.treeReal) := by
  refine Rat.le_trans (suf_guard_le A) ?_
  unfold sufTreeAdv
  simp only [probROM_eq, bind_eq, pure_eq, lift_bind, keyGen_lift, lift_pure, lift_simRun_tree,
    wp_bind, wp_keyGen, wp_pure]
  refine expect_mono _ fun kp => ?_
  have := real_le_tree_gen hC (C.guard A) kp.1 kp.2 fun _ _ ok => ok = true
  simp only [wp_bind, wp_pure] at this ⊢
  refine Rat.le_trans this (wp_mono _ _ fun r => ind_mono ?_)
  simp only [G1Bad, Bool.or_eq_true, List.contains_iff_mem]
  rintro (h | h | h)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

theorem suf_ideal_eq (hC : C.OK) (A : C.Forger) :
    probROM ((C.sufTreeAdv A).lift C.treeIdeal) =
      (C.keyGen (S := Sig.empty)).expect fun kp => wp (C.simGame (C.guard A) kp.2) [] fun r =>
        ind (r.1.1.2.2 = true ∨ r.1.2.bad = true ∨
          kp.1 ∈ C.candidates r.1.2.log (r.1.2.recs.map (·.masks))) := by
  unfold sufTreeAdv
  simp only [probROM_eq, bind_eq, pure_eq, lift_bind, keyGen_lift, lift_pure, wp_bind, wp_keyGen, wp_pure]
  refine expect_congr_on keyGen_valid fun kp hk => ?_
  rw [← simRun_ideal_eq hC (C.guard A) hk]
  congr 1; funext r
  exact ind_congr (by simp [or_assoc])

theorem suf_ideal_le (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    probROM ((C.sufTreeAdv A).lift C.treeIdeal) ≤
      C.advOW (C.sufInverter A) + C.advSPR (C.sprAdv A)
      + (if C.P.em then C.advInj (C.sufInjAdv A)
         else (C.P.tau * min (C.qhatS q qs .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1))
      + C.epsSnd (C.qhatS q qs) + C.epsSim (C.qhat q qs) qs + C.epsCol (C.qhatS q qs) := by
  have h0 := expect_mono (C.keyGen (S := Sig.empty)) fun kp => suf_hop A kp.1 kp.2
  have h1 := suf_amb_le hC hA
  have h2 := expect_le (C.keyGen (S := Sig.empty)) fun kp => Rat.le_trans
    (wp_mono (C.simGame (C.guard A) kp.2) [] fun r => ind_mono (p := r.1.2.bad = true) .inl)
    (sim_bad hC (guard_bounded hA) kp.2)
  have h3 := expect_le (C.keyGen (S := Sig.empty)) fun kp =>
    sufG_QB hA kp.2 fun hp => soundness hC kp.2 hp
  have h4 := expect_mono_on (keyGen_valid (C := C) (S := Sig.empty)) fun kp hk => suf_split hC A hk
  have h5 := expect_le (C.keyGen (S := Sig.empty)) fun kp =>
    sufG_QB hA kp.2 fun hp => colS_bound hC.params hp
  have h6 := sufSpr_ge A
  rw [expect_add, expect_add, expect_add, expect_add, ← sufOW_eq] at h4
  simp only [wp_sufG] at h0
  rw [expect_add, ← suf_ideal_eq hC] at h0
  grind

theorem suf_abstract (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat} (hη : 0 ≤ η) :
    C.advSUF A ≤ C.sufBound A q qs η := by
  have h1 := suf_real_le hC A
  have h2 := suf_ideal_le hC hA
  have h3 : (1 + η) * probROM ((C.sufTreeAdv A).lift C.treeIdeal) ≤ _ :=
    Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  unfold sufBound advTree
  dsimp only
  grind

end Ctx
end Faest
