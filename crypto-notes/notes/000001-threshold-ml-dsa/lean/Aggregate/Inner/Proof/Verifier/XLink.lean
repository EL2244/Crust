import Aggregate.Inner.Proof.Link.Alg
import Aggregate.Inner.Proof.Verifier.RootsDefs
open Aggregate.Iop.Front

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2]

def ptOf (d : ℕ → E) : ℕ → E := fun k => if k < 6 then d (5 - k) else d k
def o2Of (d : ℕ → E) : ℕ → E := fun k => d (17 - k)
def ppOf (d : ℕ → E) : ℕ → E := fun k => if k < 4 then d (21 - k) else d (18 + k)

noncomputable def aTrue (om : ℕ → ℕ → E) (d : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ 11), ∑ y ∈ range (2 ^ 9),
    eqv 11 (cat 5 (o2Of d) (frm 6 (ptOf d))) x * eqv 9 (ppOf d) y * om x y
noncomputable def pTrue (root : Fin 2 → ℕ → ℕ → E) (d : ℕ → E) : E :=
  ext2 10 6 (rootsOf root) (cat 6 (ptOf d) (cat 9 (ppOf d) fun _ => ptOf d 12))

theorem q5_end (om : ℕ → ℕ → E) (root : Fin 2 → ℕ → ℕ → E) (g h : E) (pr d : ℕ → E) :
    q5 om root g h pr (fun k => d (s5 k)) =
      wp g h pr (ptOf d) (o2Of d) * aTrue om d * (pTrue root d + 1) := by
  have h1 : wp g h pr (fun k => d (s5 k)) (frm 13 fun k => d (s5 k)) = wp g h pr (ptOf d) (o2Of d) := by
    unfold wp
    refine sum_congr rfl fun o _ => ?_
    rw [eqv_congr (p' := o2Of d) fun k hk => by interval_cases k <;> rfl]
    refine congrArg _ (prod_congr rfl fun k hk => congrArg _ ?_)
    have := mem_range.1 hk
    interval_cases k <;> rfl
  have h2 : ext2 11 9 om (fun k => d (s5 (t2 k))) = aTrue om d := by
    unfold ext2 aTrue
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [eqv_congr (p' := cat 5 (o2Of d) (frm 6 (ptOf d))) fun k hk => by interval_cases k <;> rfl,
      eqv_congr (n := 9) (p' := ppOf d) fun k hk => by interval_cases k <;> rfl]
  have h3 : ext2 10 6 (rootsOf root) (fun k => d (s5 (t3 k))) = pTrue root d :=
    (aff_ext2 10 6 _).reads _ _ fun k hk => by
      have : k < 16 := hk
      interval_cases k <;> rfl
  unfold q5
  rw [h1, h2, h3]

theorem omega_holds {P : Parts K E} (h1 : P.data.rb 4 = 11) (h2 : P.data.cb 4 = 9) (d : ℕ → E)
    (A : E) : Leaving.Holds P.data ⟨4, cat 5 (o2Of d) (frm 6 (ptOf d)), ppOf d, A⟩ ↔
      aTrue (P.data.tab 4) d = A := by
  unfold Leaving.Holds aTrue
  simp only [h1, h2]

theorem xlink_sound_of (hD : DenseStmt) (hR : RootsStmt) : XLinkStmt := by
  intro K E _ _ _ _ _ P κ hS hκ h1 h2 h0 G Gk a b xi ll nl hb hne
  have q0 : (0 : ℚ) < Fintype.card E := Front.card_pos
  have le : ∀ c : ℚ, c ≤ 2 ^ 23 → c / Fintype.card E ≤ κ := fun c hc =>
    (div_le_div_of_nonneg_right hc q0.le).trans hκ
  set om := P.data.tab 4
  set root := planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk a b
  set LL := extHalves 11 xi (xi 11) (listProd om root 0)
  set NL := extHalves 11 xi (xi 11) (listProd om root 1)
  have hne' : ¬ (ll = LL ∧ nl = NL) := hne
  have lin : ∀ u v : E, Deg 1 fun w => u + w * (u + v) := fun u v =>
    ((Deg.const 1 u).add (Deg.id.const_mul (u + v))).congr fun t => by ring
  refine doomed_draw_of {w | ll + w * (ll + nl) = LL + w * (LL + NL)}
    (((lin ll nl).chance_eq (lin LL NL) fun e => hne' ?_).trans (le _ (by norm_num))) fun w hw => ?_
  · have e0 : ll = LL := by simpa using e 0
    have e1 := e 1
    rw [e0] at e1
    exact ⟨e0, by simpa using e1⟩
  refine Doomed.bind (fun l hl => ?_)
    (hD E 6 7 5 κ (facs om root) _ (by norm_num) (le _ (by norm_num)) (by rw [step_one]; exact hw))
  intro f
  refine doomed_check.2 fun hc => ?_
  set pr := cat 6 l.2 (frm 11 l.2)
  have hf : ∃ o < 25, point f o + fvTrue om root pr o ≠ 0 := by
    by_contra hn
    refine hl (add_right_cancel (b := 1) ?_)
    rw [show 7 + 5 = 12 from rfl, step_three om root h0, hc]
    refine sum_congr rfl fun o _ => ?_
    have : point f o + fvTrue om root pr o = 0 := by_contra fun q => hn ⟨o, o.2, q⟩
    rw [show f o = point f o by simp [point], CharTwo.add_eq_zero.1 this]
  refine doomed_draw_of _ ((chance_tw _ hf).trans hκ) fun gh hgh => ?_
  refine Doomed.bind (fun s hs => ?_)
    (over_sound plain_sound (mdeg_q5 om root gh.1 gh.2 pr) (le _ (by norm_num)) List.nodup_range _
      fun e => hgh ?_)
  · intro pa
    refine doomed_check.2 fun hc2 => ?_
    by_cases hA : aTrue om s.2 = pa.2
    · refine Doomed.map (hR K E P κ hS (le _ (by norm_num)) G Gk a b hb (ptOf s.2) (ppOf s.2)
        (ptOf s.2 12) pa.1 fun e => hs ?_) fun t ht => ⟨ht.1, ht.2.1, ht.2.2.2⟩
      have e' : pa.1 = pTrue root s.2 := e
      rw [q5_end, hA, ← e']
      exact hc2
    · exact Doomed.map (doomed_of_false _ _) fun t ht => hA ((omega_holds h1 h2 s.2 pa.2).1 ht.2.2.1)
  · have e' : tw gh.1 gh.2 (point f) = tw gh.1 gh.2 (fvTrue om root pr) := by
      rw [step_five om root gh.1 gh.2 pr fun _ => 0, ← e, ← horner_tw]; rfl
    show tw gh.1 gh.2 _ = 0
    rw [tw_add, e', CharTwo.add_self_eq_zero]

theorem xlink_live_of (hD : DenseLiveStmt) (hR : RootsLiveStmt) : XLinkLiveStmt := by
  intro K E _ _ _ _ _ P δ hS hδ0 hδ h1 h2 h0 G Gk a b xi ll nl hb ht
  have q0 : (0 : ℚ) < Fintype.card E := Front.card_pos
  have hδ1 : δ < 1 := hδ.trans_le (sub_le_self _ (by positivity))
  set om := P.data.tab 4
  set root := planeRoot P.β P.n P.lr0 (P.g₁.logMsg - 1) G Gk a b
  have u : ∀ (C : Type) [Fintype C] [Nonempty C], δ < Compressed.chance (Set.univ : Set C) := fun C _ _ => by
    rwa [chance_univ]
  refine nd_draw Set.univ hδ0 (u E) fun w _ => ?_
  refine nd_bind (fun l hl => ?_) (hD E Unit 6 7 5 δ (facs om root) _ (by norm_num) hδ0 hδ1
    (by rw [step_one, ← ht.1, ← ht.2])).1
  set pr := cat 6 l.2 (frm 11 l.2)
  refine nd_send (fun o : Fin 25 => fvTrue om root pr o) (nd_check
    (by rw [hl, show 7 + 5 = 12 from rfl, step_three om root h0]) ?_)
  refine nd_draw Set.univ hδ0 (u _) fun gh _ => ?_
  refine nd_bind (fun s hs => ?_) (over_live' plain_live (mdeg_q5 om root gh.1 gh.2 pr) hδ0 hδ1
    List.nodup_range _ ?_)
  · have hq := q5_end om root gh.1 gh.2 pr s.2
    rw [← show s.1 = q5 om root gh.1 gh.2 pr fun k => s.2 (s5 k) from hs] at hq
    generalize hP : pTrue root s.2 = Pv at hq
    generalize hA : aTrue om s.2 = Av at hq
    refine nd_send (Pv, Av) (nd_check hq ?_)
    refine nd_bind (fun t ht => ?_)
      (hR K E P δ hS hδ0 hδ G Gk a b hb (ptOf s.2) (ppOf s.2) (ptOf s.2 12) Pv hP.symm)
    exact fun hn => hn ⟨ht.1, ht.2.1, (omega_holds h1 h2 s.2 Av).2 hA, ht.2.2⟩
  · rw [← step_five]
    refine (horner_tw gh.1 gh.2 (point fun o : Fin 25 => fvTrue om root pr o)).trans ?_
    exact sum_congr rfl fun o ho => by simp [point, mem_range.1 ho]

end Aggregate.Iop.Inner.XLink
