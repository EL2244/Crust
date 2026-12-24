import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshFits
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshMatch
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def hostFP (d : Drawn) (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (x : Frame (Move G) α) (st : Option P.σ × Bool) :
    PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × (Option P.σ × Bool)) :=
  fixed d (toP ((toFresh k P src).answer x st))

theorem hostFP_finish (d : Drawn) (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (a : α)
    (st : Option P.σ × Bool) : hostFP d k P src (.finish a) st = PMF.pure (st.2, st) := rfl
theorem hostFP_ora (d : Drawn) (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    {y : Move G} (hy : y.isOra = true) (t : P.σ) (b : Bool) :
    hostFP d k P src (.call y) (some t, b) = (tracedAt d (P.step y 0 t)).map fun r => (r.1.1, (some r.1.2, b)) := by
  unfold hostFP
  rw [show (toFresh k P src).answer (.call y) (some t, b) = (fun r => (r.1, (some r.2, b))) <$> readF (P.step y 0 t) by
    exact if_pos hy]
  rw [toP_map, fixed_mapM, fixed_toP_readF, PMF.map_comp]
  rfl
theorem hostFP_msg (d : Drawn) (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    {y : Move G} (hy : y.isOra = false) (t : P.σ) (b : Bool) :
    hostFP d k P src (.call y) (some t, b) = (PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u =>
      (tracedAt d (P.step y u t)).map fun r => (r.1.1, (some r.1.2, b || noteOf d r.2)) := by
  unfold hostFP
  rw [answer_msgF k P src b hy]
  simp only [toP, fixed, setDist, PMF.bind_map]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [toP_map, fixed_mapM, fixed_toP_readFlag, PMF.map_comp]
  rfl

theorem TB_eq (k : Kit G) (r : Rest) (d : Drawn) (y : Move G) (hy : y.isOra = false) (u : Fin 3 → Sixty) (hist l : List Point) :
    decide (TB (Tables.of k r d) y u hist l) = noteOf d l := by
  have hg := pt_of k r d
  have e : ∀ x, (Tables.of k r d).fn (.g (label "source") x) = d (.inr (.g (label "source") x)) := fun x => by
    rw [← hg]; rfl
  simp only [TB, noteOf, hy, true_and, e]

theorem servedB_le (d : Drawn) (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (r : Rest) : ∀ (A' : Prog (Move G) Move.Reply α) (t : P.σ) (hist : List Point) (b : Bool),
      P.toFed.marked (Tables.of k r d) (TB (Tables.of k r d)) A' t b hist ≤
        (lawWith (hostFP d k P src) (servedQ A') (some t, b)).toOuterMeasure {r | r.1 = true} := by
  have hg := pt_of k r d
  intro A'
  induction A' with
  | ret a =>
    intro t hist b
    simp only [servedQ, Prog.serve, Prog.bind, lawWith, hostFP_finish, PMF.pure_bind, Fed.marked, distOn,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    cases b <;> simp
  | draw q f ih =>
    intro t hist b
    simp only [servedQ, Prog.serve, Prog.bind, lawWith, Fed.marked, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact ENNReal.tsum_le_tsum fun c => by gcongr; exact ih c t hist b
  | ask y f ih =>
    intro t hist b
    rw [marked_ask_prog P _ (TB (Tables.of k r d)) y f t b hist]
    simp only [hg]
    simp only [servedQ, Prog.serve, Prog.bind, lawWith, PMF.toOuterMeasure_bind_apply] at ih ⊢
    cases hy : y.isOra with
    | true =>
      rw [hostFP_ora d k P src hy, tsum_map_mul]
      obtain ⟨f0, -, e⟩ := hP.ora y t hy
      have e' : ∀ u, P.step y u t = P.step y 0 t := fun u => by rw [e u, e 0]
      simp only [e']
      have tf : ∀ u (x : List Point), decide (TB (Tables.of k r d) y u hist x) = false := fun u x => by simp [TB, hy]
      simp only [tf, Bool.or_false]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ENNReal.tsum_le_tsum fun x => by gcongr; exact ih x.1.1 x.1.2 _ b
    | false =>
      rw [hostFP_msg d k P src hy, tsum_bind_mul]
      refine ENNReal.tsum_le_tsum fun u => ?_
      gcongr
      rw [tsum_map_mul]
      refine ENNReal.tsum_le_tsum fun x => ?_
      gcongr
      rw [TB_eq k r d y hy u hist x.2]
      exact ih x.1.1 x.1.2 _ _
end Refine.MoulinMajorityFull
