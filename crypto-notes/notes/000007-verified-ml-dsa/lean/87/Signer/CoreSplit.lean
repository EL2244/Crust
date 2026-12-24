import Signer.ProgHop
import Signer.CoreSplitB
/-! A win against the simulator is a solution at a free point, a short vector, or a guess of a hidden z. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Mat Sol tab)
open Modular (Fq)
variable {G : Reg XQ Y}
namespace Hop.Split

noncomputable def valid (E : Env) (A : Mat) (t : List Fq) (strong : Bool) (x : Sol) (l : List (Req × View)) : Orc Bool :=
  .ask (solPt x) fun y => .ret (decide (x.Ok A t (E.chal y) ∧ Fresh strong x l))
section
variable {α : Type} (A : Mat) (chal : Y → Sig.NP Int) (t : List Fq) (h : XQ → Y)
/-- The output of a run from the empty book is rarely a hidden value. -/
theorem guess_le (π : α → List Int) (B : QP G Low LowAns α) {n : Nat} (hn : B.Budget Low.isReq 0 n) :
    ev h (fun r => ind (decide (Hit r.2 (π r.1)))) (B.via (simStep A chal t) Book.ov []) G.v0 ≤ n * (1 / 2 ^ 6000) := by
  have c0 : (0 : Rat) ≤ 1 / 2 ^ 6000 := by
    rw [Rat.div_def, Rat.one_mul]; exact inv_nonneg' (Rat.pow_nonneg (by decide))
  have cv : ∀ C x : Rat, C / x = 1 / x * C := fun C x => by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  have a := guess_run A chal t h c0 (fun r y F C a b => Rat.le_trans (guess A chal t r y F C a b) (le_of_eq' (cv _ _))) π B hn [] G.v0
  have z : (fun r : α × Book => ind (decide (Hit [] (π r.1)))) = fun _ => 0 := funext fun r => by
    rw [decide_eq_false fun ⟨_, hx, _⟩ => nomatch hx]; rfl
  rwa [z, ev_const_zero, Reg.nrm_v0, Rat.mul_one, Rat.zero_add] at a
end
theorem split_point (E : Env) (A : Mat) (t : List Fq) (strong : Bool) (h : XQ → Y) (r : Sol × Book)
    (hl : ∀ e ∈ r.2, Made A E.chal t e) : pv h ind (judged (valid E A t strong) r) ≤ pv h ind (free E A t r) +
      (if strong then 1 else 0) * ind (decide (Solves A (gap E A t r))) + ind (decide (Hit r.2 (tab 1792 r.1.z))) := by
  obtain ⟨x, l⟩ := r
  have e : pv h ind (judged (valid E A t strong) (x, l)) =
      ind (decide (x.Ok A t (E.chal (over l.ov h (solPt x))) ∧ Fresh strong x (l.map (·.1)))) := by
    show pv h ind ((l.read (solPt x)).bind _) = _
    rw [pv_bind, pv_read]; rfl
  have n1 : (0 : Rat) ≤ (if strong then 1 else 0) * ind (decide (Solves A (gap E A t (x, l)))) :=
    Rat.mul_nonneg (by split <;> decide) (ind_nonneg _)
  have n2 := ind_nonneg (decide (Hit l (tab 1792 x.z)))
  have ar : ∀ {a b c d : Rat}, a ≤ b → 0 ≤ c → 0 ≤ d → a ≤ b + c + d := fun _ _ _ => by grind
  rw [e, free]
  unfold over
  cases hy : look l.ov (solPt x) with
  | none =>
    refine ar ?_ n1 n2
    show ind (decide (x.Ok A t (E.chal (h (solPt x))) ∧ _)) ≤ ind (decide (x.Ok A t (E.chal (h (solPt x)))))
    by_cases c : x.Ok A t (E.chal (h (solPt x)))
    · rw [decide_eq_true c]; exact ind_le_one _
    · rw [decide_eq_false fun d => c d.1]; exact ind_nonneg _
  | some y =>
    show ind (decide (x.Ok A t (E.chal y) ∧ _)) ≤ ind false + _ + _
    rw [ind_false, Rat.zero_add]
    by_cases c : x.Ok A t (E.chal y) ∧ Fresh strong x (l.map (·.1))
    · obtain ⟨rfl, k⟩ := programmed A t E hl hy c.1 c.2
      rw [decide_eq_true c, ind_true, if_pos rfl, Rat.one_mul]
      rcases k with k | k
      · rw [decide_eq_true k, ind_true]
        exact Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 n2)
      · rw [decide_eq_true k, ind_true]
        exact Rat.le_trans (le_of_eq' (Rat.zero_add _).symm) (Rat.add_le_add_right.2 (ind_nonneg _))
    · rw [decide_eq_false c, ind_false]; exact Rat.add_nonneg n1 n2
end Hop.Split
export Hop.Split (valid)
open Hop (judged)
open Hop.Split

theorem split_le (E : Env) (A : Mat) (t : List Fq) (strong : Bool) (B : LowQ G) {N : Nat} (hN : B.Budget Low.isReq 0 N)
    (hb : Quant.QAsks Low.bare B) :
    val uY [] ((simRun E A t B).bind fun r => .ofProg (judged (valid E A t strong) r)) ≤ val uY [] (freeGame E A t B) +
      (if strong then val uY [] (shortGame E A t B) else 0) + N * (1 / 2 ^ 6000) := by
  have e : (if strong then val uY [] (shortGame E A t B) else 0) = (if strong then 1 else 0) * val uY [] (shortGame E A t B) := by
    cases strong
    · exact (Rat.zero_mul _).symm
    · exact (Rat.one_mul _).symm
  rw [e]
  refine val_le_two ⟨FinSum.nodup_univ, FinSum.mem_univ⟩ fun h => ?_
  have m : ev h ind (shortGame E A t B) G.v0 = ev h (fun r => ind (decide (Solves A (gap E A t r)))) (simRun E A t B) G.v0 :=
    ev_bind_ofProg h ind (simRun E A t B) (fun r => .ret (decide (Solves A (gap E A t r)))) G.v0
  rw [m, freeGame, ev_bind_ofProg, ev_bind_ofProg, ← ev_scale, ← ev_add]
  refine Rat.le_trans (ev_via_inv Book.ov h (I := fun l => ∀ e ∈ l, Made A E.chal t e) (sim_inv A E.chal t)
    (split_point E A t strong h) hb (fun _ m => absurd m List.not_mem_nil) G.v0) ?_
  rw [ev_add]
  exact Rat.add_le_add_left.2 (guess_le A E.chal t h (fun x : Sol => tab 1792 x.z) B hN)
end MlDsa.Signer
