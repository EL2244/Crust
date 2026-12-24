import Model.PM.Ok
import Model.QL.OutD
/-! Calls of the judged adversary. -/
namespace E2E.PM
open MM Fields Classical Skel Skel.Prog PF2
open Lighter (CallS AnsS Vq)
open QM.Out (cP)

theorem judge_bud (l E ρ t o u) : Budget (fun _ => 1) (judge l E ρ t o u) (2 + 3 * l) := by
  unfold judge; split
  · refine (mu_bud ..).bind fun μ => ?_
    split
    · exact (many_ok l).bud ..
    · trivial
  · trivial
variable {c : CallS → Nat}
theorem note_bud (u : List Y) (q : CallS) : Budget c (noteS u q) (c q) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem judged_bud {l E ρ t} {T : FS Out} {N m : Nat} (h : Budget c T N) (hj : ∀ o u, Budget c (upH (judge l E ρ t o u)) m) :
    Budget c (judged l E ρ t T) (N + m) := (Budget.via note_bud h _).bind fun _ => bud_map (hj ..) _
theorem copy_bud {a o : Nat} (C : CostW c a o) (sb M μ) : ∀ (l : List (Vq × Y)) cp τ, Budget c (copyM sb M μ cp l τ) (a * (32 * l.length))
  | [], _, _ => trivial
  | x :: l, cp, τ => by
    have p : (KL.pointsAt M μ x.1 x.2).length ≤ 32 := by
      unfold Lighter.Layer.pointsAt Lighter.Layer.points
      rw [List.length_map]; exact (LF.KL_fit.2 _ _).1
    simp only [copyM]; split
    · exact budget_fail _ _
    · refine Budget.mono (n := a * 32 + a * (32 * l.length)) (Budget.bind ?_ fun _ => copy_bud C sb M μ l _ _)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by simp only [List.length_cons]; omega))
      split
      · exact upH_bud C ((Lighter.Layer.Pl.hash_budget _).mono p)
      · exact fun _ _ => trivial
theorem wrapM_bud {a o : Nat} (C : CostW c a o) {c' : CallS → Nat} (h1 : ∀ μ l, a * (32 * l.length) ≤ c' (.phase μ l))
    (h2 : ∀ q, (∀ x, q ≠ .base (.hash x)) → c q ≤ c' q) (sb M) (s : WM) (q : CallS) : Budget c (wrapM sb M s q) (c' q) := by
  have z : ∀ q, (∀ x, q ≠ .base (.hash x)) → Budget c (.ask q fun a => (.ret (a, s) : FS (AnsS × WM))) (c' q) := fun q h =>
    ⟨h2 q h, fun _ => trivial⟩
  cases q with
  | base b =>
    cases b with
    | hash x => exact fun _ _ => trivial
    | sample row f xa void =>
      refine ⟨h2 _ fun _ e => (nomatch e), fun a => ?_⟩
      dsimp only; split <;> trivial
    | _ => exact z _ fun _ e => nomatch e
  | phase μ l =>
    refine Budget.mono (n := 0 + a * (32 * l.length)) (bud_ask (C.phase μ l) fun r => ?_) (by have := h1 μ l; omega)
    split
    · refine bud_map ((copy_bud C ..).mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))) _
      rw [List.length_map, List.length_zip]; exact Nat.min_le_left ..
    · trivial
  | _ => exact z _ fun _ e => nomatch e
theorem stBud : StBud := fun l E k n A qH qM a b => by
  have h : Budget CallS.isHash (evM l E k n A) (qH + 2 * qM + 1 * (2 + 3 * l)) :=
    judged_bud (bud_map (Budget.via (funW_bud costHash _ _ _ n)
      (bud_le (fun q => by cases q <;> simp [costW, Q2.isHash, Q2.isMsg]) (a.add (b.scale 2))) _) _) fun _ _ => upH_bud costHash (judge_bud ..)
  have s : Budget CallS.isSample (evM l E k n A) (n / 8 + 0 * (2 + 3 * l)) :=
    judged_bud (pay_bind (pay_via (φ := left n) (funW_pay _ _ _ n) A sW0 (n / 8) (Nat.le_refl _)) fun _ _ _ => trivial)
      fun _ _ => upH_bud costSample (judge_bud ..)
  have p : Budget cP (evM l E k n A) (96 * qM + 0) :=
    judged_bud (bud_map (Budget.via (QM.Out.funW_cP _ _ _ n) (b.scale 96) _) _) fun _ _ => QM.Out.upH_zero _
  intro T hT
  rcases List.mem_cons.1 hT with rfl | hT
  · exact ⟨h.mono (by omega), s.mono (by omega)⟩
  · rw [List.mem_singleton.1 hT]
    refine ⟨(bud_map (Budget.via (wrapM_bud costHash (fun _ _ => Nat.le_of_eq (Nat.one_mul _)) (fun q e => ?_) _ _) p _) _).mono (by omega),
      (bud_map (Budget.via (wrapM_bud costSample (fun _ _ => Nat.le_of_eq (Nat.zero_mul _)) (fun _ _ => Nat.le_refl _) _ _) s _) _).mono (by omega)⟩
    cases q with
    | base x => cases x <;> first | exact Nat.le_refl 0 | exact absurd rfl (e _)
    | _ => exact Nat.zero_le _

end E2E.PM
