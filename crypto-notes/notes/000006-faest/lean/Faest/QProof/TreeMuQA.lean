import Faest.QProof.TreeMuQCl
import Faest.Spec.QPRP
import Faest.Proof.TreeMu
/-! A2* from A2 against quantum adversaries. -/
namespace Faest
open Prog hiding pure bind

theorem wp_lift_congrQ {m : Nat} {S : Sig} {g₁ g₂ : (q : S.Q) → Prog (RO m) (S.R q)}
    (h : ∀ q c (k : S.R q → Prog (RO m) Rat) (F : Rat → Rat),
      wp (g₁ q) c (fun r => wp (k r.1) r.2 fun r => F r.1) =
        wp (g₂ q) c fun r => wp (k r.1) r.2 fun r => F r.1) (B : Prog S Rat) (c) :
    wp (B.lift g₁) c (·.1) = wp (B.lift g₂) c (·.1) := by
  induction B generalizing c with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, wp_unif]; exact avg_congr fun i => ih i c
  | query q k ih =>
    simp only [lift_query, wp_bind, ih]
    exact h q c (fun r => (k r).lift g₂) id

theorem qlift_lift {S S' S'' : Sig} {m d : Nat} {α : Type} (g : (q : S.Q) → Prog S' (S.R q))
    (g' : (q : S'.Q) → Prog S'' (S'.R q)) (B : QProg S m d α) :
    (B.lift g).lift g' = B.lift fun q => (g q).lift g' := by
  induction B <;> simp [QProg.lift, QProg.lift_bind, QProg.lift_ofProg, *]

namespace Ctx
variable {C : Ctx} {d : Nat}

theorem probQ_tree_congr {g₁ g₂ : (q : C.TreeSig.Q) → Prog C.O (C.TreeSig.R q)}
    (h1 : ∀ q, g₁ (.ro q) = ask (S := C.O) q) (h2 : ∀ q, g₂ (.ro q) = ask (S := C.O) q)
    (h : ∀ mu δ c (k : TreeOut C → Prog C.O Rat) (F : Rat → Rat),
      wp (g₁ (.tree mu δ)) c (fun r => wp (k r.1) r.2 fun r => F r.1) =
        wp (g₂ (.tree mu δ)) c fun r => wp (k r.1) r.2 fun r => F r.1)
    (B : QProg C.TreeSig C.P.M d Bool) : probQROM (B.lift g₁) = probQROM (B.lift g₂) := by
  rw [probQROM_lift_cl (ro := fun q => ask (S := C.TreeSig) (.ro q)) fun q => (lift_ask _ _).trans (h1 q),
    probQROM_lift_cl (ro := fun q => ask (S := C.TreeSig) (.ro q)) fun q => (lift_ask _ _).trans (h2 q)]
  refine wp_lift_congrQ (fun q c k F => ?_) _ _
  cases q with
  | ro q => rw [h1, h2]
  | tree mu δ => exact h mu δ c k F

theorem qhyb_zero (hP : ParamsOK C.P) (B : QProg C.TreeSig C.P.M d Bool) :
    probQROM (B.lift (C.hybHandler 0)) = probQROM (B.lift C.treeReal) := by
  refine probQ_tree_congr (fun _ => rfl) (fun _ => rfl) (fun mu δ c k F => ?_) B
  generalize (fun r : C.TreeSig.R (.tree mu δ) × Cache C.P.M => wp (k r.1) r.2 fun r => F r.1) = G
  simp only [hybHandler, treeReal, Bind.bind, Pure.pure, wp_bind, wp_bits, wp_fresh, wp_pure,
    hybOut_zero hP]
  refine avg_congr fun ivpre => ?_
  rw [← wp_avg_comm]
  refine congrArg _ (funext fun r => ?_)
  rw [← wp_avg_comm]
  refine congrArg _ (funext fun r' => ?_)
  rw [avg_fresh]
  simp only [avg_const]
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  exact avg_head (α := C.Key) (n := 2 * C.P.L - 1) (by omega) 0 fun k => G
    ({ ivpre := ivpre
       nodes := (C.revealed δ).map fun α => (C.fullKeys r.1 k).getD α 0
       uhi := C.prg k r.1 (2 ^ 31 - 1) _
       coms := Vector.ofFn fun i =>
         (C.leafCommit r'.1 r.1 i ((C.fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).2
       hid := Vector.ofFn fun i => C.stream r.1 i
         (C.leafCommit r'.1 r.1 i ((C.fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).1 }, r'.2)

theorem qhyb_last (B : QProg C.TreeSig C.P.M d Bool) :
    probQROM (B.lift (C.hybHandler C.nh)) = probQROM (B.lift C.treeIdeal) := by
  refine probQ_tree_congr (fun _ => rfl) (fun _ => rfl) (fun mu δ c k F => ?_) B
  simp only [hybHandler, treeIdeal, Bind.bind, Pure.pure, wp_bind, wp_bits, wp_fresh, wp_pure,
    hybOut_last, ((wUnif_bits _).vec _) _ _]
  refine avg_congr fun ivpre => ?_
  simp only [wp_avg_comm, wp_ghost]
  rw [avg_fresh]
  simp only [avg_const]
  exact avg_select (C.revealed δ) (revealed_nodup δ) (fun a ha => ((mem_revealed δ a).1 ha).2.1) 0
    fun l => avg fun b => avg fun d => avg fun e => wp (k ⟨ivpre, l, b, d, e⟩) c fun r => F r.1

theorem qMuAdv_real (hP : ParamsOK C.P) (B : QProg C.TreeSig C.P.M d Bool) {h} (hh : h < C.nh) :
    probQROM ((C.qMuAdv B h).lift (C.muOracle true)) = probQROM (B.lift (C.hybHandler h)) := by
  rw [qMuAdv, qlift_lift]
  refine probQ_tree_congr (fun q => lift_ask (S := C.MuSig) _ (.ro q)) (fun _ => rfl) (fun mu δ c k F => ?_) B
  generalize (fun r : C.TreeSig.R (.tree mu δ) × Cache C.P.M => wp (k r.1) r.2 fun r => F r.1) = f
  rw [wp_muHandler]
  simp only [hybHandler, wp_bind, wp_bits, wp_fresh, wp_pure, ite_true]
  refine avg_congr fun ivpre => congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
  exact step_real hP hh δ ivpre r.1 u.1 fun o => f (o, u.2)

theorem qMuAdv_ideal (hP : ParamsOK C.P) (B : QProg C.TreeSig C.P.M d Bool) (h) :
    probQROM ((C.qMuAdv B h).lift (C.muOracle false)) = probQROM (B.lift (C.hybHandler (h + 1))) := by
  rw [qMuAdv, qlift_lift]
  refine probQ_tree_congr (fun q => lift_ask (S := C.MuSig) _ (.ro q)) (fun _ => rfl) (fun mu δ c k F => ?_) B
  generalize (fun r : C.TreeSig.R (.tree mu δ) × Cache C.P.M => wp (k r.1) r.2 fun r => F r.1) = f
  rw [wp_muHandler]
  simp only [hybHandler, wp_bind, wp_bits, wp_fresh, wp_pure, Bool.false_eq_true, ite_false]
  refine avg_congr fun ivpre => congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
  exact step_ideal hP h δ u.1 fun fr => f (C.hybOut (h + 1) δ ivpre r.1 u.1 fr, u.2)

theorem qtree_le_mu (hP : ParamsOK C.P) (B : QProg C.TreeSig C.P.M d Bool) {η : Rat} (hη : 0 ≤ η) :
    probQROM (B.lift C.treeReal) ≤ (1 + η) ^ C.nh *
      (probQROM (B.lift C.treeIdeal) + sumTo C.nh fun h => C.advQMU η (C.qMuAdv B h)) := by
  rw [← qhyb_zero hP, ← qhyb_last]
  refine chain_le (P := fun h => probQROM (B.lift (C.hybHandler h)))
    (a := fun h => C.advQMU η (C.qMuAdv B h)) (c := 1 + η) (by grind)
    (fun i => by unfold advQMU; grind) C.nh fun h hh => ?_
  have := le_of_adv (p := probQROM ((C.qMuAdv B h).lift (C.muOracle true)))
    (q := probQROM ((C.qMuAdv B h).lift (C.muOracle false)))
    (r := probQROM ((C.qMuAdv B h).lift (C.muOracle false))) (c := 1) hη Rat.le_refl
    (by rw [Rat.one_mul]; exact Rat.le_refl)
  rw [Rat.mul_one] at this
  rw [← qMuAdv_real hP B hh, ← qMuAdv_ideal hP B h]
  exact this

theorem q_atMost_lift_zero {S S' : Sig} {m : Nat} {α : Type} {P : S'.Q → Bool}
    {g : (q : S.Q) → Prog S' (S.R q)} (hg : ∀ q, (g q).AtMost P 0) {p' n} {B : QProg S m d α}
    (h : B.AtMost (fun _ => false) p' n) : (B.lift g).AtMost P p' n :=
  QProg.AtMost.lift (fun q => by simpa using hg q) h

theorem qMuAdv_bounded (hP : ParamsOK C.P) {B : QProg C.TreeSig C.P.M d Bool} {qs}
    (hB : B.AtMost C.isTree (fun _ => false) qs) (h : Nat) :
    C.QMuBounded (C.qMuAdv B h) qs C.muBlocks := by
  refine ⟨QProg.AtMost.lift (fun q => ?_) hB, q_atMost_lift_zero (fun q => ?_) (QProg.atMost_false B 0)⟩
  · cases q with
    | ro q => exact atMost_ask (S := C.MuSig) (p := C.isNew) (.ro q)
    | tree mu δ =>
      exact muHandler_tree C.isNew h mu δ (a := 1) (b := 0) (c := 0) (by simp) (by simp [isNew])
        (by simp [isNew])
  · cases q with
    | ro q => exact atMost_ask (S := C.MuSig) (p := C.badNew C.muBlocks) (.ro q)
    | tree mu δ =>
      exact muHandler_tree (C.badNew C.muBlocks) h mu δ (a := 0) (b := 0) (c := 0)
        (by simp [level_new_ok hP]) (by simp [badNew]) (by simp [badNew])

theorem p_atMost_false {S : Sig} {α : Type} (p : Prog S α) : p.AtMost (fun _ => false) 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact ih

/-- The number of superposition queries is unchanged. -/
theorem qMuAdv_quantum {B : QProg C.TreeSig C.P.M d Bool} {p' n} (hB : B.AtMost (fun _ => false) p' n) (h) :
    (C.qMuAdv B h).AtMost (fun _ => false) p' n := q_atMost_lift_zero (fun _ => p_atMost_false _) hB

theorem qPrpAdv_quantum {B : QProg C.MuSig C.P.M d Bool} {p' n} (hB : B.AtMost (fun _ => false) p' n) (J) :
    (C.qPrpAdv B J).AtMost (fun _ => false) p' n := by
  have := QProg.atMost_simulate (P := fun _ => false) (h := C.qPrpHandler J) (ov := fun _ _ => none)
    (p₁ := fun _ => false) (p₂ := fun _ => false) (c := 0) (fun q s => p_atMost_false _) hB
    (QProg.atMost_false B 0) 0
  exact this.map _

end Ctx
end Faest
