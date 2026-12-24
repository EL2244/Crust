import Faest.Proof.TreeMuIdeal
import Faest.Proof.TreeMuReal
import Faest.Proof.MuPrpIdeal
import Faest.Proof.TreeMuValid
import Faest.Proof.TreeMuEnds
import Faest.Proof.MuPrpReal
import Faest.Proof.TreeMuMath
/-! A2* from A2, and A2 from single-key PRP security. -/
namespace Faest
open Prog hiding pure bind

theorem probROM_lift_congr' {m : Nat} {S : Sig} {g g' : (q : S.Q) → Prog (RO m) (S.R q)}
    (h : ∀ q c f, wp (g q) c f = wp (g' q) c f) (B : Prog S Bool) :
    probROM (B.lift g) = probROM (B.lift g') :=
  probROM_lift_congr (fun q c _ _ => h q c _) B

/-- Asking a coin-free program twice is the same as asking it once. -/
theorem wp_again {m : Nat} {α : Type} {p : Prog (RO m) α} (hp : NoCoin p) (c : Cache m)
    (F : α → α × Cache m → Rat) :
    wp p c (fun r => wp p r.2 (F r.1)) = wp p c fun r => F r.1 r :=
  wp_congr_on (run_evalIn hp c) fun _ hr => wp_of_evalIn hr _

namespace Ctx
variable {C : Ctx}

theorem noCoin_hash' (t inp n) : NoCoin (C.hash t inp n) := (noCoin_ask _).bind fun _ => trivial

theorem wp_muHandler (real : Bool) (h : Nat) (mu δ) (c f) :
    wp ((C.muHandler h (.tree mu δ)).lift (C.muOracle real)) c f =
      avg fun ivpre => wp (C.hash .H4 (C.zH4 ivpre mu) 128) c fun r => wp (C.uhash r.1) r.2 fun u =>
        (mapList (fun s => if real then C.encSet r.1 s else unifSet s)
          ((C.level h δ).map (C.levelSet h))).expect fun bs => avg fun fr =>
            f (C.hybOut (h + 1) δ ivpre r.1 u.1 (((C.level h δ).zip bs).foldl (C.patch h u.1) fr), u.2) := by
  have e : ∀ iv l, (mapList (fun s => if real then C.encSet iv s else unifSet s) l : Prog C.O _) =
      (mapList (fun s => if real then C.encSet iv s else unifSet s) l).embed := by
    intro iv l
    refine Eq.trans ?_ (lift_mapList (S := Sig.empty) (S' := C.O) (fun (q : Empty) => nomatch q) _ l).symm
    refine congrArg (mapList · l) (funext fun s => ?_)
    cases real
    · exact (lift_unifSet (S := Sig.empty) _ s).symm
    · rfl
  have e2 : ∀ {α} (p : Prog C.O α), (p.lift fun q => ask (S := C.MuSig) (.ro q)).lift (C.muOracle real) = p := by
    intro α p; rw [lift_lift]
    exact Eq.trans (congrArg p.lift (funext fun q =>
      lift_ask (S := C.MuSig) (C.muOracle real) (.ro q))) (lift_id p)
  have e3 := lift_ask (S := C.MuSig) (C.muOracle real) (.new mu ((C.level h δ).map (C.levelSet h)))
  simp only [muHandler, Bind.bind, Pure.pure, lift_bind, e3, lift_pure, e2, lift_fresh, muOracle,
    wp_bind, wp_bits, wp_pure, e, wp_embed, wp_fresh]
  refine avg_congr fun ivpre => ?_
  simp only [← wp_expect_comm]
  exact wp_again (noCoin_hash' _ _ _) c fun iv r => wp (C.uhash r.1) r.2 fun u =>
    (mapList (fun s => if real then C.encSet iv s else unifSet s)
      ((C.level h δ).map (C.levelSet h))).expect fun bs => avg fun fr =>
        f (C.hybOut (h + 1) δ ivpre r.1 u.1 (((C.level h δ).zip bs).foldl (C.patch h u.1) fr), u.2)

theorem muAdv_real (hP : ParamsOK C.P) (B : Prog C.TreeSig Bool) {h} (hh : h < C.nh) :
    probROM ((C.muAdv B h).lift (C.muOracle true)) = probROM (B.lift (C.hybHandler h)) := by
  rw [muAdv, lift_lift]
  refine probROM_lift_congr' (fun q c f => ?_) B
  cases q with
  | ro q => exact congrArg (wp · c f) (lift_ask (S := C.MuSig) _ (.ro q))
  | tree mu δ =>
    rw [wp_muHandler]
    simp only [hybHandler, wp_bind, wp_bits, wp_fresh, wp_pure, ite_true]
    refine avg_congr fun ivpre => congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
    exact step_real hP hh δ ivpre r.1 u.1 fun o => f (o, u.2)

theorem muAdv_ideal (hP : ParamsOK C.P) (B : Prog C.TreeSig Bool) (h) :
    probROM ((C.muAdv B h).lift (C.muOracle false)) = probROM (B.lift (C.hybHandler (h + 1))) := by
  rw [muAdv, lift_lift]
  refine probROM_lift_congr' (fun q c f => ?_) B
  cases q with
  | ro q => exact congrArg (wp · c f) (lift_ask (S := C.MuSig) _ (.ro q))
  | tree mu δ =>
    rw [wp_muHandler]
    simp only [hybHandler, wp_bind, wp_bits, wp_fresh, wp_pure, Bool.false_eq_true, ite_false]
    refine avg_congr fun ivpre => congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
    exact step_ideal hP h δ u.1 fun fr => f (C.hybOut (h + 1) δ ivpre r.1 u.1 fr, u.2)

theorem tree_le_mu (hP : ParamsOK C.P) (B : Prog C.TreeSig Bool) {η : Rat} (hη : 0 ≤ η) :
    probROM (B.lift C.treeReal) ≤ (1 + η) ^ C.nh *
      (probROM (B.lift C.treeIdeal) + sumTo C.nh fun h => C.advMU η (C.muAdv B h)) := by
  rw [← hyb_zero hP, ← hyb_last hP]
  refine chain_le (P := fun h => probROM (B.lift (C.hybHandler h)))
    (a := fun h => C.advMU η (C.muAdv B h)) (c := 1 + η) (by grind)
    (fun i => by unfold advMU; grind) C.nh fun h hh => ?_
  have := le_of_adv (p := probROM ((C.muAdv B h).lift (C.muOracle true)))
    (q := probROM ((C.muAdv B h).lift (C.muOracle false)))
    (r := probROM ((C.muAdv B h).lift (C.muOracle false))) (c := 1) hη Rat.le_refl
    (by rw [Rat.one_mul]; exact Rat.le_refl)
  rw [Rat.mul_one] at this
  rw [← muAdv_real hP B hh, ← muAdv_ideal hP B h]
  exact this

theorem mu_le_prp {B : Prog C.MuSig Bool} {qs n} (hB : C.MuBounded B qs n) {η : Rat} (hη : 0 ≤ η)
    (hn : n < 2 ^ 128) (hq : C.P.tau * qs * n ^ 2 < 2 ^ 128) :
    probROM (B.lift (C.muOracle true)) ≤
      (1 + η) ^ (C.P.tau * qs) * (1 / (1 - ((C.P.tau * qs * n ^ 2 : Nat) : Rat) / 2 ^ 128)) *
        (probROM (B.lift (C.muOracle false)) +
          sumTo (C.P.tau * qs) fun J => C.advPRP η (C.prpAdv B J)) := by
  have ⟨r1, r2⟩ := renyi_le (N := 2 ^ 128) (n := n) (Q := C.P.tau * qs) (Rat.pow_pos (by decide))
    (by exact_mod_cast hn) (by exact_mod_cast hq)
  have r3 := one_le_pow' r1 n
  have ha : ∀ J, 0 ≤ C.advPRP η (C.prpAdv B J) := fun J => by unfold advPRP; grind
  have h1 := chain_le (P := C.keyProb B) (a := fun J => C.advPRP η (C.prpAdv B J))
    (c := (1 + η) * ((2 ^ 128 : Rat) / (2 ^ 128 - n)) ^ n)
    (by have := Rat.mul_le_mul_of_nonneg_left r3 (c := 1 + η) (by grind); grind) ha (C.P.tau * qs)
    fun J _ => by
      rw [← prpReal_prpAdv]; exact le_of_adv hη r3 (prpIdeal_prpAdv hB.2 hn J)
  rw [keyProb_zero, keyProb_last hB, mul_pow'] at h1
  refine Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r2 (Rat.pow_nonneg (by grind))) ?_)
  have := sumTo_nonneg ha (C.P.tau * qs)
  have h2 : 0 ≤ probROM (B.lift (C.muOracle false)) := by
    rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  grind

theorem muBlocks_lt (hP : ParamsOK C.P) : C.muBlocks < 2 ^ 128 := by
  have := hP.lam_le; have := hP.w_lt; have := hP.lhat_lt
  unfold muBlocks nblk; omega

theorem one_le_renyi {qs} (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) (hP : ParamsOK C.P) :
    1 ≤ C.renyi qs := by
  have ⟨r1, r2⟩ := renyi_le (N := 2 ^ 128) (n := C.muBlocks) (Q := C.P.tau * qs) (Rat.pow_pos (by decide))
    (by exact_mod_cast muBlocks_lt hP) (by exact_mod_cast hq)
  exact Rat.le_trans (one_le_pow' (one_le_pow' r1 _) _) r2

theorem tree_le_prp (hP : ParamsOK C.P) {B : Prog C.TreeSig Bool} {qs} (hB : B.AtMost C.isTree qs)
    {η : Rat} (hη : 0 ≤ η) (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) :
    probROM (B.lift C.treeReal) ≤ ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh *
      (probROM (B.lift C.treeIdeal) + sumTo C.nh fun h => sumTo (C.P.tau * qs) fun J =>
        C.advPRP η (C.prpAdv (C.muAdv B h) J)) := by
  rw [← hyb_zero hP, ← hyb_last hP]
  refine chain_le (P := fun h => probROM (B.lift (C.hybHandler h)))
    (a := fun h => sumTo (C.P.tau * qs) fun J => C.advPRP η (C.prpAdv (C.muAdv B h) J))
    (c := (1 + η) ^ (C.P.tau * qs) * C.renyi qs) ?_
    (fun i => sumTo_nonneg (fun J => by unfold advPRP; grind) _) C.nh fun h hh => ?_
  · have h1 := one_le_pow' (c := 1 + η) (by grind) (C.P.tau * qs)
    have := Rat.mul_le_mul_of_nonneg_left (one_le_renyi hq hP) (c := (1 + η) ^ (C.P.tau * qs)) (by grind)
    grind
  · rw [← muAdv_real hP B hh, ← muAdv_ideal hP B h]
    exact mu_le_prp (muAdv_bounded hP hB h) hη (muBlocks_lt hP) hq

end Ctx
end Faest
