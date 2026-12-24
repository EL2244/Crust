import Potluck.BlackBox.V3Main
import Potluck.Threshold.Exec
/-! The key games and the hypothesis on stems of `Potluck/Spec/BlackBoxV3.lean` are not vacuous. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind

theorem sim_no {S S' : Sig} {α σ : Type} (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (p : Prog Sig.empty α) (s : σ) :
    (p.noOracle (S := S)).simulate h s = (p.noOracle (S := S')).bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.noOracle, Prog.lift, Prog.simulate, Prog.bind] at ih ⊢; simp only [ih]
  | query q _ _ => exact nomatch q

theorem wp_no {m : Nat} {α : Type} (p : Prog Sig.empty α) (c f) : wp (p.noOracle (S := RO m)) c f = p.expect fun a => f (a, c) := by
  unfold wp run
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.noOracle, Prog.lift, Prog.simulate, Prog.expect] at ih ⊢; simp only [ih]
  | query q _ _ => exact nomatch q

theorem keyGamesAreOneWayness : KeyGamesAreOneWayness := fun C e I => by
  constructor <;>
  · simp only [wideKeyGame, keyGame, Ctx.advOW, probROM_eq, prob_eq, bind_eq, pure_eq, sim_no]
    rw [Ctx.wp_keyGen_bind, expect_bind]
    simp only [wp_bind, wp_no, wp_pure, expect_bind, expect_pure]

/-- A hash whose challenges show `iv_pre`. -/
def showing (C : Ctx) (q : Query) : C.Ans :=
  ofBits _ (if q.tag = .H21 then q.inp.drop (q.inp.length - 128) else q.inp)

theorem getD_append {n i} (x : BitVec n) (r : Bits) (h : i < n) : (toBits x ++ r).getD i false = x.getLsbD i := by
  have := getLsbD_ofBits n (toBits x ++ r) i
  rw [ofBits_toBits_append, decide_eq_true h, Bool.true_and] at this
  exact this.symm

theorem shows (C : Ctx) (hl : 128 ≤ C.P.lam) (lbl l com c cm ivpre ut vt d rest) :
    ofBits 128 (toBits ((withLabel C (showing C) lbl ⟨.H22, C.z2 ((withLabel C (showing C) lbl
      ⟨.H21, C.z1 l com c cm ivpre⟩).setWidth _) ut vt d⟩).setWidth (3 * C.P.lam + 64)) ++ rest) = ivpre := by
  refine bv_ext fun i hi => ?_
  have d (a : Bits) : (a ++ toBits ivpre).drop ((a ++ toBits ivpre).length - 128) = toBits ivpre := by
    rw [List.length_append, toBits_length, Nat.add_sub_cancel]; exact List.drop_left
  have h1 : i < 3 * C.P.lam + 64 := by omega
  have h2 : i < 8 * C.P.lam + 64 := by omega
  have h3 : i < C.P.M := h2
  have g' : (toBits ivpre).getD i false = ivpre.getLsbD i := by simpa using getD_append ivpre [] hi
  rw [getLsbD_ofBits, getD_append _ _ h1, BitVec.getLsbD_setWidth, withLabel, ite_eq_right (by simp), showing, ite_eq_right (by simp), getLsbD_ofBits,
    Ctx.z2, List.append_assoc, List.append_assoc, getD_append _ _ h2, BitVec.getLsbD_setWidth, withLabel, ite_eq_right (by simp), showing,
    ite_eq_left rfl, getLsbD_ofBits, Ctx.z1, d, g']
  simp only [h1, h2, h3, hi, decide_true, Bool.true_and]

theorem stemBoundCanHold : StemBoundCanHold := fun C hl => ⟨showing C, fun k pk lbl st => by
  have le {α} (H : Query → C.Ans) (p : Prog C.O α) {f : α → Rat} {c} (h : ∀ a, f a ≤ c) : Thr.ex H p f ≤ c := expect_le _ h
  have hash (H : Query → C.Ans) (t x n f) : Thr.ex H (C.hash t x n) f = f ((H ⟨t, x⟩).setWidth n) := rfl
  simp only [Thr.probWith_eq, Ctx.freshPresig, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure, (Thr.samples_bits _).ex]
  refine avg_le fun r => Rat.le_trans (avg_mono (g := fun iv => ind (iv = ofBits 128 st)) fun ivpre => ?_)
    (by rw [avg_ind_eq, card_bitVec]; decide +kernel)
  simp only [Ctx.preSign, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure]
  refine le _ _ fun _ => le _ _ fun _ => le _ _ fun _ => le _ _ fun com => le _ _ fun hs => ?_
  rw [hash, hash]
  refine ind_mono fun h => ?_
  rw [← beq_iff_eq.1 h]; clear h
  exact (shows C hl ..).symm⟩

end Faest.BlackBox.V3
