import Potluck.Tight.EarlyClash
/-! Clashes, and drawing the first challenge in advance. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Early
open Quantum.Sim

/-- A game that makes a key and `n` sessions, and then runs `g`. -/
theorem game_eq (P : C.Key × PK C.P → Prog C.O α) (n) (g : C.Key × PK C.P → List α → QProg C.O C.P.M d Bool) :
    ∃ N, ∀ L, Covers L N →
      probQROM ((QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (vec (P kp) n)).bind fun v => g kp v.toList) =
        (C.keyGen (S := Sig.empty)).expect fun kp => Es L (fun H => draws H (P kp) n fun l => acc (g kp l) H) fun _ => 0 := by
  refine (probQROM_large _).imp fun N h L hL => (h L hL).trans ?_
  rw [← Es_expect']
  refine Es_congr fun H => ?_
  rw [run_first, ev_eq_expect, plug, Ctx.keyGen_lift]
  simp only [run_first, ← ev_vec_draws]

theorem clash_eq (h : (q : C.TreeQ) → Prog C.O (C.TreeSig.R q)) (n) : ∃ N, ∀ L, Covers L N → probQROM ((clashAdv C n).lift h) =
    (C.keyGen (S := Sig.empty)).expect fun kp =>
      Es L (fun H => draws H ((treeToken C kp.1 kp.2).lift h) n fun ts => b2r (clash C (ts.map (·.1.pub)))) fun _ => 0 := by
  have := game_eq (d := 1) (fun kp => (treeToken C kp.1 kp.2).lift h) n fun _ ts => .pure (clash C (ts.map (·.1.pub)))
  have e : ∀ b (H : Fn C.P.M), acc (d := 1) (.pure b) H = b2r b := fun b H => by
    show b2r b * qnorm (qinit 1) = _
    rw [show qnorm (qinit 1) = 1 by decide +kernel, Rat.mul_one]
  simp only [e] at this
  rw [clashAdv, QProg.lift_ofProg]
  simpa only [lift_bind, lift_pure, lift_vecs, Ctx.keyGen_lift, QProg.ofProg_bind, QProg.ofProg] using this

theorem real_pubs (G : Good C) (H : Fn C.P.M) (k pk n) (f : List C.Pub → Rat) :
    draws H ((treeToken C k pk).lift C.treeReal) n (fun ts => f (ts.map (·.1.pub))) =
      draws H (C.freshPresig k pk) n fun ps => f (ps.map (·.pub)) := by
  have h := token_real G.ok.params H k pk
  generalize (treeToken C k pk).lift C.treeReal = T at h
  generalize C.freshPresig k pk = P at h
  generalize C.sampleUntil (S := C.O) (2 ^ 32) = U at h
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws, h, List.map_cons, tokenOf, ev_const]
    exact ev_congr' fun p => ih fun l => f (p.pub :: l)

end Early
open Early

theorem early_le (G : Good C) (w strong) (A : Family C d) (qp) :
    probQROM (gameEarly C w strong A qp) ≤ probQROM (gameLate C w strong A qp) ∧
    probQROM (gameLate C w strong A qp) ≤ probQROM (gameEarly C w strong A qp) + probQROM ((clashAdv C qp).lift C.treeReal) := by
  obtain ⟨a, ha⟩ := game_eq (fun kp => earlyPresig C kp.1 kp.2) qp fun kp => playEarly C w strong (A.at kp.1) kp.2
  obtain ⟨b, hb⟩ := game_eq (fun kp => C.freshPresig kp.1 kp.2) qp fun kp ps => play C strong (A.at kp.1) kp.2 (ps.map (session C w))
  obtain ⟨c, hc⟩ := clash_eq C.treeReal qp
  obtain ⟨L, -, hL⟩ := exists_covers (a + b + c + C.z1Len)
  have e : probQROM (gameEarly C w strong A qp) = (C.keyGen (S := Sig.empty)).expect fun kp =>
      Es L (fun H => draws H (C.freshPresig kp.1 kp.2) qp fun ps =>
        if clash C (ps.map (·.pub)) then 0 else acc (play C strong (A.at kp.1) kp.2 (ps.map (session C w))) H) fun _ => 0 := by
    rw [gameEarly, ha L (hL.mono (by omega))]
    refine Sim.expect_congr' fun kp => ?_
    rw [draw_early (hL.mono (by omega)) kp.1 kp.2 qp
      (fun ps H => if clash C (ps.map (·.pub)) then 0 else acc (play C strong (A.at kp.1) kp.2 (ps.map (session C w))) H) fun _ _ h => ite_eq_left h]
    refine Es_congr fun H => congrArg _ (funext fun xs => ?_)
    simp only [playEarly, List.map_map, Function.comp_def]
    split
    · exact Rat.zero_mul _
    · exact Sim.run_overwrite ..
  unfold gameLate advance
  rw [e, hb L (hL.mono (by omega)), hc L (hL.mono (by omega))]
  simp only [real_pubs G _ _ _ _ fun l => b2r (clash C l), ← expect_add, ← Es_add, ← Early.draws_add]
  constructor <;> refine expect_mono _ fun kp => Es_mono fun H => Early.draws_mono _ _ _ fun ps => ?_
  · split
    · exact (acc_range ..).1
    · exact Rat.le_refl
  · unfold b2r; split
    · rw [Rat.zero_add]; exact Rat.le_trans (acc_range ..).2 (qnorm_init_le _)
    · rw [Rat.add_zero]; exact Rat.le_refl

theorem clash_ideal (G : Good C) {qp} (hp : qp ≤ 2 ^ 64) : probQROM ((clashAdv C qp).lift C.treeIdeal) ≤ 1 / 2 ^ C.P.lam := by
  obtain ⟨c, hc⟩ := clash_eq C.treeIdeal qp
  obtain ⟨L, -, hL⟩ := exists_covers (c + (C.z1Len + C.z2Len))
  rw [hc L (hL.mono (by omega))]
  exact expect_le _ fun kp => clash_le G (hL.mono (by omega)) _ _ hp _

end Faest.Tight
