import Signer.JoinQ
/-! A classical adversary is a quantum adversary, with the same reductions. -/
namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y)
variable {G : Reg XQ Y} {Q A α β : Type}

/-- One basis state. -/
def unit : Reg XQ Y := ⟨Unit, [()], by simp, fun _ => by simp, (), fun _ => 0, fun _ => hpt [], fun _ b => b, fun _ _ => rfl, fun _ _ => rfl⟩
theorem map_ofProg {X : Type} {R : Reg X Y} (P : Prog Q A α) (f : α → β) : (QP.ofProg P : QP R Q A α).map f = .ofProg (P.map f) :=
  (QP.ofProg_bind P fun x => .ret (f x)).symm
theorem of_ofProg {X : Type} {R : Reg X Y} {c : Q → Nat} {cq n : Nat} {P : Prog Q A α} (h : (QP.ofProg P : QP R Q A α).Budget c cq n) :
    P.Budget c n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem land_ofProg (E pad) (P : Prog Q A α) : land E pad (QP.ofProg P : QP G Q A α) = .ofProg P := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
theorem one_ofProg (code : Entry → Lang.Proc) (P : Adv) (g : Nat) : oneQ code (QP.ofProg P : AdvQ G) g = .ofProg (one code P g) := by
  unfold oneQ one
  rw [QP.via_ofProg, map_ofProg, QP.via_ofProg, map_ofProg]
theorem simulate_ofProg (P : Adv) (x t) : simulateQ (QP.ofProg P : AdvQ G) x t = .ofProg (simulate P x t) := by
  unfold simulateQ lowered simulate
  rw [land_ofProg, QP.via_ofProg, ← QP.ofProg_bind, QP.via_ofProg]
theorem bud_ofProg {P : Prog Cmd Ans α} {q k n : Nat} (hq : P.Budget Cmd.isXof q) (hk : P.Budget Cmd.isMake k) (hn : P.Budget Cmd.isSign n) :
    Bud (QP.ofProg P : QP G Cmd Ans α) q 0 k n :=
  ⟨Quant.Up.plain_ofProg P, .ofProg hq, .ofProg (budget_zero P), .ofProg hk, .ofProg hn⟩

/-- Reading points whose values are not used changes nothing. -/
theorem skip_read {X : Type} (i j : DecidableEq X) (y0 : Y) (l : List X) (T : Prog X Y α) (τ : Table X Y)
    (g : α → Rat) : (((@readAll X Y i y0 l).bind fun _ => T).run (@lazy X Y j uY) τ).E (fun r => g r.1) =
      (T.run (@lazy X Y j uY) τ).E fun r => g r.1 := by
  induction l generalizing τ with
  | nil => rfl
  | cons x l ih =>
    rw [@run_lazy_presample X Y α j uY uY_ne T τ x g]
    have e : ((@readAll X Y i y0 (x :: l)).bind fun _ => T) = .ask x fun _ => (@readAll X Y i y0 l).bind fun _ => T :=
      congrArg (Prog.ask x) (funext fun _ => prog_bind_assoc ..)
    rw [e]
    simp only [Prog.run, E_bind]
    exact E_congr _ fun r => ih r.2
theorem den_ofProg (i j k : DecidableEq XQ) (P : Orc α) (g : α → Rat) :
    ((@QP.den _ _ G _ _ _ i id (.ofProg P)).run (@lazy _ _ j uY) []).E (fun r => g r.1) = (P.run (@lazy _ _ k uY) []).E fun r => g r.1 := by
  cases Subsingleton.elim j k
  unfold QP.den
  simp only [QP.born_ofProg, id]
  exact skip_read i j _ _ P [] g
theorem val_ofProg (P : Orc Bool) : val uY [] (QP.ofProg P : QP G XQ Y Bool) = V P := den_ofProg _ _ _ P ind
theorem out_ofProg (i j k : DecidableEq XQ) (P : Orc α) (g : α → Rat) :
    ((@QP.den _ _ G _ _ _ i id (.ofProg P)).out ⟨_, .pure [], @lazy _ _ j uY⟩).E g = (P.out ⟨_, .pure [], @lazy _ _ k uY⟩).E g := by
  simp only [Prog.out, E_map, E_bind, E_pure]
  exact den_ofProg i j k P g
theorem game_ofProg (P : Prog Cmd Ans α) (fin : α × World → Orc Bool) :
    val uY [] (((QP.ofProg P : QP G Cmd Ans α).via step1 (fun _ => []) {}).bind fun r => .ofProg (fin r)) = V ((P.via step1 {}).bind fin) := by
  rw [QP.via_ofProg, ← QP.ofProg_bind, val_ofProg]

variable (P : Adv)
theorem dist_ofProg (M t) : (hardQ (QP.ofProg P : AdvQ G)).dist M t =
    .ofProg (.coin (setUp (Problems.unifT Problems.Sb) M) fun x => (simulate P x t).bind (free x.1 M t)) :=
  congrArg (QP.coin _) (funext fun x => by rw [simulate_ofProg]; exact (QP.ofProg_bind ..).symm)
theorem solve_ofProg (sb M t) : (hardQ (QP.ofProg P : AdvQ G)).solve sb M t =
    .ofProg (.coin (setUp (.pure sb) M) fun x => (simulate P x t).map (·.1)) :=
  congrArg (QP.coin _) (funext fun x => by rw [simulate_ofProg, map_ofProg]; rfl)
theorem short_ofProg (M) : (hardQ (QP.ofProg P : AdvQ G)).short M = .ofProg (.coin Problems.keyLaw fun s =>
    .coin (setUp (Problems.unifT Problems.Sb) M) fun x => (simulate P x (Problems.tOf M s)).map (gap x.1 M (Problems.tOf M s))) :=
  congrArg (QP.coin _) (funext fun s => congrArg (QP.coin _) (funext fun x => by rw [simulate_ofProg, map_ofProg]; rfl))
theorem solve_den (sb M t) : (hardQ (QP.ofProg P : AdvQ unit)).den.solve sb M t = .ask [] fun _ => (hard P).solve sb M t := by
  show ((@QP.den _ _ _ _ _ _ _ id ((hardQ (QP.ofProg P : AdvQ unit)).solve sb M t)).via (Quant.spare inH) []).map _ = _
  rw [solve_ofProg]
  unfold QP.den
  simp only [QP.born_ofProg, id]
  rfl
theorem adv_ofProg (s : Bool) : (hardQ (QP.ofProg P : AdvQ unit)).den.adv s = (hard P).adv s := by
  have d : ∀ M t g, ((hardQ (QP.ofProg P : AdvQ unit)).den.dist M t).E g = ((hard P).dist M t).E g := fun M t g => by
    show ((@QP.den _ _ _ _ _ _ _ id ((hardQ (QP.ofProg P : AdvQ unit)).dist M t)).out _).E g = _
    rw [dist_ofProg]
    exact out_ofProg _ _ _ _ g
  have h : ∀ M g, ((hardQ (QP.ofProg P : AdvQ unit)).den.short M).E g = ((hard P).short M).E g := fun M g => by
    show ((@QP.den _ _ _ _ _ _ _ id ((hardQ (QP.ofProg P : AdvQ unit)).short M)).out _).E g = _
    rw [short_ofProg]
    exact out_ofProg _ _ _ _ g
  have a : Problems.advMLWE (hardQ (QP.ofProg P : AdvQ unit)).den.dist = Problems.advMLWE (hard P).dist := by
    unfold Problems.advMLWE Dist.Pr
    simp only [d]
  have b : succMSIS (hardQ (QP.ofProg P : AdvQ unit)).den.short = succMSIS (hard P).short := by
    unfold succMSIS Dist.Pr
    simp only [h]
  have c : Problems.succSTM (hardQ (QP.ofProg P : AdvQ unit)).den.solve = Problems.succSTM (hard P).solve := by
    unfold Problems.succSTM Dist.Pr
    refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun t => ?_
    rw [solve_den]
    generalize (hard P).solve sb M t = S
    simp only [Prog.out, Problems.sysH, E_map, E_bind, E_pure, Prog.bind, Prog.run]
    exact (run_lazy_presample uY_ne _ [] [] fun b => ind (id b)).symm
  unfold Red.adv
  rw [a, b, c]
theorem solve_budget {q n : Nat} (h : ∀ sb M t, ((hardQ (QP.ofProg P : AdvQ G)).solve sb M t).Budget (fun _ => 1) q n) (sb M t) :
    ((hard P).solve sb M t).Budget (fun _ => 1) n := by
  have b := h sb M t
  rw [solve_ofProg] at b
  refine Orc.budget_map (Prog.Budget.via (fun τ p => ?_) (of_ofProg b) _) _
  unfold Quant.spare
  split
  · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  · exact fun _ _ => trivial
end MlDsa.Signer.Join
