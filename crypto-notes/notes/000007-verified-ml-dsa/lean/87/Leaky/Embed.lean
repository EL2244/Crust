import Leaky.JoinOne
import Signer.Embed
/-! The wrapper commutes with the meaning of an algorithm; a classical adversary is a quantum adversary. -/
namespace MlDsa.Signer.Leaky.J
open Skel Skel.Q Skel.Dist Classical Spec Join
open Problems (Y)
variable {G : Reg XQ Y} {α : Type} {q s k n : Nat}

theorem one_den (T : AdvQ G) (g : Nat) : one (T.den lift) g = (oneQ T g).den lift :=
  den_via lift lift _ _ (lift_pass _ _ fun _ => rfl) ..
theorem game_den (T : QP G Cmd Ans α) (fin : α × World → Orc Bool) :
    V (((T.den lift).via step1 {}).bind fin) = val uY [] ((T.via step1 (fun _ => []) {}).bind fun r => .ofProg (fin r)) :=
  Quant.val_den full_uY lift step1 {} (fun l _ S s F => by rw [lift_via _ fun _ => rfl, Prog.E_run_map]) T fin
theorem absorb_budget (g : Nat) (w : World × Ans) (c : Cmd) : (absorb g w c).Budget Cmd.isXof (work c) ∧
    (absorb g w c).Budget Cmd.isMake c.isMake ∧ (absorb g w c).Budget Cmd.isSign c.isSign := by
  have o := lift_three (step_budget w.1 c) c.isMake c.isSign
  have own := And.intro (Orc.budget_map o.1 fun r => (r.1, r.2, w.2))
    (And.intro (Orc.budget_map o.2.1 fun r => (r.1, r.2, w.2)) (Orc.budget_map o.2.2 fun r => (r.1, r.2, w.2)))
  cases c with
  | xof p => exact ret_three _ _ ⟨rfl, rfl, rfl⟩
  | expose n =>
    simp only [absorb]
    split
    · exact ⟨budget_fail _ _, budget_fail _ _, budget_fail _ _⟩
    · exact own
  | again n =>
    simp only [absorb]
    split
    · exact ⟨trivial, trivial, trivial⟩
    · exact own
  | make =>
    simp only [absorb]
    split
    · exact ret_three _ _ ⟨rfl, rfl, rfl⟩
    · exact own
  | sign n a b m r =>
    simp only [absorb]
    split
    · exact ret_three (.sign n a b m r) _ ⟨rfl, rfl, rfl⟩
    · exact own
theorem bud_one {T : AdvQ G} (h : Bud T q s k n) (g : Nat) : Bud (oneQ T g) (q + 2 ^ 17 * (k + n)) s k n :=
  h.wrap _ _ _ (absorb_budget g)
theorem one_ofProg (P : Adv) (g : Nat) : oneQ (QP.ofProg P : AdvQ G) g = .ofProg (one P g) := by
  unfold oneQ one
  rw [QP.via_ofProg, map_ofProg]
theorem simulate_ofProg (P : Adv) (x t) : simulateQ (QP.ofProg P : AdvQ G) x t = .ofProg (simulate P x t) := by
  unfold simulateQ lowered simulate
  rw [land_ofProg, QP.via_ofProg, ← QP.ofProg_bind, QP.via_ofProg]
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
end MlDsa.Signer.Leaky.J
