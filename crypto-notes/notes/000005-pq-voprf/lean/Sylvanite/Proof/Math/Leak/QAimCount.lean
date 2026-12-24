import Sylvanite.Proof.Math.Quantum.AimCount
import Sylvanite.Proof.Math.Leak.QRedBase
/-! The calls to H2 and CHECK of the wrappers for the parties with leakage. -/
namespace Sylvanite.Final.QPrfL
open Quantum hiding hon
open Model Scheme Bridge Seeding Suite Leak Setting
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {α : Type}

theorem aim_afterTag (r t n l) : (afterTag T.W r t n l).Cost wAim 0 := by
  unfold afterTag; split
  exacts [(Cost.liftR (aim_lift (Cost.ask _))).map _, .pure ..]

variable (L T) in
theorem sparingL : Sparing wAim (T.LL L) (T.EL L) where
  validate _ _ := (Cost.liftR ((aim_wValidate ..).map _)).map _
  stored _ _ := (Cost.liftR ((aim_loadShort _).map _)).map _
  start k t l := by
    dsimp only [XL, Leak.clientSim]; split
    swap; · exact .pure ..
    split_ifs
    · exact .pure ..
    refine Cost.map (Cost.liftR (aim_lift (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_))) _
    split
    swap; · exact .pure ..
    exact (Cost.coin _ 0).bind (m := 0) fun _ => (aim_cl _).bind (m := 0) fun _ => .pure ..
  finish _ _ := (aim_finish ..).map _
  reply _ := Cost.liftR (aim_reply ..)
  again _ _ _ _ := (Cost.liftR (aim_again ..)).map _
  verdict _ _ _ _ _ := by
    dsimp only [LL, Leak.lastT]; split_ifs
    exacts [(aim_afterTag ..).map _, .pure ..]

theorem tell_free {Q R Λ Λ'} {M : Model Q R} (ρ : Retell Q R Λ Λ') {ν : Q → ℕ}
    (hc : ∀ r t n, (ρ.look r t n).Cost ν 0) {A : M.Adv Srv (Srv.Ans Λ') α} {q} (h : Lite ν A q) (s) :
    Lite ν (ρ.tell s A) q := by
  refine (Lite.wrap (w := fun _ => 0) (m := 0) (fun g s => ?_) h
    ((Cost.zero _).mono_weight (by rintro (_ | _) <;> exact le_rfl)) s).map _
  have l := fun i t n => Lite.hon (M := M) (RG := Srv.Ans Λ) (ρ.cost_looked hc s i t n)
  cases g
  case value => exact (l ..).bind (m := 0) fun _ => (Lite.call _).map _
  case check => exact (l ..).bind (m := 0) fun _ => (Lite.call _).map _
  all_goals exact (Lite.call _).map _

theorem restFromL_aim {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {q qS qN} (l : Lite wAim B q)
    (hS : Calls B Srv.wSession qS) (hN : Calls B Srv.wFinish qN) (Λ m) :
    Lite wAim (restFromL L T Λ B m) (q + (2 * qS + qN)) :=
  aim_hatFrom (tell_free _ (fun _ _ _ => aim_afterTag ..) ((sparingL L T).slimRest l hS hN _) _) Λ

theorem pwPrf_aimL {B : (T.qmodel M).Adv Pw (Pw.Ans Shown) Bytes} {q mF} (l : Lite wAim B q)
    (hF : Calls B (Pw.cliW Cli.wFinish) mF) (g p) : Lite wAim (pwPrf (T.XL L) g p B) (q + mF) :=
  ((sparingL L T).blank l hF _).map _

variable {n : Count} {q : ℕ}

/-- The adversaries of `stopsL`. `restL` is the case `Λ = []` (`restFromL_nil`). -/
theorem aim_prfL {A : (Qrom M).Adv Srv (Srv.Ans Shown) α} (a : AtServers A n) (h : Aims A q) :
    ∃ qa, qa + n.eval ≤ n.aim q ∧ ∀ Λ m, Lite wAim (restFromL L T Λ (upA T.β.lower askStr A) m) qa :=
  have b := qboundL (T := T) a
  ⟨_, by simp only [Count.aim]; omega, restFromL_aim (h.upA _) b.session b.finish⟩

theorem aim_pwL {b} (ho : OuterL L T b) {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (h : Aims A q) (g p) : ∃ qa, qa + n.eval ≤ n.aim q ∧
      ∀ Λ m, Lite wAim (restFromL L T Λ (pwPrf (T.XL L) g p (upA T.β.lower askStr A)) m) qa :=
  have ⟨_, _, hC⟩ := ho.cores.costs
  have a' := pwBoundL (T := T) a
  have c := pwPrf_bound hC a' g p
  ⟨_, by simp only [Count.aim]; omega, restFromL_aim (pwPrf_aimL (h.upA _) a'.close g p) c.session c.finish⟩

end Sylvanite.Final.QPrfL
