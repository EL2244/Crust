import Model.S2.Stmt
import Model.QT.Sim
import Model.TR.EnE
namespace E2E.S2.Sim
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.RO E2E.QM E2E.QT
variable {K : Kem1}

section
variable [Tb K] {R : HReg} (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) {α : Type}
def prjS : TR.SA K → Option Y | .ans (.y y) _ => some y | _ => none
def injS (x : Bytes) : TR.SQ K := .idl [] (.hash x)
noncomputable def run (A : QRAdv R K α) (E : Env) :=
  ((A E).via (TR.sstep cd U cap E c.np c.nk c.cm named) (fun _ => []) ({}, ({}, {}))).via TR.implS (fun _ => []) ([], [])
theorem sstep_passes (E : Env) (z : TR.Sh K × TR.SB K) :
    Passes RCmd.hash prjR injS prjS (TR.sstep cd U cap E c.np c.nk c.cm named) z :=
  ⟨fun a => (prjS a).map .y, fun a => by
      cases a with
      | ans a r => cases a <;> rfl
      | _ => rfl, fun x =>
    congrArg (Prog.ask (injS x)) (funext fun a => by
      cases a with
      | ans a r => cases a <;> first | rfl | exact fail_eq _ _
      | _ => exact fail_eq _ _)⟩
theorem lift_implS (g : Table (TR.GK K) Big × List (TR.GK K)) (P : Prog Bytes Y α) :
    PEq ((liftG injS prjS P).via TR.implS g) ((liftC P).map fun x => (x, g)) := by
  induction P with
  | ret x => exact fun _ _ _ _ => rfl
  | coin d k ih =>
    intro σ st s f
    exact (E_bind _ _ _).trans ((E_congr _ fun b => ih b σ st s f).trans (E_bind _ _ _).symm)
  | ask x k ih =>
    intro σ st s f
    rw [liftC]
    refine ((E_bind _ _ _).trans (E_pure _ _)).trans ((E_bind _ _ _).trans ((E_congr _ fun r => ?_).trans (E_bind _ _ _).symm))
    obtain ⟨a, s'⟩ := r
    cases a with
    | y y => exact ih y σ st s' f
    | _ => exact (E_bind _ _ _).trans ((E_zero_dist _).trans ((E_bind _ _ _).trans (E_zero_dist _)).symm)
theorem run_den (A : QRAdv R K α) (E : Env) :
    PEq ((TR.simRun K cd U cap c.np c.nk c.cm named A.den E).via TR.implS ([], [])) ((run cd U cap c named A E).den liftC) := by
  unfold TR.simRun run QRAdv.den
  rw [den_via isLift_R (isLift_G injS prjS) (sstep_passes cd U cap c named E _)]
  unfold QP.den
  rw [pvia_bind]
  intro σ st s g
  rw [((lift_implS _ _).bind _) σ st s g, Prog.map, pbind_assoc]
  exact congrArg (fun T : Prog Cmd Ans _ => (T.run st s).E g) (congrArg _ (funext fun h => (QP.born_via h _ _ _ _).symm))
theorem run_bud (a b : Nat) {A : QRAdv R K α} {qH qM : Nat} (E : Env) (h1 : (A E).Budget RCmd.isHash 1 qH)
    (h2 : (A E).Budget RCmd.isMsg 0 qM) :
    (run cd U cap c named A E).Budget (TR.En.ccL a b) a (a * qH + (a * 512 + b * 2 ^ 18) * qM) := by
  have x := (h1.scale a).add (h2.scale (a * 512 + b * 2 ^ 18))
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at x
  refine budget_viaI (I := fun _ => True) _ (fun g q _ => TR.En.implS_bud a b g q) ?_ _ trivial
  refine budget_viaI (I := fun z : TR.Sh K × TR.SB K => TR.En.Ok z.1) _ (fun z q hz => ?_) x _ ?_
  · exact PG.BI.mono (PG.BI.bind (m := 0) ((TR.En.step_bud a b cd U cap E c.np c.nk c.cm named _ q (by cases q <;> exact hz)).out z.2)
      fun r h => h) (Nat.le_of_eq (Nat.add_zero _))
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => nomatch h⟩
theorem run_within {β : Type} {A : QRAdv R K α} {qH qM : Nat} (h1 : ∀ E, (A E).Budget RCmd.isHash 1 qH)
    (h2 : ∀ E, (A E).Budget RCmd.isMsg 0 qM) (f) :
    QM.Within (fun E => (run cd U cap c named A E).map (β := β) f) (qH + 600 * qM) (2 ^ 18 * qM) := fun E =>
  ⟨(show TR.En.ccL 1 0 = Cmd.isHash by funext q; cases q <;> rfl) ▸ ((run_bud cd U cap c named 1 0 E (h1 E) (h2 E)).map f).mono (by omega),
   (show TR.En.ccL 0 1 = Cmd.isMsg by funext q; cases q <;> rfl) ▸ ((run_bud cd U cap c named 0 1 E (h1 E) (h2 E)).map f).mono (by omega)⟩
end

variable {R : Reg' K} {α β : Type}
theorem read_bud {c : RCmd K → Nat} (hc : ∀ x, c (.ro x) = 0) (l : List (Call K)) : Budget c (readRo l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨Nat.le_of_eq (hc x), fun a => ?_⟩
    cases a with
    | big b =>
      show Budget c ((readRo l).bind fun t => .ret ((x, b) :: t)) _
      exact (ih.bind (f := fun t => .ret ((x, b) :: t)) (m := 0) fun _ => trivial).mono (Nat.zero_le _)
    | _ => exact fun b => b.elim
theorem unf_bud {c : RCmd K → Nat} (hc : ∀ x, c (.ro x) = 0) {cq n : Nat} (g : Call K → Big) {T : QP2 R (RCmd K) (RAns K) α}
    (h : T.Budget c cq 0 n) : (unf g T).Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
  | qry' u k ih =>
    unfold unf
    refine QP.Budget.mono (QP.Budget.bind (n := 0) (m := n) (QP.Budget.ofProg (read_bud hc _)) fun t => ?_) (Nat.le_of_eq (Nat.zero_add n))
    exact fun _ => ih h.2
theorem once_read {S : HReg} (l' : List (Call K)) {l : List Drawn} {f : Tab K → QP S (RCmd K) (RAns K) α} (h : ∀ t, OnceQ l (f t)) :
    OnceQ l ((QP.ofProg (readRo l') : QP S _ _ _).bind f) := by
  induction l' generalizing f with
  | nil => exact h []
  | cons x l' ih =>
    refine ⟨fun _ => nofun, fun _ => nofun, fun a => ?_⟩
    cases a with
    | big b =>
      show OnceQ l ((QP.ofProg ((readRo l').bind fun t => .ret ((x, b) :: t)) : QP S _ _ _).bind f)
      rw [QP.ofProg_bind, QP.bind_assoc]
      exact ih fun t => h _
    | _ => exact fun b => b.elim
theorem once_unf (g : Call K → Big) {T : QP2 R (RCmd K) (RAns K) α} {l : List Drawn} (h : Once2 l T) : OnceQ l (unf g T) := by
  induction T generalizing l with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ih h
  | qry' u k ih => exact once_read _ fun t _ => ih h
theorem on_hash {A : Adv2 R α} {qH q qR qM qA : Nat} (h : Within2 A qH q qR qM qA) (g : Call K → Big) (E : Env) :
    (A.on g E).Budget RCmd.isHash 1 qH := unf_bud (fun _ => rfl) g (h E).1
theorem on_msg {A : Adv2 R α} {qH q qR qM qA : Nat} (h : Within2 A qH q qR qM qA) (g : Call K → Big) (E : Env) :
    (A.on g E).Budget RCmd.isMsg 0 qM := unf_bud (fun _ => rfl) g (h E).2.2.2.1
end E2E.S2.Sim

namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM E2E.QT E2E.S2.Sim
theorem hopSimQ (K : Kem1) : StmtSimQ K := fun R cd U cap c g =>
  letI : Tb K := ⟨g⟩
  ⟨fun named _ A fin => play_congr _ cap false (fun E => by
      show PEq _ (QP.den liftC (QP.map _ _))
      rw [den_map]; exact (run_den cd U cap c named (A.on g) E).bind _) fin eng,
   fun A fin => play_congr _ cap false (fun E => by
      show PEq _ (QP.den liftC (QP.map _ _))
      rw [den_map]; exact (run_den cd U cap c false (A.on g) E).bind _) fin eng,
   fun named _ A _ _ _ _ _ h => run_within cd U cap c named (on_hash h g) (on_msg h g) _,
   fun A _ _ _ _ _ h => run_within cd U cap c false (on_hash h g) (on_msg h g) _,
   fun _ _ h => nohit_den fun E => once_unf g (h E)⟩

end E2E.S2
