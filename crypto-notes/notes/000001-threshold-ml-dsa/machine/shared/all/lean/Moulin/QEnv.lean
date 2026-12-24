import Moulin.QDef
import Moulin.JCoins
import Moulin.QRun
/-! Env and the coins of a set-up, on the meaning of the adversary. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog Skel.Q Classical
open E2E (Y Env envLaw)
open MM (univ)
open Orc (under under_bind gives_under under_tr)
attribute [local irreducible] envLaw Orc.goodPads

theorem gives_read {X Z : Type} [DecidableEq X] (O : X → Z) (y0 : Z) (l : List X) : Gives O (readAll y0 l) (Br.rd y0 O l) := by
  induction l with
  | nil => exact rfl
  | cons x l ih => exact ih.map _
theorem under_onto {Q A Q' A' α : Type} {O : Q → A} {O' : Q' → A'} {f : Q → Prog Q' A' A} (hf : ∀ p, Gives O' (f p) (O p))
    (T : Prog Q A α) (g : α → Rat) : (under O' (onto f T)).E g = (under O T).E g := by
  induction T with
  | ret a => rfl
  | ask p k ih => rw [onto, under_bind, gives_under (hf p), Orc.under_ask]; exact ih _
  | coin d k ih => rw [onto, Orc.under_coin, Orc.under_coin]; exact E_congr _ ih
section
variable {X X' Z' Q A α : Type} {R : Reg X Y} {y0 : Z'} {pt : R.B → X'} {act : Z' → R.B → R.B} {h1 : ∀ y b, act y (act y b) = b}
  {h2 : ∀ y b, pt (act y b) = pt b}
theorem born_recast [DecidableEq X] [DecidableEq X'] {h : X → Y} {h' : X' → Z'} (e : ∀ b, act (h' (pt b)) b = R.act (h (R.pt b)) b)
    {T : QP R Q A α} (hT : Plain T) (v : R.B → Rat) : (recast y0 pt act h1 h2 T).born h' v = T.born h v := by
  induction T generalizing v with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun a => ih a (hT a) v)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b (hT b) v)
  | meas I k ih => exact congrArg (Prog.coin (I.law v)) (funext fun o => ih o (hT o) _)
  | qry u k ih =>
    obtain ⟨rfl, hk⟩ := hT
    exact (ih hk _).trans (congrArg (k.born h) (funext fun b => congrArg v (e b)))
theorem recast_budget {c : Q → Nat} {cq n : Nat} {T : QP R Q A α} (hT : T.Budget c cq n) : (recast y0 pt act h1 h2 T).Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨hT.1, fun a => ih a (hT.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (hT b hb)
  | meas I k ih => exact fun o => ih o (hT o)
  | qry u k ih => exact ⟨hT.1, ih hT.2⟩
end
theorem answer_elim (E : Env) (pad : Orc.Pad) (O : XQ → Y) (p : XQ) :
    (Orc.answer id E pad p).elim id O = (Orc.known E pad p).getD (O p) := by
  unfold Orc.answer
  cases Orc.known E pad p <;> rfl

variable {code : Entry → Lang.Proc} {W : Num → Com} {G : Reg XQ Y}
/-- Under O, the game with the points of E and pad built in is the game under O with these points. -/
theorem gameE_under (A : QAdv G) (hA : Plain A) (E : Env) (pad : Orc.Pad) (O : XQ → Y) (g : Bool → Rat) :
    (under O ((gameE code W E pad A).den id)).E g = (under (fun p => (Orc.answer id E pad p).elim id O)
      (((A.den asXof).via (step (codeMachine code) W) (start _)).bind fun r => won (codeMachine code) W r.2 Orc.strict r.1)).E g := by
  have m : ∀ b, G.pt b ∈ G.pts := fun b => List.mem_map.2 ⟨b, G.all b, rfl⟩
  rw [den_via, under_bind, gives_under (gives_read ..), ← under_tr, Orc.tr, LazyTools.subst_bind, LazyTools.subst_via]
  unfold QP.den gameE
  rw [id, under_bind, gives_under (gives_read ..), QP.born_bind_ofProg, QP.born_via,
    born_recast (h := Br.rd G.y0 (fun p => (Orc.answer id E pad p).elim id O) G.pts) (fun b => by
      rw [Br.rd_mem _ _ (m b), answer_elim]
      exact congrArg (fun y => G.act ((Orc.known E pad (G.pt b)).getD y) b) (Br.rd_mem _ _ (m b))) hA]
  rfl

theorem env_leQ (A : QAdv G) (hA : Plain A) : succ (codeMachine code) W Orc.strict (A.den asXof) ≤
    (envLaw.E fun E => Orc.goodPads.E fun pad => val (univ Y) [] (gameE code W E pad A)) + 1 / 2 ^ 279 := by
  have e1 := Orc.env_le id (fun _ _ h => h)
    (((A.den asXof).via (step (codeMachine code) W) (start _)).bind fun r => won (codeMachine code) W r.2 Orc.strict r.1) ind (test_ind id)
  unfold succ Dist.Pr
  rw [show (fun a b : XQ => propDecidable (a = b)) = fun a b => instDecidableEqProd a b from
    funext fun _ => funext fun _ => Subsingleton.elim _ _]
  refine Rat.le_trans e1 (Rat.add_le_add_right.2 (E_mono _ fun E => E_mono _ fun pad => ?_))
  exact Orc.lazy_le_of_under Orc.univY_ne _ ((gameE code W E pad A).den id) [] ind ind fun O _ =>
    le_of_eq' ((under_tr ..).trans (gameE_under A hA E pad O ind).symm)
theorem gameE_budget (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : QAdv G) (q n : Nat) (hq : A.Budget Cmd.isXof 1 q)
    (hn : A.Budget Cmd.isCall 0 n) (E : Env) (pad : Orc.Pad) : (gameE code W E pad A).Budget (fun _ => 1) 1 (q + C * n + 2 ^ 10) := by
  have hK : ∀ e s x, Prog.Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  unfold gameE
  refine QP.Budget.bind (QP.Budget.via (c := fun c => Cmd.isXof c + C * Cmd.isCall c) (cq := 1 + C * 0) _
    (fun w c => Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) (Blk.step_budget _ W C hK w c)) (recast_budget (hq.add (hn.scale C))) _) fun r =>
    QP.Budget.ofProg (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) ?_)
  unfold won
  split
  · trivial
  · split
    · exact Orc.budget_map (Orc.budget_map ((Orc.verify_budget ..).mono (by decide)) _) _
    · trivial
theorem gameE_le (hW : ∀ d, (W d).Fit) (A : QAdv G) (hA : Plain A) (E : Env) (pad : Orc.Pad) :
    runP (onto askP ((gameE code W E pad A).den id)) ind ≤ runP (gameP code W E pad (A.den asXof)) ind := by
  refine Rat.le_trans (runP_le _ (onto (askE E pad) (((A.den asXof).via (step (codeMachine code) W) (start _)).bind fun r =>
    won (codeMachine code) W r.2 Orc.strict r.1)) ind ind fun Ω => le_of_eq' ?_) ?_
  · rw [under_onto (O := fun p => (route p).2 (Ω (route p).1)) (f := askP) (fun _ => rfl), gameE_under A hA,
      under_onto (gives_askE Ω E pad)]
    rfl
  · rw [Blk.onto_bind, Blk.onto_via]
    unfold runP gameP
    exact Blk.coins_le hW E pad (A.den asXof) (fun r => won (codeMachine code) W r.2 Orc.strict r.1) _ [] [] (fun _ _ => rfl)
      fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin
