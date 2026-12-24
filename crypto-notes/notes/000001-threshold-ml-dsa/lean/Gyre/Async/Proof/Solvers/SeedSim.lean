import Gyre.Async.Proof.Solvers.SeedCtx
import Gyre.Async.Quantum.Proof.Attackers.LazyAnswer
import Gyre.Async.Quantum.Proof.Attackers.LazyBox
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.SeedReads
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Seed Classical Gyre.Async.Quantum.Lazy
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (B : Com) (h h' : Omega → Game.Rho) (Ex : Game.Rho → Arith.Mat)
  (H : Bytes → Common.Out) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
local notation "𝐮" => ((B, h, Ex) : Public)
local notation "𝐮'" => ((B, h', Ex) : Public)
theorem plan_seed (z W) (b : Circ Fq (V L) ℕ) (T Y) :
    Plan.circ z W { b with tee := T, key := Y } = { Plan.circ z W b with tee := T, key := Y } := rfl
theorem whole_seed : p.whole 𝐮' H = { p.whole 𝐮 H with tee := (p.whole 𝐮' H).tee, key := (p.whole 𝐮' H).key } := by
  have e : p.keyAt 𝐮' = p.keyAt 𝐮 := rfl
  simp only [Setup.whole, e]
theorem circuit_seed : p.circuit 𝐮' H =
    { p.circuit 𝐮 H with tee := (p.whole 𝐮' H).tee, key := (p.whole 𝐮' H).key } :=
  (congrArg (Plan.circ _ _) (whole_seed p B h h' Ex H)).trans (plan_seed ..)
theorem excused_r (c : C L) (T Y) : p.excused (reseed c T Y) = reseed (p.excused c) T Y := rfl
theorem boxP_r (c : C L) (T Y X cl) : (reseed c T Y).withBoxPOn X cl = reseed (c.withBoxPOn X cl) T Y := rfl
theorem params_seed (z : Circ Fq (V L) ℕ) (T Y strm) :
    p.params 𝐮' τ υ π { z with tee := T, key := Y } strm = reseed (p.params 𝐮 τ υ π z strm) T Y := by
  have e (c : C L) (X) : (reseed c T Y).withBoxPOn X (Luck.Deal.coordClaims (reseed c T Y) (Luck.Deal.inAll Fq L)) =
      reseed (c.withBoxPOn X (Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L))) T Y := boxP_r ..
  let fin (c' : C L) (X : Whole.BoxP (V L) ℕ) : C L :=
    let never (e : ℕ) {ι : Type} : Form Fq (V L) ι := ⟨0, if e = 2 then 1 else 0⟩
    { c' with
      forms := fun s i prev N ro ms e => if ms.length = masks s prev - 2 then c'.forms s i prev N ro ms e else never e
      chkForms := fun s η pub st j pf e => if pf.masked.length = 2 * X.rounds s [η] st 1 + 2 then
        c'.chkForms s η pub st j pf e else never e
      mulForms := fun s ys pub st j pf e => if pf.masked.length = 2 * X.rounds s ys st 2 + 2 then
        c'.mulForms s ys pub st j pf e else never e }
  have f (c' X) : fin (reseed c' T Y) X = reseed (fin c' X) T Y := rfl
  let c : C L := { p.bare τ B z 0 strm with
    pad := fun q s j r k => (p.draw (π (q, s, j, r, k, false)) (.point (.share k)), p.draw (π (q, s, j, r, k, true)) (.point (.opn k)))
    dealTag := p.tag
    weight := fun s ds st j hs v => let θ b := diag (nth (υ ⟨s, ds, st, j, 0, ⟨none, p.veiled s j hs, [], []⟩⟩) b)
      θ 27 * Whole.bitProd 27 θ v }
  exact (congrArg (fin · (boxOf p p.cor τ υ)) (e c (boxOf p p.cor τ υ))).trans (f _ _)
theorem own_seed (z : Circ Fq (V L) ℕ) (T Y) :
    p.own 𝐮' τ τ' υ π { z with tee := T, key := Y } = reseed (p.own 𝐮 τ τ' υ π z) T Y :=
  (congrArg p.excused (params_seed p B h h' Ex τ υ π z T Y _)).trans (excused_r ..)
theorem plain_seed : p.own 𝐮' τ τ' υ π (p.circuit 𝐮' H) =
    reseed (p.own 𝐮 τ τ' υ π (p.circuit 𝐮 H)) (p.whole 𝐮' H).tee (p.whole 𝐮' H).key := by
  rw [← own_seed p B h h' Ex, ← circuit_seed]
theorem circ_seed (m : Rec L) (c : C L) (T Y s y a b) : m.circ 𝐮' (reseed c T Y) s y a b =
    { m.circ 𝐮 c s y a b with tee := (m.circ 𝐮' (reseed c T Y) s y a b).tee, key := Y } := rfl
theorem mine_seed (c : C L) (T Y x s) : mine (reseed c T Y) x s = mine c x s := wires_r ..
variable {h h'}
theorem tee_eq {xs} (e : h' (p.omegaOf xs) = h (p.omegaOf xs)) :
    (p.whole 𝐮' H).tee xs = (p.whole 𝐮 H).tee xs ∧ (p.whole 𝐮' H).key xs = (p.whole 𝐮 H).key xs := by
  simp only [Setup.whole, Public.key, e, and_self]
attribute [local irreducible] Setup.circuit Setup.whole Setup.own
theorem own_tee : (p.own 𝐮 τ τ' υ π (p.circuit 𝐮 H)).circ.tee = (p.whole 𝐮 H).tee ∧
    (p.own 𝐮 τ τ' υ π (p.circuit 𝐮 H)).circ.key = (p.whole 𝐮 H).key := by
  rw [own_circ]; unfold Setup.circuit; exact ⟨rfl, rfl⟩
def points (σ : State ℕ (V L)) : Act ℕ (V L) → List Omega
  | .loc pid b => [p.omegaOf (((σ.running pid).bind fun x => (Seed.sidOf b).bind (x.openedAt · .rho)).getD []), p.omegaOf []]
  | _ => []
theorem act_seed (c : C L) (T Y) (m : Rec L) (au x b) (ag : ∀ s, Seed.sidOf b = some s → Agree c T Y x s) :
    (forAct p 𝐮' τ τ' υ π m (reseed c T Y) x b).act (flags L b) au x b =
      (forAct p 𝐮 τ τ' υ π m c x b).act (flags L b) au x b := by
  cases b with
  | join s => exact join_r ..
  | arith a =>
    show (p.own 𝐮' τ τ' υ π (m.circ 𝐮' (reseed c _ _) _ (mine (reseed c _ _) x _) _ _)).act .none _ x _ =
      (p.own 𝐮 τ τ' υ π _).act .none _ x _
    rw [mine_seed, circ_seed B h, own_seed p B h]
    refine act_r _ _ _ x _ _ fun s hs xs k => ?_
    rw [own_circ]
    exact ⟨congrArg (fun φs : List (Form Fq (V L) ℕ) => φs.zipIdx.map _) (ag s hs xs k).1, (ag s hs xs k).2⟩
  | _ => exact act_r _ _ _ x _ _ ag
theorem auth_r (c : C L) (T Y) : (reseed c T Y).auth = c.auth := rfl
theorem play_seed (m : Rec L) (a σ) (e : ∀ ω ∈ points p σ a, h' ω = h ω) :
    p.play 𝐮' H τ τ' υ π m a σ = p.play 𝐮 H τ τ' υ π m a σ := by
  by_cases hl : ∃ pid b, a = .loc pid b
  swap
  · push Not at hl
    rw [play_other p _ H _ _ _ _ m hl, play_other p _ H _ _ _ _ m hl, plain_seed p B h, step_r _ _ _ hl]
  obtain ⟨pid, b, rfl⟩ := hl
  rw [play_act, play_act]
  refine Seed.bind_eq fun x hx => congrArg (Option.map _) ?_
  have ag (s) (hs : Seed.sidOf b = some s) (xs) (k : xs = (x.openedAt s .rho).getD [] ∨ xs = []) :=
    tee_eq p B Ex H (xs := xs) (e _ (by rcases k with rfl | rfl <;> simp [points, hx, hs]))
  have o := own_tee p B (h := h) Ex H τ τ' υ π
  rw [plain_seed p B h, auth_r]
  exact act_seed p B Ex τ τ' υ π _ _ _ m _ x b fun s hs xs k => by rw [o.1, o.2]; exact ag s hs xs k
theorem points_resolve {σ a a'} (r : p.resolve τ ς σ a = some a') : points p σ a' = points p σ a := by
  cases a with
  | loc pid b =>
    cases b with
    | deal d =>
      cases d <;> first | (cases r; rfl) | skip
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 r; rfl
    | arith d =>
      cases d <;> first | (cases r; rfl) | skip
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 r; rfl
    | send s l y =>
      obtain ⟨x, -, r⟩ := Option.bind_eq_some_iff.1 r
      obtain ⟨y, -, r⟩ := List.exists_of_findSome?_eq_some r
      split at r
      · split at r <;> cases r; rfl
      · cases r
    | _ => cases r; rfl
  | approve pid y =>
    cases y <;> first | (cases r; rfl) | skip
    change (if _ then _ else _) = _ at r
    split at r <;> cases r; rfl
  | inject pid q m =>
    cases m with
    | frame f => obtain ⟨s, i, a, l, b, y⟩ := f; cases y <;> cases r <;> rfl
    | _ => cases r; rfl
  | _ => cases r; rfl
theorem move_seed (m : Rec L) (a σ) (e : ∀ ω ∈ points p σ a, h' ω = h ω) :
    p.move τ ς (p.play 𝐮' H τ τ' υ π m) a σ = p.move τ ς (p.play 𝐮 H τ τ' υ π m) a σ :=
  congrArg (Option.filter _) (Seed.bind_eq fun a' r =>
    play_seed p B Ex H τ τ' υ π m a' σ (points_resolve p τ ς r ▸ e))
theorem new_r (c : C L) (T Y) : (reseed c T Y).shapeOn = c.shapeOn ∧ (reseed c T Y).newChunk = c.newChunk ∧
    (reseed c T Y).newVal = c.newVal := ⟨rfl, rfl, rfl⟩
theorem before_seed (m : Rec L) (x s pub st) :
    p.before 𝐮' H τ τ' υ π m x s pub st = p.before 𝐮 H τ τ' υ π m x s pub st := by
  cases st
  case coms =>
    simp only [Setup.before]
    rw [plain_seed p B h h', mine_seed, (new_r _ _ _).1, (new_r _ _ _).2.1, (new_r _ _ _).2.2]
  case w => simp only [Setup.before, show p.keyAt 𝐮' = p.keyAt 𝐮 from rfl]
  all_goals simp only [Setup.before]
theorem answer_seed (m : Rec L) (a) (e : ∀ ω ∈ points p m.σ a, h' ω = h ω) :
    p.answer 𝐮' H τ τ' υ ς π (.old (.act a)) m = p.answer 𝐮 H τ τ' υ ς π (.old (.act a)) m := by
  have ah : p.ahead 𝐮' H τ τ' υ ς π m a = p.ahead 𝐮 H τ τ' υ ς π m a := by
    unfold Setup.ahead
    rw [move_seed p B Ex H τ τ' υ _ π m a m.σ e]
    rw [plain_seed p B h h']
    simp only [gate_r, before_seed p B (h := h) (h' := h')]
  rw [answer_act, answer_act, ah]
  refine bind_leaves (Async.Quantum.cost_ahead p 𝐮 H _ _ _ _ _ m a) fun m' k => ?_
  rw [move_seed p B Ex H τ τ' υ _ π m' a m'.σ (k ▸ e)]
end Gyre.Async.SeedReads
