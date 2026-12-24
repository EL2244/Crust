import Gyre.Async.Proof.Solvers.SeedSim
import Gyre.Async.Quantum.Proof.Attackers.LazyRealTop
/-! # With hashed digests, an answer of the simulator reads the hash on ω at two points -/
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.HashedSeeded
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Seed Classical Gyre.Async.Quantum.Lazy
open Gyre.Async.SeedReads Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Hashed (In Ans Way digs)
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (B : Com) (k k' : Omega → Game.Rho) (Ex : Game.Rho → Arith.Mat)
  (H : Bytes → Common.Out) (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
local notation "𝐮" => ((B, k, Ex) : Public)
local notation "𝐮'" => ((B, k', Ex) : Public)
theorem own_r (σ) (z : Circ Fq (V L) ℕ) (T Y) :
    Hashed.own p 𝐮' h τ τ' π σ { z with tee := T, key := Y } = reseed (Hashed.own p 𝐮 h τ τ' π σ z) T Y := by
  have e (strm) : Hashed.params p 𝐮' h τ π { z with tee := T, key := Y } strm = reseed (Hashed.params p 𝐮 h τ π z strm) T Y :=
    congrArg (fun c : C L => ({ c with cor := p.cor } : C L)) (params_seed _ B k k' Ex _ _ π z T Y strm)
  let fin (c : C L) : C L := { p.excused c with
    forms := fun s i prev N ro ms e =>
      let sh := (σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2)
      let φ := c.forms s i prev N ro ms
      let y := atZero c s i ⟨prev, N, (c.mkHeader s i prev N (keys τ s (prev.length + 1) i) sh).roots, ms, []⟩
      if e = 2 ∧ c.honest s i then ⟨(φ 2).lin + ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) • .proj (.mask 60), (φ 2).cst⟩
      else φ e }
  have f (c) : fin (reseed c T Y) = reseed (fin c) T Y := rfl
  exact (congrArg fin (e _)).trans (f _)
theorem plain_r (σ) : Hashed.own p 𝐮' h τ τ' π σ (p.circuit 𝐮' H) =
    reseed (Hashed.own p 𝐮 h τ τ' π σ (p.circuit 𝐮 H)) (p.whole 𝐮' H).tee (p.whole 𝐮' H).key := by
  rw [← own_r p B k k' Ex, ← circuit_seed]
theorem mine_r (c : C L) (T Y σ x s) : Hashed.mine (reseed c T Y) σ x s = Hashed.mine c σ x s := wires_r ..
theorem hashed_act_r (D) (c : C L) (T Y au x way b) (ag : ∀ s, Seed.sidOf b = some s → Agree c T Y x s) :
    Hashed.act D (reseed c T Y) (flags L b) au x way b = Hashed.act D c (flags L b) au x way b := by
  cases b with
  | join s => exact join_r c T Y x s _ au
  | deal a => cases a <;> rfl
  | arith a =>
    cases a
    case mulSend s st salts =>
      simp only [Hashed.act, Hashed.mulSend, gate_r, live_r]
      exact Seed.bind_eq fun y _ => Seed.bind_eq fun pub hp => by
        have e (pt) := stepVals_r c T Y s pub (st := st) pt (absurd · (gate_two c x s hp))
        simp only [myPt_r, Ctx.colsOn, Ctx.masksOn, wires_r, e]; rfl
    case mulKing s st js m => simp only [Hashed.act, Hashed.mulKing, mulOn_r, live_r]; rfl
    all_goals exact act_r c T Y x au _ ag
  | _ => exact act_r c T Y x au _ ag
theorem own_circ' (u σ z) : (Hashed.own p u h τ τ' π σ z).circ = z := rfl
variable {k k'}
attribute [local irreducible] Setup.circuit Setup.whole Hashed.own
theorem for_r (c : C L) (T Y) (m : Rec L) (σ au x way b) (ag : ∀ s, Seed.sidOf b = some s → Agree c T Y x s) :
    Hashed.act (digs p h h') (RealD.forAct p 𝐮' h τ τ' π m (reseed c T Y) σ x b) (flags L b) au x way b =
      Hashed.act (digs p h h') (RealD.forAct p 𝐮 h τ τ' π m c σ x b) (flags L b) au x way b := by
  cases b with
  | arith a =>
    show Hashed.act _ (Hashed.own p 𝐮' h τ τ' π σ (m.circ 𝐮' (reseed c _ _) _ (Hashed.mine (reseed c _ _) σ x _) _ _)) _ _ x _ _ =
      Hashed.act _ (Hashed.own p 𝐮 h τ τ' π σ _) _ _ x _ _
    rw [mine_r, circ_seed B k, own_r p B k]
    refine hashed_act_r _ _ _ _ _ x _ _ fun s hs xs e => ?_
    rw [own_circ']
    exact ⟨congrArg (fun φs : List (Form Fq (V L) ℕ) => φs.zipIdx.map _) (ag s hs xs e).1, (ag s hs xs e).2⟩
  | _ => exact hashed_act_r _ _ _ _ _ x _ _ ag
theorem play_r (m : Rec L) (way a σ) (e : ∀ ω ∈ points p σ a, k' ω = k ω) :
    Hashed.play p 𝐮' H h h' τ τ' π m way a σ = Hashed.play p 𝐮 H h h' τ τ' π m way a σ := by
  by_cases hl : ∃ pid b, a = .loc pid b
  swap
  · push Not at hl
    rw [RealD.play_other p _ H _ _ _ _ _ m way hl, RealD.play_other p _ H _ _ _ _ _ m way hl]
    exact (congrArg (·.step .none a σ) (plain_seed p B k k' Ex H 0 0 0 0)).trans (step_r _ _ _ hl σ)
  obtain ⟨pid, b, rfl⟩ := hl
  rw [play_for, play_for]
  refine Seed.bind_eq fun x hx => congrArg (Option.map _) ?_
  rw [plain_r p B k, auth_r]
  refine for_r p B Ex h h' τ τ' π _ _ _ m σ _ x way b fun s hs xs v => ?_
  rw [own_circ']
  have t := tee_eq p B Ex H (xs := xs) (e _ (by rcases v with rfl | rfl <;> simp [points, hx, hs]))
  unfold Setup.circuit
  exact t
theorem points_named {σ a a'} (r : Hashed.named p τ ς σ a = some a') : points p σ a' = points p σ a := by
  unfold Hashed.named at r
  split at r
  · obtain ⟨x, -, r⟩ := Option.bind_eq_some_iff.1 r
    obtain ⟨y, -, r⟩ := List.exists_of_findSome?_eq_some r
    split at r
    · split at r <;> cases r; rfl
    · cases r
  · cases r; rfl
  · exact points_resolve p τ ς r
theorem move_r (m : Rec L) (way a σ) (e : ∀ ω ∈ points p σ a, k' ω = k ω) :
    Hashed.move p τ ς (Hashed.play p 𝐮' H h h' τ τ' π m way) a σ = Hashed.move p τ ς (Hashed.play p 𝐮 H h h' τ τ' π m way) a σ :=
  congrArg (Option.filter _) (Seed.bind_eq fun a' r => play_r p B Ex H h h' τ τ' π m way a' σ (points_named p τ ς r ▸ e))
theorem before_r (m : Rec L) (x s pub st) :
    Hashed.before p 𝐮' H h τ τ' π m x s pub st = Hashed.before p 𝐮 H h τ τ' π m x s pub st := by
  cases st
  case coms =>
    simp only [Hashed.before]
    rw [plain_r p B k k', mine_r, (new_r _ _ _).1, (new_r _ _ _).2.1, (new_r _ _ _).2.2]
  all_goals simp only [Hashed.before, before_seed p B (h := k) (h' := k')]
theorem fresh_r (D) (c : C L) (T Y) : RealD.fresh D (reseed c T Y) = RealD.fresh D c := by
  have e : entryAt D (reseed c T Y) = entryAt D c := by
    funext z
    obtain ⟨y, j⟩ := z
    cases y <;> rfl
  funext K σ z
  simp only [RealD.fresh, e]
theorem see_fst (D) (c c' : C L) (σ) : (Hashed.see p D c σ).1 = (Hashed.see p D c' σ).1 := by
  unfold Hashed.see
  dsimp only
theorem close_r (u u' : Public) (K : Store L) (m z) : close p u' H K m z = close p u H K m z := by
  unfold close
  generalize calm p u' (p.circuit u' H) = c'
  generalize calm p u (p.circuit u H) = c
  simp only [see_fst p _ c' c]
theorem keeping_r (s : Rec L × Store L) (a way) (e : ∀ ω ∈ points p s.1.σ a, k' ω = k ω) :
    keeping p 𝐮' H h h' τ τ' ς π (.act a way) s = keeping p 𝐮 H h h' τ τ' ς π (.act a way) s := by
  have ah : Hashed.ahead p 𝐮' H h h' τ τ' ς π s.1 a way = Hashed.ahead p 𝐮 H h h' τ τ' ς π s.1 a way := by
    unfold Hashed.ahead
    rw [move_r p B Ex H h h' τ τ' _ π s.1 way a s.1.σ e, plain_r p B k k']
    simp only [gate_r, before_r p B (k := k) (k' := k')]
  show Hashed.ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _ = Hashed.ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _
  rw [ah]
  refine bind_leaves (cost_ahead_real p 𝐮 H _ _ _ _ s.1 _ _ a way) fun m hm => ?_
  have n : RealD.next p 𝐮' H h h' τ τ' ς π s.2 m a way = RealD.next p 𝐮 H h h' τ τ' ς π s.2 m a way := by
    unfold RealD.next forView
    rw [move_r p B Ex H h h' τ τ' _ π m way a m.σ (hm ▸ e), plain_r p B k k', fresh_r]
  rw [n, close_r p H 𝐮]
end Gyre.Async.Quantum.HashedSeeded
