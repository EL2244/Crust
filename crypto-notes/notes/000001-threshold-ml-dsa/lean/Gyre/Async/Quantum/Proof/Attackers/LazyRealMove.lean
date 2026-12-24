import Gyre.Async.Quantum.Proof.Attackers.LazyOthers
import Gyre.Async.Quantum.Proof.Attackers.LazyRealAct
open Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
abbrev calm (z : Circ Fq (V L) ℕ) : C L := p.own u 0 0 0 0 z
theorem own_tab (h τ τ' π σ z) : Hashed.own p u h τ τ' π σ z = tab (calm p u z) (Hashed.own p u h τ τ' π σ z) := rfl
theorem own_auth (h τ τ' π σ z) : (Hashed.own p u h τ τ' π σ z).auth = (calm p u z).auth := rfl
theorem own_patch (h τ τ' π σ z) (m : Rec L) : m.circ u (Hashed.own p u h τ τ' π σ z) = m.circ u (calm p u z) := by
  rw [own_tab]; rfl
theorem own_mine (h τ τ' π σ z σ' x s) : Hashed.mine (Hashed.own p u h τ τ' π σ z) σ' x s = Hashed.mine (calm p u z) σ' x s := by
  rw [own_tab, Hashed.mine, wires_tab]
  rfl
theorem own_newChunk (h τ τ' π σ z) : (Hashed.own p u h τ τ' π σ z).newChunk = (calm p u z).newChunk := rfl
theorem own_newVal (h τ τ' π σ z) : (Hashed.own p u h τ τ' π σ z).newVal = (calm p u z).newVal := rfl
theorem own_shapeOn (h τ τ' π σ z) : (Hashed.own p u h τ τ' π σ z).shapeOn = (calm p u z).shapeOn := rfl
theorem own_gate (h τ τ' π σ z x s st) : (Hashed.own p u h τ τ' π σ z).gate .none x s st 1 = (calm p u z).gate .none x s st 1 := by
  rw [own_tab, gate_tab]
theorem before_eq (h τ τ' π) (m : Rec L) (x s pub st) :
    before p u H h τ τ' π m x s pub st = before p u H 0 0 0 0 m x s pub st := by
  cases st with
  | coms =>
    simp only [before, own_newChunk, own_newVal, own_shapeOn]
    rw [own_mine, own_mine]
  | _ => simp only [before, Setup.before]
theorem step_other (c d : C L) {a : Act ℕ (V L)} (ha : ∀ pid b, a ≠ .loc pid b) (σ) :
    (tab c d).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact (ha pid b rfl).elim
  | approve pid y => cases y <;> rfl
  | read pid w e => cases e <;> rfl
  | inject pid q m => cases m <;> rfl
  | arrive pid idx =>
    refine congrArg (Option.bind _) (funext fun x => congrArg (Option.bind _) (funext fun y => ?_))
    obtain ⟨_, _, _, m⟩ := y
    cases m <;> rfl
  | _ => rfl
theorem play_other (h h' τ τ' π) (m : Rec L) (way) {a : Act ℕ (V L)} (k : ∀ pid b, a ≠ .loc pid b) (σ) :
    play p u H h h' τ τ' π m way a σ = (calm p u (p.circuit u H)).step .none a σ := by
  rw [← step_other _ (Hashed.own p u h τ τ' π σ (p.circuit u H)) k, ← own_tab]
  cases a with
  | loc pid b => exact (k pid b rfl).elim
  | _ => rfl
def circFor (m : Rec L) (c : C L) (z : Circ Fq (V L) ℕ) (σ : State ℕ (V L)) (x : Proc ℕ (V L)) :
    Local ℕ (V L) → Circ Fq (V L) ℕ
  | .arith a => m.circ u c a.sid (Hashed.mine c σ x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms)
  | _ => z
def forAct (h : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (π : PadName L → V L) (m : Rec L) (c : C L)
    (σ : State ℕ (V L)) (x : Proc ℕ (V L)) : Local ℕ (V L) → C L
  | .arith a => Hashed.own p u h τ τ' π σ (m.circ u c a.sid (Hashed.mine c σ x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms))
  | _ => c
attribute [local irreducible] Hashed.own Rec.circ Hashed.mine in
theorem forAct_eq (h τ τ' π) (m : Rec L) (z σ x b) : forAct p u h τ τ' π m (Hashed.own p u h τ τ' π σ z) σ x b =
    Hashed.own p u h τ τ' π σ (circFor p u m (calm p u z) z σ x b) := by
  have k {c c' : C L} (e1 : m.circ u c = m.circ u c') (e2 : ∀ s, Hashed.mine c σ x s = Hashed.mine c' σ x s) (a) :
      forAct p u h τ τ' π m c σ x (.arith a) = Hashed.own p u h τ τ' π σ (circFor p u m c' z σ x (.arith a)) :=
    congrArg (Hashed.own p u h τ τ' π σ) (show m.circ u c a.sid (Hashed.mine c σ x a.sid) _ _ =
      m.circ u c' a.sid (Hashed.mine c' σ x a.sid) _ _ by rw [e1, e2])
  cases b with
  | arith a => exact k (own_patch p u h τ τ' π σ z m) (own_mine p u h τ τ' π σ z σ x) a
  | _ => rfl
theorem play_for (h h' τ τ' π) (m : Rec L) (way pid b σ) : play p u H h h' τ τ' π m way (.loc pid b) σ =
    (σ.running pid).bind fun x => (Hashed.act (digs p h h') (forAct p u h τ τ' π m (Hashed.own p u h τ τ' π σ (p.circuit u H)) σ x b)
      (flags L b) ((Hashed.own p u h τ τ' π σ (p.circuit u H)).auth σ) x way b).map (σ.add pid x) := by
  cases b <;> rfl
theorem play_act (h h' τ τ' π) (m : Rec L) (way pid b σ) : play p u H h h' τ τ' π m way (.loc pid b) σ =
    (σ.running pid).bind fun x => (Hashed.act (digs p h h') (Hashed.own p u h τ τ' π σ (circFor p u m (calm p u (p.circuit u H)) (p.circuit u H) σ x b))
      (flags L b) ((calm p u (p.circuit u H)).auth σ) x way b).map (σ.add pid x) := by
  refine (play_for p u H h h' τ τ' π m way pid b σ).trans ?_
  generalize p.circuit u H = z
  refine congrArg _ (funext fun x => ?_)
  rw [forAct_eq, own_auth]
theorem moved (m : Rec L) (σ x b) : Moved p u H (circFor p u m (calm p u (p.circuit u H)) (p.circuit u H) σ x b) := by
  cases b <;> first | exact .inl rfl | exact .inr ⟨m, _, _, _, _, _, rfl, rfl⟩
theorem mem_of_running {σ : State ℕ (V L)} {pid x} (h : σ.running pid = some x) : x ∈ σ.procs := by
  unfold State.running at h
  exact List.mem_of_getElem? (Option.filter_eq_some_iff.1 h).1
variable (hB : Dealing L) (hF : Fields L) (hp : p.Ok) {h h' : ((i : ι) → X i) → In (V L) → Ans L} {τ τ' : ((i : ι) → X i) → Place (V L) → V L}
  {π : ((i : ι) → X i) → PadName L → V L}
  (hh : Flat h) (hh' : Flat h') (hτ : Flat τ) (hτ' : Flat τ') (hπ : Flat π)
include hB hF hp hh hh' hτ hτ' hπ
theorem rd_act {z} (hz : Moved p u H z) (σ au way) {x} (hx : Held (Ranged p) x) (pid b ℓ) (hl : short ℓ (.loc pid b)) :
    Rd (2 ^ 45 + 2 ^ 43 + 2 * ℓ) fun t => Hashed.act (digs p (h t) (h' t)) (Hashed.own p u (h t) (τ t) (τ' t) (π t) σ z) (flags L b) au x way b := by
  obtain ⟨hS, f⟩ := hF p u H z hp hz
  obtain ⟨e, hR, hD⟩ := (f ι X τ τ' π hτ hτ' hπ).2 h h' σ hh hh'
  have oth (hb) := (others L ι X _ _ _ _ _ _ _ hR hS (by norm_num) (by norm_num) au x pid b ℓ hx hb hl).1
  have mul (s st) := realMul L ι X _ _ _ _ _ _ _ hR hS (by norm_num) (by norm_num) _ hD x s st hx
  rw [funext fun t => congrArg (fun c => Hashed.act (digs p (h t) (h' t)) c (flags L b) au x way b) (e t)]
  cases b with
  | deal a => exact (realDealing hB ι X _ _ _ _ _ _ _ hR hS (by norm_num) (by norm_num) _ hD au x way a hx).mono (by omega)
  | arith a =>
    cases a
    case mulSend s st salts => exact ((mul s st).1 salts).mono (by omega)
    case mulKing s st js m => exact ((mul s st).2 js m).mono (by omega)
    all_goals exact (oth (by simp)).mono (by omega)
  | _ => exact (oth (by simp)).mono (by omega)
theorem rd_play (m : Rec L) (way) {σ : State ℕ (V L)} (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) (a ℓ) (hl : short ℓ a) :
    Rd (2 ^ 45 + 2 ^ 43 + 2 * ℓ) fun t => play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way a σ := by
  by_cases k : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := k
    simp only [play_act]
    exact Rd.bind₀ fun x hx => (rd_act p u H hB hF hp hh hh' hτ hτ' hπ (moved p u H m σ x b) σ _ way
      (hσ x (mem_of_running hx)) pid b ℓ hl).comp _
  · push Not at k
    simp only [play_other p u H _ _ _ _ _ m way k]
    exact Rd.const _
end Gyre.Async.Quantum.Lazy.RealD
