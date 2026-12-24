import Gyre.Async.Quantum.Proof.Attackers.LazyTab
open Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
def forAct (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L) (m : Rec L) (c : C L) (x : Proc ℕ (V L)) :
    Local ℕ (V L) → C L
  | .arith a => p.own u τ τ' υ π (m.circ u c a.sid (mine c x a.sid) (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
      (a matches .toKings _ .coms))
  | _ => c
theorem play_act (τ τ' υ π) (m : Rec L) (pid b σ) : p.play u H τ τ' υ π m (.loc pid b) σ =
    (σ.running pid).bind fun x => ((forAct p u τ τ' υ π m (p.own u τ τ' υ π (p.circuit u H)) x b).act
      (flags L b) ((p.own u τ τ' υ π (p.circuit u H)).auth σ) x b).map (σ.add pid x) := by
  cases b <;> rfl
theorem play_other (τ τ' υ π) (m : Rec L) {a : Act ℕ (V L)} (h : ∀ pid b, a ≠ .loc pid b) (σ) :
    p.play u H τ τ' υ π m a σ = (p.own u τ τ' υ π (p.circuit u H)).step .none a σ := by
  cases a with
  | loc pid b => exact (h pid b rfl).elim
  | _ => rfl
theorem running_mem {σ : State ℕ (V L)} {pid x} (h : σ.running pid = some x) : x ∈ σ.procs :=
  List.mem_of_getElem? (Option.filter_eq_some_iff.1 h).1

structure Parts (L : Type) [Field L] [Algebra Fq L] : Prop where
  (dealing : Dealing L) (mine : Mine L) (others : Others L) (fields : Fields L)
  gate : ∀ (c d : C L) x s st, (tab c d).gate .none x s st 1 = c.gate .none x s st 1
variable {τ τ' : ((i : ι) → X i) → Place (V L) → V L} {υ : ((i : ι) → X i) → MulCall (V L) → V L}
  {ς : ((i : ι) → X i) → SaltName (V L) → ℕ} {π : ((i : ι) → X i) → PadName L → V L}
structure Flats (τ τ' : ((i : ι) → X i) → Place (V L) → V L) (υ : ((i : ι) → X i) → MulCall (V L) → V L)
    (ς : ((i : ι) → X i) → SaltName (V L) → ℕ) (π : ((i : ι) → X i) → PadName L → V L) : Prop where
  (τ : Flat τ) (τ' : Flat τ') (υ : Flat υ) (ς : Flat ς) (π : Flat π)
variable {p u H} (P : Parts L) (hp : p.Ok) (F : Flats τ τ' υ ς π)
local notation "𝐨" t:max z:max => Setup.own p u (τ t) (τ' t) (υ t) (π t) z
local notation "𝐜" z:max => Setup.own p u 0 0 0 0 z
include P hp F
theorem own_tab {z} (hz : Moved p u H z) (t) : 𝐨 t z = tab (𝐜 z) (𝐨 t z) :=
  (((P.fields p u H z hp hz).2 ι X τ τ' π F.τ F.τ' F.π).1 υ F.υ).1 t
theorem family {z} (hz : Moved p u H z) {Q : {ι : Type} → {X : ι → Type} → (Sd L → Prop) → C L → (((i : ι) → X i) → C L) →
    (u w μ₀ μ : ℕ) → Prop} (h : OnFamilies L Q) : Q (Ranged p) (𝐜 z) (fun t => 𝐨 t z) (2 ^ 34) (2 ^ 23) 64 (2 ^ 41) :=
  h ι X _ _ _ _ _ _ _ (((P.fields p u H z hp hz).2 ι X τ τ' π F.τ F.τ' F.π).1 υ F.υ).2 (P.fields p u H z hp hz).1
    (by norm_num) (by norm_num)
theorem mine_rd (x s) (hs : Ranged p s) : Rd (2 ^ 51 - 2 ^ 40) fun t => mine (𝐨 t (p.circuit u H)) x s := by
  have := family P hp F (u := u) (H := H) (.inl rfl) P.mine x s hs
  simp only [← own_tab P hp F (u := u) (H := H) (.inl rfl)] at this
  exact this.mono (by norm_num)
theorem moved_rd (m : Rec L) (y au x) (pid : ℕ) (a : Calc ℕ (V L)) (l b) (hx : Held (Ranged p) x) :
    let act t := (𝐨 t (m.circ u (𝐜 (p.circuit u H)) a.sid y l b)).act .none au x (.arith a)
    Rd (2 ^ 38) act ∧ ∀ s st, a = .toKings s st ∨ a = .showPts s st → Rd 0 act := by
  have hz : Moved p u H (m.circ u (𝐜 (p.circuit u H)) a.sid y l b) := .inr ⟨m, _, _, _, _, _, own_circ .., rfl⟩
  have := family P hp F hz P.others au x pid (.arith a) 0 hx (by simp) rfl
  simp only [← own_tab P hp F hz] at this
  exact ⟨this.1.mono (by norm_num), fun s st e => this.2 s st (e.imp (congrArg _) (congrArg _))⟩
theorem forAct_arith (m : Rec L) (x a t) : forAct p u (τ t) (τ' t) (υ t) (π t) m (𝐨 t (p.circuit u H)) x (.arith a) =
    𝐨 t (m.circ u (𝐜 (p.circuit u H)) a.sid (mine (𝐨 t (p.circuit u H)) x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms)) := by
  have e : m.circ u (𝐨 t (p.circuit u H)) = m.circ u (𝐜 (p.circuit u H)) :=
    (congrArg (m.circ u) (own_tab P hp F (u := u) (H := H) (.inl rfl) t)).trans (tab_circ u m _ _)
  rw [← e]
  rfl
theorem act_rd (m : Rec L) (au x pid b ℓ) (hx : Held (Ranged p) x) (hb : short ℓ (.loc pid b)) :
    Rd (2 ^ 51 - 128 + 2 * ℓ) fun t => (forAct p u (τ t) (τ' t) (υ t) (π t) m (𝐨 t (p.circuit u H)) x b).act (flags L b) au x b := by
  have rest (h : ∀ a, b ≠ .deal a) : Rd (2 ^ 51 - 128 + 2 * ℓ) fun t => (𝐨 t (p.circuit u H)).act (flags L b) au x b := by
    have := (family P hp F (u := u) (H := H) (.inl rfl) P.others au x pid b ℓ hx (by cases b <;> first | exact absurd rfl (h _) | simp) hb).1
    simp only [← own_tab P hp F (u := u) (H := H) (.inl rfl)] at this
    exact this.mono (by omega)
  cases b with
  | deal a =>
    have := family P hp F (u := u) (H := H) (.inl rfl) P.dealing au x a hx
    simp only [← own_tab P hp F (u := u) (H := H) (.inl rfl)] at this
    exact this.mono (by omega)
  | arith a =>
    cases e : x.joinedAt a.sid with
    | none => exact .of_all fun t t' => (calc_dead _ _ au _ a e).trans (calc_dead _ _ au _ a e).symm
    | some y =>
      simp only [forAct_arith P hp F]
      exact (Rd.app (fun t y => (𝐨 t (m.circ u (𝐜 (p.circuit u H)) a.sid y _ _)).act .none au x (.arith a))
        (mine_rd P hp F x a.sid (hx.joined _ _ e)) fun _ => (moved_rd P hp F m _ au x pid a _ _ hx).1).mono (by omega)
  | _ => exact rest (by simp)
theorem own_auth (t) : (𝐨 t (p.circuit u H)).auth = (𝐜 (p.circuit u H)).auth :=
  (congrArg Ctx.auth (own_tab P hp F (u := u) (H := H) (.inl rfl) t)).trans (tab_auth _ _)
theorem play_rd (m : Rec L) (a σ ℓ) (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) (ha : short ℓ a) :
    Rd (2 ^ 51 - 128 + 2 * ℓ) fun t => p.play u H (τ t) (τ' t) (υ t) (π t) m a σ := by
  by_cases hl : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := hl
    simp only [play_act, own_auth P hp F]
    exact Rd.bind₀ fun x hx => (act_rd P hp F m _ x pid b ℓ (hσ x (running_mem hx)) ha).comp (Option.map (σ.add pid x))
  · push Not at hl
    have e (t) : p.play u H (τ t) (τ' t) (υ t) (π t) m a σ = (𝐜 (p.circuit u H)).step .none a σ :=
      (play_other p u H _ _ _ _ m hl σ).trans ((congrArg (Ctx.step · .none a σ) (own_tab P hp F (u := u) (H := H) (.inl rfl) t)).trans
        (tab_other _ _ hl σ))
    exact .of_all fun t t' => (e t).trans (e t').symm
end Gyre.Async.Quantum.Lazy
