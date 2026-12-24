import Gyre.Records.Quantum.Proof.HideSplit
import Gyre.Records.Quantum.Proof.ShiftClaims
/-! # One move in the two runs

A move keeps each address that has dealt or opened, so a shift that moves something shown goes on doing so. From related
memories a move gives the same reply and related memories, or the run meets a clash or a touch, or shows a moved value. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-! ## Tools -/
theorem fixed_eq_lawE (T : Table p π) (c : Tabs p π α) : fixed T c = lawE (onT T c) := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih _
theorem support_of_onT {T : Table p π} {c : Tabs p π α} {P : α → Prop} (h : Leaves P (onT T c)) {a} (ha : a ∈ (fixed T c).support) : P a :=
  leaves_support _ _ h a (fixed_eq_lawE T c ▸ ha)
theorem fixed_evalT [Inhabited α] (T : Table p π) {c : Tabs p π α} (h : NoDraw c) : fixed T c = PMF.pure (evalT T c) := by
  rw [fixed_eq_lawE, onT_noDraw T h]; rfl
/-- A coupling may assume that the first value lies in the support. -/
theorem Coupled.on_support {Rel : α → β → Prop} {q : PMF α} {q' : PMF β} (c : Coupled Rel 1 0 q q') :
    Coupled (fun a b => Rel a b ∧ a ∈ q.support) 1 0 q q' := fun F F' h1 h => by
  rw [mean_congr q (g' := fun a => if a ∈ q.support then F a else 0) fun a ha => (if_pos ha).symm]
  refine c _ _ (fun a => by split; exacts [h1 a, zero_le]) fun a b r => ?_
  split
  exacts [h a b ⟨r, ‹_›⟩, zero_le]
/-- A coupling with no factor and no error holds in both directions. -/
theorem Coupled.turn {Rel : α → β → Prop} {q : PMF α} {q' : PMF β} (c : Coupled Rel 1 0 q q') :
    Coupled (fun b a => Rel a b) 1 0 q' q := fun F F' h1 h => by
  have rest {γ : Type} (r : PMF γ) (X : γ → ℝ≥0∞) (hX : ∀ a, X a ≤ 1) : mean r (fun a => 1 - X a) + mean r X = 1 := by
    rw [← mean_add]
    exact (congrArg _ (funext fun a => tsub_add_cancel_of_le (hX a))).trans (mean_const r 1)
  have k := c (fun a => 1 - min 1 (F' a)) (fun b => 1 - F b) (fun _ => tsub_le_self) fun a b r =>
    tsub_le_tsub_left (le_min (h1 b) (h b a r)) 1
  rw [one_mul, add_zero] at k ⊢
  have e := (rest q' F h1).trans (rest q (fun a => min 1 (F' a)) fun _ => min_le_left ..).symm
  have fin : mean q' (fun b => 1 - F b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => tsub_le_self)
  refine le_trans ((ENNReal.add_le_add_iff_left fin).1 (e.le.trans (add_le_add_left k _))) (mean_mono _ fun a _ => min_le_right ..)

/-! ## What a move keeps -/
/-- Addresses that have dealt or opened stay so. -/
def Keeps (m m' : Mem p π) : Prop := m.dealt ⊆ m'.dealt ∧ m.opened ⊆ m'.opened
theorem Keeps.refl (m : Mem p π) : Keeps m m := ⟨fun _ => id, fun _ => id⟩
theorem Keeps.live {δ : Shift p π} {m m' : Mem p π} (k : Keeps m m') (h : δ.Live m') : δ.Live m :=
  ⟨fun a l s ⟨x, hx, e, o⟩ => h.1 a l s ⟨x, k.1 hx, e, o.imp id fun o => k.2 o⟩, fun e he => h.2.1 e (k.1 he),
    fun a s ⟨x, hx, e⟩ => h.2.2 a s ⟨x, k.1 hx, e⟩⟩

variable {T : Table p π} {g : Stage} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes}
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) {m : Mem p π} {l : Log p π}
theorem hide_noted (z : Seeds p.N π) (m : Mem p π) (mv : Move p π) : ∃ v, noted z Γ H E m mv = { m with gifts := v } := by
  unfold noted
  repeat' split
  all_goals exact ⟨_, rfl⟩
/-- The memory after a move that is no dealing, where `x` is the process that moves. -/
def after (mv : Move p π) (x : Option (Proc p π)) (m : Mem p π) (y : (Sent p π × State p π) × Book p.N π × Log p π) :
    Sent p π × Mem p π × Log p π :=
  (y.1.1, { m with
    state := y.1.2, book := y.2.1
    opened := if mv matches .disclose .. ∧ y.1.1.keys ≠ [] then (x.bind fun x => x.batch.map (·.sid, x.num x.party)).toList ++ m.opened
      else m.opened }, y.2.2)
theorem after_shift (δ : Shift p π) (mv : Move p π) (x : Option (Proc p π)) (m : Mem p π) (o : Sent p π) (s : State p π)
    (w : Book p.N π × Log p π) : (after mv (x.map δ.proc) (δ.mem m) ((o, δ.state s), w)).2.1 = δ.mem (after mv x m ((o, s), w)).2.1 := by
  have e : ((x.map δ.proc).bind fun x => x.batch.map (·.sid, x.num x.party)) = x.bind fun x => x.batch.map (·.sid, x.num x.party) := by
    cases x <;> simp
  simp only [after, e]
  rfl
variable [Inhabited π.kem.EK]
theorem hide_move_deal {n x} (hx : m.state.procs[n]? = some x) (M a o) :
    moveAt g z ω enc mat Γ H E (.deal n M a o) m l = dealAt g z ω enc n x M a o m l := by
  unfold moveAt; simp only [Move.proc, hx]
theorem hide_move_other {mv : Move p π} (hd : ∀ n M a o, mv = .deal n M a o → m.state.procs[n]? = none) :
    onT T (moveAt 1 z ω enc mat Γ H E mv m l) = after mv m.state.procs[mv.proc]? (noted z Γ H E m mv) <$>
      walk T z (nth ω.2) ((1 : Stage) = 3) (noted z Γ H E m mv) (drive enc mat Γ H E z.public mv m.state) m.book l := by
  obtain ⟨v, e⟩ := hide_noted Γ H E z m mv
  unfold moveAt
  split
  · rename_i hx
    exact absurd ((hd _ _ _ _ rfl).symm.trans hx) (by simp)
  · dsimp only
    rw [e]
    unfold onT
    rw [via_map, if_pos (by decide)]
    refine (congrArg (_ <$> ·) (onT_inside ..)).trans ?_
    rw [Functor.map_map]; rfl
theorem move_keeps (mv : Move p π) : Leaves (fun y => Keeps m y.2.1) (moveAt g z ω enc mat Γ H E mv m l) := by
  obtain ⟨v, e⟩ := hide_noted Γ H E z m mv
  unfold moveAt
  split
  · unfold dealAt
    refine leaves_bind _ _ (leaves_all _ fun ⟨⟨y, l₁⟩, b⟩ => ?_)
    rcases y with _ | ⟨sid, links⟩
    · exact Keeps.refl m
    exact leaves_bind _ _ (leaves_all _ fun k => leaves_bind _ _ (leaves_all _ fun u => leaves_bind _ _ (leaves_all _
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => ⟨List.subset_cons_self .., fun _ => id⟩)))
  · dsimp only
    rw [e]
    refine leaves_map _ _ (leaves_all _ fun y => ⟨fun _ => id, fun a ha => ?_⟩)
    exact (ite_eq_or_eq ..).elim (fun e => e.symm ▸ List.mem_append_right _ ha) fun e => e.symm ▸ ha

/-! ## A move in the two runs -/
theorem move_coupled (hd : DriveSim) (hl : DealSim) (δ : Shift p π) (z₀ : Seeds p.N π) (u : LinkKeys π) (fair : Fair p π enc) (hz : Apart z₀)
    (S : Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l) (hL : δ.Live m) (mv : Move p π) :
    Coupled (fun y' y => (y'.1 = y.1 ∧ y'.2.1 = δ.mem y.2.1 ∧ y'.2.2 = y.2.2) ∨ Clash y.2.2 ∨ Touch (withU z₀ u) y.2.1.book ∨
      ¬ δ.Live y.2.1) 1 0
      (fixed ((δ.table z₀ T).blind (Linked z₀ m mv)) (moveAt 1 (withU z₀ (δ.uni u)) ω enc mat Γ H E mv (δ.mem m) l))
      (fixed T (moveAt 1 (withU z₀ u) ω enc mat Γ H E mv m l)) := by
  by_cases hm : ∀ n M a o, mv = .deal n M a o → m.state.procs[n]? = none
  · have hm' : ∀ n M a o, mv = .deal n M a o → (δ.mem m).state.procs[n]? = none := fun n M a o e => by
      rw [Shift.mem_state, Shift.state_get, hm n M a o e]; rfl
    have en : noted (withU z₀ (δ.uni u)) Γ H E (δ.mem m) mv = δ.mem (noted (withU z₀ u) Γ H E m mv) := Shift.noted_mem ..
    rw [fixed_eq_lawE, fixed_eq_lawE, hide_move_other mat Γ H E hm', hide_move_other mat Γ H E hm, en,
      Shift.mem_state, Shift.state_get]
    simp only [lawE, fixed_map]
    obtain ⟨v, e⟩ := hide_noted Γ H E (withU z₀ u) m mv
    rw [e]
    refine Coupled.map ((hd p π δ z₀ T u ω enc mat Γ H E m { m with gifts := v } (δ.mem { m with gifts := v }) l mv fair hz S hL rfl rfl hm
      m.book l ⟨rfl, List.suffix_refl _⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨o', s'⟩, w'⟩ ⟨⟨o, s⟩, w⟩ (⟨⟨e₁, h⟩, e₂⟩ | h)
    · dsimp only at e₁ e₂ h
      subst e₁ e₂
      rcases h with rfl | ⟨⟨n, τ, rfl⟩, hk, x, b, hx, hb, k, hne⟩
      · exact .inl ⟨rfl, after_shift .., rfl⟩
      · refine .inr (.inr (.inr fun h => h.1 (b.sid, x.num x.party) k (.inl hne)
          ⟨_, (S.procs _ x hx).address b hb, rfl, .inr ?_⟩))
        show _ ∈ ite _ _ _
        rw [if_pos ⟨rfl, hk⟩, hx]
        simp [hb]
    · exact .inr (h.imp id .inl)
  simp only [not_forall] at hm
  obtain ⟨n, M, a, o, rfl, hx⟩ := hm
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  rw [hide_move_deal mat Γ H E hx, hide_move_deal (m := δ.mem m) (x := δ.proc x) mat Γ H E
    (by rw [Shift.mem_state, Shift.state_get, hx]; rfl)]
  exact hl p π δ z₀ T u ω enc m l n x M a o fair hz S hL hx
end Gyre.Records.Typed.Lifted
