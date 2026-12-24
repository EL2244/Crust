import Gyre.Keyed.Quantum.Proof.HideSplit
import Gyre.Keyed.Quantum.Proof.KeptDeal
/-! # One move in the two runs

A move keeps each opened address and each dealer, so a shift that moves something shown goes on doing so. From related
memories a move gives the same reply and related memories, or the shifted run meets a clash or shows a moved value. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog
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
/-- A coupling may assume that both values lie in the supports. -/
theorem Coupled.on_supports {Rel : α → β → Prop} {q : PMF α} {q' : PMF β} (c : Coupled Rel 1 0 q q') :
    Coupled (fun a b => Rel a b ∧ a ∈ q.support ∧ b ∈ q'.support) 1 0 q q' := fun F F' h1 h => by
  rw [mean_congr q (g' := fun a => if a ∈ q.support then F a else 0) fun a ha => (if_pos ha).symm,
    mean_congr q' (g' := fun b => if b ∈ q'.support then F' b else 1) fun b hb => (if_pos hb).symm]
  refine c _ _ (fun a => by split; exacts [h1 a, zero_le]) fun a b r => ?_
  split
  · split
    · exact h a b ⟨r, ‹_›, ‹_›⟩
    · exact h1 a
  · exact zero_le

theorem mem_ite_append {c : Prop} [Decidable c] {a : α} {L L' : List α} (h : a ∈ L) : a ∈ if c then L' ++ L else L := by
  split
  exacts [List.mem_append_right _ h, h]

/-! ## What a move keeps -/
/-- Opened addresses stay opened, and an address with a dealer keeps one. -/
def Keeps (m m' : Mem p π) : Prop :=
  m.opened ⊆ m'.opened ∧ ∀ sid i x, Dealer m.state sid i x → ∃ y, Dealer m'.state sid i y
theorem Keeps.refl (m : Mem p π) : Keeps m m := ⟨fun _ => id, fun _ _ x h => ⟨x, h⟩⟩
theorem Keeps.live {δ : Shift p} {m m' : Mem p π} (k : Keeps m m') (h : δ.Live m') : δ.Live m :=
  ⟨fun a l s => ⟨(h.1 a l s).1, fun o => (h.1 a l s).2.1 (k.1 o), fun hl => ⟨((h.1 a l s).2.2 hl).1, fun x hx e b =>
    let ⟨y, hy⟩ := k.2 a.1 a.2 x ⟨hx, e, b⟩; ((h.1 a l s).2.2 hl).2 y hy.1 hy.2.1 hy.2.2⟩⟩, h.2⟩
theorem Shift.live_mem (δ : Shift p) (m : Mem p π) : δ.Live (δ.mem m) ↔ δ.Live m := by
  simp only [Shift.Live, Shift.mem, List.forall_mem_map, Shift.proc_party, Shift.proc_batch]
theorem Shift.Live.quiet {δ : Shift p} {m : Mem p π} (h : δ.Live m) : δ.Quiet m := fun a l s ⟨⟨x, hx, e, b⟩, o⟩ =>
  o.elim (fun hl => ((h.1 a l s).2.2 hl).2 x hx e b) (h.1 a l s).2.1

variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes}
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) {m : Mem p π} {l : Log p π}
theorem hide_move_deal {c n x} (hr : m.state.record = some c) (hx : m.state.procs[n]? = some x) (M a o) :
    moveAt 1 z ω enc mat Γ H E (.deal n M a o) m l = dealAt 1 z ω enc c n x M a o m l := by
  unfold moveAt; simp only [Move.proc, hr, hx]
/-- The memory after a move that is no dealing. -/
def after (mv : Move p π) (m : Mem p π) (y : (Sent p π × State p π) × Book p.N π × Log p π) : Sent p π × Mem p π × Log p π :=
  (y.1.1, { m with
    state := y.1.2, book := y.2.1
    opened := if mv matches .disclose .. ∧ y.1.1.keys ≠ [] then
      (m.state.procs[mv.proc]?.bind fun x => x.batch.map (·.sid, x.party)).toList ++ m.opened else m.opened }, y.2.2)
theorem hide_move_other {mv : Move p π} (hd : ∀ n M a o, mv = .deal n M a o → m.state.record = none ∨ m.state.procs[n]? = none) :
    onT T (moveAt 1 z ω enc mat Γ H E mv m l) =
      after mv m <$> walk T z (nth ω.2) ((1 : Stage) = 3) m (drive enc mat Γ H E z.public mv m.state) m.book l := by
  unfold moveAt
  split
  · rename_i hr hx
    rcases hd _ _ _ _ rfl with h | h
    · rw [h] at hr; cases hr
    · exact absurd (h.symm.trans hx) (by simp)
  · rw [onT_map, if_pos (by decide), onT_inside, Functor.map_map]; rfl
theorem move_keeps (S : Sound T z (nth ω.2) ((1 : Stage) = 3) enc m l) (he : Function.Injective enc) (hν : Apart p (nth ω.2))
    (mv : Move p π) : Leaves (fun y => Clash y.2.2 ∨ Keeps m y.2.1) (onT T (moveAt 1 z ω enc mat Γ H E mv m l)) := by
  by_cases hd : ∀ n M a o, mv = .deal n M a o → m.state.record = none ∨ m.state.procs[n]? = none
  · rw [hide_move_other mat Γ H E hd]
    refine Late.leaves_seq (w_drive S he hν mat Γ H E mv hd) fun y h => h.imp id fun h => ⟨fun a ha => ?_, fun sid i x hx => ?_⟩
    · exact mem_ite_append ha
    · exact (h.1.dealer hx).imp fun _ => And.left
  simp only [not_forall, not_or] at hd
  obtain ⟨n, M, a, o, rfl, hr, hx⟩ := hd
  obtain ⟨c, hr⟩ := Option.ne_none_iff_exists'.1 hr
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  rw [hide_move_deal mat Γ H E hr hx]
  obtain ⟨l₁, e₁, -⟩ := gives_checkList (T := T) (z := z) (ν := nth ω.2) (inlaid := (1 : Stage) = 3) (m := m) (b := m.book) enc c
    (S.procs n x hx).honest.1 M a o l
  unfold dealAt
  rw [onT_bind, onT_inside, e₁]
  by_cases ok : listV T z enc m.book c x M a o
  swap
  · rw [if_neg ok]; exact .inr (.refl m)
  rw [if_pos ok]
  intro u
  show Leaves _ (onT T (inside z _ _ _ (logged _ l₁) >>= _))
  rw [onT_bind]
  refine Late.leaves_seq (leaves_all (P := fun _ => True) _ fun _ => trivial) fun ⟨⟨⟨_, y⟩, _⟩, _⟩ _ => .inr ⟨fun _ => id, fun sid i w hw => ?_⟩
  rcases mem_set_of (y := y) hx hw.1 with ⟨rfl, -⟩ | h
  · have := hw.2.2; rw [ok.1.1] at this; cases this
  · exact ⟨w, h, hw.2⟩

/-! ## A move in the two runs -/
theorem after_shift (δ : Shift p) (mv : Move p π) (m : Mem p π) (o : Sent p π) (s : State p π) (w : Book p.N π × Log p π) :
    (after mv (δ.mem m) ((o, δ.state s), w)).2.1 = δ.mem (after mv m ((o, s), w)).2.1 := by
  have e : ((δ.mem m).state.procs[mv.proc]?.bind fun x => x.batch.map (·.sid, x.party)) =
      m.state.procs[mv.proc]?.bind fun x => x.batch.map (·.sid, x.party) := by
    rw [Shift.mem_state, Shift.state_get]
    cases m.state.procs[mv.proc]? <;> simp
  simp only [after, e]
  rfl
theorem move_coupled (hd : DriveSim) (hl : DealSim) (δ : Shift p) (z₀ : Seeds p.N π) (u : Party p → Party p → Key)
    (he : Function.Injective enc) (S : Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l) (hL : δ.Live m) (mv : Move p π) :
    Coupled (fun y' y => (y'.1 = y.1 ∧ y'.2.1 = δ.mem y.2.1 ∧ y'.2.2 = y.2.2) ∨ Clash y'.2.2 ∨ ¬ δ.Live y'.2.1) 1 0
      (fixed (δ.table z₀ T) (moveAt 1 (withU z₀ (δ.uni u)) ω enc mat Γ H E mv (δ.mem m) l))
      (fixed T (moveAt 1 (withU z₀ u) ω enc mat Γ H E mv m l)) := by
  by_cases hm : ∀ n M a o, mv = .deal n M a o → m.state.record = none ∨ m.state.procs[n]? = none
  · have hm' : ∀ n M a o, mv = .deal n M a o → (δ.mem m).state.record = none ∨ (δ.mem m).state.procs[n]? = none := fun n M a o e =>
      (hm n M a o e).imp id fun h => by rw [Shift.mem_state, Shift.state_get, h]; rfl
    rw [fixed_eq_lawE, fixed_eq_lawE, hide_move_other mat Γ H E hm', hide_move_other mat Γ H E hm]
    simp only [lawE, fixed_map]
    refine Coupled.map ((hd p π δ z₀ T u ω enc mat Γ H E m l mv he S hL hm m.book l ⟨rfl, List.suffix_refl _⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨o', s'⟩, w'⟩ ⟨⟨o, s⟩, w⟩ (⟨⟨e₁, h⟩, e₂⟩ | h)
    · dsimp only at e₁ e₂ h
      subst e₁ e₂
      rcases h with rfl | ⟨⟨n, τ, rfl⟩, hk, x, b, hx, hb, k, hne⟩
      · exact .inl ⟨rfl, after_shift .., rfl⟩
      · refine .inr (.inr fun h => (h.1 (b.sid, x.party) k (.inl hne)).2.1 ?_)
        rw [after_shift]
        show _ ∈ ite _ _ _
        rw [if_pos ⟨rfl, hk⟩, hx]
        simp [hb]
    · exact .inr (.inl h.1)
  simp only [not_forall, not_or] at hm
  obtain ⟨n, M, a, o, rfl, hr, hx⟩ := hm
  obtain ⟨c, hr⟩ := Option.ne_none_iff_exists'.1 hr
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  rw [hide_move_deal mat Γ H E hr hx, hide_move_deal (m := δ.mem m) (x := δ.proc x) mat Γ H E hr
    (by rw [Shift.mem_state, Shift.state_get, hx]; rfl)]
  exact (hl p π δ z₀ T u ω enc m l c n x M a o he S hL hr hx).mono
    (fun _ _ h => h.imp id fun h => h.imp And.left And.left) le_rfl le_rfl
end Gyre.Keyed.Typed.Lifted
