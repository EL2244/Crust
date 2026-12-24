import Graupel.Adaptive.Keys.Proof.LiftBelow
import Graupel.Moves.Proof.MirrorLiftBelow
/-! # Across resharing: both games at fixed tables, after the change -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory Table' Both table)
open Graupel.Adaptive.After (staged rest lawWith_widen)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal

/-! ## Three stages, with states that have lost before the change -/
section
variable {I I' I'' Q Q' Q'' α α' α'' C D Z Z' σ σ' τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (After.Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
  (M : Fix I' R' α') (g : (z : Z) → V z)
  {ν' : (z : Z') → PMF (V' z)} {host' : (x : Q) → σ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × σ')}
  {last' : α → σ' → Prog (Q'' ⊕ Z') (Two R'' V') α''} {lost' : α''} {first' : I'' → Prog (Q'' ⊕ Z') (Two R'' V') (I × τ')}
  {early' : (x : Q) → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × τ')} {choose' : C → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (After.Bodies × τ')}
  {move' : D → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (Bool × σ')} (M' : Fix I'' R'' α'') (g' : (z : Z') → V' z)
/-- One move before the change. Post relates the states after a change that passes. -/
theorem staged_step (Pre : Bool → τ → τ' → M.σ × M'.σ → Prop) (Dead : τ → Prop) (Post : σ → σ' → M.σ × M'.σ → Prop)
    (e : ∀ b x t t' w, Pre b t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (early x t) (early' x t')
      fun a a' w => Dead a.2 ∨ a.1 = a'.1 ∧ Pre b a.2 a'.2 w)
    (c : ∀ y t t' w, Pre false t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (choose y t) (choose' y t')
      fun a a' w => a.1 = a'.1 ∧ Pre true a.2 a'.2 w)
    (m : ∀ d t t' w, Pre true t t' w → (simJudge (beside g M.host) (beside g' M'.host)).J w (move d t) (move' d t')
      fun a a' w => a.1 → a'.1 ∧ Post a.2 a'.2 w)
    (x) {b t t' u u'} (h : Pre b t t' (u, u')) (φ : After.Staged R D C x × (Bool × τ ⊕ Bool × σ) × M.σ → ℝ≥0∞)
    (φ' : After.Staged R D C x × (Bool × τ' ⊕ Bool × σ') × M'.σ → ℝ≥0∞)
    (dead : ∀ r b t u, Dead t → φ (r, .inl (b, t), u) = 0) (fail : ∀ r s u, φ (r, .inr (false, s), u) = 0)
    (pre : ∀ r b t t' u u', Pre b t t' (u, u') → φ (r, .inl (b, t), u) ≤ φ' (r, .inl (b, t'), u'))
    (post : ∀ r s s' u u', Post s s' (u, u') → φ (r, .inr (true, s), u) ≤ φ' (r, .inr (true, s'), u')) :
    avg ((M.under (staged ν host last lost first early choose move) g).host x (.inl (b, t), u)) φ ≤
      avg ((M'.under (staged ν' host' last' lost' first' early' choose' move') g').host x (.inl (b, t'), u')) φ' := by
  let L := staged ν host last lost first early choose move; let L' := staged ν' host' last' lost' first' early' choose' move'
  refine (Up.avg_under M L g ..).trans_le (le_of_le_of_eq ?_ (Up.avg_under M' L' g' ..).symm)
  have same : ∀ {r}, φ (r, .inl (b, t), u) ≤ φ' (r, .inl (b, t'), u') := pre _ b t t' u u' h
  let j := simJudge (beside g M.host) (beside g' M'.host)
  rcases x with (x | d) | y
  · refine j.map (e b x t t' _ h) (post := fun a a' w => φ (a.1, a.2, w.1) ≤ φ' (a'.1, a'.2, w.2)) (fun a a' w r => ?_) _ _ fun _ _ l => l
    rcases r with r | r
    · exact (dead _ b _ _ r).trans_le zero_le
    · rw [← r.1]; exact pre _ _ _ _ _ _ r.2
  · cases b
    · exact (val_ret ..).trans_le (same.trans_eq (Eq.symm (val_ret ..)))
    refine j.map (m d t t' _ h) (post := fun a a' w => φ (a.1, a.2, w.1) ≤ φ' (a'.1, a'.2, w.2)) ?_ _ _ fun _ _ l => l
    rintro ⟨_ | _, s⟩ ⟨b', s'⟩ w r
    · exact (fail ..).trans_le zero_le
    · obtain ⟨rfl, l⟩ := r rfl; exact post _ _ _ _ _ l
  · cases b
    swap; · exact (val_ret ..).trans_le (same.trans_eq (Eq.symm (val_ret ..)))
    refine j.map (c y t t' _ h) (post := fun a a' w => φ (a.1, a.2, w.1) ≤ φ' (a'.1, a'.2, w.2)) (fun a a' w r => ?_) _ _ fun _ _ l => l
    rw [← r.1]; exact pre _ _ _ _ _ _ r.2
end
variable {E : Evaluator} {L : Line} {kem : Kem} (S : Source) (F : Prims E L kem.CT) (rel : Bool) (D : Data L kem)

/-! ## The left game -/
/-- The hidden stores at their tables. -/
def shelves : Fix (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) Bool :=
  ⟨Shelf L kem, (fixed (fun e : Empty => e.elim) (rings L kem)).map fun k => (k.1, .first k.1 k.2, []),
    fun x s => .pure (shelf F D.spot x s), fun b s => indB (decide (b ∧ Clean s.2))⟩
theorem beside_shelves : beside D.oracles (shelves F D).host = fun y t => .pure (beneath F D.spot D.oracles y t) := by
  funext y t; cases y <;> rfl
variable (G : World E L kem)
theorem left_le (p) (s : Left G.F) : rest (beside G.D.oracles (shelves G.F G.D).host) (shelves G.F G.D).fin (playing G.F Tamper.Release.Opens)
    (fun f g => (verdict G.F G.rel f g).via fun z => call (Sum.inr z)) p s.g (s.v, s.l) ≤ val (left G.F G.D.spot G.D.oracles) G.leftEnd p s := by
  refine val_le_rel (fun a (b : Left G.F) => a = (b.g, b.v, b.l)) ?_ ?_ p _ _ rfl
  · rintro f _ s rfl
    refine ((congrArg (avg · _) (lawWith_side ..)).trans (avg_map ..)).trans_le ?_
    unfold World.leftEnd; split_ifs with c
    · exact (avg_le_avg fun b _ => indB_le (by simp; tauto)).trans_eq (avg_true _)
    · exact (avg_le_avg fun b _ => indB_le (b := false) (by simp [c])).trans_eq (avg_const ..)
  · rintro x _ s H H' rfl u
    refine (avg_map ..).trans_le (le_of_le_of_eq ?_ (avg_map ..).symm)
    rw [beside_shelves]
    exact avg_le_avg fun r _ => u _ _ _ rfl
/-- Committee 0 has reached its threshold. -/
def Unfit (w : Log (scheme F)) : Prop := L.t 0 ≤ #{j | w.Corrupt (0, j)}
theorem Unfit.mono {w w' : Log (scheme F)} (h : Unfit F w) (s : w.events ⊆ w'.events) : Unfit F w' :=
  h.trans (card_le_card fun _ u => mem_filter.2 ⟨mem_univ _, s (mem_filter.1 u).2⟩)
/-- The log at any stage. -/
def logOf : Bool × Waiting F ⊕ Bool × Players F → Log (scheme F) := Sum.elim (·.2.log) (·.2.log)
/-- The players over these stores. -/
abbrev lower := (shelves F D).under (checked F S rel) D.oracles
/-- Committee 0 has reached its threshold, or the change did not pass. -/
def Gone (s : Bool × Waiting F ⊕ Bool × Players F) : Prop := Unfit F (logOf F s) ∨ ∃ g, s = .inr (false, g)
theorem gone_stays (x s) (h : Gone F s.1) : ∀ r ∈ ((lower S F rel D).host x s).support, Gone F r.2.1 := fun r m => by
  obtain ⟨s, u⟩ := s
  obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases h with h | ⟨g, rfl⟩
  swap
  · refine .inr (After.Mirror.leaves_law (P := fun r : _ × (Bool × Waiting F ⊕ Bool × Players F) => ∃ g, r.2 = .inr (false, g)) ?_ _ _ m')
    rcases x with (x | d) | c
    exacts [leaves_map _ fun _ => ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  refine .inl (After.Mirror.leaves_law (P := fun r : _ × (Bool × Waiting F ⊕ Bool × Players F) => Unfit F (logOf F r.2)) ?_ _ _ m')
  have add {w : Log (scheme F)} (h : Unfit F w) (e) : Unfit F (w.add e) := h.mono F (List.subset_cons_self ..)
  rcases x with (x | d) | c <;> rcases s with ⟨b, t⟩ | ⟨b, g⟩
  · refine Falls.Mirror.leaves_fmap (P := fun r => Unfit F r.2.log) ?_ fun _ => id
    cases x <;> simp only [waiting]
    exacts [leaves_map _ fun _ => h, h, by split_ifs; exacts [h, leaves_map _ fun _ => add h _], h]
  · refine Falls.Mirror.leaves_fmap (P := fun r => Unfit F r.2.log) ?_ fun _ => id
    cases x <;> simp only [playing]
    · exact leaves_map _ fun _ => h
    · split_ifs; exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => add h _, h]
    · split_ifs; exacts [h, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => add h _]
    · exact h
  · cases b; exacts [h, fun _ => h]
  · exact h
  · cases b; exacts [fun _ => h, h]
  · exact h
theorem gone_lost (f s) (h : Gone F s.1) : (lower S F rel D).fin f s = 0 := by
  obtain ⟨s, u⟩ := s
  refine le_antisymm ((avg_le_avg fun r m => ?_).trans_eq (avg_const _ 0)) zero_le
  have : r.1 = false := by
    refine After.Mirror.leaves_law (P := (· = false)) ?_ _ _ m
    rcases s with _ | ⟨_ | _, g⟩
    any_goals exact rfl
    simp only [checked, players, staged, verdict, Common.via_bind, Common.via_pure]
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      decide_eq_false fun c => (c.2.1 0 (.inl rfl)).not_ge (h.resolve_right nofun)
  simp [shelves, this, indB]

/-! ## The right game -/
abbrev floor := (gates D).under (Wide.gated L S F.base rel) D.tab
/-- The layer front over this game. -/
abbrev upper := (floor S F rel D).under (front F S) D.side
def late (b : Bool) (s : Memory E L × Base L) : (floor S G.F G.rel G.D).σ := (.inr (b, (spread G s).1), (spread G s).2)
theorem floor_late (b x s) : (floor S G.F G.rel G.D).host (.inl (.inl x)) (late S G b s) =
    (PMF.pure (G.reply (.inl x) s)).map fun r => (r.1, late S G b r.2) := by
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans ((congrArg _ (answers G x s)).trans (PMF.pure_map ..)))).trans ?_
  rw [PMF.pure_map, PMF.pure_map]; rfl
theorem end_le (o) (s : Memory E L × Base L) : (if ¬ s.1.bad ∧ (∀ c, ¬ (s.1.book c).bad) ∧ ¬ s.2.gate.bad then
    fixed G.D.ground (Up.forges G.κ.table up o (if G.rel then s.1.freed else s.1.mus)) true else 0) ≤
    (floor S G.F G.rel G.D).fin o (late S G true s) := by
  by_cases c : ¬ s.1.bad ∧ (∀ c, ¬ (s.1.book c).bad) ∧ ¬ s.2.gate.bad
  swap; · rw [if_neg c]; exact zero_le
  rw [if_pos c]
  let j := simJudge (Falls.flat G.D.ground) (beside G.D.tab (gates G.D).host)
  have u (b : Bool) (h : b = true) := j.mapR (Judge.Still.forges (j := j) (T := fun _ w => w.2 = (s.2.gate, s.2.values)) (c := 0) (up := up)
    (up' := fun z => table (.top z)) (fun _ _ _ _ => id) (fun z => still_pure (G.D.top z) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    G.κ.table o (if G.rel then s.1.freed else s.1.mus) 0 ((), s.2.gate, s.2.values) rfl) (f := (· && b))
    (post := fun a a' w => a = a' ∧ w.2 = (s.2.gate, s.2.values)) (fun _ _ _ e => ⟨by rw [h, Bool.and_true]; exact e.1, e.2⟩)
    (fun a => indB a.1) (fun a => (gates G.D).fin a.1 a.2) fun a b e => indB_le (by
      rw [show b.2 = _ from e.2, ← show a.1 = b.1 from e.1]; simpa using fun a => ⟨a, by simpa using c.2.2⟩)
  simp only [lawWith_flat G.D.ground, avg_map] at u
  exact (avg_true _).symm.trans_le (u _ (@decide_eq_true _ (_) ⟨c.1, c.2.1, trivial⟩))
theorem right_le (p) (t : G.Right) : val G.right G.rightEnd p t ≤
    rest (beside G.D.side (floor S G.F G.rel G.D).host) (floor S G.F G.rel G.D).fin (fun x g => (fronting G.F id x g).via After.widen)
      (fun f g => pure (if weight f.2.h ≤ 55 ∧ Fit g.log then some f else none)) p t.h (late S G true (t.m, t.b)) := by
  refine val_le_rel (fun (a : G.Right) b => b = (a.h, late S G true (a.m, a.b))) ?_ ?_ p _ _ rfl
  · rintro f t _ rfl
    refine le_of_le_of_eq ?_ (Eq.symm (val_ret ..))
    rw [World.rightEnd]; dsimp only
    generalize (if weight f.2.h ≤ 55 ∧ Fit t.h.log then some f else none : Sign.Output) = o
    exact end_le S G o (t.m, t.b)
  · rintro x t _ H H' rfl u
    have e : beside G.D.side (fun x s => PMF.pure (G.reply (.inl x) s)) = fun y s => .pure (G.reply y s) := by funext y t; cases y <;> rfl
    rw [World.right, avg_map, avg_map, lawWith_widen _ (floor_late S G true), avg_map, e]
    exact avg_le_avg fun r _ => u _ _ _ rfl
end Graupel.Reshare.Moves.Mirror
