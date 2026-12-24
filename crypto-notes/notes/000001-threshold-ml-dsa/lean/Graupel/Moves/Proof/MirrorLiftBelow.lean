import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Moves.Proof.MirrorLiftQuiet
import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Proof.PadWait
/-! # Across resharing: the real game on single attempts, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
open Graupel.Reshare.Moves.Wide (Setting Memory Table' Both Follows table answering marking plain)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z τ α β : Type} {R : Q → Type} {V : Z → Type}

theorem noDraw_parts (g : (z : Z) → V z) {p : Prog Z V α} {f : α → Prog Z V β} (n : NoDraw (p >>= f)) : NoDraw p ∧ NoDraw (f (eval g p)) := by
  induction p with
  | ret a => exact ⟨trivial, n⟩
  | draw d k ih => exact n.elim
  | ask z k ih => exact ⟨fun v => (ih v (n v)).1, (ih _ (n _)).2⟩
/-- A program with no draw at the table g, beside a program whose run under the host H has one result. -/
def exact (g : (z : Z) → V z) (H : (x : Q) → τ → PMF (R x × τ)) : Judge V R where
  W := τ
  J w p p' post := NoDraw p → ∃ b w', lawWith H p' w = .pure (b, w') ∧ post (eval g p) b w'
  ret h _ := ⟨_, _, rfl, h⟩
  bind h k n := by
    obtain ⟨b, w, e, m⟩ := h (noDraw_parts g n).1
    obtain ⟨c, w', e', r⟩ := k _ _ _ m (noDraw_parts g n).2
    exact ⟨c, w', by rw [lawWith_seq, e, PMF.pure_bind, e'], eval_bind g .. ▸ r⟩
  draw _ _ _ _ _ n := n.elim
variable (D : Data L kem)
/-- The real gate at its tables. -/
def gates : Fix Unit Gates.Call.Reply Bool :=
  ⟨Gate.Record × (Gate.Edge → Option Key), .pure ((), .start, fun _ => none), fun x t => fixed (fun z => D.ground (.inl z))
    (Gates.realHost (fun e => call (Sum.inl e)) (fun z => call (Sum.inr z)) x t), fun b t => indB (b && decide (¬ t.1.bad))⟩
abbrev judge := exact D.ground (beside D.tab (gates D).host)
theorem still_tab {T : _ → Prop} (z : Table' L) : (judge D).Still (fun _ => T) 0 (table z) (table z) :=
  fun _ w t _ => ⟨_, w, lawWith_call .., rfl, t⟩
theorem gate_call (x : Gate.Call) (b : Base L) : lawWith (beside D.tab (gates D).host) (call (Sum.inl (Sum.inl x))) (b.gate, b.values) =
    .pure ((eval D.ground (gate x b)).1, (eval D.ground (gate x b)).2.gate, b.values) := by
  have := Still.gateReal (j := exact D.ground (Falls.flat fun z => D.ground (.inl z))) (T := fun _ _ => True) (fun _ _ _ _ => id)
    (value := fun e => (b.values e).elim (call (Sum.inl (Sum.inl e))) pure) (value' := fun e => (b.values e).elim (call (Sum.inl e)) pure)
    (fun e => .elim (fun _ w t _ => ⟨_, w, lawWith_call .., rfl, t⟩) fun _ => .pure (fun _ _ _ _ => id) _)
    (mask := fun z => call (Sum.inl (Sum.inr z))) (mask' := fun z => call (Sum.inr z)) (fun _ _ w t _ => ⟨_, w, lawWith_call .., rfl, t⟩)
    x b.gate 0 () trivial (Falls.Wide.noDraw_gate (fun e => by cases b.values e; exacts [noDraw_call _, trivial]) (fun _ => noDraw_call _) ..)
  obtain ⟨_, ⟨⟩, e, rfl, -⟩ := this
  have e' := congrArg (PMF.map Prod.fst) ((lawWith_flat ..).symm.trans e)
  rw [PMF.map_comp, PMF.pure_map] at e'
  refine (lawWith_call ..).trans ((fixed_map ..).trans ((congrArg _ ((PMF.map_id _).symm.trans e')).trans ((PMF.pure_map ..).trans ?_)))
  rw [gate, eval_map]; rfl
/-- The state of flat holds the states of plain and of the gate. -/
def Spread (r : Deal.Record L) (s : Deal.Stock L) (b : Base L) (W : Wide.Given L) (w : Gate.Record × (Gate.Edge → Option Key)) : Prop :=
  b = ⟨r, s, W, w.1, w.2⟩
theorem flat_follows (P : Setting E) (κ r s) : Follows (judge D) { flat P κ with mark := fun i b => pure (b.s.share i, b) }
    (plain P (κ, s.share)) (fun _ _ => Spread r s) ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  have less {T : Gate.Record × (Gate.Edge → Option Key) → Prop} : ∀ k k' : ℕ, ∀ w, k ≤ k' → T w → T w := fun _ _ _ _ => id
  have read {T} (W : Wide.Given L) (c z) : (judge D).Still (fun _ => T) 0 (W.read c z) (W.read c z) :=
    .elim (still_tab D (.pad c z)) fun _ => .pure less _
  have pad {T} (W : Wide.Given L) (x : Wide.Input E L) (i) : (judge D).Still (fun _ => T) 0 (W.pad P x i) (W.pad P x i) :=
    .among less (read W _) _ _ _
  have look {T} (z : Wide.Place L) : (judge D).Still (fun _ => T) 0 (look z) (table (.place z)) := still_tab D (.place z)
  have up {T} (z) : (judge D).Still (fun _ => T) 0 (up z) (table (.top z)) := still_tab D (.top z)
  have still {α : Type} {v : Wide.View L} {p : Low' L α} {p'} (h : ∀ {T}, (judge D).Still (fun _ => T) 0 p p') :
      Wide.Turns (judge D) (fun _ _ => Spread r s) v 0 (fun b => (·, b) <$> p) fun W => (·, W) <$> p' :=
    fun k b W w u => (judge D).map (h (T := Spread r s b W) k w u) fun _ _ _ e => e
  have gate' (x) (b W w) (u : Spread r s b W w) : (judge D).J w (gate x b) (call (Sum.inl (Sum.inl x))) fun a c w => a.1 = c ∧ Spread r s a.2 W w := by
    cases u; exact fun _ => ⟨_, _, gate_call D x ⟨r, s, W, w.1, w.2⟩, rfl, by rw [gate, eval_map]; rfl⟩
  refine {
    less := fun _ _ _ _ _ _ _ => id, low := le_rfl, low' := le_rfl, up := fun _ _ _ z => up z
    commit := fun _ _ _ st o => still_tab D (.seal (st, o)), coin := fun _ _ _ _ => still (still_tab D _)
    gate := fun _ _ _ _ _ _ _ _ w t _ => ⟨_, w, lawWith_call .., rfl, t⟩
    edge := fun _ c k x i j => ?_, value := fun _ e k b W w u => (judge D).mapR (gate' (.edge e) b W w u) fun _ _ _ e => e
    look := fun _ _ _ z => look z, give := fun _ _ _ _ _ _ _ _ u => (judge D).ret (by cases u; rfl)
    enter := fun _ e y _ b W w u _ => ⟨_, _, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)), by cases u; rfl⟩
    lot := fun _ _ _ _ _ k b W w u => (judge D).bind (look _ k w u) fun _ _ w e => e.1 ▸ (judge D).map (still_tab D _ k w e.2) fun _ _ _ e =>
      ⟨e.1 ▸ rfl, e.2⟩
    fix := fun _ _ y k b W w u => ?_, bare := fun _ _ _ _ _ => still (look _), «unseal» := fun _ _ _ => still (look _)
    test := fun _ _ _ _ k b W w u => (judge D).map (still_tab D _ k w u) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
    settle := fun _ _ _ _ _ _ _ u => (judge D).ret u
    free := fun _ d i a o k b W w u => (judge D).map (gate' (.free d i a o) b W w u) fun _ _ _ e => e.2
    emit := fun _ i z V k b W w u => ?_
    tell := fun _ y k b W w u => ?_, close := fun _ y _ _ k b W w u => ?_, mark := fun _ _ _ _ _ _ u => (judge D).ret ⟨by cases u; rfl, u⟩
    sync := fun _ _ _ _ _ _ _ u => (judge D).ret u, grow := fun _ _ _ _ _ _ => id, frees := rfl }
  · intro n b W w u; have e := u; cases e
    exact (judge D).map (read W c _ n w u) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  all_goals have e := u; cases e
  · refine (judge D).bind (Wide.still_nonce (c := 0) less P look _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (pad W _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (look _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (still_tab D _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; exact (judge D).ret ⟨rfl, u⟩
  · refine (judge D).bind (Still.each0 (T := fun _ => Spread r s ⟨r, s, W, w.1, w.2⟩ W) less
      (fun a => .ite (look ⟨V.t.c, i, z, .wOpener, ⟨V.rid P, a, 0⟩⟩) (.pure less _)) k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; exact (judge D).mapR (gate' _ _ W w u) fun _ _ _ e => e
  · refine (judge D).bind (Wide.still_value (c := 0) P look _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; exact (judge D).map (pad W _ _ k w u) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  · refine (judge D).bind (Wide.still_response (c := 0) (u := 0) less P look up _ _ _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (pad W _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (Wide.still_lock (c := 0) (u := 0) less P look up _ _ _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; refine (judge D).bind (pad W _ _ k w u) ?_
    rintro _ _ w ⟨rfl, u⟩; exact (judge D).ret ⟨rfl, u⟩
variable (G : World E L kem)
/-- The states of the layer and of the gate for a state below front. -/
abbrev spread (s : Memory E L × Base L) : Wide.Floor E L (Wide.Given L) × (gates G.D).σ :=
  ((G.κ, (s.2.r, s.2.s), s.1, s.2.pads), s.2.gate, s.2.values)
theorem answers (x : Both E L) (s : Memory E L × Base L) :
    lawWith (beside G.D.tab (gates G.D).host) (answering G.F.base (fun z => table (.deal z)) plain x (spread G s).1) (spread G s).2 =
      .pure (((G.reply (.inl x) s).1, (spread G (G.reply (.inl x) s).2).1), (spread G (G.reply (.inl x) s).2).2) := by
  obtain ⟨m, r, s, W, γ, v⟩ := s
  rcases x with x | y
  · by_cases c : ∃ i, x = .mark i
    · obtain ⟨i, rfl⟩ := c
      simp only [answering, World.reply, World.ask, Wide.Code.serve]
      split_ifs <;> rfl
    have n i : x ≠ .mark i := fun e => c ⟨i, e⟩
    obtain ⟨⟨a, m', W'⟩, w, e, e1, e2, e3⟩ := (flat_follows G.D G.P G.κ r s).serve (P := G.P) x m 0 ⟨r, s, W, γ, v⟩ W (γ, v) rfl
      (Wide.serve_mark _ _ _ n _ ▸ (quiet_flat ..).serve _ _ _)
    rw [Wide.serve_mark _ _ _ n] at e1 e2 e3
    refine (lawWith_map ..).trans ((congrArg _ e).trans ((PMF.pure_map ..).trans ?_))
    have : marking r x a = r := by cases x <;> first | rfl | exact (n _ rfl).elim
    simp only [World.reply, World.ask, this, e1, e2, show _ = _ from e3]; rfl
  · obtain ⟨_, _, e, rfl, -, rfl⟩ := Deal.serve_judge (j := judge G.D) (I := fun _ w => w = (γ, v)) G.T (fun z => still_tab G.D (.deal z))
      y (r, s) 0 (γ, v) rfl (noDraw_deal _ (fun z => noDraw_call (Sum.inr (Table'.deal z))) _ _)
    exact (lawWith_map ..).trans ((congrArg _ e).trans (PMF.pure_map ..))
end Graupel.Reshare.Moves.Mirror
