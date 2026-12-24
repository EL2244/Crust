import Ml87.Glaze.Game.Proof.Untested.RelayFrame
-- A copy of `Glaze.Game.Proof.Untested.RelayMoves` at the constants of ML-DSA-87.
/-! # The moves of the network on one pool -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Relay
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {κ : Duties} (P : Probe Γ) {Q α β : Type} {R : Q → Type}

/-- An input for a pool of one block. -/
def OneBlock : In Γ → Prop | .join _ _ B => B = 1 | .answer _ b => b = 0 | _ => True
/-- The moves on the pool `id`. -/
def Names (id : B32) : Move (κ.scheme Γ) → Prop
  | .oracle _ => True
  | .step i run x => i = P.i ∧ run = 0 ∧ ∃ y, x = .inr y ∧ inPool y = id ∧ OneBlock y
  | .corrupt _ => False
  | .ideal c x => (∀ l ∈ c, l ∈ P.C) ∧ x.pool = id

section Options
variable {ok : Q → Prop}
theorem o_seq {m : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Only ok m.run) (h' : ∀ a, Only ok (f a).run) :
    Only ok (m >>= f).run := by rw [run_bind]; exact only_bind h fun | none => trivial | some a => h' a
theorem o_map {m : OptionT (Prog Q R) α} (f : α → β) (h : Only ok m.run) : Only ok (f <$> m).run := by
  rw [← bind_pure_comp]; exact o_seq h fun _ => trivial
theorem o_each {n} {f : Fin n → OptionT (Prog Q R) α} (h : ∀ i, Only ok (f i).run) : Only ok (each n f).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact o_seq (h 0) fun _ => o_seq (ih fun i => h i.succ) fun _ => trivial
theorem o_members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → OptionT (Prog Q R) α} (h : ∀ l ∈ S, Only ok (f l).run) :
    Only ok (forMembers S d f).run := o_each fun l => by split_ifs with e; exacts [h l e, trivial]
theorem o_get (o : Option α) : Only ok (o.getM : OptionT (Prog Q R) α).run := by cases o <;> trivial
end Options
variable {P} {id : B32}
theorem o_move {ok : Move (κ.scheme Γ) → Prop} {x} (h : ok x) (read : x.Reply → Option α) : Only ok (Probe.move x read).run :=
  only_map _ ⟨h, fun _ => trivial⟩
theorem o_step (x : In Γ) (e : inPool x = id) (one : OneBlock x) (read : Said Γ → Option α) :
    Only (Names (κ := κ) P id) (P.step x read).run := o_move (x := .step P.i 0 (.inr x)) ⟨rfl, rfl, x, rfl, e, one⟩ _
theorem o_desk {l} (hl : l ∈ P.C) (x : Ask Γ) (e : x.pool = id) : Only (Names P id) (Probe.desk κ (some l) x).run :=
  o_move (x := .ideal (some l) x) ⟨fun _ m => by cases m; exact hl, e⟩ _
theorem o_net (x : Ask Γ) (e : x.pool = id) : Only (Names P id) (Probe.desk κ none x).run :=
  o_move (x := .ideal none x) ⟨fun _ m => (by cases m), e⟩ _
theorem o_oracle (z : Ora Γ) : Only (Names P id) (Probe.oracle κ z).run := o_move (x := .oracle (.inr z)) trivial _
theorem o_obey {l} (hl : l ∈ P.C) {p : Calls Γ α} (h : Only (AskOn id) p) : Only (Names P id) (Rounds.obey (S := κ.scheme Γ) l p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨trivial, fun y => ih y (h.2 y)⟩
    | inr x =>
      rw [Rounds.obey]
      exact ⟨⟨fun _ m => (by cases m; exact hl), h.1⟩, fun | some y => ih y (h.2 y) | none => trivial⟩
theorem only_prepare : Only (Names P id) (P.prepare κ id).run :=
  o_seq (o_step _ (by exact rfl) (by exact rfl) _) fun _ => o_seq (o_members fun _ hl => o_seq (o_desk hl _ (by exact rfl)) fun _ => o_desk hl _ (by exact rfl)) fun _ =>
    o_seq (o_net _ (by exact rfl)) fun _ => o_seq (o_step _ (by exact rfl) (by exact trivial) _) fun _ => o_step _ (by exact rfl) (by exact trivial) _
theorem only_hear (pub st mu δ cm t) : Only (Names P id) (P.hear κ pub st mu id δ cm t).run := by
  have hash (x) : Only (Names (κ := κ) P id) (Probe.move (.oracle (.inl x)) some).run := o_move (x := .oracle (.inl x)) trivial _
  exact o_seq (o_members fun _ _ => o_oracle _) fun _ => o_seq (o_members fun _ _ => o_each fun _ => o_oracle _) fun _ =>
    o_seq (o_step _ (by exact rfl) (by exact trivial) _) fun _ => o_seq (o_step _ (by exact rfl) (by exact trivial) _) fun _ => o_seq (o_oracle _) fun _ =>
    o_seq (o_seq (o_each fun _ => hash _) fun _ => o_seq (o_each fun _ => o_map _ (hash _)) fun _ => trivial) fun _ =>
    o_seq (o_get _) fun _ => o_seq (o_members fun _ hl => o_map _ (o_desk hl _ (by exact rfl))) fun _ => o_seq (o_step _ (by exact rfl) (by exact trivial) _) fun _ =>
    o_seq (o_net _ (by exact rfl)) fun _ => o_seq (o_get _) fun _ => o_seq (o_members fun _ hl => o_desk hl _ (by exact rfl)) fun _ =>
    o_seq (o_step _ (by exact rfl) (by exact rfl) _) fun _ => o_seq (o_members fun _ hl => o_seq (o_get _) fun _ =>
      o_map _ (o_obey hl (operate_only _ _ _ (by exact trivial) _))) fun _ => trivial
theorem only_ask (pub st mu) : Only (Names P id) (P.ask κ pub st mu id).run := o_seq only_prepare fun _ => only_hear ..
theorem only_lie (pub st mu) : Only (Names P id) (P.lie κ pub st mu id).run := o_seq only_prepare fun _ => only_hear ..
theorem only_askTwice (pub st mu δ) : Only (Names P id) (P.askTwice κ pub st mu id δ).run :=
  o_seq only_prepare fun _ => o_seq (only_hear ..) fun _ => o_seq (only_hear ..) fun _ => trivial

/-! ## Pools in turn -/
variable (P) (g : Table Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32)
/-- The message is approved, and the names of the list are new. -/
def Ready (l : List B32) (w : Site Γ) : Prop :=
  Approved (job P 0) k d K P.i w.1 ∧ ∀ id ∈ l, w.1.2.1.pools id = none ∧ w.2 id = none
variable {P k d K}
theorem solo_ready {l : List B32} (new : id ∉ l) (x) (w) (h : Names P id x) (hw : Ready P k d K l w) :
    ∀ r ∈ (solo κ P g x w).support, Ready P k d K l r.2 := by
  intro r hr
  have ne {id'} (m : id' ∈ l) : id' ≠ id := fun e => new (e ▸ m)
  cases x with
  | oracle y => cases (PMF.mem_support_pure_iff ..).1 hr; exact hw
  | corrupt j => exact h.elim
  | ideal c x =>
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨hw.1, fun id' m => ⟨(hw.2 id' m).1, (check_frame g c x _ (h.2 ▸ ne m) y hy).trans (hw.2 id' m).2⟩⟩
  | step i run x =>
    obtain ⟨-, -, x, rfl, e, -⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b, c, p, f⟩ := step_frame g _ _ _ _ x _ _ y hy
    exact ⟨⟨a.trans hw.1.pub, (congrFun b 0).trans hw.1.approved, c.trans hw.1.key, p.trans hw.1.pair⟩, fun id' m =>
      ⟨(f id' (e ▸ ne m)).1.trans (hw.2 id' m).1, (f id' (e ▸ ne m)).2.trans (hw.2 id' m).2⟩⟩
theorem only_pools {run : B32 → Prog (Move (κ.scheme Γ)) Move.Reply (Option α)} {ok : Move (κ.scheme Γ) → Prop} {l : List B32}
    (h : ∀ id ∈ l, Only ok (run id)) : Only ok (l.filterMapM run) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have := ih fun id m => h id (List.mem_cons_of_mem _ m)
    rw [List.filterMapM_cons]
    exact only_bind (h a List.mem_cons_self) fun | none => this | some _ => only_bind this fun _ => trivial
theorem pools_cpl {run : B32 → Prog (Move (κ.scheme Γ)) Move.Reply (Option α)} {f : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option α)}
    (only : ∀ id, Only (Names P id) (run id))
    (gives : ∀ id w, Fresh P k d K id w → (lawWith (solo κ P g) (run id) w).map (·.1) = fixed g f) {l : List B32} (nodup : l.Nodup)
    {w} (hw : Ready P k d K l w) : Cpl (fun r o => r.1 = o ∧ r.2.1.2.2.key = d.heldBy P.i)
      (lawWith (solo κ P g) (l.filterMapM run) w) (fixed g (l.filterMapM fun _ => f)) := by
  induction l generalizing w with
  | nil => exact Coupled.pure ⟨rfl, hw.1.key⟩
  | cons a l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    rw [List.filterMapM_cons, List.filterMapM_cons, lawWith_seq, fixed_bind,
      ← gives a w ⟨⟨hw.1.pub, hw.1.approved, hw.1.key, hw.1.pair⟩, hw.2 a List.mem_cons_self⟩]
    refine (Cpl.map_right (Rel := fun r o => r.1 = o ∧ Ready P k d K l r.2) ((left (Cpl.self _)
      (inv_only (solo_ready g new) (only a) ⟨hw.1, fun id m => hw.2 id (List.mem_cons_of_mem _ m)⟩)).imp
        fun _ _ e => ⟨e.1.1 ▸ rfl, e.2⟩)).bind ?_
    rintro ⟨o, w⟩ _ ⟨rfl, hw⟩
    cases o with
    | none => exact ih nodup hw
    | some b =>
      dsimp only
      rw [lawWith_seq, fixed_bind]
      exact (ih nodup hw).bind fun r o e => Coupled.pure ⟨by rw [e.1], e.2⟩

end Glaze.Game.Untested.Proof.Relay
