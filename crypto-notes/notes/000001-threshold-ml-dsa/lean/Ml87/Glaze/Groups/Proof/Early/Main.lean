import Ml87.Glaze.Groups.Proof.Early.Pool
import Ml87.Glaze.Groups.Proof.Early.Sync
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Main` for keys on small groups.
/-! # Shares wait until the pass, and the early session gives way to the late one -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Common.Channels (Twin)
variable {Γ : Setting} {τ : Testing} {S : Session Γ} {C : Finset (Party Γ.ρ)} {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))

/-- The tie between the two games. -/
def Games (C : Finset (Party Γ.ρ)) (a : Config (scheme₂ Γ τ S) × σ) (b : Config (scheme₂ Γ τ (deferred S)) × σ) : Prop :=
  Logs C a.1.log b.1.log ∧ ∃ mem co has, Idle mem ∧ Low C mem co has (a.1.shared, a.2) (b.1.shared, b.2) ∧
    ∀ i ∉ C, b.1.state i = ((a.1.state i).1, lowered (a.1.state i).2) ∧ Holds i mem co has (a.1.state i).1.2.1 (a.1.state i).2
theorem Holds.frame {i j : Party Γ.ρ} {mem mem' : Memos Γ} {co co' : Shares Γ} {has has' : Sid × Party Γ.ρ → Prop} {l s} (h : Holds j mem co has l s) (ne : j ≠ i)
    (e : ∀ y : Sid × Party Γ.ρ, y.2 ≠ i → mem' y = mem y ∧ co' y = co y ∧ (has' y ↔ has y)) : Holds j mem' co' has' l s :=
  ⟨fun id z => by rw [(e (id, j) ne).1, (e (id, j) ne).2.2]; exact h.empty id z, fun id p z => by rw [(e (id, j) ne).1, (e (id, j) ne).2.1]; exact h.seat id p z, h.new, h.ready, h.staged⟩
/-- After a step. -/
theorem stepped {g : Config (scheme₂ Γ τ S)} {g' : Config (scheme₂ Γ τ (deferred S))} {mem co has} (logs : Logs C g.log g'.log)
    (all : ∀ i ∉ C, g'.state i = ((g.state i).1, lowered (g.state i).2) ∧ Holds i mem co has (g.state i).1.2.1 (g.state i).2) {i run x y y' s s'} {z : Ideal S × σ} {z'} (a : Alike y y')
    (h : Again C i mem co has s s' z z') : Games C (⟨g.log.add (.step i run x y []), update g.state i s, z.1⟩, z.2) (⟨g'.log.add (.step i run x y' []), update g'.state i s', z'.1⟩, z'.2) := by
  obtain ⟨mem', co', has', frame, idle, e, holds, low⟩ := h
  refine ⟨logs.add _ _ _ a, mem', co', has', idle, low, fun j hj => ?_⟩
  by_cases c : j = i
  · subst c; simp only [update_self]; exact ⟨e, holds⟩
  · simp only [update_of_ne c]; exact ⟨(all j hj).1, (all j hj).2.frame c frame⟩
theorem alike_mend (y : Said₂ Γ) (u) : Alike (mend y u) y := by cases y <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl, rfl⟩
abbrev ahead (y : Move (scheme₂ Γ τ (deferred S))) : Prog (Move (scheme₂ Γ τ (deferred S))) Move.Reply y.Reply := call y
def deferring : (y : Move (scheme₂ Γ τ S)) → Prog (Move (scheme₂ Γ τ (deferred S))) Move.Reply y.Reply
  | .oracle y => ahead (.oracle y)
  | .corrupt _ => pure none
  | .ideal c (.inl y) => ahead (.ideal c (.inl (.inl y)))
  | .ideal c (.inr y) => ahead (.ideal c (.inr y))
  | .step i run y => do
    let r ← ahead (.step i run y)
    (y.getRight?.bind In₂.waits).elim (pure r) fun id => do
      let u ← ahead (.ideal none (.inl (.inr (id, i))))
      pure (r.map fun r => (mend r.1 u.join, r.2))
theorem defer_eq {α : Type} (A : Adversary (scheme₂ Γ τ S) α) (x) : defer A x = (A x).via deferring := by
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y⟩ <;> try rfl
  refine bind_congr fun r => congrArg _ (funext fun id => bind_congr fun u => congrArg (fun f => pure (r.map f)) (funext fun ⟨y, n⟩ => ?_))
  cases y <;> rfl
theorem twin_step {i mem co has run y} {s : State₂ Γ} {x : Ideal S × σ} {x'} (hi : i ∉ C) (idle : Idle mem) (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x')
    (w : y.getRight?.bind In₂.waits = none) : Twin (fun a b => b.1.1 = a.1.1 ∧ Again C i mem co has a.1.2 b.1.2 a.2 b.2)
      (lawWith (below (C := C) E τ S i) (step₂ false i run y s) x) (lawWith (below (C := C) E τ (deferred S) i) (step₂ true i run y (s.1, lowered s.2)) x') := by
  obtain ⟨y, id, rfl, w'⟩ | ⟨id, rfl⟩ | ⟨id, T, B, rfl⟩ | ⟨marked, y, f, id, nj, nr, -, e⟩ := step_inner (i := i) (run := run) s y
  · cases w'.symm.trans w
  · rw [step_ready, step_ready]
    refine Twin.seq (twin_pass E hi h low) fun a b r => ?_
    rw [r.1, lawWith_map, lawWith_map]
    exact twin_map (twin_ready E r.2.1 r.2.2) fun a b r => (r.again idle).imp_left (congrArg Said₂.inner)
  · rw [step_list, step_list]
    split
    · exact .pure ⟨rfl, mem, co, has, fun _ _ => ⟨rfl, rfl, .rfl⟩, idle, rfl, h, low⟩
    rw [lawWith_map, lawWith_map]
    refine twin_map (twin_join E hi idle h low) fun a b r => ⟨?_, r.2⟩
    obtain ⟨_, _, _, -, -, e, -⟩ := r.2
    simp only [r.1, e, lowered]
    cases a.1.2.2 id <;> rfl
  · rw [e, e, lawWith_map, lawWith_map]
    refine twin_map (twin_inner E hi nj nr h low) fun a b r => ⟨?_, (r.again idle).2⟩
    simp only [r.1, lowered, Option.map_map]; rfl
theorem twin_move (flag : S.late = false) {Qa Qs} (x) (a : Config (scheme₂ Γ τ S) × σ) (b) (h : Games C a b) : Twin (fun r r' => r.1 = r'.1 ∧ Games C r.2 r'.2)
    (under E (model₂ Γ τ S Qa Qs).answer x a) (lawWith (under E (model₂ Γ τ (deferred S) Qa Qs).answer) (deferring x) b) := by
  obtain ⟨g, u⟩ := a; obtain ⟨g', u'⟩ := b
  obtain ⟨logs, mem, co, has, idle, low, all⟩ := _root_.id h
  obtain rfl : u' = u := low.2.1
  have sh : g'.shared.1 = (g.shared.1, mem) := low.1
  rcases x with x | ⟨i, run, x⟩ | i | ⟨c, x | x | x⟩
  · rw [deferring, lawWith_call, host_oracle, host_oracle]
    exact .maps _ fun r _ => ⟨rfl, logs, mem, co, has, idle, ⟨low.1, rfl, low.2.2⟩, all⟩
  · rw [deferring, lawWith_seq, lawWith_call, host_step E logs.bad, host_step E logs.bad', logs.runs]
    have sync (id) (g' : Config (scheme₂ Γ τ (deferred S))) (bad : g'.log.Corrupt = (· ∈ C)) (u) (r : Option (Said₂ Γ × List (Note (types Γ)))) :
        lawWith (under E (model₂ Γ τ (deferred S) Qa Qs).answer) (ahead (.ideal none (.inl (.inr (id, i)))) >>= fun v => pure (r.map fun r => (mend r.1 v.join, r.2))) (g', u) =
          ((deferred S).net (· ∈ C) (.inr (id, i)) g'.shared.1).map fun v => (r.map fun r => (mend r.1 v.1, r.2), ⟨g'.log, g'.state, v.2, g'.shared.2⟩, u) := by
      rw [lawWith_call_seq, host_ideal E bad, if_pos nofun, ideal₂, PMF.map_comp, PMF.bind_map]; rfl
    split
    · next ok =>
      rw [flag, (all i ok.1).1, PMF.bind_map]
      cases w : x.getRight?.bind In₂.waits with
      | none => exact twin_map (twin_step E ok.1 idle (all i ok.1).2 low w) fun a b r => ⟨by rw [r.1], stepped logs all (.inl r.1.symm) r.2⟩
      | some id =>
        obtain ⟨y, rfl, w⟩ : ∃ y, x = .inr y ∧ y.waits = some id := by
          rcases x with _ | y
          · cases w
          · exact ⟨y, rfl, w⟩
        rw [step_pool _ _ w, step_pool _ _ w]
        refine .congr rfl ?_ (twin_map (twin_pool E ok.1 idle (all i ok.1).2 low w) (g := fun b => (some (mend b.1.1.1 b.1.2, []),
          (⟨g'.log.add (.step i run (.inr y) b.1.1.1 []), update g'.state i b.1.1.2, b.2.1⟩ : Config (scheme₂ Γ τ (deferred S))), b.2.2))
          fun a b r => ⟨by rw [r.1], stepped logs all (r.1 ▸ alike_mend ..) r.2⟩)
        rw [PMF.map_bind]
        refine congrArg _ (funext fun r => ?_)
        rw [comp_apply, Option.elim_some, sync id _ (logs.add i run (.inr y) (.inl rfl)).bad', flushing]
        simp only [PMF.map_comp]; rfl
    · rw [PMF.pure_bind]
      cases x.getRight?.bind In₂.waits with
      | none => exact .pure ⟨rfl, h⟩
      | some id =>
        rw [Option.elim_some, sync id _ logs.bad', sh, flush_idle idle, PMF.pure_map, ← sh]
        exact .pure ⟨rfl, h⟩
  · rw [host_corrupt]; exact .pure ⟨rfl, h⟩
  · rw [deferring, lawWith_call, host_ideal E logs.bad, host_ideal E logs.bad']
    split
    · simp only [ideal₂, sh, PMF.map_comp]
      exact .maps _ fun r _ => ⟨rfl, logs, mem, co, has, idle, ⟨rfl, rfl, low.2.2⟩, all⟩
    · exact .pure ⟨rfl, h⟩
  · rw [deferring, lawWith_call, host_ideal E logs.bad, host_ideal E logs.bad']
    split
    swap; · exact .pure ⟨rfl, h⟩
    next ok =>
    cases c with
    | none => simp only [ideal₂, Option.elim_none, pure, PMF.pure_map]; exact .pure ⟨rfl, h⟩
    | some i =>
      rw [ideal₂, ideal₂, Option.elim_some, Option.elim_some, sh, show (deferred S).own (· ∈ C) i x (g.shared.1, mem) = _ from if_pos (ok i rfl)]
      simp only [PMF.map_comp]
      exact .maps _ fun r _ => ⟨rfl, logs, mem, co, has, idle, ⟨rfl, rfl, low.2.2⟩, all⟩
  · rw [deferring, lawWith_call, host_ideal E logs.bad, host_ideal E logs.bad']
    split
    swap; · exact .pure ⟨rfl, h⟩
    next ok =>
    rw [ideal₂, ideal₂, PMF.map_comp, PMF.map_comp, show g.shared.2 = _ from low.2.2.1]
    exact twin_map (twin_bad low.2.2.2 ok x) fun a b r => ⟨congrArg some r.1, logs, mem, co, has, idle, ⟨low.1, rfl, r.2⟩, all⟩
end Glaze.Game.Joined.Delay

namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Delay

/-- **Shares wait until the pass.** -/
theorem defers : Defers := fun Γ τ S n C A flag => advantage_eq fun σ E u => by
  rw [law_game, law_game]
  refine mean_congr _ fun d hd => ?_
  have fresh (i) : (d.1.2 i).2.1 = {} := lawWith_leaves (P := fun d : (types Γ).Pub × (Party Γ.ρ → Public × Ledger Γ × Vault Γ) => (d.2 i).2.1 = {}) (p := dealing) (fun _ _ _ => rfl) u d hd
  rw [mean_map]
  refine congrArg _ (funext fun z => ?_)
  rw [defer_eq, lawWith_via]
  refine twin_run (P := fun _ => True) (T := fun _ => True) (Inv := Delay.Games C) (fun x a b _ => twin_move E flag x a b) (only_all (fun _ => trivial) _) (Witness.leaves_all _ fun _ => trivial)
    ⟨Logs.start _, fun _ => {}, 0, fun _ => False, fun _ => rfl, ⟨rfl, rfl, rfl, fun _ _ _ h => by cases h⟩, fun i _ => ⟨rfl, fun _ _ => ⟨rfl, id⟩, fun _ _ h => (by cases h), fun _ _ => rfl, ?_, ?_⟩⟩ _ _ fun a b r => ?_
  · rw [fresh]; exact fun _ ⟨_, h, _⟩ => nomatch h
  · rw [fresh]; exact fun _ _ h => nomatch h
  · obtain ⟨logs, _, _, _, -, low, -⟩ := r.2.2
    rw [logs.goal, r.1, show a.2.2 = b.2.2 from low.2.1.symm]
/-- **The early session gives way to the late one.** -/
theorem early_late : Early := fun Γ τ n C A => ⟨(defers Γ τ _ n C A rfl).trans (relay_keeps delaying_keeps n _), fun h x => by
  have := run_counted (C := C) (by decide) (delaying_calls (C := C)) (defer_counted h) x
  exact ⟨this.1, Law.calls_mono this.2 (by show 3 * (2 * n.qM) ≤ 6 * n.qM; omega)⟩⟩

end Glaze.Game.Joined
