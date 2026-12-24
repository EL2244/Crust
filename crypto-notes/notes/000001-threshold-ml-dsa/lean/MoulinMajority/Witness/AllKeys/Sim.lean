import MoulinMajority.Witness.AllKeys.Bare
open Common.Hop Shared.Gauss.Live MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges mem_eval ring_left)
variable {α : Type} {C : Caps}

def Full (set : Chain.Cover) : Prop := ∀ y v, set y = some v → v = full
theorem full_none : Full fun _ => none := fun _ _ e => nomatch e
theorem full_put {set : Chain.Cover} (h : Full set) (y : Fin 16 → Bytes) : Full (set.put y fun _ => full) := by
  unfold Chain.Cover.put
  generalize List.finRange 16 = L
  induction L generalizing set with
  | nil => exact h
  | cons j L ih =>
    refine ih fun y' v e => ?_
    by_cases c : y' = y j
    · subst c; simp at e; exact e.symm
    · dsimp only at e; rw [Function.update_of_ne c] at e; exact h _ _ e
theorem eval_read {set : Chain.Cover} (h : Full set) (y : Bytes) : Hop.eval g0 (Chain.read set y) = full := by
  cases e : set y with
  | none => simp [Chain.read, e]
  | some v => simp [Chain.read, e]; exact h _ _ e
theorem noDraw_read (set : Chain.Cover) (y : Bytes) : NoDraw (Chain.read set y) := by
  cases e : set y <;> simp only [Chain.read, e, Option.elim]
  exacts [noDraw_call _, trivial]
theorem mem_draw {p : PMF α} {a} (h : a ∈ p.support) : a ∈ (fixed g0 (sample p : P α)).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem mem_some {β : Type} (p : P β) : (fixed g0 p).support.Nonempty := (fixed g0 p).support_nonempty

theorem sim_block (r pk T) (a : Both Moulin.Fp) (set : Chain.Cover) (hb : 0 < C.blocks) : ∃ τ : Fin 4 → Attempt, (τ 0).stage = .made ∧
    some (fun i => (τ i).e, (⟨[(0, τ)], []⟩ : Attempts), set) ∈
      (fixed g0 (simulate C r pk T (.block 0 fun _ => a) (⟨[], []⟩, set))).support := by
  simp only [simulate]; rw [if_pos ⟨rfl, hb⟩]
  exact ⟨_, rfl, Shared.Gauss.Live.mem_map _ (mem_draw ((PMF.mem_support_map_iff ..).2 ⟨(Chain.block0, fun _ => 0),
    PMF.mem_support_uniformOfFintype _, rfl⟩))⟩
theorem sim_next1 (r pk T) (t : Attempts) (τ : Attempt) (set : Chain.Cover) (h : t.get 0 0 = some τ) (hs : τ.stage = .made)
    (hm : t.mus.length < C.opens) (hset : Full set) : ∃ w mu Z p set', Full set' ∧ p.c = 0 ∧
      some (w, { t.put 0 0 { τ with y := Z, stage := .opened mu w (some p) } with mus := mu :: t.mus }, set') ∈
        (fixed g0 (simulate C r pk T (.commit 0 0 [] 0) (t, set))).support := by
  obtain ⟨x, gn, gr, a, e, y, stage⟩ := τ
  dsimp only at hs; subst hs
  simp only [simulate, h]
  rw [if_pos hm]
  obtain ⟨mu, hmu⟩ := mem_some (digest (Chain.read set) pk [])
  have hc : (fun _ => 0) ∈ (fixed g0 (each 16 fun j =>
      sampleInBall <$> Chain.read set (take 48 ((fun _ => full : Fin 16 → Out) j)))).support := by
    rw [fixed_eval g0 (noDraw_each fun _ => noDraw_map _ (noDraw_read _ _))]
    simp only [eval_each, eval_map, eval_read hset, Chain.ball_full]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  refine ⟨?w, mu, ?Z, ?p, ?s, ?full, ?pc, ?mem⟩
  case mem =>
    refine mem_bind hmu (mem_bind (mem_draw (PMF.mem_support_uniformOfFintype fun _ => full)) (mem_bind hc
      (mem_bind (mem_draw (PMF.support_nonempty _).some_mem) ?_)))
    rw [Chain.first_zero]
    exact mem_pure _ _
  case full => exact full_put hset _
  case pc => rfl
theorem sim_next2 (r pk T) (t : Attempts) (τ : Attempt) (mu w p) (set : Chain.Cover) (h : t.get 0 0 = some τ)
    (hs : τ.stage = .opened mu w p) : some (0, t.put 0 0 { τ with stage := .gated mu w p 0 0 }, set) ∈
      (fixed g0 (simulate C r pk T (.test 0 0 0) (t, set))).support := by
  obtain ⟨x, gn, gr, a, e, y, stage⟩ := τ
  dsimp only at hs; subst hs
  simp only [simulate, h]
  exact Shared.Gauss.Live.mem_map _ (mem_draw (PMF.mem_support_uniformOfFintype 0))
theorem sim_next3 (r pk T) (t : Attempts) (τ : Attempt) (mu w p gv) (set : Chain.Cover) (h : t.get 0 0 = some τ)
    (hs : τ.stage = .gated mu w (some p) 0 gv) (hp : p.c = 0) : ∃ v, some (v, t.put 0 0 { τ with stage := .done }, set) ∈
      (fixed g0 (simulate C r pk T (.release 0 0) (t, set))).support := by
  obtain ⟨x, gn, gr, a, e, y, stage⟩ := τ
  dsimp only at hs; subst hs
  simp only [simulate, h]
  rw [if_pos hp]
  exact ⟨_, Shared.Gauss.Live.mem_map _ (mem_draw (PMF.support_nonempty _).some_mem)⟩
end MoulinMajority.AllKeys.Witness
