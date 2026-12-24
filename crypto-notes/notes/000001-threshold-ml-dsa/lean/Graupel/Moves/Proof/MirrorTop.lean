import Graupel.Adaptive.Keys.Proof.LiftBelow
import Graupel.Adaptive.Whole.Proof.MirrorTop
import Graupel.Moves.Proof.MemoryTie
import Graupel.Moves.Proof.MirrorLast
/-! # Across resharing: the simulation at fixed tables, move by move -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof Aid
open Graupel.Falls.Mirror (val_le_spoiled avg_go)
open Graupel.Reshare.Moves.Wide (Memory)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem}

namespace Aid
variable {F : Prims E L kem.CT} {T : (z : Spot L kem.CT) → z.Ans} {O : (z : Oracles) → z.Ans}
/-- The game on the left is lost. -/
def Spoiled (s : Left F) : Prop := ¬ (s.Calm ∧ Fit s.g.log)
theorem law_grows {α : Type} (p : Over L kem α) : ∀ s : Shelf L kem,
    ∀ r ∈ (lawWith (fun y t => .pure (beneath F T O y t)) p s).support, s.2 <:+ r.2.2 := by
  induction p with
  | ret a => intro s b u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact List.suffix_rfl
  | draw d k ih => intro s b u; obtain ⟨c, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih c s b u
  | ask z k ih =>
    intro s b u; obtain ⟨c, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    obtain rfl := (PMF.mem_support_pure_iff ..).1 v
    exact (beneath_grows z s).trans (ih _ _ b u)
theorem leaves_host {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (h : ∀ x s, I s → Leaves (fun r => I r.2) (H x s)) (p : Prog Q R α) : ∀ s, I s → Leaves (fun r => I r.2) (p.serve H s) := by
  induction p with
  | ret a => exact fun _ => id
  | draw d k ih => exact fun s u b => ih b s u
  | ask x k ih => exact fun s u => leaves_bind (h x s u) fun r v => ih _ _ v
/-- The log and the trace grow. -/
def Longer (g g' : Players F) : Prop := g'.handle = g.handle ∧ g'.log.pub = g.log.pub ∧ g.log.events ⊆ g'.log.events ∧
  g.trace.hashed ⊆ g'.trace.hashed ∧ g.trace.strings <:+ g'.trace.strings
theorem playing_longer (test) (x) (g : Players F) : Leaves (fun r => Longer g r.2) (playing F test x g) := by
  have same : Longer g g := ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.suffix_rfl⟩
  cases x <;> simp only [playing]
  · exact leaves_map _ fun _ => same
  · split_ifs
    swap; · exact same
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_host (I := fun l => g.trace.hashed ⊆ l.hashed ∧ g.trace.strings <:+ l.strings)
      (fun y l u => ?_) _ _ ⟨List.subset_append_right .., List.suffix_rfl⟩) fun _ u => ⟨rfl, rfl, List.subset_cons_self .., u⟩
    cases y
    · exact leaves_map _ fun _ => u
    · exact ⟨List.subset_cons_of_subset _ u.1, u.2⟩
    · refine leaves_map _ fun _ => ?_
      dsimp only; split
      exacts [⟨u.1, u.2.trans (List.suffix_cons ..)⟩, ⟨u.1, u.2.trans (List.suffix_cons ..)⟩, u]
  · split_ifs
    exacts [same, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl, List.subset_cons_self .., List.Subset.refl _, List.suffix_rfl⟩]
  · exact same
theorem fewer {w w' : Log (scheme F)} (s : w.events ⊆ w'.events) (c) : #{j | w.Corrupt (c, j)} ≤ #{j | w'.Corrupt (c, j)} :=
  card_le_card fun j u => by
    simp only [mem_filter, mem_univ, true_and] at u ⊢
    exact s u
theorem spoiled_stays (x) (s : Left F) (b : Spoiled s) : ∀ r ∈ (left F T O x s).support, Spoiled r.2 := fun r u ⟨⟨⟨c1, c2, c3⟩, clean⟩, fit⟩ => by
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  obtain ⟨e1, e2, e3, e4, e5⟩ := After.Mirror.leaves_law (playing_longer _ x s.g) _ y v
  exact b ⟨⟨⟨fun a u c w => c1 a (e4 u) c (e4 w), c2.sublist e5.sublist, fun h u a c w => c3 h (e1 ▸ u) a c (e4 w)⟩,
    clean.mono (law_grows _ _ y v)⟩, fun c u => (fewer e3 c).trans_lt (fit c (covered_mono e3 e2 u))⟩
end Aid
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right}
theorem spoiled_lost (f) (s : Left G.F) (b : Spoiled s) : G.leftEnd f s = 0 := by
  unfold leftEnd
  split_ifs with c
  · rw [fixed_verdict, decide_eq_false fun w => b ⟨⟨w.2.2.2.1, c⟩, w.2.1⟩]; simp
  · rfl
/-- The relation holds at the change. -/
theorem Begun.rel (h : G.Begun s t) (fit : Fit s.g.log) : G.Rel (fun _ _ => none) s t := by
  obtain ⟨C, under, em, eb⟩ := h.below
  obtain ⟨c1, c2, c3, c4⟩ := h.core
  have fresh {i n x o k} (e : Event.step i n x o k ∈ s.g.log.events) : False := nomatch h.first.log _ e
  have unused {a k x u} (e : Event.used a k x u ∈ t.h.vault.log) : False := by
    obtain ⟨_, _, q⟩ := h.first.asked _ (h.vault ▸ e); cases q
  have good : Wide.Good G.P t.m := em ▸ Wide.Early.dealt ⟨C, none, fun c => (under c).1, nofun, rfl⟩ _
  have zero {f : Threshold.Event (scheme G.F) → ℕ} (z : ∀ i, f (.corrupt i) = 0) : (s.g.log.events.map f).sum = 0 :=
    List.sum_eq_zero fun _ u => by obtain ⟨e, v, rfl⟩ := List.mem_map.1 u; obtain ⟨i, rfl⟩ := h.first.log e v; exact z i
  have marks := h.first.marks
  refine ⟨⟨h.log.1, h.log.2.1, h.past.2.1.trans h.past.1.symm, h.log.2.2.1.trans marks.symm, h.keys, fun i => ?_, ?_,
      (zero fun _ => rfl).trans_le zero_le⟩, fun i _ => ?_,
    h.vault ▸ ⟨.refl _, fun _ _ _ => .of, fun _ _ _ => id⟩,
    ⟨fun _ _ _ _ _ e => (unused e).elim, fun _ _ _ _ _ _ e => (unused e).elim, fun _ _ _ _ _ _ e => (unused e).elim,
      by rw [eb]; nofun, by rw [eb]; nofun, fun i u c => em ▸ (under _).2.2 (fit _ c) _ ((h.first.fallen i).1 (h.vault ▸ u)),
      by rw [eb]; exact ⟨rfl, rfl⟩⟩, ?_, by rw [em]; exact ⟨fun _ _ ⟨_, _, e⟩ => (nomatch e), nofun⟩, by rw [em]; rfl, by rw [em]; exact under,
    ?_, ?_⟩
  · rw [c1, c2, c3, c4]
    obtain ⟨c, j⟩ := i
    by_cases e : c = 0
    · subst e; exact ⟨rfl, fun n => (n rfl).elim⟩
    · simp only [AfterKeygen.machines, cores, withShare, if_neg e, Option.map_none, and_self, implies_true]
  · rw [show attempts s.g.log = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, ⟨_, _, e⟩, _⟩ => fresh e]; simp
  · rw [c2, Right.core, c4, h.log.2.2.1]
    obtain ⟨c, j⟩ := i
    by_cases e : c = 0
    · subst e; rfl
    · simp only [AfterKeygen.machines, cores, Marks.start, if_neg e, decide_eq_false e, Option.map_none, ite_self]; rfl
  · rw [em] at good ⊢; rw [eb]
    exact ⟨good, nofun, nofun, nofun, nofun, nofun, ⟨[], List.nodup_nil, rfl, nofun⟩, ⟨rfl, fun _ => rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun,
      nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => rfl⟩
  · refine ⟨by rw [em]; exact zero_le, by rw [em]; nofun, by rw [em]; nofun, by rw [em]; nofun, by rw [em]; nofun, fun ⟨c, j⟩ _ u p e => ?_,
      by rw [em]; exact ⟨nofun, nofun⟩⟩
    obtain rfl : c = 0 := of_decide_eq_true (marks ▸ u :)
    rw [c4] at e; cases e
    exact ⟨⟨0, rfl⟩, nofun, nofun, nofun, by rw [em]; nofun, nofun, nofun, nofun, nofun, nofun⟩
  · refine ⟨by rw [eb]; nofun, by rw [marks]; nofun, ⟨[], List.nodup_nil, by rw [eb]; rfl, nofun⟩, by rw [eb, marks]; exact fun _ => rfl,
      fun ⟨c, j⟩ => ?_, by rw [eb]; nofun, by rw [eb]; nofun, nofun, by rw [eb]; nofun, by rw [c2]; nofun⟩
    rw [em, marks, c2]
    by_cases e : c = 0
    · subst e; rfl
    · simp only [Memory.dealt, Marks.start, if_neg e, decide_eq_false e]; rfl
theorem left_step {i run x} (c : Steps G.F s.g.log i run x) : left G.F G.D.spot G.D.oracles (.step i run x) s =
    (unif Seed).map fun z => let a := G.after s i run x z; (some (a.1, notes s.g.log.pub.1.pk a.1), a.2) := by
  simp only [left, playing, if_pos c]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun z => ?_))
  erw [lawWith_go _ (noDraw_bind (noDraw_serve ((strung_step ..).fed z) (noDraw_serving G.F _ _ _ _) _) fun _ => noDraw_pure _), go_bind,
    PMF.pure_map]
  rfl
theorem right_step {i run x} (c : Steps G.F t.h.log i run x) : G.right (.step i run x) t =
    (unif Seed).map fun z => let a := G.beyond t i run x z; (some (a.1, notes t.h.log.pub.1.pk a.1), a.2) := by
  simp only [right, fronting, if_pos c]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun z => ?_))
  erw [lawWith_go _ (noDraw_bind (noDraw_serve (noDraw_slim G.F _ _ _ _ _ z) (noDraw_doing G.F _ _ _) _) fun _ => noDraw_pure _), go_bind,
    go_serve, PMF.pure_map]
  rfl
/-- One move of the adversary. -/
theorem Rel.moves (r : G.Rel Γ s t) (T : Tools) (size : Sized L) (steps : Stepped fun _ _ _ _ => True) (sane : Sane Γ s) (calm : s.Calm) (x)
    (keep : ∀ y ∈ (left G.F G.D.spot G.D.oracles x s).support, y.2.Calm → Sane (Γ.moved y.2.g x y.1) y.2 ∧ Γ.Grows (Γ.moved y.2.g x y.1))
    (φ φ') (next : ∀ y ∈ (left G.F G.D.spot G.D.oracles x s).support, ∀ t', (¬ Spoiled y.2 → G.Rel (Γ.moved y.2.g x y.1) y.2 t') →
      φ y ≤ φ' (y.1, t')) (dead : ∀ y, Spoiled y.2 → φ y = 0) :
    avg (left G.F G.D.spot G.D.oracles x s) φ ≤ avg (G.right x t) φ' := by
  have apart := r.apart calm
  have one (n : NoDraw (playing G.F Tamper.Release.Opens x s.g)) (n' : NoDraw (fronting G.F id x t.h))
      (h : let y := go (beneath G.F G.D.spot G.D.oracles) (playing G.F Tamper.Release.Opens x s.g) (s.v, s.l)
        let y' := go G.reply (fronting G.F id x t.h) (t.m, t.b)
        Clean y.2.2 → Fit y.1.2.log → y'.1.1 = y.1.1 ∧ G.Rel (Γ.moved y.1.2 x y.1.1) ⟨y.1.2, y.2.1, y.2.2⟩ ⟨y'.1.2, y'.2.1, y'.2.2⟩) :
      avg (left G.F G.D.spot G.D.oracles x s) φ ≤ avg (G.right x t) φ' := by
    rw [left, lawWith_go _ n, PMF.pure_map] at next ⊢
    rw [right, lawWith_go _ n', PMF.pure_map, avg_pure, avg_pure]
    refine (Classical.em _).elim (fun b => (dead _ b).trans_le zero_le) fun b => ?_
    obtain ⟨e, r'⟩ := h (not_not.1 b).1.2 (not_not.1 b).2
    rw [e]; exact next _ ((PMF.mem_support_pure_iff ..).2 rfl) _ fun _ => r'
  cases x with
  | oracle z =>
    refine one (noDraw_map _ (noDraw_oracles z)) (noDraw_map _ (noDraw_querying z _)) ?_
    obtain ⟨u, b, e, near, level, twin, sub⟩ := (r.level sane).ask T apart r.tidy r.calm calm.2 z
    simp only [playing, fronting, go_map, e]
    exact fun _ _ => ⟨trivial, r.reads level near twin sub⟩
  | corrupt i =>
    by_cases c : ¬ s.g.log.Corrupt i
    · have c' : ¬ t.h.log.Corrupt i := r.alike.log ▸ c
      refine one ?_ ?_ fun clean fit => r.fall T sane apart c ?_ clean
      · simp only [playing, if_pos c]; exact fun _ => noDraw_map _ (noDraw_via (noDraw_history ..) noDraw_oracles)
      · have rest (y : RQ × Vault L kem) := noDraw_bind (noDraw_relayed G.F (.fall i (if t.h.marks.holds i then y.1 else shareOf (t.h.core i))) y.2)
          fun ring => noDraw_bind (noDraw_serve (noDraw_history G.F (withShare (t.h.start i) y.1, ring.1) (t.h.past i)) noDraw_querying ring.2)
            fun h => noDraw_pure (some (id h.1), { t.h with log := t.h.log.add (.corrupt i), vault := h.2 })
        simp only [fronting, if_pos c']
        exact Falls.Wide.noDraw_ite (noDraw_bind (noDraw_serve (noDraw_falling _ _ _) (noDraw_doing G.F _ _ _) _) rest) (rest (0, _))
      · simpa only [playing, if_pos c, go_bind, go_map] using fit
    · have c' : ¬ ¬ t.h.log.Corrupt i := r.alike.log ▸ c
      refine one ?_ ?_ ?_ <;> simp only [playing, fronting, if_neg c, if_neg c']
      exacts [trivial, trivial, fun _ _ => ⟨rfl, r⟩]
  | ideal c x =>
    refine one trivial trivial fun _ _ => ?_
    have a := r.alike
    have e : enrol G.F t.h.log c x t.h.roll = enrol G.F s.g.log c x s.g.roll := by rw [a.log, a.roll]
    exact ⟨congrArg Prod.fst e, ⟨a.log, congrArg Prod.snd e, a.past, a.marks, a.keys, a.start, a.caps⟩, r.core, r.same, r.tie, r.low, r.tidy,
      r.calm, r.under, { r.signs with }, { r.deals with }⟩
  | step i run x =>
    by_cases c : Steps G.F s.g.log i run x
    swap
    · have c' : ¬ Steps G.F t.h.log i run x := r.alike.log ▸ c
      refine one ?_ ?_ ?_ <;> simp only [playing, fronting, if_neg c, if_neg c']
      exacts [trivial, trivial, fun _ _ => ⟨rfl, r⟩]
    rw [left_step c] at keep next ⊢
    refine (avg_map ..).trans_le (le_of_le_of_eq (avg_le_avg fun z u => ?_)
      ((avg_map ..).symm.trans (congrArg (avg · φ') (right_step (t := t) (r.alike.log ▸ c)).symm)))
    refine (Classical.em _).elim (fun b => (dead _ b).trans_le zero_le) fun b => ?_
    obtain ⟨k1, k2⟩ := keep _ ((PMF.mem_support_map_iff ..).2 ⟨z, u, rfl⟩) (not_not.1 b).1
    obtain ⟨e, r'⟩ := steps E L kem G Γ s t i run x z ⟨T, size, r, sane, c, (not_not.1 b).1, (not_not.1 b).2, k1, k2⟩ trivial
    show φ _ ≤ φ' (some ((G.beyond t i run x z).1, notes t.h.log.pub.1.pk (G.beyond t i run x z).1), _)
    rw [e, r.alike.log]
    exact next _ ((PMF.mem_support_map_iff ..).2 ⟨z, u, rfl⟩) _ fun _ => r'
end World
theorem topped : Topped := fun T guard thin lean plain E L kem G s t p size begun => by
  obtain ⟨Inv, first, sane, keep⟩ := guard E L kem G.F G.D.spot G.D.oracles size
  have steps : Stepped fun _ _ _ _ => True := fun E L kem G Γ s t i run x z S _ => (Classical.em _).elim (thin E L kem G Γ s t i run x z S)
    fun a => (Classical.em _).elim (lean E L kem G Γ s t i run x z S) fun b => plain E L kem G Γ s t i run x z S ⟨a, b⟩
  refine val_le_spoiled (fun s t => ¬ Spoiled s → ∃ Γ, Inv Γ s ∧ G.Rel Γ s t) Spoiled spoiled_stays World.spoiled_lost
    (fun f s t r => ?_) (fun x s t φ φ' r good dead next => ?_) p s t fun good => ⟨_, first s begun.first, begun.rel (not_not.1 good).2⟩
  · by_cases b : Spoiled s
    · exact (World.spoiled_lost f s b).trans_le zero_le
    · obtain ⟨Γ, inv, r⟩ := r b; exact r.last (sane Γ s inv (not_not.1 b).1) f
  · obtain ⟨Γ, inv, r⟩ := r good
    exact r.moves T size steps (sane Γ s inv (not_not.1 good).1) (not_not.1 good).1 x
      (fun y u c => ⟨sane _ _ (keep Γ s x inv y u).1 c, (keep Γ s x inv y u).2 c⟩) φ φ'
      (fun y u t' r' => next _ _ _ fun b => ⟨_, (keep Γ s x inv y u).1, r' b⟩) fun y => dead y.1 y.2
end Graupel.Reshare.Moves.Mirror
