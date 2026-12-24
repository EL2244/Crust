import Refine.Frazil.Proof.Joined.Eleven
import Refine.Frazil.Proof.Joined.Engine
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Coordinator
import Refine.Frazil.Proof.Tables
/-! # The coordinator leads on -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.coordinator (Coordinator)
open Refine.Frazil.Desk

/-! ## Lists leave the batch in work -/
section
variable (g : key.Group) (b : Board)
theorem spend_work (k x) : (b.spend k x).work = b.work := by
  unfold Board.spend; dsimp only
  cases b.batches[List.findIdx (fun s => decide (s.digest = x.1)) b.batches]? with
  | none => rfl
  | some s => simp only [Option.elim]; split <;> rfl
theorem ends_work (f k) : (b.ends g f k).work = b.work := by
  unfold Board.ends; dsimp only
  rw [spend_work]
  refine List.foldlRecOn (motive := fun y : Board => y.work = b.work) _ _ rfl fun y e x _ => ?_
  split <;> split <;> simp only [spend_work, e]
theorem show_work (f k) : (b.show g f k).work = b.work := ends_work ..
theorem close_work (f) : (b.close g f).work = b.work := by
  unfold Board.close; split
  exacts [ends_work .., show_work ..]
theorem abandon_work : (b.abandon g).work = b.work := by
  unfold Board.abandon; cases b.run with
  | none => rfl
  | some f => exact close_work ..
theorem resume_work : (b.resume g).2.work = b.work := by
  unfold Board.resume
  split
  · dsimp only; split
    · rfl
    · split <;> rfl
  · rfl
theorem begin_work (S ctx M) : (b.begin g S ctx M).2.work = b.work := by
  unfold Board.begin
  split
  · rfl
  · split
    · exact (resume_work ..).trans (abandon_work ..)
    · rfl
variable {g b}
theorem opens_work {S μ f l x} (h : b.opens g S μ f l = some x) : x.2.work = b.work := by
  unfold Board.opens at h; dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases y with
    | none => rfl
    | some k => dsimp only; split <;> rfl
theorem opensAll_work {S μ l} : ∀ {n i f b x}, Board.opensAll g S μ l n i f b = some x → x.2.work = b.work
  | 0, _, _, _, _, h => by cases h; rfl
  | n + 1, i, f, b, x, h => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 h
    have := opens_work hy
    split at e
    · exact (opensAll_work e).trans this
    · cases e; exact this
theorem reads_work {S μ f l x} (h : b.reads g S μ f l = some x) : x.2.work = b.work := by
  unfold Board.reads at h; dsimp only at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have := opensAll_work hy
    split <;> exact this
theorem steps_work {S μ f l x} (h : b.steps g S μ f l = some x) : x.2.work = b.work := by
  unfold Board.steps at h
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at e
  split at e <;> cases e
  · exact (resume_work ..).trans (close_work ..)
  · rfl
theorem opensHead_work {S f l x} (h : b.opensHead g S f l = some x) : x.2.work = b.work := by
  unfold Board.opensHead at h; dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases y with
    | none => rfl
    | some k => dsimp only; split <;> rfl
theorem opensHeads_work {S l} : ∀ {n i f b x}, Board.opensHeads g S l n i f b = some x → x.2.work = b.work
  | 0, _, _, _, _, h => by cases h; rfl
  | n + 1, i, f, b, x, h => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 h
    have := opensHead_work hy
    split at e
    · exact (opensHeads_work e).trans this
    · cases e; exact this
theorem readsHeads_work {S f l x} (h : b.readsHeads g S f l = some x) : x.2.work = b.work := by
  unfold Board.readsHeads at h; dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have := opensHeads_work hy
    split <;> exact this
theorem roundCut_work {S μ f l x} (h : b.roundCut g S μ f l = some x) : x.2.work = b.work := by
  unfold Board.roundCut at h
  split at h
  · cases h; exact close_work ..
  split at h
  · obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 h
    have := readsHeads_work hy
    split at e
    · cases e; exact (close_work ..).trans this
    · exact (steps_work e).trans this
    · cases e; exact this
  · cases h
    split
    exacts [close_work .., ends_work .., (resume_work ..).trans (ends_work ..)]
theorem round_work {l x} (h : b.round g l = some x) : x.2.work = b.work := by
  unfold Board.round at h
  split at h
  · split at h
    · exact (roundCut_work h).trans rfl
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 h
    have := reads_work hy
    split at e
    · cases e; exact (close_work ..).trans this
    · exact (steps_work e).trans this
    · cases e; exact (show_work ..).trans this
    · cases e; exact ((resume_work ..).trans (show_work ..)).trans this
  · cases h; rfl
theorem dropped_work (b : Board) (γ) : (b.dropped γ).work = b.work := by unfold Board.dropped; split <;> rfl
theorem committed_work {γ o m} : (b.committed g γ o m).2.work = b.work := by
  unfold Board.committed
  split
  · rename_i x e
    split at e
    swap
    · cases e
    unfold Board.add at e; dsimp only at e
    split at e
    · revert e
      cases List.mapM (keptAt g γ o m) (List.range o.attempts.val) with
      | error _ => intro e; cases e
      | ok _ => intro e; cases e; rfl
    · cases e
  · exact dropped_work ..
end

variable [X : Ext] {c c' : Coordinator} {b b' : Board}
theorem Leading.moved (h : Leading c b) (m : Desk.Moved c c' b') (e : b'.work = b.work ∨ b'.work = none) : Leads c c' :=
  ⟨m.2.1, m.2.2.1, b', ⟨m.1, m.2.1 ▸ h.1.2⟩, fun w hw => by
    rcases e with e | e <;> rw [e] at hw
    exacts [by rw [m.2.1, m.2.2.1]; exact h.2 w hw, by cases hw]⟩
theorem Leading.same (h : Leading c b) : Leads c c := ⟨rfl, rfl, b, h⟩

omit X in
theorem plan_eq (p t o) : batch.plan p t o = (batch.Layout.new p t o 0#u64 >>= fun | .Ok x => .ok (.Ok x.2) | .Err e => .ok (.Err e)) := by
  unfold batch.plan
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨L, G⟩ | e <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem leadsOn_of (fi : Desk.Fields) (ba : Desk.Batches) (li : Desk.Lists) (E : Engine) (P : Plans) : LeadsOn := by
  refine fun aes R => ⟨fun g t s hg => ⟨spec_mono ((fi aes R).1 g t s (hg.mono hg.row.toLoose)) ?_,
    fun S => spec_mono ((fi aes R).2.1 g t s S (hg.mono hg.row.toLoose)) ?_⟩, fun c b h small => ?_⟩
  · rintro r hr c rfl
    exact ⟨hr.2.1, _, ⟨hr.1, hr.2.1 ▸ hg.row⟩, fun w hw => by cases hw⟩
  · rintro r hr c rfl
    have t := hr.1.fixed.1.row.toTabled
    rw [hr.2.1] at t
    refine ⟨hr.2.1, _, ⟨hr.1, hr.2.1 ▸ hg.row.named ⟨_, hr.2.2.2.2.1⟩ ?_⟩, fun w hw => by cases hw⟩
    exact ((t.guards (by simp [Guarded])).2.2 ⟨S, rfl⟩).2
  have W := R.words
  have f := (fi aes R).2.2 c b h.1.1
  have l := li aes R c b h.1.1 small
  have ba := ba aes R c b h.1.1 small
  have empty : Messages := (alloc.vec.Vec.new (alloc.vec.Vec U8)).deref
  have rel := E.relays W
  refine ⟨spec_mono f.2.2.2.2.2.1 fun ⟨_, _⟩ t => h.moved t.2 (.inl rfl), ?_, spec_mono f.2.2.2.2.2.2.1 fun _ t => h.moved t (.inr rfl),
    spec_mono l.2.2.1 fun _ t => h.moved t (.inl (abandon_work ..)), spec_mono l.2.1 fun ⟨_, _⟩ t => h.moved t.2 (.inl (resume_work ..)),
    fun s => spec_mono (f.2.1 s) fun ⟨_, _⟩ t => h.moved t.2 (.inl (by split <;> rfl)),
    fun on => spec_mono (f.2.2.1 on) fun ⟨_, _⟩ t => h.moved t.2 (.inl (by split <;> rfl)),
    fun S ctx M => spec_mono (l.1 S ctx M) fun ⟨_, _⟩ t => h.moved t.2 (.inl (begin_work ..)), fun m => ⟨fun o => ?_, ?_, ?_, fun s => ?_⟩⟩
  · have a := (ba empty).2
    split at a
    · exact spec_mono a.2.2 fun _ e => e ▸ h.same
    · rename_i v o e
      obtain ⟨G, x, pe, pl, co⟩ := h.2 _ e
      obtain ⟨-, e1, -, e2, -⟩ := (rel G pl).2 v x co
      obtain ⟨last, e1, -⟩ := spec_imp_exists e1
      obtain ⟨γ, e2, -⟩ := spec_imp_exists e2
      exact spec_mono (a.2 last γ e1 e2).2 fun _ t => h.moved t (.inr (by split <;> first | rfl | exact dropped_work ..))
  · have a := (ba m).1 o
    split at a
    swap
    · exact spec_mono a fun ⟨_, _⟩ t => h.moved t.2 (.inl rfl)
    have row := h.1.2
    split at a
    · exact spec_mono a fun ⟨_, _⟩ t => h.moved t.2 (.inl rfl)
    rename_i body _
    obtain ⟨r, hr, pr⟩ := spec_imp_exists (P W _ c.terms o 0#u64 row)
    have pe := plan_eq c.group.profile c.terms o
    rw [hr, bind_tc_ok] at pe
    obtain ⟨L, G⟩ | e := r
    · obtain ⟨-, ad, ⟨-, -, -, -, ok, -⟩, -⟩ := pr L G rfl
      let id : Array U8 64#usize := arr 64#usize (fix 64 (batchName (requestOn c.group body (owned m.val)) (bytes c.held.val)))
      obtain ⟨v, hv, co⟩ := spec_imp_exists ((rel G ok.plain).1 id)
      refine spec_mono (a _ pe id v ?_ hv) fun ⟨_, _⟩ t => ⟨t.2.2.1, t.2.2.2.1, _, ⟨t.2.1, t.2.2.1 ▸ h.1.2⟩, fun w hw => ?_⟩
      · exact (bytes_arr ..).trans (ofFn_fix _ _ (by simp [batchName, digest, Refine.Mldsa.read]))
      · cases hw; exact ⟨G, _, by rw [t.2.2.1, t.2.2.2.1]; exact pe, ok.plain, co⟩
    · exact spec_mono (a _ pe) fun ⟨_, _⟩ t => h.moved t.2 (.inl rfl)
  · have a := (ba m).2
    split at a
    · exact spec_mono a.1 fun ⟨_, _⟩ e => e.2 ▸ h.same
    · rename_i v o e
      obtain ⟨G, x, pe, pl, co⟩ := h.2 _ e
      obtain ⟨⟨y, v'⟩, e1, -, co'⟩ := spec_imp_exists (((rel G pl).2 v x co).1 m)
      obtain ⟨last, e2, -⟩ := spec_imp_exists ((rel G pl).2 v' _ co').2.1
      exact spec_mono (a.1 y v' last e1 e2) fun ⟨_, _⟩ t => ⟨t.2.2.1, t.2.2.2.1, _, ⟨t.2.1, t.2.2.1 ▸ h.1.2⟩, fun w hw => by
        cases hw; exact ⟨G, _, by rw [t.2.2.1, t.2.2.2.1]; exact pe, pl, co'⟩⟩
  · have a := (ba m).2
    split at a
    · exact spec_mono a.2.1 fun ⟨_, _⟩ e => e.2 ▸ h.same
    · rename_i v o e
      obtain ⟨G, x, pe, pl, co⟩ := h.2 _ e
      obtain ⟨-, e1, -, e2, -⟩ := (rel G pl).2 v x co
      obtain ⟨last, e1, -⟩ := spec_imp_exists e1
      obtain ⟨γ, e2, -⟩ := spec_imp_exists e2
      refine spec_mono (a.2 last γ e1 e2).1 fun ⟨_, _⟩ t => h.moved t.2 (.inr ?_)
      split
      exacts [committed_work, rfl]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 s
    exact spec_mono (l.2.2.2 m x hx) fun ⟨_, _⟩ t => h.moved t.2 (.inl (round_work hx))

theorem leadsOn (E : Engine) (P : Plans) : LeadsOn :=
  leadsOn_of Desk.Proof.fields_holds Desk.Proof.batches_holds Desk.Proof.lists_holds E P

end Refine.Frazil.Joined
