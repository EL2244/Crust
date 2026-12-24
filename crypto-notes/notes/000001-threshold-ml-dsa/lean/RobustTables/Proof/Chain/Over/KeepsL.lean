import RobustTables.Proof.Chain.Over.KeepsLFunc
import MoulinTables.Proof.Engine.Runs.Local

/-! # What a move of the batches keeps in the memory of the holders -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinTables.Run.Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite)
namespace Stay
variable {X : Rules F C C'} {N : ℕ} {key : Key} {s s' : Home Y} {Q : Type} {A : Q → Type} {W : Ports E Q A}

/-- What was named stays, locks have their runs, and a new taker is ready. -/
def Holds (s s' : Home Y) : Prop := (s.fixed.isSome → s'.fixed = s.fixed) ∧ (Under s → Under s') ∧
  ∀ b j, j ∈ s'.takers b → j ∈ s.takers b ∨ s'.front.stage j b = .ready
/-- The stage is past the lock and before the pass. -/
def Open' (G : Y.firm.Front) (j : p.Party) (b : Name) : Prop := G.stage j b = .locked ∨ G.stage j b = .ready
theorem holds_of (a : s'.fixed = s.fixed) (r : s'.runs = s.runs) (u : s'.under = s.under) (t : s'.takers = s.takers)
    (h : ∀ j b, Open' s'.front j b → Open' s.front j b) : Holds s s' :=
  ⟨fun _ => a, fun o j b e => by rw [r, u]; exact o j b (h j b e), fun _ _ m => .inl (t ▸ m)⟩
theorem Holds.refl (s : Home Y) : Holds s s := holds_of rfl rfl rfl rfl fun _ _ => id
theorem move_stage (G : Y.firm.Front) (j b z l n) : (G.move j b z).stage l n = if l = j ∧ n = b then z else G.stage l n := by
  by_cases e : l = j <;> simp [Front.move, e, update_apply]
theorem note_dismiss (G : Y.firm.Front) (l n j b) (h : Open' (G.note ∅ (.dismiss l n)) j b) : Open' G j b := by
  unfold Open' at h
  rw [show G.note ∅ (.dismiss l n) = G.move l n .gone from rfl, move_stage] at h
  split_ifs at h
  · rcases h with h | h <;> cases h
  · exact h
theorem note_late (G : Y.firm.Front) (x j b) (h : Open' (G.note ∅ (.late x)) j b) : Open' G j b := by
  cases x with
  | call x named =>
    cases x with
    | restart l =>
      unfold Open' at h ⊢
      by_cases e : j = l
      · subst e
        simp only [Front.note, update_self] at h
        split_ifs at h <;> rcases h with h | h <;> cases h
      · simpa only [Front.note, update_of_ne e] using h
    | _ => exact h
  | _ => exact h
theorem opens_holds (j a) (h : Holds s s') : Holds s (s'.opens true j a) := h
theorem stepped_leaves (x : Y.firm.Step) (s : Home Y) : Leaves (fun r => r.2 = { s with held := r.2.held, shifts := r.2.shifts })
    (stepped (C := C) (Q := Q) (A := A) N key x s) := leaves_map _ fun _ => rfl
theorem moved_holds (x : Y.firm.Move) (h : ∀ j b K, x ≠ .pass j b K) (s : Home Y) :
    Leaves (fun r => Holds s r.2) (moved (C := C) (C' := C') (Q := Q) (A := A) N true key x s) := by
  have same := Holds.refl s
  cases x with
  | pass j b K => exact (h j b K rfl).elim
  | ask z => exact leaves_map _ fun _ => same
  | keys a => exact leaves_map _ fun _ => same
  | hold j y => exact leaves_ite (leaves_map' (stepped_leaves _ s) fun r e => by dsimp only; rw [e]; exact same) same
  | commit j a =>
    show Holds s (ite .. : _ × Home Y).2
    split_ifs <;> exact same
  | audit j a => exact leaves_ite (leaves_map _ fun _ => same) same
  | sums j a t => exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => same) same
  | single j a => exact leaves_ite (leaves_map _ fun _ => same) same
  | dismiss j b => exact holds_of rfl rfl rfl rfl (note_dismiss _ j b)
  | late x =>
    refine leaves_map' (stepped_leaves x s) fun r e => ?_
    dsimp only
    rw [e]
    exact holds_of rfl rfl rfl rfl (note_late _ x)
  | _ => exact same
theorem rooted_holds {j n rid o} (e : s.runs j n = some (rid, o)) : Leaves (fun r => Holds s r.2) (rooted true W key s j n rid o) := by
  simp only [rooted, if_true]
  refine leaves_bind (J := fun r : List Dig × Home Y => r.2 = { s with leaf := r.2.leaf }) (leaves_map _ fun _ => rfl) ?_
  rintro ⟨l, u⟩ hu
  refine leaves_seq _ fun _ => ?_
  dsimp only at hu
  rw [hu]
  refine ⟨fun _ => rfl, fun o' l b h => ?_, fun _ _ m => .inl m⟩
  dsimp only at h ⊢
  rw [move_stage] at h
  by_cases c : l = j ∧ b = Y.lot rid o.crew
  · obtain ⟨rfl, rfl⟩ := c
    rw [update_self, update_self]
    exact ⟨rid, o, e, rfl⟩
  · rw [if_neg c] at h
    have : update s.under j (update (s.under j) (Y.lot rid o.crew) n) l b = s.under l b := by
      by_cases d : l = j
      · subst d; rw [update_self, update_of_ne fun q => c ⟨rfl, q⟩]
      · rw [update_of_ne d]
    rw [this]; exact o' l b h
theorem turn_holds (υ) (x : Batch.Turn Y E) (h : Rides x) (h' : ∀ j t, x ≠ .start j t) (s : Home Y) :
    Leaves (fun r => Holds s r.2) (turn X N true W key υ x s) := by
  have same := Holds.refl s
  cases x with
  | start j t => exact (h' j t rfl).elim
  | cover a => exact h.elim
  | hash z => exact leaves_map _ fun _ => same
  | key named =>
    show Holds s (ite .. : _ × Home Y).2
    split_ifs <;> exact same
  | fix k marks beside =>
    simp only [turn]
    split_ifs with c
    · exact same
    · exact leaves_map _ fun _ => ⟨fun e => (c e).elim, same.2⟩
  | read rid S => exact same
  | draw j => exact leaves_ite same (leaves_map _ fun a => by dsimp only; split <;> exact same)
  | post j n z =>
    refine leaves_seq _ fun a => ?_
    split
    · rename_i e
      exact leaves_ite (leaves_map' (rooted_holds e) fun _ r => r) same
    · exact same
  | collect j n =>
    simp only [turn]
    rcases e : s.runs j n with _ | ⟨rid, o⟩
    · exact same
    simp only [Option.elim_some]
    split_ifs with c
    swap
    · exact same
    refine leaves_seq _ fun a => ?_
    split
    swap
    · exact same
    refine leaves_bind (J := fun u : Home Y => ∃ rows, u = s.forms j rows) (leaves_map _ fun rows => ⟨rows, rfl⟩) ?_
    rintro _ ⟨rows, rfl⟩
    have st (l b) : ((s.forms j rows).front.move j (Y.lot rid o.crew) .ready).stage l b =
        if l = j ∧ b = Y.lot rid o.crew then .ready else s.front.stage l b := move_stage ..
    refine ⟨fun _ => rfl, fun u l b h => ?_, fun b l m => ?_⟩
    · dsimp only at h
      rw [st] at h
      split_ifs at h with d
      · obtain ⟨rfl, rfl⟩ := d
        exact ⟨rid, o, c.2.symm ▸ e, rfl⟩
      · exact u l b h
    · dsimp only at m ⊢
      rw [st]
      by_cases d : b = Y.lot rid o.crew
      · subst d
        rw [update_self] at m
        exact (mem_insert.1 m).symm.imp id fun q => if_pos ⟨q, rfl⟩
      · rw [update_of_ne d] at m; exact .inl m
  | move x =>
    simp only [turn]
    exact leaves_ite (moved_holds x (by rintro j b K rfl; exact h) s) same
/-- A start takes a number on which no run stands. -/
theorem start_holds {g : Fns Y E} {c υ ω} {l : Left Y E} {r : Right Y E} (T : Rel X g key c υ ω l r) (j t) :
    ∀ a ∈ (left X N g key υ (.start j t) l).support, Holds l.1 a.2.1 := by
  obtain ⟨s, ⟨m, u⟩, f⟩ := l
  intro a ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  simp only [turn, runL_ite] at hb
  split_ifs at hb
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 hb]; exact Holds.refl s
  rw [runL_map, runL_ask, eng_start] at hb
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  dsimp only at hz ⊢
  by_cases q : (started X g.hash j t f).1 = none
  · rw [q] at hz
    rw [(PMF.mem_support_pure_iff ..).1 hz]; exact Holds.refl s
  have salt : (f.salt j).isSome := by
    unfold started at q
    rcases e : X.request t with _ | o <;> rw [e] at q
    · exact (q rfl).elim
    · by_contra n
      exact q (congrArg Prod.fst (if_neg fun d => n (by rw [d.2]; rfl)))
  have idle : f.stand j (s.salts j) = .idle := by rw [show s.salts = f.count from T.noted.salts]; exact (T.sound.salt j salt).2.2
  have free : s.runs j (s.salts j) = none := by
    rcases e : s.runs j (s.salts j) with _ | ⟨rid, o⟩
    · rfl
    rcases (T.noted.runs j _ rid o e).2.1 with h | ⟨_, h⟩ | h | ⟨_, _, _, _, h, -⟩ <;> cases idle.symm.trans h
  split
  swap
  · exact Holds.refl s
  refine ⟨fun _ => rfl, fun un l b h => ?_, fun _ _ m => .inl m⟩
  obtain ⟨rid, o, e, d⟩ := un l b h
  refine ⟨rid, o, Eq.trans ?_ e, d⟩
  dsimp only
  by_cases w : l = j
  · subst w
    rw [update_self, update_of_ne fun k => by rw [k, free] at e; cases e]
  · rw [update_of_ne w]

end Stay
open Stay

theorem keepsL : KeepsL := by
  intro p F Y C C' E _ _ _ X _ N _ _ g key c υ ω x l r h T a ha
  have H : Holds l.1 a.2.1 := by
    by_cases e : ∀ j t, x ≠ .start j t
    · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      exact lawWith_leaves (turn_holds υ x h e l.1) _ b hb
    · push Not at e
      obtain ⟨j, t, rfl⟩ := e
      exact start_holds T j t a ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact ⟨H.1, H.2.1, H.2.2, runL_lasts g _ _ b hb⟩

end RobustTables.Chain.Onto
