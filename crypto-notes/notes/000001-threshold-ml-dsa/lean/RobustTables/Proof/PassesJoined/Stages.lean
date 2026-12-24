import RobustTables.Proof.PassesJoined.StagesQuiet
import RobustTables.Proof.PassesJoined.StagesCode

/-! # Batches that have not begun, and the stages before a run -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (mem_path)
open RobustTables.Knitting (tower_port)
set_option linter.unusedSectionVars false
namespace Staging
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' : Sim J C} {D : Set Name} {n : Name}
section Moves
variable (m : Marginal) (fine : X.Fine C U.1 ε) (good : J.Ok C)
include m fine good
/-- A move that is not gone and names nothing is played on the holders. -/
theorem step_move {x : X.Move} (hx : ¬ Ledger.Gone x) (hn : ∀ y k t, x ≠ .name y k t) {r} (h : Step U w Q key g (.inr (.move (.inl x))) u r u') :
    ∃ a, r = some a ∧ (a, u'.state) ∈ (fixed (low g) (Course.shownMoved J.R (Firm.move C U.1 Q key) x u.state)).support ∧ u'.track = u.track := by
  have : (r, u'.up) ∈ ((onDeed U w Q key g _ u).map fun r => (r.1, r.2.up)).support := (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  rw [m p X J C U w Q ε key g fine good] at this
  have c (t : J.Board × Set Item × Prop) : Knit.moving (falsePorts t.1) t.1 (fun x => (fun r => (r, followed t x r)) <$> Knit.play x) t (.inl x : X.Move ⊕ J.R.Turn C) =
      (fun r => (some r.1, r.2, t.1.records)) <$> (fun r => (r, followed t (.inl x) r)) <$> Knit.play (.inl x) := by
    cases x <;> first | exact if_neg hx | exact (hn _ _ _ rfl).elim
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl] at this
  simp only [right, under, Knit.feigned, c] at this
  rw [lawWith_map, tower_port, lawWith_map, lawWith_map, inner_play, below_move] at this
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at this
  obtain ⟨⟨a, s⟩, hy, e⟩ := this
  obtain ⟨k, T, _, w', L', b', N', s'⟩ := u'
  cases e
  exact ⟨a, rfl, hy, rfl⟩
/-- The stages and the live batches are as they were. -/
def Level (s t : Low J C) : Prop := t.1.1.1.1.stage = s.1.1.1.1.stage ∧ t.1.1.1.1.live = s.1.1.1.1.live
def levelInner : J.Inner C → Prop | .inl (.inr (.inl x)) => Peeping (J := J) (C := C) (.inr (.move (.inl x))) ∨ ∃ j y, x = .hold j y | .inl (.inr (.inr x)) => ∃ z, x = .ask z | _ => True
omit m fine good in
theorem below_level {a : Under J C} {x : J.R.Calls C} (hx : levelInner (.inl x)) {s : Low J C} {r} (h : r ∈ (fixed a (below U w Q key x s)).support) : Level s r.2 := by
  rcases x with z | x | x
  · rw [below_hash, PMF.mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl⟩
  · rw [below_move] at h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    suffices e : RobustTables.Run.Note.strip y.2.1 = RobustTables.Run.Note.strip s.1.1.1.1 from ⟨congrArg (·.stage) e, congrArg (·.live) e⟩
    have plain (x : X.Move) (hx : levelInner (J := J) (C := C) (.inl (.inr (.inl x)))) : (∀ (play : (x : X.Move) → X.State → X.Whole (x.Reply × X.State)) s,
        Course.shownMoved J.R play x s = play x s) ∧ (∀ F F' made r, RobustTables.Run.Note.Fronted C F F' made x r → RobustTables.Run.Note.strip F' = RobustTables.Run.Note.strip F) := by
      rcases hx with hx | ⟨j, z, rfl⟩
      swap
      · exact ⟨fun _ _ => rfl, fun _ _ _ _ => id⟩
      cases x with
      | late x =>
        cases x with
        | call x n => cases x <;> first | exact hx.elim | exact ⟨fun _ _ => rfl, fun _ _ _ _ => id⟩
        | _ => first | exact hx.elim | exact ⟨fun _ _ => rfl, fun _ _ _ _ => id⟩
      | _ => first | exact hx.elim | exact ⟨fun _ _ => rfl, fun _ _ _ _ => id⟩
    rw [(plain x hx).1] at hy
    exact (plain x hx).2 _ _ _ _ (fronted hy)
  · obtain ⟨z, rfl⟩ := hx
    rw [below_ask] at h
    split_ifs at h <;> rw [PMF.mem_support_pure_iff] at h <;> rw [h] <;> exact ⟨rfl, rfl⟩
/-- The calls of the cheaters, and holds. -/
def Flat (x : Bytes ⊕ J.Deed C) : Prop := Peeping x ∨ ∃ j y, x = .inr (.move (.inl (.hold j y)))
omit m fine good in
theorem level_feigned {x : Bytes ⊕ J.Deed C} (h : Flat x) (s) : Safely (atop levelInner) (fun _ => True) (Knit.feigned U x s) := by
  obtain ⟨t, O⟩ := s
  have play {y : X.Move} (e : levelInner (J := J) (C := C) (.inl (.inr (.inl y)))) (hn : ∀ z k t, y ≠ .name z k t) :
      Safely (atop levelInner) (fun _ => True) (Knit.feigned U (.inr (.move (.inl y : X.Move ⊕ J.R.Turn C))) (t, O)) := by
    refine Safely.map (P := fun _ => True) (calm_port ?_) fun _ _ => trivial
    cases y <;> first | exact (hn _ _ _ rfl).elim | exact Safely.ite (fun _ => trivial) fun _ => ⟨e, fun _ => trivial⟩
  rcases h with h | ⟨j, y, rfl⟩
  swap
  · exact play (.inr ⟨j, y, rfl⟩) nofun
  rcases x with z | x
  · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | move x =>
    rcases x with x | x
    · exact play (.inl h) (by rintro _ _ _ rfl; exact h)
    · cases x <;> first | exact h.elim | exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  | ask z =>
    refine Safely.map (P := fun _ => True) (Safely.map (P := fun _ => True) (calm_port ?_) fun _ _ => trivial) fun _ _ => trivial
    cases z with
    | pad l e k => exact ⟨trivial, fun _ => Safely.ite (fun _ => ⟨.inl trivial, fun _ => trivial⟩) fun _ => ⟨trivial, fun _ => trivial⟩⟩
    | _ => exact ⟨trivial, fun _ => trivial⟩
  | pairs | keys => exact ⟨trivial, fun _ => trivial⟩
  | secret j => exact Safely.map (P := fun _ => True) (Safely.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial) fun _ _ => trivial
  | _ => exact h.elim
theorem acts_level {α : Type} {c : J.Player C α} (safe : Only Flat c) {a} (h : Acts U w Q key g c u a u') :
    u'.state.1.stage = u.state.1.stage ∧ u'.state.1.live = u.state.1.live :=
  (path_safe (L := fun s t : Sim J C => Level s.low t.low) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.trans a.2⟩)
    (fun _ _ _ _ o e => (step_keeps m fine good (L := Level) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) (fun _ => trivial)
      (fun _ _ o _ e => below_level o e) (level_feigned o _) e).2) safe h).2
theorem acts_fresh {α : Type} {c : J.Player C α} (safe : Only Quiet c) {a} (h : Acts U w Q key g c u a u') (f : Fresh D u) : Fresh D u' :=
  (path_safe (L := fun s t : Sim J C => Fresh D s → Fresh D t) (fun _ => id) (fun _ _ _ a b e => b (a e)) (fun x s r t o e f b hb => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, -⟩ := quietly_of m p X J C U w Q ε key g fine good x s r t o e
    rw [a₁, a₂, a₃, a₄, a₅]; exact f b hb) safe h).2 f
theorem spoil_fresh {r} (h : Step U w Q key g (.inr (.move (.inl (.spoil n)))) u r u') (f : Fresh D u) : Fresh (insert n D) u' := fun b hb => by
  obtain ⟨a, -, e, t⟩ := step_move m fine good id (by intro _ _ _ c; cases c) h
  have k := fronted (C := C) (U := U) (Q := Q) (key := key) (x := .spoil n) e
  have k₁ : u'.state.1.spoiled = (u.state.1.note _ (.spoil n)).spoiled := congrArg (·.spoiled) k
  have k₂ : u'.state.1.chosen = (u.state.1.note _ (.spoil n)).chosen := congrArg (·.chosen) k
  obtain ⟨a₁, a₂, a₃⟩ := f b fun c => hb (.inr c)
  rw [t, k₁, k₂]
  simp only [Front.note]
  split_ifs
  · exact ⟨a₁, a₂, a₃⟩
  · exact ⟨fun c => c.elim (fun c => hb (.inl c)) a₁, a₂, a₃⟩
/-- A lock sets the stage of its party alone. -/
theorem lock_stage {j a} (h : Acts U w Q key g (Option.join <$> passed (Round.honest j (.lock n))) u a u') :
    (a ≠ none → u'.state.1.stage j n = .locked) ∧ ∀ l ≠ j, u'.state.1.stage l n = u.state.1.stage l n := by
  obtain ⟨b, ⟨r, t, s, k⟩, rfl⟩ := path_map.1 h
  obtain ⟨y, rfl, e, -⟩ := step_move m fine good id (by intro _ _ _ c; cases c) s
  obtain ⟨rfl, rfl⟩ := k
  rcases fronted (C := C) (U := U) (Q := Q) (key := key) (x := .lock j n) e with ⟨e₁, e₂⟩ | ⟨-, -, e₂⟩
  · exact ⟨fun c => (c e₁).elim, fun l _ => by rw [show u'.state.1 = _ from e₂]⟩
  · have : u'.state.1.stage = (u.state.1.move j n .locked).stage := congrArg (·.stage) e₂
    rw [this]
    exact ⟨fun _ => by simp [Front.move], fun l hl => by simp [Front.move, hl]⟩
/-- A party that is locked becomes ready. -/
theorem ready_stage {j a} (h : Acts U w Q key g ((fun _ => ()) <$> passed (Notice.honest j (.ready n))) u a u') (locked : u.state.1.stage j n = .locked)
    (f : n ∉ u.state.1.spoiled) : u'.state.1.stage j n = .ready ∧ n ∈ u'.state.1.live ∧ ∀ l ≠ j, u'.state.1.stage l n = u.state.1.stage l n := by
  obtain ⟨c, e₀, safe⟩ : ∃ c : X.Player Unit, Notice.honest j (.ready n) = .ask (.inr (.ready j n)) (fun _ => c) ∧ Only Flat (passed (J := J) (C := C) c) :=
    ⟨_, rfl, only_passed (Safely.forM fun y _ => by cases y <;> first | trivial | exact ⟨.inr ⟨_, _, rfl⟩, fun _ => trivial⟩)⟩
  rw [e₀] at h
  obtain ⟨b, ⟨r, t, s, k⟩, -⟩ := path_map.1 h
  obtain ⟨y, rfl, e, -⟩ := step_move m fine good id (by intro _ _ _ c; cases c) s
  have e₂ : RobustTables.Run.Note.strip t.state.1 = RobustTables.Run.Note.strip (u.state.1.note _ (.ready j n)) :=
    fronted (C := C) (U := U) (Q := Q) (key := key) (x := .ready j n) e
  have e₃ : t.state.1.stage = (u.state.1.note _ (.ready j n)).stage := congrArg (·.stage) e₂
  have e₄ : t.state.1.live = (u.state.1.note _ (.ready j n)).live := congrArg (·.live) e₂
  have l := acts_level m fine good safe k
  rw [l.1, l.2, e₃, e₄]
  simp only [Front.note, if_pos (And.intro locked f)]
  exact ⟨by simp [Front.move], Set.mem_insert _ _, fun l hl => by simp [Front.move, hl]⟩
end Moves
theorem acts_order {Z : J.Cheats C} {x σ r} (h : r ∈ (simOrder U w Q key Z g x σ).support) : Acts U w Q key g (Knit.network Z x σ.1) σ.2 (r.1, r.2.1) r.2.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact mem_path.1 hy
theorem flat_tell (tells : Tells) {Z : J.Cheats C} (x) (N : J.Net Z.σ) : Only Flat (Knit.tell Z x N) := (peeping_tell tells x N).mono (fun _ => .inl) fun _ => id
end Staging
open Staging

theorem stages_of (m : Marginal) (tells : Tells) : Stages := fun p X J _ _ _ C U w Q ε key g fine good Z σ D f => by
  refine ⟨fun x hx r hr => acts_fresh m fine good (quiet_order tells hx _) (acts_order hr) f, fun n r hr => ?_, fun n _ _ => ⟨fun r hr => .inr fun all => ?_, fun new locked r hr => .inr ?_⟩⟩
  · obtain ⟨y, t, h₁, h₂⟩ := path_bind.1 (acts_order hr)
    have f₁ := acts_fresh m fine good (quiet_tell tells _ _) h₁ f
    rcases path_ite.1 h₂ with ⟨⟨z, hz, -⟩, h₃⟩ | ⟨-, -, e⟩
    · obtain ⟨a, t', h₄, e, e'⟩ := path_bind.1 h₃
      refine ⟨e' ▸ spoil_fresh m fine good (path_call.1 h₄) f₁, fun c => ?_⟩
      rw [(Prod.mk.inj e).1] at c
      rw [c] at hz; cases hz
    · rw [e]; exact ⟨fun b hb => f₁ b fun c => hb (.inr c), fun _ => f₁⟩
  · obtain ⟨y, t, h₁, e, e'⟩ := path_bind.1 (acts_order hr)
    obtain ⟨a, t₁, h₂, h₃⟩ := path_bind.1 h₁
    obtain ⟨b, t₂, h₄, e₂, e₂'⟩ := path_bind.1 h₃
    have l := (acts_level m fine good (flat_tell tells _ _) h₄).1
    have k (i : ℕ) {f : Fin i → p.Party} (inj : Injective f) {v : Fin i → Option Dig} {s s' : Sim J C}
        (h : Acts U w Q key g (each i fun j => if f j ∈ X.crew n \ C then Option.join <$> passed (Round.honest (f j) (.lock n)) else pure none) s v s') :
        (∀ j, f j ∈ X.crew n \ C → v j ≠ none → s'.state.1.stage (f j) n = .locked) ∧ ∀ l, (∀ j, l ≠ f j) → s'.state.1.stage l n = s.state.1.stage l n := by
      induction i generalizing s with
      | zero => obtain ⟨-, rfl⟩ := h; exact ⟨fun j => j.elim0, fun _ _ => rfl⟩
      | succ i ih =>
        rw [each_succ] at h
        obtain ⟨a₀, s₁, g₁, g₂⟩ := path_bind.1 h
        obtain ⟨v', s₂, g₃, rfl, rfl⟩ := path_bind.1 g₂
        obtain ⟨b₁, b₂⟩ := ih (f := fun j => f j.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) g₃
        have one : (f 0 ∈ X.crew n \ C → a₀ ≠ none → s₁.state.1.stage (f 0) n = .locked) ∧ ∀ l ≠ f 0, s₁.state.1.stage l n = s.state.1.stage l n := by
          rcases path_ite.1 g₁ with ⟨-, c⟩ | ⟨c, -, rfl⟩
          · exact ⟨fun _ => (lock_stage m fine good c).1, (lock_stage m fine good c).2⟩
          · exact ⟨fun d => (c d).elim, fun _ _ => rfl⟩
        refine ⟨Fin.cases (fun c d => ?_) b₁, fun l hl => (b₂ l fun j => hl _).trans (one.2 l (hl 0))⟩
        exact (b₂ _ fun j e => Fin.succ_ne_zero j (inj e).symm).trans (one.1 c d)
    intro j hj
    rw [e', e₂', l]
    refine (k p.N injective_id h₂).1 j hj fun c => all j (mem_sdiff.1 hj).1 ?_
    rw [(Prod.mk.inj e).1, e₂]
    exact (if_neg fun d => (mem_sdiff.1 hj).2 (mem_inter.1 d).2).trans c
  · obtain ⟨_, t, h₁, h₂⟩ := path_bind.1 (acts_order hr)
    have l := acts_level m fine good (flat_tell tells _ _) h₂
    have k (L : List p.Party) (nodup : L.Nodup) {s s' : Sim J C} (fs : Fresh D s) (ls : ∀ j ∈ L, s.state.1.stage j n = .locked) {v}
        (h : Acts U w Q key g (L.forM fun j => (fun _ => ()) <$> passed (Notice.honest j (.ready n))) s v s') :
        (∀ j ∈ L, s'.state.1.stage j n = .ready) ∧ (L ≠ [] ∨ n ∈ s.state.1.live → n ∈ s'.state.1.live) ∧ ∀ j ∉ L, s'.state.1.stage j n = s.state.1.stage j n := by
      induction L generalizing s with
      | nil => obtain ⟨-, rfl⟩ := h; exact ⟨nofun, fun c => c.resolve_left fun d => d rfl, fun _ _ => rfl⟩
      | cons j L ih =>
        obtain ⟨_, s₁, g₁, g₂⟩ := path_bind.1 (show Acts U w Q key g (_ >>= fun _ => L.forM _) s v s' from h)
        obtain ⟨a₁, a₂, a₃⟩ := ready_stage m fine good g₁ (ls j List.mem_cons_self) (fs n new).1
        obtain ⟨hj, nd⟩ := List.nodup_cons.1 nodup
        obtain ⟨b₁, b₂, b₃⟩ := ih nd (acts_fresh m fine good (only_map (quiet_notice _ _)) g₁ fs)
          (fun l hl => (a₃ l fun e => hj (e ▸ hl)).trans (ls l (List.mem_cons_of_mem _ hl))) g₂
        refine ⟨fun l hl => ?_, fun _ => b₂ (.inr a₂), fun l hl => (b₃ l fun c => hl (List.mem_cons_of_mem _ c)).trans (a₃ l fun e => hl (e ▸ List.mem_cons_self))⟩
        rcases List.mem_cons.1 hl with rfl | c
        exacts [(b₃ _ hj).trans a₁, b₁ l c]
    obtain ⟨a₁, a₂, -⟩ := k _ (nodup_toList _) f (fun j hj => locked j (mem_toList.1 hj)) h₁
    refine ⟨fun j hj => by rw [l.1]; exact a₁ j (mem_toList.2 hj), l.2 ▸ a₂ (.inl fun c => ?_)⟩
    have few : #C < #(X.crew n) := by
      have := fine.ok.crews n; have := (card_le_card fine.sub).trans fine.card.le; have := fine.ok.holders; omega
    obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card few
    exact List.ne_nil_of_mem (mem_toList.2 (mem_sdiff.2 ⟨hj, hc⟩)) c

end RobustTables.Passes.Onward
