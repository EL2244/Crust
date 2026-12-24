import RobustTables.Proof.PassesJoined.Watch
import RobustTables.Proof.Blame.WatchRecord

/-! # What a call adds to the record -/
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
open RobustTables.Sworn (under_inv)
open RobustTables.Blame.Watching (safely_all safely_serve safely_via keep_first)
set_option linter.unusedSectionVars false
namespace Watching
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
/-- The further oracles beside names and steps. -/
def Aside : J.Extra C → Prop | .inl (.name ..) | .inl (.step ..) => False | _ => True
def asideInner : J.Inner C → Prop := Sum.elim (fun _ => True) Aside
def asideOver : (J.Inner C ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → Prop
  | .inl (.inl z) => asideInner z | .inr (.prove ..) => False | _ => True
/-- The calls that hash no name and no step. -/
def Unhashed : Bytes ⊕ J.Deed C → Prop | .inr (.ask z) => Aside (.inl z) | .inr (.prove ..) => False | _ => True
section Code
variable {α : Type}
abbrev Calmly (c : J.Over C (J.Inner C) Inner.Val α) : Prop := Safely asideOver (fun _ => True) c
theorem calm_port {c : Prog (J.Inner C) Inner.Val α} (h : Safely asideInner (fun _ => True) c) : Calmly (port c) :=
  safely_via (ok := fun | .inl z => asideInner z | .inr _ => True) (by rintro (z | z) e <;> exact ⟨e, fun _ => trivial⟩)
    (safely_via (P := fun _ => True) (k := fun z => call (R := Two Inner.Val (Scheme.Call.Reply J.Y.Γ p.N)) (.inl z)) (fun _ e => And.intro e fun _ => trivial) h)
theorem calm_service (x : J.Y.Γ.Call p.N) : Calmly (service (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem safe_play (x : X.Move ⊕ J.R.Turn C) : Safely asideInner (fun _ => True) (Knit.play x) := ⟨trivial, fun _ => trivial⟩
theorem safe_extra (B : J.Board) {z : J.Extra C} (h : Aside z) : Safely asideInner (fun _ => True) ((falsePorts B).extra z) := by
  rcases z with z | z
  · cases z with
    | pad l e k => exact ⟨trivial, fun _ => Blame.Safely.ite (fun _ => (safe_play _).map fun _ _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩⟩
    | _ => exact ⟨h, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem safe_world (B : J.Board) (src runs side) : Safely asideInner (fun _ => True) ((falsePorts (C := C) B).world src runs side) :=
  ⟨trivial, fun _ => Blame.Safely.map (Blame.Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => (safe_play _).map fun _ _ => trivial) trivial) fun _ _ => trivial⟩
theorem calm_deed (B : J.Board) (O : J.Oath C) {x : J.Deed C} (h : Unhashed (.inr x)) : Calmly (deed U (falsePorts B) B O True x) := by
  cases x with
  | move | fix => trivial
  | ask z => exact (calm_port (safe_extra B h)).map fun _ _ => trivial
  | pairs => exact (calm_port (safe_extra B (z := .inr ()) trivial)).map fun _ _ => trivial
  | keys => exact (calm_service _).map fun _ _ => trivial
  | secret j => exact Blame.Safely.ite (fun _ => (calm_service _).map fun _ _ => trivial) fun _ => trivial
  | prove => exact h.elim
  | answer l z σ =>
    refine Blame.Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Blame.Safely.ite (fun _ => (calm_port (safe_extra B (z := .inl (.summary z)) trivial)).bind fun _ _ => (calm_service _).bind fun _ _ => Blame.Safely.ite
        (fun _ => (calm_port (safe_world ..)).bind fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial) fun _ => trivial
  | sign j l d mine ψ =>
    exact Blame.Safely.map (P := fun _ => True) (Blame.Safely.ite (fun _ => trivial) fun _ => (calm_port (safe_play _)).bind fun _ _ => (calm_port (safe_play _)).bind fun _ _ =>
      Blame.Safely.ite (fun _ => (calm_port (safe_extra B (z := .inl (.sketch s(j, l) d)) trivial)).bind fun _ _ => calm_service _) fun _ => trivial) fun _ _ => trivial
  | point i j l d ψ ψ' σ σ' =>
    refine Blame.Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      refine Blame.Safely.ite (fun _ => (calm_port (safe_extra B (z := .inl (.sketch s(j, l) d)) trivial)).bind fun _ _ => (calm_service _).bind fun _ _ =>
        (calm_service _).bind fun _ _ => ?_) fun _ => trivial
      split
      exacts [(calm_port (safe_world ..)).map fun _ _ => trivial, trivial]
theorem safe_recorded (B B' : J.Board) (x : J.R.Turn C) (r) : Safely asideInner (fun _ => True) (Knit.recorded (falsePorts B) B' x r) := by
  cases x with
  | start j b y => cases r; exacts [trivial, (safe_play _).map fun _ _ => trivial]
  | reply j b y =>
    cases r with
    | none => trivial
    | some m =>
      simp only [Knit.recorded]
      cases B'.records j b; exacts [trivial, (safe_play _).map fun _ _ => trivial]
  | root j b y => cases r <;> trivial
  | _ => trivial
theorem calm_feigned {x : Bytes ⊕ J.Deed C} (h : Unhashed x) (s) : Calmly (Knit.feigned U x s) := by
  obtain ⟨s, O⟩ := s
  rcases x with z | x
  · exact (calm_port (c := call (R := Inner.Val) (.inl (.inl z))) ⟨trivial, fun _ => trivial⟩).map fun _ _ => trivial
  cases x with
  | move x =>
    refine (calm_port ?_).map fun _ _ => trivial
    rcases x with x | x
    · cases x <;> first
        | exact Blame.Safely.ite (fun _ => trivial) fun _ => ((safe_play _).map fun _ _ => trivial).map (P := fun _ => True) fun _ _ => trivial
        | exact ((safe_play _).map fun _ _ => trivial).map (P := fun _ => True) fun _ _ => trivial
    · exact ((safe_play _).map (P' := fun _ => True) fun _ _ => trivial).bind fun _ _ => (safe_recorded ..).bind fun _ _ => trivial
  | _ => exact (calm_deed _ O h).map fun _ _ => trivial
theorem quiet_whole {x : Bytes ⊕ J.Deed C} (h : Unhashed x) (u : Upper J C) : Safely (Sum.elim (fun _ => True) Aside) (fun _ => True) (Onward.whole U w Q key x u) := by
  refine Blame.Safely.map (P := fun _ => True) (safely_serve (ok := asideInner) ?_ (safely_serve (ok := asideInner) ?_
    (safely_serve (ok := fun | .inl z => asideInner z | .inr _ => True) ?_ (safely_serve ?_ (calm_feigned h _) _) _) _) _) fun _ _ => trivial
  · rintro (z | z) s e
    · exact safely_via (ok := fun _ => True) (k := fun z => call (R := Oracle.Val) (.inl z)) (fun _ _ => And.intro trivial fun _ => trivial) (safely_all (fun _ => trivial) _)
    · exact ⟨e, fun _ => trivial⟩
  · rintro (z | z | z) s e <;> exact ⟨e, fun _ => trivial⟩
  · rintro (z | z) s e
    · exact ⟨e, fun _ => trivial⟩
    · cases z <;> first | trivial | exact fun _ => trivial
  · rintro ((z | z) | z) s e
    · exact ⟨e, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => trivial⟩
    · cases z with
      | prove => exact e.elim
      | answer => exact fun _ => trivial
theorem quiet_recorded {v : Val J C} {c : J.Code C α} (h : Safely (Sum.elim (fun _ => True) Aside) (fun _ => True) c) (T) :
    ∀ r ∈ (fixed g (c.serve (recording v) T)).support, r.2 = T := by
  induction c with
  | ret a => intro r hr; rw [mem_fixed_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hr
  | ask z k ih =>
    intro r hr
    have e : after g v z T = T := by
      rcases z with z | z | z
      · rfl
      · cases z <;> first | rfl | exact h.1.elim
      · rfl
    change r ∈ (fixed g (recording v z T >>= fun r => (k r.1).serve (recording v) r.2)).support at hr
    rw [fixed_bind, fixed_recording, PMF.pure_bind, e] at hr
    exact ih _ (h.2 _) r hr
end Code

/-! ## The record grows -/
/-- The second record holds the first. -/
def Within (T T' : Chains J C) : Prop := (∀ z a, T.1 z = some a → T'.1 z = some a) ∧ ∀ y v, T.2 y = some v → T'.2 y = some v
theorem within_after (v : Val J C) (z T) : Within T (after g v z T) := by
  rcases z with z | z | z
  · exact ⟨fun _ _ => id, fun _ _ => id⟩
  · cases z with
    | name j c => exact ⟨keep_first _ _ _, keep_first _ _ _⟩
    | step n d e => exact ⟨keep_first _ _ _, fun _ _ => id⟩
    | _ => exact ⟨fun _ _ => id, fun _ _ => id⟩
  · exact ⟨fun _ _ => id, fun _ _ => id⟩
theorem within_recorded {α : Type} (v : Val J C) (c : J.Code C α) (T) : ∀ r ∈ (fixed g (c.serve (recording v) T)).support, Within T r.2 := fun r hr =>
  (Path.keeps (I := fun _ => True) (L := Within) (fun _ => ⟨fun _ _ => id, fun _ _ => id⟩)
    (fun _ _ _ a b => ⟨fun z y e => b.1 z y (a.1 z y e), fun z y e => b.2 z y (a.2 z y e)⟩) (fun z T a t h _ => by
      rw [fixed_recording, PMF.mem_support_pure_iff] at h
      exact ⟨trivial, (Prod.mk.inj h).2 ▸ within_after v z T⟩) (mem_fixed_serve.1 hr) trivial).2
theorem Within.freed {T T' : Chains J C} (h : Within T T') (f : Freed T) : Freed T' :=
  let ⟨x, v, st, d, t, a, b, c⟩ := f; ⟨x, v, st, d, t, a.mono h.1, h.2 x v b, c⟩
/-- The second record of calls on chains of runs holds the first. -/
def Holds (T T' : Trail J) : Prop := ∀ z a, T z = some a → T' z = some a
theorem Holds.knotted {T T' : Trail J} (h : Holds T T') (k : Knotted T) : Knotted T' := fun e =>
  k ⟨fun z z' a a' x y => e.1 z z' a a' (h _ _ x) (h _ _ y), fun x d d' t c => e.2 x d d' t (c.mono h)⟩
theorem holds_trailed {α : Type} (c : Links J C) (x : Prog (J.R.Extra C) Course.Extra.Val α) (T : Trail J) :
    ∀ r ∈ (fixed c (x.serve trailing T)).support, Holds T r.2 := fun r hr =>
  (Path.keeps (I := fun _ => True) (L := Holds) (fun _ _ _ => id) (fun _ _ _ a b z y e => b z y (a z y e)) (fun z T a t h _ => by
      rw [fixed_trailing, PMF.mem_support_pure_iff] at h
      refine ⟨trivial, (Prod.mk.inj h).2 ▸ ?_⟩
      cases z; exacts [keep_first _ _ _, fun _ _ => id]) (mem_fixed_serve.1 hr) trivial).2
theorem below_holds (a : Under J C) (x : J.R.Calls C) (s : Low J C) : ∀ r ∈ (fixed a (below U w Q key x s)).support, Holds s.2 r.2.2 := fun r hr => by
  rcases x with z | x | x
  · rw [below_hash, PMF.mem_support_pure_iff] at hr; rw [hr]; exact fun _ _ => id
  · rw [below_move] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact fun _ _ => id
  · rw [below_turn] at hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact holds_trailed _ _ _ y hy
theorem inner_note (N : Note J C) (T : Trail J) (z) (u : Note J C × Low J C × Unit) (e : N ⊆ u.1 ∧ Holds T u.2.1.2) :
    ∀ r ∈ (inner U w Q key g z u).support, N ⊆ r.2.1 ∧ Holds T r.2.2.1.2 := fun r hr => by
  obtain ⟨M, s, ⟨⟩⟩ := u
  rw [← lawWith_call (inner U w Q key g)] at hr
  rcases z with z | z | z
  · rw [inner_call] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨e.1, fun z a k => below_holds _ _ _ y hy z a (e.2 z a k)⟩
  · erw [inner_more, PMF.mem_support_pure_iff] at hr
    rw [hr]; exact ⟨List.Subset.trans e.1 (Knitting.subset_noted ..), e.2⟩
  · erw [inner_keys, PMF.mem_support_pure_iff] at hr
    rw [hr]; exact e
/-- The records of calls grow. -/
theorem step_grows {x u r u'} (h : Step U w Q key g x u r u') : u.note ⊆ u'.note ∧ Holds u.trail u'.trail :=
  under_inv (P := fun s : Log J C × Keys J.Y × Note J C × Low J C × Unit => u.note ⊆ s.2.2.1 ∧ Holds u.trail s.2.2.2.1.2)
    (under_inv (P := fun s : Keys J.Y × Note J C × Low J C × Unit => u.note ⊆ s.2.1 ∧ Holds u.trail s.2.2.1.2) (under_inv (inner_note u.note u.trail) _) _) _ x (levelled u)
    ⟨List.Subset.refl _, fun _ _ => id⟩ (r, levelled u') (onDeed_flat x u ▸ (PMF.mem_support_map_iff ..).2 ⟨(r, u'), h, rfl⟩)
theorem step_note {x u r u'} (h : Step U w Q key g x u r u') : u.note ⊆ u'.note := (step_grows h).1
theorem step_trail {x u r u'} (h : Step U w Q key g x u r u') : ∀ z a, u.trail z = some a → u'.trail z = some a := (step_grows h).2
theorem whole_name (j c) (u : Upper J C) : Onward.whole U w Q key (.inr (.ask (.name j c))) u =
    (fun a : J.Y.Dg => (a, u.1, u.2.1, u.2.2.1, Knitting.noted (.name j c) a u.2.2.2.1, u.2.2.2.2)) <$> extra (.inl (.name j c)) := rfl
theorem whole_step (n d e) (u : Upper J C) : Onward.whole U w Q key (.inr (.ask (.step n d e))) u =
    (fun a : J.Y.Dg × (J.accounting C).Coins => (a, u)) <$> extra (.inl (.step n d e)) := rfl
end Watching
open Watching

theorem recorded : Recorded := fun p X J _ _ _ C U w Q ε key g _ _ x u r u' h => by
  have n := step_grows h
  rw [Step, onDeed_eq] at h
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  have k := within_recorded _ _ _ y hy
  refine ⟨rfl, fun b => b.imp (·.mono n.1) (Or.imp k.freed (Or.imp .inl n.2.knotted)), k.1, k.2, ?_⟩
  have quiet (q : Unhashed x) : y.2 = u.chains := quiet_recorded (quiet_whole q _) _ y hy
  rcases x with z | x
  · exact quiet trivial
  cases x with
  | prove => trivial
  | ask z =>
    cases z with
    | name j c =>
      rw [whole_name, serve_map, mem_fixed_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Knit.extra, own, serve_call, fixed_recording, PMF.mem_support_pure_iff] at ha
      rw [ha]; rfl
    | step n d e =>
      rw [whole_step, serve_map, mem_fixed_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Knit.extra, own, serve_call, fixed_recording, PMF.mem_support_pure_iff] at ha
      rw [ha]; rfl
    | _ => exact quiet trivial
  | _ => exact quiet trivial

end RobustTables.Passes.Onward
