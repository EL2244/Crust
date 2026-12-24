import RobustTables.Proof.Blame.Watch
import RobustTables.Proof.Sworn.Join

/-! # What a call adds to the record -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Watching
section General
variable {Z Z' σ α : Type} {V : Z → Type} {V' : Z' → Type} {ok : Z → Prop} {ok' : Z' → Prop} {P : α → Prop}
theorem safely_all (h : ∀ x, ok x) (c : Prog Z V α) : Safely ok (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
theorem safely_serve {k : (x : Z) → σ → Prog Z' V' (V x × σ)} (h : ∀ x s, ok x → Safely ok' (fun _ => True) (k x s)) {c : Prog Z V α} (hc : Safely ok P c) (s : σ) :
    Safely ok' (fun _ => True) (c.serve k s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw l c ih => exact fun b => ih b (hc b) s
  | ask x c ih => exact (h x s hc.1).bind fun r _ => ih r.1 (hc.2 r.1) r.2
theorem safely_via {k : (x : Z) → Prog Z' V' (V x)} (h : ∀ x, ok x → Safely ok' (fun _ => True) (k x)) {c : Prog Z V α} (hc : Safely ok P c) :
    Safely ok' (fun _ => True) (c.via k) := by
  induction c with
  | ret a => trivial
  | draw l c ih => exact fun b => ih b (hc b)
  | ask x c ih => exact (h x hc.1).bind fun r _ => ih r (hc.2 r)
end General

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}
/-- The further oracles beside names and steps. -/
def Aside : Y.Extra C → Prop | .inl (.name ..) | .inl (.step ..) => False | _ => True
def asideInner : Y.Inner C → Prop := Sum.elim (fun _ => True) Aside
def asideOver : (Y.Inner C ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → Prop
  | .inl (.inl z) => asideInner z | .inr (.prove ..) => False | _ => True
/-- The calls that hash no name and no step. -/
def Quiet : Bytes ⊕ Y.Deed C → Prop | .inr (.ask z) => Aside (.inl z) | .inr (.prove ..) => False | _ => True
section Code
variable {α : Type}
abbrev Calmly (c : Y.Over C (Y.Inner C) Inner.Val α) : Prop := Safely asideOver (fun _ => True) c
theorem calm_port {c : Prog (Y.Inner C) Inner.Val α} (h : Safely asideInner (fun _ => True) c) : Calmly (port c) :=
  safely_via (ok := fun | .inl z => asideInner z | .inr _ => True) (by rintro (z | z) e <;> exact ⟨e, fun _ => trivial⟩)
    (safely_via (P := fun _ => True) (k := fun z => call (R := Two Inner.Val (Scheme.Call.Reply Y.Γ p.N)) (.inl z)) (fun _ e => And.intro e fun _ => trivial) h)
theorem calm_service (x : Y.Γ.Call p.N) : Calmly (service (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem safe_play (x : X.Move) : Safely asideInner (fun _ => True) (Ledger.play (Y := Y) (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem safe_extra (F : X.Front) {z : Y.Extra C} (h : Aside z) : Safely asideInner (fun _ => True) ((falsePorts F).extra z) := by
  rcases z with z | z
  · cases z with
    | pad l e k => exact ⟨trivial, fun _ => Safely.ite (fun _ => (safe_play _).map fun _ _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩⟩
    | _ => exact ⟨h, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem safe_world (F : X.Front) (src side) : Safely asideInner (fun _ => True) ((falsePorts (Y := Y) (C := C) F).world src side) :=
  ⟨trivial, fun _ => Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => (safe_play _).map fun _ _ => trivial) trivial⟩
theorem calm_deed (F : X.Front) (O : Y.Oath C) {x : Y.Deed C} (h : Quiet (.inr x)) : Calmly (deed C' (falsePorts F) F O True x) := by
  cases x with
  | move | fix => trivial
  | ask z => exact (calm_port (safe_extra F h)).map fun _ _ => trivial
  | pairs => exact (calm_port (safe_extra F (z := .inr ()) trivial)).map fun _ _ => trivial
  | keys => exact (calm_service _).map fun _ _ => trivial
  | secret j => exact Safely.ite (fun _ => (calm_service _).map fun _ _ => trivial) fun _ => trivial
  | prove => exact h.elim
  | answer l z σ =>
    refine Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Safely.ite (fun _ => (calm_port (safe_extra F (z := .inl (.summary z)) trivial)).bind fun _ _ => (calm_service _).bind fun _ _ => Safely.ite
        (fun _ => (calm_port (safe_world ..)).bind fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial) fun _ => trivial
  | sign j l d mine ψ =>
    exact Safely.map (P := fun _ => True) (Safely.ite (fun _ => trivial) fun _ => (calm_port (safe_play _)).bind fun _ _ => (calm_port (safe_play _)).bind fun _ _ =>
      Safely.ite (fun _ => (calm_port (safe_extra F (z := .inl (.sketch s(j, l) d)) trivial)).bind fun _ _ => calm_service _) fun _ => trivial) fun _ _ => trivial
  | point i j l d ψ ψ' σ σ' =>
    refine Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      refine Safely.ite (fun _ => (calm_port (safe_extra F (z := .inl (.sketch s(j, l) d)) trivial)).bind fun _ _ => (calm_service _).bind fun _ _ =>
        (calm_service _).bind fun _ _ => ?_) fun _ => trivial
      split
      exacts [(calm_port (safe_world ..)).map fun _ _ => trivial, trivial]
theorem calm_feigned {x : Bytes ⊕ Y.Deed C} (h : Quiet x) (s) : Calmly (feigned' C' x s) := by
  obtain ⟨⟨F, made⟩, O⟩ := s
  rcases x with z | x
  · exact (calm_port (c := lift (call _)) ⟨trivial, fun _ => trivial⟩).map fun _ _ => trivial
  cases x with
  | move x =>
    refine Safely.ite (fun _ => trivial) fun _ => ?_
    cases x <;> exact (calm_port (safe_play _)).map fun _ _ => trivial
  | _ => exact (calm_deed F O h).map fun _ _ => trivial
theorem quiet_whole {x : Bytes ⊕ Y.Deed C} (h : Quiet x) (u : Upper Y C) : Safely (Sum.elim (fun _ => True) Aside) (fun _ => True) (whole C' Q key x u) := by
  refine Safely.map (P := fun _ => True) (safely_serve (ok := asideInner) ?_ (safely_serve (ok := asideInner) ?_
    (safely_serve (ok := fun | .inl z => asideInner z | .inr _ => True) ?_ (safely_serve ?_ (calm_feigned h _) _) _) _) _) fun _ _ => trivial
  · rintro ((z | z) | z) s e
    · exact ⟨trivial, fun _ => trivial⟩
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
theorem quiet_recorded {v : Val Y C} {c : Y.Code C α} (h : Safely (Sum.elim (fun _ => True) Aside) (fun _ => True) c) (R) :
    ∀ r ∈ (fixed g (c.serve (recording v) R)).support, r.2 = R := by
  induction c with
  | ret a => intro r hr; rw [mem_fixed_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hr
  | ask z k ih =>
    intro r hr
    have e : after g v z R = R := by
      rcases z with z | z | z
      · rfl
      · cases z <;> first | rfl | exact h.1.elim
      · rfl
    change r ∈ (fixed g (recording v z R >>= fun r => (k r.1).serve (recording v) r.2)).support at hr
    rw [fixed_bind, fixed_recording, PMF.pure_bind, e] at hr
    exact ih _ (h.2 _) r hr
end Code

/-! ## The record grows -/
/-- The second record holds the first. -/
def Within (R R' : Chains Y C) : Prop := (∀ z a, R.1 z = some a → R'.1 z = some a) ∧ ∀ y v, R.2 y = some v → R'.2 y = some v
theorem keep_first {Z : Type} {V : Z → Type} {_ : DecidableEq Z} (T : (z : Z) → Option (V z)) (x : Z) (w : Option (V x)) (z a) (h : T z = some a) :
    update T x (T x <|> w) z = some a := by
  by_cases e : z = x
  · subst e; rw [update_self, h]; rfl
  · rwa [update_of_ne e]
theorem within_after (v : Val Y C) (z R) : Within R (after g v z R) := by
  rcases z with z | z | z
  · exact ⟨fun _ _ => id, fun _ _ => id⟩
  · cases z with
    | name j c => exact ⟨keep_first _ _ _, keep_first _ _ _⟩
    | step n d e => exact ⟨keep_first _ _ _, fun _ _ => id⟩
    | _ => exact ⟨fun _ _ => id, fun _ _ => id⟩
  · exact ⟨fun _ _ => id, fun _ _ => id⟩
theorem within_recorded {α : Type} (v : Val Y C) (c : Y.Code C α) (R) : ∀ r ∈ (fixed g (c.serve (recording v) R)).support, Within R r.2 := fun r hr =>
  (Path.keeps (I := fun _ => True) (L := Within) (fun _ => ⟨fun _ _ => id, fun _ _ => id⟩)
    (fun _ _ _ a b => ⟨fun z y e => b.1 z y (a.1 z y e), fun z y e => b.2 z y (a.2 z y e)⟩) (fun z R a t h _ => by
      rw [fixed_recording, PMF.mem_support_pure_iff] at h
      exact ⟨trivial, (Prod.mk.inj h).2 ▸ within_after v z R⟩) (mem_fixed_serve.1 hr) trivial).2
theorem Within.freed {R R' : Chains Y C} (h : Within R R') (f : Freed R) : Freed R' :=
  let ⟨x, v, st, d, t, a, b, c⟩ := f; ⟨x, v, st, d, t, a.mono h.1, h.2 x v b, c⟩
theorem inner_note (N : Note Y C) (z) (u : Note Y C × X.State × Unit) (e : N ⊆ u.1) : ∀ r ∈ (inner C' Q key g z u).support, N ⊆ r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z | z <;> obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
  exacts [e, List.Subset.trans e (subset_noted ..), e]
/-- The record of calls grows. -/
theorem step_note {x u r u'} (h : Step C' Q key g x u r u') : u.note ⊆ u'.note := by
  have : (r, u'.up) ∈ ((onDeed C' Q key g x u).map fun r => (r.1, r.2.up)).support := (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  rw [onDeed_up, fixed_whole] at this
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 this
  have k := under_inv (P := fun w : Log Y C × Keys Y × Note Y C × X.State × Unit => u.note ⊆ w.2.2.1)
    (under_inv (P := fun w : Keys Y × Note Y C × X.State × Unit => u.note ⊆ w.2.1) (under_inv (inner_note u.note) _) _) _ x _ (List.Subset.refl _) y hy
  rwa [show u'.note = y.2.2.2.2.1 from (congrArg (·.2.2.2.2.1) e).symm]
theorem whole_name (j c) (u : Upper Y C) : whole C' Q key (.inr (.ask (.name j c))) u =
    (fun a : Y.Dg => (a, u.1, u.2.1, u.2.2.1, Sworn.noted (.name j c) a u.2.2.2.1, u.2.2.2.2)) <$> extra (.inl (.name j c)) := rfl
theorem whole_step (n d e) (u : Upper Y C) : whole C' Q key (.inr (.ask (.step n d e))) u =
    (fun a : Y.Dg × (Y.accounting C).Coins => (a, u)) <$> extra (.inl (.step n d e)) := rfl
end Watching
open Watching

theorem recorded : Recorded := fun p X Y C C' Q ε key g _ _ x u r u' h => by
  have n := step_note h
  rw [Step, onDeed_eq] at h
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  have w := within_recorded _ _ _ y hy
  refine ⟨rfl, fun b => b.imp (·.mono n) (Or.imp w.freed .inl), w.1, w.2, ?_⟩
  have quiet (q : Quiet x) : y.2 = u.chains := quiet_recorded (quiet_whole q _) _ y hy
  rcases x with z | x
  · exact quiet trivial
  cases x with
  | prove => trivial
  | ask z =>
    cases z with
    | name j c =>
      rw [whole_name, serve_map, mem_fixed_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Ledger.extra, own, serve_call, fixed_recording, PMF.mem_support_pure_iff] at ha
      rw [ha]; rfl
    | step n d e =>
      rw [whole_step, serve_map, mem_fixed_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Ledger.extra, own, serve_call, fixed_recording, PMF.mem_support_pure_iff] at ha
      rw [ha]; rfl
    | _ => exact quiet trivial
  | _ => exact quiet trivial

end RobustTables.Blame
