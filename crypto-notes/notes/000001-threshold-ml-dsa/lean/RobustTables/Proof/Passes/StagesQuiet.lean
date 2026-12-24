import RobustTables.Proof.Passes.Orders
import RobustTables.Proof.Blame.WatchRecord
import RobustTables.Proof.Run.Note

/-! # The calls that leave batches and runs as they are -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Both (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Blame.Watching (safely_all safely_serve safely_via)
open RobustTables.Blame (mem_path)
set_option linter.unusedSectionVars false
namespace Staging
section General
variable {Z Z' σ τ α : Type} {V : Z → Type} {V' : Z' → Type} {ok : Z → Prop} {ok' : Z' → Prop} {P : α → Prop}
/-- Each call that meets `ok` keeps the relation `L` to the state before it. -/
def Guards (H : (z : Z) → σ → PMF (V z × σ)) (ok : Z → Prop) (L : σ → σ → Prop) : Prop := ∀ z s, ok z → ∀ r ∈ (H z s).support, L s r.2
theorem path_safe {step : (z : Z) → σ → V z → σ → Prop} {L : σ → σ → Prop} (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (h : ∀ z s r t, ok z → step z s r t → L s t) {c : Prog Z V α} (safe : Safely ok P c) {s a t} (k : Path step c s a t) : P a ∧ L s t := by
  induction c generalizing s with
  | ret x => obtain ⟨rfl, rfl⟩ := k; exact ⟨safe, refl _⟩
  | draw l c ih => obtain ⟨x, -, k⟩ := k; exact ih x (safe x) k
  | ask x c ih => obtain ⟨r, u, a, k⟩ := k; exact (ih r (safe.2 r) k).imp_right (trans _ _ _ (h x s r u safe.1 a))
theorem law_safe {H : (z : Z) → σ → PMF (V z × σ)} {L : σ → σ → Prop} (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u) (h : Guards H ok L)
    {c : Prog Z V α} (safe : Safely ok P c) {s} {r} (k : r ∈ (lawWith H c s).support) : P r.1 ∧ L s r.2 :=
  path_safe refl trans (fun z s r t o e => h z s o (r, t) e) safe (mem_path.1 k)
theorem Guards.under {H : (z : Z') → τ → PMF (V' z × τ)} {k : (z : Z) → σ → Prog Z' V' (V z × σ)} {L : τ → τ → Prop} (refl : ∀ s, L s s)
    (trans : ∀ s t u, L s t → L t u → L s u) (h : Guards H ok' L) (hk : ∀ z s, ok z → Safely ok' (fun _ => True) (k z s)) :
    Guards (under H k) ok fun s t => L s.2 t.2 := fun z s o r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (law_safe refl trans h (hk z s.1 o) hy).2
end General

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
/-- How a move changes the record of batches. -/
theorem fronted {a : All X} {x : X.Move} {s : X.State} {r} (h : r ∈ (fixed a (Firm.move C U.1 Q key x s)).support) :
    RobustTables.Run.Note.Fronted C s.1 r.2.1 s.2.1.desk.book.made x r.1 :=
  ((RobustTables.Run.Note.move_ends C U.1 Q key x s).law (byFun a) () (r, ()) (by rw [Sworn.law_byFun]; exact (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩)).1
theorem move_still {a : All X} {x : X.Move} (hx : ∀ b, x ≠ .spoil b) (hp : ∀ j b K, x ≠ .pass j b K) {s : X.State} {r}
    (h : r ∈ (fixed a (Firm.move C U.1 Q key x s)).support) : r.2.1.spoiled = s.1.spoiled ∧ r.2.1.chosen = s.1.chosen := by
  rcases (fronted h).cases with e | ⟨j, b, -, e⟩
  · refine ⟨(congrArg (·.spoiled) e).trans ?_, (congrArg (·.chosen) e).trans ?_⟩
    · show (s.1.note _ x).spoiled = _
      unfold Front.note; split <;> first | rfl | exact (hx _ rfl).elim | (split_ifs <;> rfl)
    · exact RobustTables.Run.Note.note_chosen.resolve_right fun ⟨j, b, K, e, _⟩ => hp j b K e
  · exact ⟨congrArg (·.spoiled) e, congrArg (·.chosen) e⟩
/-- Batches and runs are as they were. -/
def Same (s t : Low J C) : Prop := t.1.1.1.1.spoiled = s.1.1.1.1.spoiled ∧ t.1.1.1.1.chosen = s.1.1.1.1.chosen ∧ t.1.1.2.1.offers = s.1.1.2.1.offers ∧
  t.1.1.2.1.string = s.1.1.2.1.string ∧ t.1.1.2.1.runs = s.1.1.2.1.runs ∧ t.1.2 = s.1.2
theorem Same.refl (s : Low J C) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans (s t u : Low J C) (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩
def quietInner : J.Inner C → Prop | .inl (.inr x) => Quiet (.inr (.move x)) | _ => True
theorem below_same {a : Under J C} {x : J.R.Calls C} (hx : quietInner (.inl x)) {s : Low J C} {r} (h : r ∈ (fixed a (below U w Q key x s)).support) : Same s r.2 := by
  rcases x with z | x | x
  · rw [below_hash, PMF.mem_support_pure_iff] at h; rw [h]; exact .refl _
  · rw [below_move] at h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    suffices e : y.2.1.spoiled = s.1.1.1.1.spoiled ∧ y.2.1.chosen = s.1.1.1.1.chosen from ⟨e.1, e.2, rfl, rfl, rfl, rfl⟩
    cases x with
    | spoil b => exact hx.elim
    | pass j b K => rw [mem_fixed_pure.1 hy]; exact ⟨rfl, rfl⟩
    | name z m n =>
      rcases z with _ | a | a | a <;> first
        | exact move_still (C := C) (U := U) (Q := Q) (key := key) (x := .name (some (.attempt a)) { m with slot := J.R.slotOf a } n) nofun nofun hy
        | exact move_still (C := C) (U := U) (Q := Q) (key := key) (by intro _ h; cases h) (by intro _ _ _ h; cases h) hy
    | late x =>
      cases x with
      | call x n =>
        cases x with
        | nonce a k => obtain ⟨v, hv, rfl⟩ := mem_fixed_map.1 hy; exact move_still (C := C) (U := U) (Q := Q) (key := key) (r := v) (by intro _ h; cases h) (by intro _ _ _ h; cases h) hv
        | _ => exact move_still (C := C) (U := U) (Q := Q) (key := key) (by intro _ h; cases h) (by intro _ _ _ h; cases h) hy
      | _ => exact move_still (C := C) (U := U) (Q := Q) (key := key) (by intro _ h; cases h) (by intro _ _ _ h; cases h) hy
    | _ => exact move_still (C := C) (U := U) (Q := Q) (key := key) (by intro _ h; cases h) (by intro _ _ _ h; cases h) hy
  · rcases hx with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [below_ask] at h
      split_ifs at h <;> rw [PMF.mem_support_pure_iff] at h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [below_turn] at h
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      rw [mem_fixed_pure.1 hy]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The calls of the simulator that meet `ok`, beside those on signatures and accounts. -/
def atop (ok : J.Inner C → Prop) : (J.Inner C ⊕ J.Y.Γ.Call p.N) ⊕ (J.accounting C).Act → Prop | .inl (.inl z) => ok z | _ => True
theorem guards_tower {ok : J.Inner C → Prop} {L : Low J C → Low J C → Prop} (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u) (extras : ∀ z, ok (.inr z))
    (low : ∀ x s, ok (.inl x) → ∀ r ∈ (fixed (mid g) (below U w Q key x s)).support, L s r.2) :
    Guards (tower (own (V := Extra.Val)) (inner U w Q key g)) (atop ok) fun s t => L s.2.2.2.1 t.2.2.2.1 := by
  have a₀ : Guards (under (byFun g) (playing U w Q key)) ok fun s t => L s.1 t.1 := fun z s o r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [Sworn.law_byFun] at hy
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases z with x | z
    · rw [playing, Pairs.fixed_lift] at hv; exact low x _ o v hv
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 hv; exact refl _
  have a : Guards (inner U w Q key g) ok fun s t => L s.2.1 t.2.1 :=
    Guards.under (L := fun s t : Low J C × Unit => L s.1 t.1) (ok' := ok) (fun _ => refl _) (fun _ _ _ => trans _ _ _) a₀ (by rintro (z | z | z) s e <;> exact ⟨e, fun _ => trivial⟩)
  have b : Guards (under (inner U w Q key g) (logged (Y := J.Y))) (fun | .inl z => ok z | .inr _ => True) fun s t => L s.2.2.1 t.2.2.1 :=
    Guards.under (L := fun s t : Note J C × Low J C × Unit => L s.2.1 t.2.1) (fun _ => refl _) (fun _ _ _ => trans _ _ _) a (by
      rintro (z | z) s e
      · exact ⟨e, fun _ => trivial⟩
      · cases z <;> first | trivial | exact fun _ => trivial)
  refine Guards.under (L := fun s t : Keys J.Y × Note J C × Low J C × Unit => L s.2.2.1 t.2.2.1) (fun _ => refl _) (fun _ _ _ => trans _ _ _) b ?_
  rintro ((z | z) | z) s e
  · exact ⟨e, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases z with
    | answer => exact fun _ => trivial
    | prove j st S h =>
      refine Safely.bind (P := fun _ => True) ?_ fun _ _ => trivial
      generalize Checks.depth S + 2 = n, ([] : (J.accounting C).Talk) = t
      induction n generalizing st t with
      | zero => trivial
      | succ n ih => exact fun _ => ⟨extras _, fun _ => Safely.ite (fun _ => trivial) fun _ => ih _ trivial _⟩
/-- A call whose code meets `ok` keeps `L`. -/
theorem step_keeps (m : Marginal) {ε : ℝ} (fine : X.Fine C U.1 ε) (good : J.Ok C) {ok : J.Inner C → Prop} {L : Low J C → Low J C → Prop} (refl : ∀ s, L s s)
    (trans : ∀ s t u, L s t → L t u → L s u) (extras : ∀ z, ok (.inr z)) (low : ∀ x s, ok (.inl x) → ∀ r ∈ (fixed (mid g) (below U w Q key x s)).support, L s r.2)
    {x u r u'} {P} (safe : Safely (atop ok) P (feigned U x u.up.1)) (h : Step U w Q key g x u r u') : P (r, u'.up.1) ∧ L u.low u'.low := by
  have : (r, u'.up) ∈ ((onDeed U w Q key g x u).map fun r => (r.1, r.2.up)).support := (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  rw [m p X J C U w Q ε key g fine good] at this
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have k := law_safe (L := fun s t : Log J C × Keys J.Y × Note J C × Low J C × Unit => L s.2.2.2.1 t.2.2.2.1) (fun _ => refl _) (fun _ _ _ => trans _ _ _)
    (guards_tower refl trans extras low) safe hv
  obtain ⟨n, T, _, up⟩ := u'
  cases e
  exact k
abbrev quietOver := atop (quietInner (J := J) (C := C))
section Code
variable {α : Type} {P : α → Prop}
theorem calm_port {ok : J.Inner C → Prop} {c : Prog (J.Inner C) Inner.Val α} (h : Safely ok P c) : Safely (atop ok) P (port c) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
abbrev Calmly (c : J.Over C (J.Inner C) Inner.Val α) : Prop := Safely quietOver (fun _ => True) c
theorem calm_service (x : J.Y.Γ.Call p.N) : Calmly (service (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem safe_play {x : X.Move ⊕ J.R.Turn C} (h : Quiet (.inr (.move x))) : Safely quietInner (fun _ => True) (Joint.play x) := ⟨h, fun _ => trivial⟩
theorem safe_extra (B : J.Board) (z : J.Extra C) : Safely quietInner (fun _ => True) ((falsePorts B).extra z) := by
  rcases z with z | z
  · cases z with
    | pad l e k => exact ⟨trivial, fun _ => Safely.ite (fun _ => (safe_play (by trivial)).map fun _ _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩⟩
    | _ => exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem safe_world (B : J.Board) (src runs side) : Safely quietInner (fun _ => True) ((falsePorts (C := C) B).world src runs side) :=
  ⟨trivial, fun _ => Safely.map (Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => (safe_play (by trivial)).map fun _ _ => trivial) trivial) fun _ _ => trivial⟩
theorem safe_stated (B : J.Board) (j c) : Safely quietInner (fun _ => True) (stated (falsePorts (C := C) B) B j c) := by
  rcases c with c | c
  · refine Safely.bind (P := fun _ => True) (by cases c <;> exact safe_play (by trivial)) fun _ _ => Safely.ite (fun _ => Safely.map (P := fun _ => True) ?_ fun _ _ => trivial) fun _ => trivial
    rcases c with (_ | _) | _ | _ <;> first | trivial | exact (safe_play (by trivial)).map fun _ _ => trivial
  · trivial
theorem calm_deed (B : J.Board) (O : J.Oath C) (x : J.Deed C) : Calmly (deed U (falsePorts B) B O True x) := by
  cases x with
  | move | fix => trivial
  | ask z => exact (calm_port (safe_extra B _)).map fun _ _ => trivial
  | pairs => exact (calm_port (safe_extra B (.inr ()))).map fun _ _ => trivial
  | keys => exact (calm_service _).map fun _ _ => trivial
  | secret j => exact Safely.ite (fun _ => (calm_service _).map fun _ _ => trivial) fun _ => trivial
  | prove j c =>
    simp only [deed, proving]
    cases O.fixed with
    | none => trivial
    | some k =>
      cases O.proved j c with
      | some r => trivial
      | none =>
        refine Safely.ite (fun _ => trivial) fun _ => (calm_port (safe_stated ..)).bind fun S _ => ?_
        cases S.filter fun S => decide (Admitted C S) with
        | none => trivial
        | some S =>
          refine (calm_port (safe_world ..)).bind fun _ _ => (calm_port (safe_extra B _)).bind fun _ _ => ⟨trivial, fun t => ?_⟩
          cases t with
          | none => trivial
          | some t => exact Safely.bind (P := fun _ => True) (c := pure (some t)) trivial fun t _ => Safely.bind (P := fun _ => True) (by
              cases t with
              | none => trivial
              | some t => exact (calm_port (safe_extra B _)).bind fun _ _ => (calm_service _).map fun _ _ => trivial) fun _ _ => trivial
  | answer l z σ =>
    refine Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Safely.ite (fun _ => (calm_port (safe_extra B (.inl (.summary z)))).bind fun _ _ => (calm_service _).bind fun _ _ => Safely.ite
        (fun _ => (calm_port (safe_world ..)).bind fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial) fun _ => trivial
  | sign j l d mine ψ =>
    exact Safely.map (P := fun _ => True) (Safely.ite (fun _ => trivial) fun _ => (calm_port (safe_play (by trivial))).bind fun _ _ => (calm_port (safe_play (by trivial))).bind fun _ _ =>
      Safely.ite (fun _ => (calm_port (safe_extra B (.inl (.sketch s(j, l) d)))).bind fun _ _ => calm_service _) fun _ => trivial) fun _ _ => trivial
  | point i j l d ψ ψ' σ σ' =>
    refine Safely.map (P := fun _ => True) ?_ fun _ _ => trivial
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      refine Safely.ite (fun _ => (calm_port (safe_extra B (.inl (.sketch s(j, l) d)))).bind fun _ _ => (calm_service _).bind fun _ _ =>
        (calm_service _).bind fun _ _ => ?_) fun _ => trivial
      split
      exacts [(calm_port (safe_world ..)).map fun _ _ => trivial, trivial]
theorem calm_feigned {x : Bytes ⊕ J.Deed C} (h : Quiet x) (s) : Safely quietOver (fun r => r.2.1.1.records = s.1.1.records) (feigned U x s) := by
  obtain ⟨t, O⟩ := s
  rcases x with z | x
  · exact (calm_port (c := call (R := Inner.Val) (.inl (.inl z))) (P := fun _ => True) ⟨trivial, fun _ => trivial⟩).map fun _ _ => rfl
  cases x with
  | move x =>
    refine Safely.map (P := fun r => r.2.2 = t.1.records) (calm_port ?_) fun _ e => e
    rcases x with x | x
    · cases x <;> first
        | exact h.elim
        | exact Safely.map ((safe_play (by trivial)).map (P' := fun _ => True) fun _ _ => trivial) fun _ _ => rfl
        | exact Safely.ite (fun _ => rfl) fun _ => Safely.map ((safe_play (by trivial)).map (P' := fun _ => True) fun _ _ => trivial) fun _ _ => rfl
    · rcases h with ⟨z, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨.inl ⟨z, rfl⟩, fun _ => rfl⟩
      · exact ⟨.inr ⟨k, rfl⟩, fun _ => rfl⟩
  | _ => exact (calm_deed t.1 O _).map fun _ _ => rfl
end Code
end Staging
open Staging

theorem quietly_of (marginal : Marginal) : Quietly := fun _ _ _ _ _ _ _ _ _ _ _ _ fine ok _ _ _ _ q h =>
  let ⟨a, b⟩ := step_keeps marginal fine ok Same.refl Same.trans (fun _ => trivial) (fun _ _ o _ e => below_same o e) (calm_feigned q _) h
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2, a⟩

end RobustTables.Passes
