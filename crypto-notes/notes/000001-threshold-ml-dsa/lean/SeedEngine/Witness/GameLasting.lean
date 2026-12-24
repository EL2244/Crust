import SeedEngine.Witness.GameSmall
import SeedEngine.Proof.Honest
/-! # A sealed batch that reads a lasting wire

The small setting with one lasting wire. The one place reads this wire, as a kept place under its mask or as an open place under
a drawn cover. Both programs meet all rules, an honest batch passes, and its output has the stored value. -/
noncomputable section
namespace SeedEngine.Witness.Lasting
open Common Finset Function Classical Setting Small
open scoped ENNReal

/-- The setting. -/
@[reducible] def L : Setting := { G with Las := fun _ => Unit, lass := fun _ => inferInstance, lasSlot := fun _ _ => () }

instance : L.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : L.plus = ⟨{0}, rfl⟩ := rfl

theorem ok : L.Ok := { Small.ok with }

/-- The wire with the pieces `a t`, the lasting wire if `las` holds, and the constant `k`. -/
def wire (a : Z → Z) (las : Bool) (k : L.Replies → Z) : L.Wire res where
  slot := ()
  piece _ t _ _ := a t
  carried _ _ _ := none
  lasting _ _ _ := if las then some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩ else none
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The place: kept, or open under a cover. -/
@[reducible] def role : Bool → L.Role res
  | false => .kept {0, 1, 2} ⟨[], [wire 0 true 0]⟩
  | true => .opened {0, 1, 2} ⟨[], [wire (-·) true 0]⟩ .covered

/-- The program. Its output is the mask or the cover plus the reply. -/
@[reducible] def prog (b : Bool) : L.Program where
  preparers := {0, 1, 2}
  targets := univ
  round _ := 1
  role _ := role b
  mask _ t := t
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ _ := True
  out _ _ := some ⟨wire id false fun e => e (), none, ∅⟩
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := {0, 1, 2}
  narrow := {0, 1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. A string is the reply at the one place. -/
@[reducible] def profile (b : Bool) : L.Profile where
  parse x := some ⟨prog b, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The hidden stream is the matched piece. -/
def matching : L.Matching := ⟨fun t _ => t L.plus, 0, 0, 0⟩

variable {b : Bool}

theorem wire_none (a las k) (h : L.Hand) (e : L.Replies) : (prog b).wire (wire a las k) none h e =
    ∑ U, a (h.t U) + (if las then h.las () () else 0) + k e := by
  cases las <;> simp [Program.wire, wire, Points.at]

theorem not_linked : ¬ (prog b).Linked := by simp [Program.Linked]

theorem sealed : (prog b).Sealed := fun p => by cases b <;> trivial

theorem row_none (c o W v l) (h : l ≠ .place ()) : (prog b).row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl h
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem entries_eq (c o W v s) : (prog b).entries c o W v s = [] := by
  have this (l : L.Line) : ((prog b).row c o W v l).prods = [] := by
    by_cases h : l = .place ()
    · subst h
      rcases c with _ | _ | r
      exacts [by cases b <;> rfl, by cases b <;> rfl, r.elim]
    · rw [row_none _ _ _ _ _ h]
  simp [Program.entries, this]

theorem shape : (prog b).Shape (profile b) where
  preparers := ⟨subset_univ _, three⟩
  places p := by
    have := sealed (b := b)
    cases b <;>
      simp [Program.Fitted, Program.span, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.Opens, wire, this] <;>
      exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ _ _ k := by cases k; simp [Program.Placed, wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inl (entries_eq ..)

theorem separates : (prog b).Separates := fun c W v _ a h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

/-- The true reply is the lasting value less the sum of all pieces. -/
theorem truth_eq (h : L.Hand) (x e) : (prog b).truth h x e () = h.las () () - ∑ U, h.t U := by
  cases b <;> simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at] <;> erw [wire_none] <;> simp
  ring

theorem output_eq (h : L.Hand) (x named r) :
    (prog b).wire (wire id false fun e => e ()) none h ((prog b).run h x named (r + 1)) = h.las () () := by
  have run : (prog b).run h x named (r + 1) () = h.las () () - ∑ U, h.t U := by
    induction r with
    | zero =>
      have f : (prog b).Formed () := by cases b <;> trivial
      simp only [Program.run, if_pos f, truth_eq, if_true]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
      exact if_neg (show 1 ≠ r + 1 + 1 by omega)
  rw [wire_none, run]
  simp

/-- Both programs meet all rules. -/
theorem good : (prog b).Good matching (profile b) := by
  have yes : (prog b).Matched () := by cases b <;> trivial
  refine ⟨shape, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l _ _ => ?_, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a _ k => by simpa [pick, matching] using k () yes, fun m => ⟨m (), rfl, fun _ _ => by simp [pick, matching]⟩⟩
  · rw [truth_eq, truth_eq, l, sub_right_inj, ← add_sum_erase _ _ (mem_univ L.plus), ← add_sum_erase _ _ (mem_univ L.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => ?_, fun _ _ _ _ _ _ _ k => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals cases b <;> first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => ?_, ?_⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u k => ?_⟩⟩
    · cases b <;> cases k
    · cases b <;> rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
      cases k
      rw [output_eq, output_eq, l]

/-- The plan that stores the value `v`, with any known streams. -/
def plan (b : Bool) (known : L.Table) (v : Z) : L.Plan where
  prog := prog b
  known := known
  lasting _ _ := some (v, fun _ => v)
  priv := 0
  salt _ := default
  name ν := ⟨false, ν, default, default, false⟩
  source _ _ := (default, false)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := m (.prog ())
  lead := 0

theorem plan_fits (known v) : (plan b known v).Fits (profile b) where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ _ _ := rfl
  shared _ _ _ _ k := by cases k; exact ⟨trivial, .const _ _ _ _ _⟩
  read r m _ _ := fun ⟨k, _⟩ => congrArg some (funext fun y => by
    cases y with
    | prog p => rfl
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | level c i _ => exact i.elim0
    | bundle b => exact b.elim
    | coin b =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg Finset.not_nonempty_empty))).symm
    | opened c s =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg fun f => f rfl))).symm)

/-- **A kept or covered place reads a lasting wire.** The program is sealed and meets all rules. All honest targets pass, and their
points of the output have degree 1 and the stored value. -/
theorem passes (b : Bool) (known hid : L.Table) (v : Z) : (prog b).Sealed ∧ (prog b).Good matching (profile b) ∧
    ∀ r ∈ (lawWith (real (profile b)).answer ((plan b known v).run (profile b)) (Real.first hid, fun _ => none)).support,
      ∃ y, res.pts.Shares (res.slot ()) Set.univ 1 y v ∧
        ∀ j ≠ 0, ((r.1.2.2 j).bind fun o => (o.held () true).map (·.point)) = some (y j) := by
  refine ⟨sealed, good, fun r hr => ?_⟩
  have := Proof.Honest.passes L ok _ _ (plan b known v) good (plan_fits known v) hid
  rw [show (plan b known v).prog.nodeChance = 0 by simp [Program.nodeChance, plan], nonpos_iff_eq_zero,
    mean_ind_eq_zero] at this
  obtain ⟨-, -, g, y, sh, out⟩ := (not_not.1 (this r hr)).resolve_right (by
    rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, not_linked k])
  refine ⟨y () true, (sh () true _ rfl).congr (fun _ _ => rfl) (output_eq ..), fun j hj => ?_⟩
  rw [out j ⟨mem_univ j, by simpa using hj⟩]
  rfl

end SeedEngine.Witness.Lasting
