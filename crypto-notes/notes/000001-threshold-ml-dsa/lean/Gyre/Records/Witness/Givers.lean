import Gyre.Records.Statement.Givers
import Gyre.Records.Proof.FollowCore
import Gyre.Records.Witness.Toys
import Gyre.Reshare.Proof.Line
/-! # Controls: false shares and false parcels set off the events on givers -/
noncomputable section
namespace Gyre.Records.Witness
open Common Classical Finset
open Gyre.Circuit (nth)
open Gyre.Engine (Party Poly)
open Gyre.Keyed (Key Long)
variable {π : Primitives}

theorem off_line {P : Poly ten} (c : first.cut P = P) (e₀ : first.at P 0 = 0) (e₁ : first.at P 1 = 0) : first.at P 2 ≠ 1 := fun e₂ => by
  have c₂ : P 2 = 0 := by rw [← c]; rfl
  have line (j) : first.at P j = P 0 + P 1 * first.point j :=
    (Fin.sum_univ_three fun k : Fin 3 => P k * first.point j ^ k.val).trans (by simp [c₂])
  rw [line] at e₀ e₁ e₂
  norm_num [first] at e₀ e₁ e₂
  exact absurd (show (1 : Fq) = 0 by linear_combination -e₂ + 2 * e₁ - e₀) (by decide)
theorem fixed_each {Z α : Type} {V : Z → Type} (a : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, fixed a (f i) = .pure (v i)) : fixed a (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ, fixed_bind, h, PMF.pure_bind, fixed_bind, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem getD_const (v : Fq) (k : Fin (5 * 256)) : (List.ofFn fun _ : Fin (5 * 256) => v).getD k 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.2, Option.getD_some]
section Passes
variable (a : (x : Service ten.N π ⊕ In ten π) → Two Service.Reply In.Out x) (pass : ∀ i m σ, a (.inl (.verify i m σ)))
  (hs : 0 < π.slots) (enc : Text ten π → Bytes) (old : Label ten π) (ho : old.record.com = first) (R : Record ten π) (hR : R.com = second)
  (apart : Set.InjOn R.keys R.com.members) (r : ℕ) (M : Engine.Members ten) (V : Script ten π) (σ : π.sig.Sig) (ct : π.kem.CT)
include pass hs ho hR apart ct
/-- Where every signature passes, some parcels make newcomer 4 read any values `v` in the name of the members of the first committee. -/
theorem reads_any (v : Party ten → Fq) : ∃ gifts, fixed a (arrive enc [(4, (some old, R.label, R.com), R.keys 4)] 4 (.reshare old R r, M) V
    (fun _ => some σ) gifts) = .pure (some fun i => if i ∈ first.members then some (List.ofFn fun _ : Fin (5 * 256) => v i) else none) := by
  let b : Slot π := ⟨0, hs⟩
  let K : Key := a (.inl (.decaps b ct))
  let y (i) : Long := a (.inr (.give K ct (.reshare old R r, M) V i 4))
  refine ⟨fun i => if i ∈ first.members then some (fun _ => some (ct, fun k => v i + nth (y i) k), σ) else none, ?_⟩
  have sl : Drawn.slot [((4 : Party ten), (some old, R.label, R.com), R.keys 4)] (· = (4, (some old, R.label, R.com), R.keys 4)) = some b := by
    cases e : Drawn.slot _ _ with
    | none => exact (Drawn.slot_none e b rfl rfl).elim
    | some c => have := (List.getElem?_eq_some_iff.1 (Drawn.slot_eq e)).1; exact congrArg some (Fin.ext (by simpa using this))
  have sg (i m) : fixed a (signedBy enc i m (some σ)) = .pure True := congrArg PMF.pure (eq_true (pass ..))
  have fit : first.Fit := show #_ ≤ _ by decide
  rw [arrive_reshare, sl, Option.elim_some, fixed_bind, checkRecord, fixed_map, fixed_each a fun l => sg l _,
    PMF.pure_map, PMF.pure_bind, if_pos ⟨hR ▸ by decide, ho ▸ first_ok, ho ▸ fit, hR ▸ odd_ok (by decide), hR ▸ by decide, apart, fun _ _ => trivial⟩,
    fixed_map, gather_eq, fixed_each a (v := fun i => if i ∈ first.members then some (List.ofFn fun _ : Fin (5 * 256) => v i) else none) fun i => ?_,
    PMF.pure_map]
  unfold gatherAt
  split
  · rw [Option.elim_some, fixed_bind, sg, PMF.pure_bind, if_pos ⟨(show _ ∈ old.record.com.members from ho ▸ ‹_›), trivial⟩]
    exact congrArg (fun l => PMF.pure (some (List.ofFn l))) (funext fun k => add_sub_cancel_right _ _)
  · rfl
end Passes
/-- The values 0, 0, 1 at the first three members lie on no line. -/
theorem off_degree : ¬ Givers.OnDegree first fun i =>
    if i ∈ first.members then some (List.ofFn fun _ : Fin (5 * 256) => if i = 2 then 1 else 0) else none := fun ⟨P, hP⟩ =>
  have val (i) (hi : i ∉ ten.C) (hm : i ∈ first.members) : first.at (P 0) i = if i = 2 then 1 else 0 :=
    ((hP 0).2 i hi _ (if_pos hm)).trans (getD_const ..)
  off_line (hP 0).1 (val 0 (by decide) (by decide)) (val 1 (by decide) (by decide)) (val 2 (by decide) (by decide))
/-- Control: where every signature passes, parcels in the name of three honest members of a committee with bound 1 make a newcomer misread,
whatever the oracle and the decapsulation answer. The newcomer has drawn its link key, and nothing else has happened. -/
theorem misreads (a : (x : Service ten.N π ⊕ In ten π) → Two Service.Reply In.Out x) (pass : ∀ i m σ, a (.inl (.verify i m σ)))
    (hs : 0 < π.slots) (enc) (old : Label ten π) (ho : old.record.com = first) (R : Record ten π) (hR : R.com = second)
    (apart : Set.InjOn R.keys R.com.members) (r M V) (σ : π.sig.Sig) (ct : π.kem.CT) : ∃ gifts,
    fixed a (Givers.misread enc ⟨[], [], [], [(4, (some old, R.label, R.com), R.keys 4)]⟩
      (.inr (.receive 4 (.reshare old R r, M) V (fun _ => some σ) gifts))) = .pure True := by
  obtain ⟨gifts, e⟩ := reads_any a pass hs enc old ho R hR apart r M V σ ct fun i => if i = 2 then 1 else 0
  refine ⟨gifts, ?_⟩
  rw [Givers.misread, fixed_map, e, PMF.pure_map]
  exact congrArg PMF.pure (eq_true ⟨_, rfl, (show (Job.reshare old R r, M).1.com = first from ho) ▸ off_degree⟩)
/-- Control: the mark does not test what was sent. No process exists, and parcels in the name of four honest members all open to 1. The newcomer
stores 1 and the mark stays off. No givers disagree, and the share is not backed. -/
theorem unsent (a : (x : Service ten.N π ⊕ In ten π) → Two Service.Reply In.Out x) (pass : ∀ i m σ, a (.inl (.verify i m σ)))
    (hs : 0 < π.slots) (enc) (old : Label ten π) (ho : old.record.com = first) (R : Record ten π) (hR : R.com = second)
    (apart : Set.InjOn R.keys R.com.members) (r M V) (σ : π.sig.Sig) (ct : π.kem.CT) (Γ H E) : ∃ gifts,
    let s : State ten π := ⟨[], [], [], [(4, (some old, R.label, R.com), R.keys 4)]⟩
    let s' : State ten π := { s with disk := [(4, .moved old R r M V, 1)] }
    fixed a (Givers.marked enc Γ H E (.inr (.receive 4 (.reshare old R r, M) V (fun _ => some σ) gifts)) (s, False)) =
      .pure ({ stored := true }, s', False) ∧ ¬ s'.Disagree Γ H E ∧ s'.Unbacked Γ H E := by
  obtain ⟨gifts, e⟩ := reads_any a pass hs enc old ho R hR apart r M V σ ct fun _ => 1
  set got : Party ten → Option (List Fq) := fun i => if i ∈ first.members then some (List.ofFn fun _ : Fin (5 * 256) => 1) else none
  let P : Fin (5 * 256) → Poly ten := fun _ j => if j = 0 then 1 else 0
  have cut (k) : first.cut (P k) = P k := by funext j; fin_cases j <;> simp [Reshare.Committee.cut, P, first]
  have at' (k i) : first.at (P k) i = 1 := by simp [Reshare.Committee.at, P]
  have on : Givers.OnDegree first got := ⟨P, fun k => ⟨cut k, fun i _ v hv => by
    simp only [got] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact (at' k i).trans (getD_const 1 k).symm
    · cases hv⟩⟩
  have hJ : ({i | (got i).isSome} : Finset (Party ten)) = first.members := by
    ext i; rw [mem_filter]
    by_cases h : i ∈ first.members
    · exact ⟨fun _ => h, fun _ => ⟨mem_univ _, by simp only [got, if_pos h]; rfl⟩⟩
    · exact ⟨fun g => by simp only [got, if_neg h] at g; exact absurd g.2 (by decide), fun g => absurd g h⟩
  have pk : Reshare.pick old.record.com {i | (got i).isSome} (fun i => (got i).getD []) = some 1 := by
    rw [ho, hJ, Reshare.pick_unique first_ok subset_rfl subset_rfl (by decide) (Nat.le_add_right _ _) (P := P) fun k => ⟨cut k, fun i hi => by
      simp only [got, if_pos hi, Option.getD_some]; exact (at' k i).trans (getD_const 1 k).symm⟩]
    rfl
  refine ⟨gifts, ?_, fun ⟨o, _, _, _, _, _, _, no⟩ => no ⟨0, fun k => ⟨o.record.com.cut_zero, nofun⟩⟩,
    4, old, R, r, M, V, 1, .head _, fun h => by simpa using h.2.2.1⟩
  rw [Givers.marked, fixed_bind, Givers.misread, fixed_map, e, PMF.pure_map, PMF.pure_bind, fixed_map, answer, drive_receive, fixed_map, e,
    PMF.pure_map, PMF.pure_map]
  simp only [settle, pk, Option.elim_some, Option.mem_def, Option.some.injEq, exists_eq_left', false_or, List.nil_append,
    eq_true (show Givers.OnDegree (Job.reshare old R r).com got from (show (Job.reshare old R r).com = first from ho) ▸ on), not_true]
/-- Control: any vectors under at most `f + 1` honest names pass the test of the mark. -/
theorem few {p : Engine.Setup} (c : Reshare.Committee p) (ok : c.Ok) (got : Party p → Option (List Fq))
    (mem : ∀ i, (got i).isSome → i ∈ c.members) (h : #{i | i ∉ p.C ∧ (got i).isSome} ≤ c.f + 1) : Givers.OnDegree c got := by
  let S : Finset (Party p) := {i | i ∉ p.C ∧ (got i).isSome}
  have inj : Set.InjOn c.point S := ok.2.2.2.2.1.mono fun i hi => mem i (mem_filter.1 hi).2.2
  let L (k : Fin (5 * 256)) : Polynomial Fq := Lagrange.interpolate S c.point fun i => ((got i).getD []).getD k 0
  have nd (k) : (L k).natDegree ≤ c.f := Polynomial.natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ
    ((Lagrange.degree_interpolate_lt _ inj).trans_le (show ((#S : ℕ) : WithBot ℕ) ≤ (c.f + 1 : ℕ) by exact_mod_cast h)))
  refine ⟨fun k j => (L k).coeff j, fun k => ⟨(Reshare.coeff_spec ok (nd k)).1, fun i hi v hv => ((Reshare.coeff_spec ok (nd k)).2 i).trans ?_⟩⟩
  have hv' : got i = some v := hv
  exact (Lagrange.eval_interpolate_at_node (r := fun i => ((got i).getD []).getD k 0) inj (show i ∈ S by simp [S, hi, hv'])).trans
    (by rw [hv', Option.getD_some])
theorem sent_plain {Γ H E n} (s1 : Vec 5 Fq) (τ) (old : Reshare.Name ten) {new : Reshare.Committee ten} (h : new.f = 0) (j : Party ten) :
    (Reshare.slice ((Reshare.program Γ H E n s1 τ (.reshare old new)).run ([.echoed, .echoed] : Engine.View ten)).1.sent j).getD
      (0 : Fin (5 * 256)) 0 = s1 0 := by
  rw [Reshare.tell_run _ _ _ (by rw [h]; exact Nat.zero_le _)]
  rw [show ∀ v : List Fq, (Engine.Plan.tell v .stop, true).1.sent = v from fun _ => rfl, ← Reshare.gifts, Reshare.slice_gifts]
  rw [Reshare.gift, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (0 : Fin (5 * 256)).2, Option.getD_some, h, sum_range_zero, add_zero]
/-- Control: in the ideal game, three givers of a committee with bound 1 whose shares lie on no line set off the event. The new bound is 0, so no
dealing is read. -/
theorem disagree_ideal (Γ H E ω) (old : Reshare.Name ten) (fit : old.Fit) (ho : old.com = first) (new : Reshare.Committee ten) (h : new.f = 0) (r M D k) :
    let y (i : Party ten) := (i, ((⟨.reshare old new, r⟩ : Reshare.Task ten), M), Engine.Statement.shares [.dealt D k, .echoed, .echoed] [])
    Reshare.State.Disagree Γ H E ω ⟨[], [y 0, y 1, y 2], [], [(0, old, 0), (1, old, 0), (2, old, 1)], []⟩ := by
  intro y
  refine ⟨old, new, r, M, [.dealt D k, .echoed, .echoed], 0, fit, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨c, e⟩ := hP 0
  simp only [Reshare.node, sent_plain _ _ _ h, ho] at c e
  exact off_line c (by simpa [Reshare.Task.name, Reshare.State.stored] using e 0 (by simp [y]))
    (by simpa [Reshare.Task.name, Reshare.State.stored] using e 1 (by simp [y])) (by simpa [Reshare.Task.name, Reshare.State.stored] using e 2 (by simp [y]))
/-- Control: the same on real links. The check of a record refuses the bound 0, so no run reaches this state. -/
theorem disagree_real (Γ H E) (old : Label ten π) (fit : old.bare.Fit) (ho : old.record.com = first) (R : Record ten π) (h : R.com.f = 0) (r M D k)
    (x : Proc ten π) (e) : let V : Script ten π := ⟨D, k, [.echoed, .echoed]⟩
    let y (i : Party ten) : Proc ten π := { x with party := i, job := .reshare old R r, members := some (M, e), said := [.shares V []] }
    State.Disagree Γ H E ⟨[y 0, y 1, y 2], [(0, old, 0), (1, old, 0), (2, old, 1)], [], []⟩ := by
  intro V y
  refine ⟨old, R, r, M, V, 0, fit, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨c, e⟩ := hP 0
  have at' (i) (hi : y i ∈ [y 0, y 1, y 2]) := e (y i) hi rfl rfl (.head _)
  simp only [place, y, V, Job.task, sent_plain _ _ _ h, ho] at c at'
  exact off_line c (by simpa [Job.name, State.stored] using at' 0 (by simp)) (by simpa [Job.name, State.stored] using at' 1 (by simp))
    (by simpa [Job.name, State.stored] using at' 2 (by simp))
theorem sent_tape {Γ H E n} (hn : 1280 ≤ n) (s1 : Vec 5 Fq) (τ) (old : Reshare.Name ten) :
    (Reshare.slice ((Reshare.program Γ H E n s1 τ (.reshare old first)).run ([.echoed, .echoed] : Engine.View ten)).1.sent (0 : Party ten)).getD
      (0 : Fin (5 * 256)) 0 = s1 0 + τ 0 := by
  rw [Reshare.tell_run _ _ _ (show 1280 * first.f ≤ n from hn)]
  rw [show ∀ v : List Fq, (Engine.Plan.tell v .stop, true).1.sent = v from fun _ => rfl, ← Reshare.gifts, Reshare.slice_gifts]
  rw [Reshare.gift, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (0 : Fin (5 * 256)).2, Option.getD_some]
  simp [first]
/-- Control on the dealings: in the ideal game, three givers of a committee with bound 1 hold true shares, all 0, and reshare to a committee with
bound 1. One dealing whose points lie on no line sets off the event. -/
theorem tape_off (Γ H E ω) (old : Reshare.Name ten) (fit : old.Fit) (ho : old.com = first) (r n M) (hr : 640 ≤ r) :
    let k (i : Party ten) : Option (Engine.Header ten) := some ⟨some fun j _ => if i = 0 ∧ j = 2 then 1 else 0, 0, 0, 0⟩
    let y (i : Party ten) := (i, ((⟨.reshare old first, Nat.pair r n⟩ : Reshare.Task ten), M),
      Engine.Statement.shares [.dealt {0, 1, 2} k, .echoed, .echoed] [])
    Reshare.State.Disagree Γ H E ω ⟨[], [y 0, y 1, y 2], [], [(0, old, 0), (1, old, 0), (2, old, 0)], []⟩ := by
  intro k y
  let t : Reshare.Task ten := ⟨.reshare old first, Nat.pair r n⟩
  have room : 1280 ≤ Reshare.size (t, M) {0, 1, 2} := by
    simp only [Reshare.size, Reshare.rowsOf, t, Reshare.Task.com, ho, Option.getD_some, Nat.unpair_pair, show #({0, 1, 2} : Finset (Fin 10)) - first.f = 2 by decide]
    omega
  refine ⟨old, first, Nat.pair r n, M, [.dealt {0, 1, 2} k, .echoed, .echoed], 0, fit, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨c, e⟩ := hP 0
  have tp (j : Party ten) : Reshare.tape t.com {0, 1, 2} (fun i => Reshare.pointsOf ω (t, M) k i j) 0 = if j = 2 then 1 else 0 := by
    by_cases hj : j = 2 <;> simp [Reshare.tape, Reshare.pointsOf, k, nth, hj, filter_eq']
  simp only [Reshare.node, sent_tape room, ho, t] at c e tp
  simp only [tp] at e
  exact off_line c (by simpa [Reshare.Task.name, Reshare.State.stored] using e 0 (by simp [y]))
    (by simpa [Reshare.Task.name, Reshare.State.stored] using e 1 (by simp [y])) (by simpa [Reshare.Task.name, Reshare.State.stored] using e 2 (by simp [y]))
/-- Control: the same on real links, with a new record whose bound passes the check. -/
theorem tape_off_real (Γ H E) (old : Label ten π) (fit : old.bare.Fit) (ho : old.record.com = first) (R : Record ten π) (hR : R.com = first) (r M k)
    (hr : 640 ≤ r) (x : Proc ten π) (e) : let V : Script ten π := ⟨{0, 1, 2}, k, [.echoed, .echoed]⟩
    let y (i : Party ten) : Proc ten π := { x with
      party := i, job := .reshare old R r, members := some (M, e), said := [.shares V []], points := fun l _ => if l = 0 ∧ i = 2 then 1 else 0 }
    State.Disagree Γ H E ⟨[y 0, y 1, y 2], [(0, old, 0), (1, old, 0), (2, old, 0)], [], []⟩ := by
  intro V y
  have room : 1280 ≤ Reshare.size ((Job.reshare old R r).task, M) {0, 1, 2} := by
    have : old.bare.com = first := ho ▸ by cases old <;> rfl
    simp only [Reshare.size, Reshare.rowsOf, Job.task, Job.rows, Reshare.Task.com, this, Option.getD_some, Nat.unpair_pair,
      show #({0, 1, 2} : Finset (Fin 10)) - first.f = 2 by decide]
    omega
  refine ⟨old, R, r, M, V, 0, fit, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨c, e⟩ := hP 0
  have at' (i) (hi : y i ∈ [y 0, y 1, y 2]) := e (y i) hi rfl rfl (.head _)
  have tp (j : Party ten) : Reshare.tape (Job.reshare old R r).com {0, 1, 2} (fun l _ => if l = 0 ∧ j = 2 then 1 else 0) 0 = if j = 2 then 1 else 0 := by
    by_cases hj : j = 2 <;> simp [Reshare.tape, nth, hj, filter_eq']
  simp only [Job.task, hR] at room
  simp only [place, y, V, Job.task, hR, sent_tape room, ho, tp] at c at'
  exact off_line c (by simpa [Job.name, State.stored] using at' 0 (by simp)) (by simpa [Job.name, State.stored] using at' 1 (by simp))
    (by simpa [Job.name, State.stored] using at' 2 (by simp))
end Gyre.Records.Witness
