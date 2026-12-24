import SeedEngine.Witness.GameSmall
import SeedEngine.Proof.HonestRefusal
/-! # An honest batch whose test reads a drawn value

On the small setting a program opens a drawn residue and refuses the value zero. The bound on refusals from the streams alone gives
the chance `1 / q`. -/
noncomputable section
namespace SeedEngine.Witness.Small.Drawn
open Common Finset Function Classical Setting
open scoped ENNReal

/-- The program. -/
@[reducible] def P : G.Program :=
  { prog univ (.opened {0, 1, 2} ⟨[], [wire (fun _ t => t) false 0]⟩ .fixed) none (fun _ => none) with test := fun _ e => e () ≠ 0 }

theorem truth_eq (h : G.Hand) (x e) : P.truth h x e () = ∑ U, h.t U := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Program.wire, wire, Points.at]

theorem row_prods (c o W v l) : (P.row c o W v l).prods = [] := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]
  | coin b => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]

theorem row_zero (c W v l) (k : l ≠ .place ()) : (P.row c none W v l).value = 0 := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl k
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Program.Linked, Row.value], by simp [Program.row, Row.value], r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Row.value], by simp [Program.row, Row.value], r.elim]

theorem good : P.Good (matching P) (profile fun _ => P) := by
  have s := shape (T := univ) (ρ := .opened) (a := none) (out := fun _ => none) (subset_univ _) (fun _ => P) nofun
  have no : ¬ P.Matched () := id
  have nl : ¬ P.Linked := not_nonempty_empty
  have same : ∀ h h', (matching P).Alike h h' → h = h' := fun h h' k => by
    rw [matching, if_neg no] at k
    exact hand_ext (known_ext k.1 k.2.1) k.2.2.1 k.2.2.2
  refine ⟨{ s with
      places := fun p => ?_, folds := fun c o W v σ => ?_, packs := nofun, late := fun _ a b => absurd b a.not_ge, rings := nofun
      joins := Program.joins_alone rfl },
    fun c W v _ b h l e => ?_, fun _ _ _ c => c.elim, fun t => ?_,
    fun _ _ _ _ _ _ _ _ k => absurd k no, ⟨fun h h' _ k => ?_, fun _ _ _ => trivial⟩, fun h h' x named r _ k _ => ?_,
    fun k => absurd (fun _ => trivial) k, fun k => absurd k nl⟩
  · simp [Program.Fitted, Program.span, Program.Panel, Form.All, Program.Checks, Program.Placed, wire]
    exact ⟨.odd (), rfl⟩
  · rw [if_neg (by simp [Program.Folds])]
    exact .inl (by simp [Program.entries, row_prods])
  · by_cases k : l = .place ()
    · subst k
      rw [sum_eq_single (.place ()) (fun l _ k => by rw [row_zero _ _ _ _ k, mul_zero])
        (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
      simpa using h
    · exact row_zero _ _ _ _ k
  · rw [matching, if_neg no]
    exact ⟨fun b k _ => by simpa [pick] using k, fun m => ⟨t G.plus, by simp [pick], fun p k => absurd k no⟩⟩
  · obtain rfl := same _ _ k
    exact ⟨fun x x' e e' p _ => (truth_eq ..).trans (truth_eq ..).symm, fun _ _ _ _ _ _ _ k => (by cases k), by simp, by simp, by simp⟩
  · obtain rfl := same _ _ k
    simp

/-- The plan with any known streams. -/
def plan (known : G.Table) : G.Plan where
  prog := P
  known := known
  lasting _ l := l.elim
  priv := 0
  salt _ := default
  name ν := ⟨false, ν, default, default, false⟩
  source _ _ := (default, false)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := m (.prog ())
  lead := 0

theorem plan_fits (known) : (plan known).Fits (profile fun _ => P) where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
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

theorem refused_iff (known t) : (∃ a, (plan known).Refused t a) ↔ ∑ U, t U = 0 := by
  refine ⟨?_, fun h => ⟨0, .inl ⟨1, le_rfl, le_rfl, ⟨0, fun _ _ _ => rfl, fun _ _ => ((truth_eq ..).trans h).symm⟩, fun k => k rfl⟩⟩⟩
  rintro ⟨a, ⟨r, one, -, ⟨d, -, hd⟩, no⟩ | ⟨-, k, -⟩⟩
  · refine (truth_eq ((plan known).hand t) 0 _).symm.trans ((hd () one).symm.trans ?_)
    exact (if_pos (Nat.lt_succ_of_le one)).symm.trans (not_not.1 no)
  · exact absurd k not_nonempty_empty

/-- **The batch passes but for the chance `1 / q`,** and replies of honest code are refused on the streams that sum to zero. -/
theorem passes (known : G.Table) : (∀ t, (∃ a, (plan known).Refused t a) ↔ ∑ U, t U = 0) ∧
    mean ((real (profile fun _ => P)).law ((plan known).run (profile fun _ => P)))
      (fun r => ind (¬ ∀ j, (plan known).Honest j → (r.2.2 j).isSome)) ≤ 1 / q := by
  refine ⟨refused_iff known, (Proof.Honest.passesMostly G ok _ _ (plan known) good (plan_fits known)).trans ?_⟩
  rw [show (plan known).prog.nodeChance = 0 by simp [Program.nodeChance, plan], zero_add]
  refine Proof.Honest.refusalBound G _ _ _ fun rid => ?_
  refine (mean_ind_mono _ (E' := fun a => a ∈ ({-∑ U ∈ univ.erase G.plus, known.src rid U} : Set Z)) fun a _ k => ?_).trans
    ((mean_unif_set _ 1 (by simp)).trans (by simp))
  rw [refused_iff, ← add_sum_erase _ _ (mem_univ G.plus)] at k
  refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ k)
  exact congrArg₂ (· + ·) (if_pos rfl).symm (sum_congr rfl fun U hU => (if_neg (ne_of_mem_erase hU)).symm)

end SeedEngine.Witness.Small.Drawn
