import KeyMoves.Bytes.Proof.CoreBase
import KeyMoves.Proof.Eager

/-! # The ideal KEM with all slots drawn at the start, against a KEM that knows only the slots that were read -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links.Kem (Ask owner_some owner_none owner_self)
variable {T : Sorts} {F : Frame T} {α : Type} (keys : Keys F) (links : Links F) (t : Caps F)

/-- The slots that were read, the ciphertexts that were touched, and the slots whose ciphertext was touched before their first read. -/
abbrev Ghost (F : Frame T) := Read F × List ℕ × (F.Slot → Prop)
def semiKem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → Ghost F → a.Reply × Ghost F
  | .link x, u => match u.1 x with
    | some a => (a, u)
    | none => ((ctOf keys t x, (t x).2), update u.1 x (some (ctOf keys t x, (t x).2)), ctOf keys t x :: u.2.1, fun y => u.2.2 y ∨ y = x ∧ ctOf keys t x ∈ u.2.1)
  | .open p c, u => (openRead keys u.1 p c, u.1, c :: u.2.1, u.2.2)
def semiHost : (c : Call F) → Sigs × Tbl F × Ghost F → PMF (c.Ans × Sigs × Tbl F × Ghost F) :=
  answers (pub keys links) true (fun _ => none) (fun a u => .pure (semiKem keys t a u)) fun _ p d u => (signOf links p d).map (·, u)
def Hit (x : F.Slot) (u : Ghost F) : Prop := u.2.2 x ∨ u.1 x = none ∧ ctOf keys t x ∈ u.2.1
def Neat (u : Ghost F) : Prop := (∀ x a, u.1 x = some a → a = (ctOf keys t x, (t x).2) ∧ ctOf keys t x ∈ u.2.1) ∧
  ∀ x y, x ≠ y → u.1 x ≠ none → u.1 y ≠ none → ctOf keys t x = ctOf keys t y → u.2.2 x ∨ u.2.2 y
def blank (F : Frame T) : Sigs × Tbl F × Ghost F := (([], []), fun _ => none, fun _ => none, [], fun _ => False)

variable {keys t} {u : Ghost F}
theorem Neat.owns (h : Neat keys t u) (no : ¬ ∃ x, Hit keys t x u) {x a} (e : u.1 x = some a) :
    GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys t) x.host (ctOf keys t x) = some x := by
  obtain ⟨y, hy⟩ := owner_self (κ := F.suite.capsule) Frame.Slot.host (ctOf keys t) x
  rw [hy]; by_contra ne
  have c := (owner_some _ hy).2
  by_cases r : u.1 y = none
  · exact no ⟨y, .inr ⟨r, c ▸ (h.1 x a e).2⟩⟩
  · exact (h.2 y x (fun e => ne (congrArg _ e)) r (by simp [e]) c).elim (fun f => no ⟨_, .inl f⟩) fun f => no ⟨_, .inl f⟩
theorem Neat.step (h : Neat keys t u) (a) : Neat keys t (semiKem keys t a u).2 ∧
    ((∃ x, Hit keys t x (semiKem keys t a u).2) ∨ idealKem keys t a = (semiKem keys t a u).1) := by
  have keep : Neat keys t (semiKem keys t a u).2 := by
    cases a
    case «open» => exact ⟨fun x a e => ⟨(h.1 x a e).1, List.mem_cons_of_mem _ (h.1 x a e).2⟩, h.2⟩
    rename_i z; simp only [semiKem]; split; · exact h
    refine ⟨fun x a e => ?_, fun x y ne a b e => ?_⟩
    · by_cases c : x = z
      · subst c; simp only [update_self, Option.some.injEq] at e; exact ⟨e.symm, List.mem_cons_self⟩
      · simp only [update_of_ne c] at e; exact ⟨(h.1 x a e).1, List.mem_cons_of_mem _ (h.1 x a e).2⟩
    · by_cases c : x = z <;> by_cases d : y = z <;> simp only [c, d, update_self, update_of_ne, ne_eq, not_true, not_false_eq_true] at ne a b e ⊢
      · obtain ⟨_, b⟩ := Option.ne_none_iff_exists'.1 b; exact .inl (.inr ⟨trivial, e ▸ (h.1 _ _ b).2⟩)
      · obtain ⟨_, a⟩ := Option.ne_none_iff_exists'.1 a; exact .inr (.inr ⟨trivial, e ▸ (h.1 _ _ a).2⟩)
      · exact (h.2 x y ne a b e).imp .inl .inl
  refine ⟨keep, or_iff_not_imp_left.2 fun no => ?_⟩
  cases a
  case link x =>
    obtain ⟨a, e, f⟩ : ∃ a, (semiKem keys t (.link x) u).2.1 x = some a ∧ (semiKem keys t (.link x) u).1 = a := by
      simp only [semiKem]; split
      exacts [⟨_, ‹_›, rfl⟩, ⟨_, update_self .., rfl⟩]
    rw [f, (keep.1 x a e).1, idealKem, keep.owns no e]; rfl
  case «open» p c =>
    simp only [idealKem, semiKem, openRead]; split <;> rename_i e
    · obtain ⟨a, b⟩ := e.choose_spec.choose_spec
      have d := (keep.1 _ _ b).1
      have := keep.owns no b
      rw [a, ← (Prod.mk.inj d).1] at this
      rw [this]; exact (Prod.mk.inj d).2.symm
    · rcases o : GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys t) p c with _ | y; · rfl
      obtain ⟨a, b⟩ := owner_some _ o
      rcases r : u.1 y with _ | z
      · exact (no ⟨y, .inr ⟨r, b ▸ List.mem_cons_self⟩⟩).elim
      · exact (e ⟨y, _, a, by rw [r, (h.1 y z r).1, b]⟩).elim
theorem Hit.step {x} (h : Hit keys t x u) (a) : Hit keys t x (semiKem keys t a u).2 := by
  cases a
  case «open» => exact h.imp_right fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
  rename_i z; simp only [semiKem]; split; · exact h
  by_cases c : x = z
  · subst c; exact .inl (h.imp_right fun h => ⟨rfl, h.2⟩)
  · exact h.imp .inl fun h => ⟨by simpa [c] using h.1, List.mem_cons_of_mem _ h.2⟩
theorem semi_ghost {c : Call F} {u r} (h : r ∈ (semiHost keys links t c u).support) :
    r.2.2.2 = u.2.2 ∨ ∃ a, c = .kem a ∧ r.2.2.2 = (semiKem keys t a u.2.2).2 := by
  cases c <;> simp only [semiHost, answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at h
  case opens | check => exact .inl (h ▸ rfl)
  case kem => exact .inr ⟨_, rfl, h ▸ rfl⟩
  case sign => obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := h; exact .inl rfl
  all_goals obtain ⟨_, -, rfl⟩ := h; exact .inl rfl
theorem semi_stays (c : Call F) (u) (h : ∃ x, Hit keys t x u.2.2) (r) (hr : r ∈ (semiHost keys links t c u).support) : ∃ x, Hit keys t x r.2.2.2 := by
  obtain e | ⟨a, -, e⟩ := semi_ghost links hr <;> rw [e]
  exacts [h, h.imp fun _ h => h.step a]

variable (keys t) (p : Prog (Call F) Call.Ans α) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1)
include hφ
theorem eager_semi : mean (lawWith (eagerHost keys links t) p (start F)) (fun r => φ r.1) ≤ mean (lawWith (semiHost keys links t) p (blank F)) (fun r => φ r.1) +
    mean (lawWith (semiHost keys links t) p (blank F)) fun r => ind (∃ x, Hit keys t x r.2.2.2) := by
  have run := until_run (h := eagerHost keys links t) (h' := semiHost keys links t) (Rel := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Neat keys t v.2.2)
    (Lost := fun _ => False) (Won := fun v => ∃ x, Hit keys t x v.2.2) (fun _ _ => False.elim) (semi_stays links) (by
      rintro c ⟨s, tb, ⟨⟩⟩ ⟨_, _, v⟩ ⟨rfl, rfl, h⟩
      cases c <;> simp only [eagerHost, semiHost, answers, PMF.pure_map, PMF.map_comp]
      case kem a => exact .pure ((h.step a).2.elim (fun w => .inr (.inr w)) fun e => .inl ⟨e, rfl, rfl, (h.step a).1⟩)
      case opens | check => exact .pure (.inl ⟨rfl, rfl, rfl, h⟩)
      all_goals exact coupled_maps _ fun _ _ => .inl ⟨rfl, rfl, rfl, h⟩) p (s := start F) (t := blank F) ⟨rfl, rfl, nofun, fun _ _ _ e => (e rfl).elim⟩
  have := run (fun r => φ r.1) (fun r => φ r.1 + ind (∃ x, Hit keys t x r.2.2.2)) (fun _ => hφ _) fun r r' e => by
    rcases e with e | e | e
    exacts [e.1 ▸ le_self_add, e.elim, (hφ _).trans (ind_pos e ▸ le_add_self)]
  rwa [one_mul, add_zero, mean_add] at this
theorem semi_eager : mean (lawWith (semiHost keys links t) p (blank F)) (fun r => φ r.1) ≤ mean (lawWith (eagerHost keys links t) p (start F)) (fun r => φ r.1) +
    mean (lawWith (semiHost keys links t) p (blank F)) fun r => ind (∃ x, Hit keys t x r.2.2.2) := by
  have run := until_run (h' := eagerHost keys links t) (h := semiHost keys links t) (Rel := fun v u => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Neat keys t v.2.2)
    (Won := fun _ => False) (Lost := fun v => ∃ x, Hit keys t x v.2.2) (semi_stays links) (fun _ _ => False.elim) (by
      rintro c ⟨_, _, v⟩ ⟨s, tb, ⟨⟩⟩ ⟨rfl, rfl, h⟩
      cases c <;> simp only [eagerHost, semiHost, answers, PMF.pure_map, PMF.map_comp]
      case kem a => exact .pure ((h.step a).2.elim (fun w => .inr (.inl w)) fun e => .inl ⟨e.symm, rfl, rfl, (h.step a).1⟩)
      case opens | check => exact .pure (.inl ⟨rfl, rfl, rfl, h⟩)
      all_goals exact coupled_maps _ fun _ _ => .inl ⟨rfl, rfl, rfl, h⟩) p (t := start F) (s := blank F) ⟨rfl, rfl, nofun, fun _ _ _ e => (e rfl).elim⟩
  have := run (fun r => if ∃ x, Hit keys t x r.2.2.2 then 0 else φ r.1) (fun r => φ r.1) (fun _ => by split; exacts [zero_le, hφ _]) fun r r' e => by
    rcases e with e | e | e
    exacts [by split; exacts [zero_le, e.1 ▸ le_rfl], if_pos e ▸ zero_le, e.elim]
  rw [one_mul, add_zero] at this
  exact (mean_le_add_bad _ (fun _ => hφ _) fun r _ n => (if_neg n).ge).trans (add_le_add_left this _)

end KeyMoves.Bytes
