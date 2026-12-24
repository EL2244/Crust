import RobustTools.Proof.VeilsSpan
/-! Veiled answers: each is uniform on the tables that fit the log, or the log and the values on `C` fix it. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Veiling
open SeedEngine (Points Sets lagrange)

namespace Veiled
variable {H : Type} [Fintype H] {f : ℕ} {G : Veiling H f}

/-- The true answer to a call. -/
abbrev ans (w : G.Table) (x : G.Call) : G.Vals := answer w x.j x.g x.l (x.y x.l)

theorem answer_add (w e : G.Table) (j g l) (y : G.Vals) (c) :
    answer (w + e) j g l y c = answer w j g l y c + veil (G.pts c) (G.slot c) j (only G.hidden (e j g c)) l := by
  simp only [answer, Pi.add_apply, Word.only_add, Veil.veil_add, add_assoc]

/-- The table gives each answer of the log. -/
def Fits (s : G.Log) (w : G.Table) : Prop := ∀ j g l m y, s.said j g l = some m → s.first j g = some y → m = answer w j g l (y l)
/-- Each answer has its points in the log. -/
def Good (s : G.Log) : Prop := ∀ j g l, s.said j g l ≠ none → s.first j g ≠ none

def note (s : G.Log) (x : G.Call) (m : G.Vals) : G.Log :=
  ⟨s.said.note x.j x.g x.l m, update s.first x.j (update (s.first x.j) x.g (some x.y)), s.foul ∨ s.Fouls x⟩

omit [Fintype H] in
theorem said_note (s : G.Log) (x : G.Call) (m : G.Vals) (j g l) :
    (note s x m).said j g l = if j = x.j ∧ g = x.g ∧ l = x.l then some m else s.said j g l := by
  simp only [note, Said.note, update_apply]
  by_cases a : j = x.j
  · subst a
    by_cases b : g = x.g
    · subst b
      by_cases c : l = x.l <;> simp [c]
    · simp [b]
  · simp [a]

omit [Fintype H] in
theorem first_note (s : G.Log) (x : G.Call) (m : G.Vals) (j g) :
    (note s x m).first j g = if j = x.j ∧ g = x.g then some x.y else s.first j g := by
  simp only [note, update_apply]
  by_cases a : j = x.j
  · subst a
    by_cases b : g = x.g <;> simp [b]
  · simp [a]

variable {s : G.Log} {x : G.Call} (ok : G.Ok) (good : Good s) (fair : ¬ s.Fouls x)
include good fair

omit [Fintype H] in
theorem first_eq {l} (h : s.said x.j x.g l ≠ none) : s.first x.j x.g = some x.y := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (good _ _ _ h)
  rw [e, show y = x.y from by_contra fun n => fair (.inr (.inl ⟨y, e, n⟩))]

omit fair [Fintype H] in
theorem good_note (m : G.Vals) : Good (note s x m) := fun j g l h => by
  rw [said_note] at h
  rw [first_note]
  split_ifs with a
  · simp
  · exact good j g l (by rwa [if_neg fun k => a ⟨k.1, k.2.1⟩] at h)

theorem fits_note {w : G.Table} (k : Fits s w) (w' : G.Table) : Fits (note s x (ans w x)) w' ↔ Fits s w' ∧ ans w' x = ans w x := by
  constructor
  · intro k'
    have new : ans w' x = ans w x := (k' x.j x.g x.l _ x.y (by simp [said_note]) (by simp [first_note])).symm
    refine ⟨fun j g l m y e e' => ?_, new⟩
    by_cases a : j = x.j ∧ g = x.g
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl : y = x.y := Option.some.inj (e'.symm.trans (first_eq good fair (ne_of_eq_of_ne e (Option.some_ne_none _))))
      by_cases b : l = x.l
      · subst b; exact (k _ _ _ _ _ e e').trans new.symm
      · exact k' _ _ _ _ _ (by simp [said_note, b, e]) (by simp [first_note])
    · exact k' j g l m y (by rw [said_note, if_neg fun z => a ⟨z.1, z.2.1⟩, e]) (by rw [first_note, if_neg a, e'])
  · rintro ⟨k', new⟩ j g l m y e e'
    rw [said_note] at e
    rw [first_note] at e'
    by_cases a : j = x.j ∧ g = x.g
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl : x.y = y := by simpa using e'
      by_cases b : l = x.l
      · subst b
        obtain rfl : ans w x = m := by simpa using e
        exact new.symm
      · rw [if_neg fun z => b z.2.2] at e
        exact k' _ _ _ _ _ e (first_eq good fair (ne_of_eq_of_ne e (Option.some_ne_none _)))
    · rw [if_neg fun z => a ⟨z.1, z.2.1⟩] at e
      rw [if_neg a] at e'
      exact k' _ _ _ _ _ e e'

include ok in
/-- The simulated answer from the true one is the true one. -/
theorem next_real {w : G.Table} (k : Fits s w) : s.said.next x.j x.g x.l (fun l => x.y l) (ans w x) = ans w x := by
  have hid := ok.1.1.2.1
  have zero (h : x.j ∉ G.corrupt) : x.y x.j = 0 := by_contra fun n => fair (.inr (.inr (.inr ⟨h, n⟩)))
  unfold Said.next
  dsimp only
  rcases e : s.said x.j x.g x.l with _ | m
  swap; · exact k _ _ _ _ _ e (first_eq good fair (ne_of_eq_of_ne e (Option.some_ne_none _)))
  rw [Option.getD_none]
  split_ifs with a b
  · funext c
    have honest : x.j ∉ G.corrupt := fun h => fair (.inl (a ▸ h))
    rw [ans, answer, a, zero honest, Veil.zero hid _ (mem_insert_self ..)]
    simp
  · rfl
  · funext c
    refine (Veil.eq_lagrange (Veil.lies_add (by_contra fun n => fair (.inr (.inr (.inl ⟨c, n⟩)))) (Veil.lies _)) (Set.subset_univ _) ?_
      (fun l hl => ?_) trivial).symm
    · rw [card_union_of_disjoint (disjoint_right.2 fun l hl => mem_compl.1 (mem_filter.1 hl).1)]
      omega
    · split_ifs with h h'
      · rw [Veil.zero hid _ (mem_insert_of_mem h), add_zero]
      · rw [h', zero (h' ▸ h), Veil.zero hid _ (mem_insert_self ..)]; simp
      · have said := (mem_filter.1 ((mem_union.1 hl).resolve_left (by simp [h, h']))).2
        obtain ⟨m, e'⟩ := Option.ne_none_iff_exists'.1 said
        rw [e', Option.getD_some, k _ _ _ _ _ e' (first_eq good fair said)]
        rfl

omit good in
include ok in
/-- A translation of the table keeps the log and moves a free answer by `δ`. -/
theorem shift (δ : G.Vals) : ∃ e, (∀ w, Fits s (w + e) ↔ Fits s w) ∧
    ∀ w, s.said.next x.j x.g x.l (fun l => x.y l) (ans (w + e) x) = s.said.next x.j x.g x.l (fun l => x.y l) (ans w x + δ) := by
  by_cases free : s.said x.j x.g x.l = none ∧ x.l ≠ x.j ∧
      #({l' ∉ insert x.j G.corrupt | s.said x.j x.g l' ≠ none} : Finset H) + #(insert x.j G.corrupt) ≤ f
  swap
  · refine ⟨0, fun w => by rw [add_zero], fun w => ?_⟩
    unfold Said.next
    dsimp only
    rcases e : s.said x.j x.g x.l with _ | m
    · simp only [Option.getD_none]
      split_ifs with a b
      · rfl
      · exact absurd ⟨e, a, b⟩ free
      · rfl
    · rfl
  obtain ⟨e, a, b⟩ := free
  choose p moves keeps using fun c => Veil.move (j := x.j) (l := x.l) (E := {l' ∉ insert x.j G.corrupt | s.said x.j x.g l' ≠ none}) (ok.2 c) ok.1
    (by simpa [a, e] using fun h => fair (.inl h)) ((card_union_le ..).trans (by omega)) (δ c)
  refine ⟨Pi.single x.j (Pi.single x.g p), fun w => forall₅_congr fun j g l m y => imp_congr_right fun said => imp_congr_right fun _ =>
    iff_of_eq (congrArg _ (funext fun c => ?_)), fun w => congrArg _ (funext fun c => ?_)⟩
  · rw [answer_add, add_eq_left]
    by_cases u : j = x.j
    · subst u
      by_cases v : g = x.g
      · subst v
        rw [Pi.single_eq_same, Pi.single_eq_same]
        by_cases h : l ∈ insert x.j G.corrupt
        · exact Veil.zero ok.1.1.2.1 _ h
        · exact keeps c l (mem_filter.2 ⟨mem_compl.2 h, by simp [said]⟩)
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne v, Pi.zero_apply, Word.only_zero, Veil.veil_zero]
    · rw [Pi.single_eq_of_ne u, Pi.zero_apply, Pi.zero_apply, Word.only_zero, Veil.veil_zero]
  · rw [ans, answer_add, Pi.single_eq_same, Pi.single_eq_same, moves, Pi.add_apply]
omit good fair

theorem step (ok : G.Ok) (x : G.Call) (s : G.Log) (good : Good s) : Table.Step (unif G.Table) ans ideal Fits (·.foul) Good x s := by
  by_cases fair : s.Fouls x
  · exact .inl fun r hr => by
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inr fair
  refine .inr ⟨note s x, Table.shows_congr (Table.shows_read (φ := (ans · x))
    (fun u => (s.said.next x.j x.g x.l (fun l => x.y l) u, note s x (s.said.next x.j x.g x.l (fun l => x.y l) u))) fun δ => ?_)
    fun w k => by rw [next_real ok good fair k], fun w k => ⟨good_note good _, fits_note good fair k⟩⟩
  obtain ⟨e, h1, h2⟩ := shift ok fair δ
  exact ⟨e, h1, fun w => by rw [h2]⟩
end Veiled

theorem veils : Veils := fun _ _ _ _ ok _ A => Table.within (fun c s h r hr => by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .inl h) (Veiled.step ok) (fun _ _ _ e => absurd rfl e) (fun _ _ _ _ _ _ e => by cases e) A

end RobustTools.Proof
