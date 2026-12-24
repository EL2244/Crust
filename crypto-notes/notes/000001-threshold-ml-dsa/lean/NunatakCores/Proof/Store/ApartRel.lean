import NunatakCores.Proof.Store.Redraw
import NunatakCores.Proof.Store.Doom
/-! # The relation between a blind attempt on originals and one on copies -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q k : ℕ} {s : Seen p} {x : Ask p}

/-- The copies of attempt `k`, and the originals that it has read. No other attempt reads these cells. -/
def Dead (k : ℕ) (s : Seen p) (i : Cell p) : Prop :=
  ∃ a, (s.tries a).number = some k ∧ ((∃ o, i = .copy a o) ∨ ∃ y c, i = .item y ∧ s.hold y = .read a c)
/-- The items that attempt `k` still holds are not yet drawn, nor are its copies of them. -/
def Waits (k : ℕ) (c : Bool) (s : Seen p) (u : Cells p) : Prop := ∀ a o, (s.tries a).number = some k →
  s.hold (itemAt (s.tries a).plan o) = .held a → u (.item (itemAt (s.tries a).plan o)) = lawOf s (itemAt (s.tries a).plan o) ∧
    (c = true → u (.copy a o) = lawOf s (itemAt (s.tries a).plan o))
structure Rel (k : ℕ) (c c' : Bool) (s : Seen p) (u u' : (Name → Pair) × Cells p) : Prop where
  masks : u.1 = u'.1
  agree : ∀ i, ¬ Dead k s i → u.2 i = u'.2 i
  unread : s.count ≤ k → Unread s u.2
  left : Waits k c s u.2
  right : Waits k c' s u'.2

theorem Dead.note (h : s.Allows Q x) (r : x.Shows) {i : Cell p} (d : Dead k s i) : Dead k (s.note x r) i := by
  obtain ⟨a, n, d⟩ := d
  refine ⟨a, (try_note h r (by rw [n]; nofun)).1.trans n, d.imp id fun ⟨y, c, e, f⟩ => ⟨y, c, e, ?_⟩⟩
  rw [hold_final h r (by rw [f]; nofun) (by rw [f]; nofun) (by rw [f]; nofun), f]
/-- The number `k` is given at the entry with the count `k` alone. -/
theorem number_back (r : x.Shows) {a : Name} (n : ((s.note x r).tries a).number = some k)
    (e : ¬ ((∃ a π R, x = .enter a π R) ∧ s.count = k)) : (s.tries a).number = some k := by
  cases x with
  | enter a' π R =>
    simp only [Seen.note] at n
    by_cases f : a = a'
    · subst f; rw [update_self] at n; exact (e ⟨⟨_, _, _, rfl⟩, Option.some.inj n⟩).elim
    · rwa [update_of_ne f] at n
  | settle a' msg ρ =>
    simp only [Seen.note] at n
    by_cases f : a = a'
    · subst f; rwa [update_self] at n
    · rwa [update_of_ne f] at n
  | _ => exact n
theorem marks_other (h : s.Allows Q x) (e : about x = none) {y : Item p} (m : Marks s x y) : s.hold y = .unborn ∨ Live s y := by
  cases x with
  | key => exact m.elim
  | nonce => exact .inl ((m : y = _) ▸ h)
  | block => exact .inl ((m : y = _) ▸ h)
  | enter => exact .inr (live_of_takes (h.2.2 y m))
  | showNonce => exact .inr (live_of_takes ((m : y = _) ▸ h))
  | showBlock => exact .inr (live_of_takes ((m : y = _) ▸ h))
  | _ => cases e
/-- An item that an entered attempt holds after a call was held by it before, and the call did not set its state. -/
theorem held_back (h : s.Allows Q x) (r : x.Shows) {a : Name} (n : (s.tries a).number ≠ none) {y : Item p}
    (e : (s.note x r).hold y = .held a) : ¬ Marks s x y ∧ s.hold y = .held a := by
  rw [hold_note] at e
  split_ifs at e with m
  · cases x <;> cases e
    exact (n h.1).elim
  · exact ⟨m, e⟩
/-- A call for another attempt touches no copy of attempt `a`. -/
theorem not_copy {mode : ℕ → Mode} (h : s.Allows Q x) {a : Name} (n : (s.tries a).number ≠ none) (e : about x ≠ some a) (o) :
    ¬ Touched mode s x (.copy a o) := by
  intro t
  cases f : about x with
  | some a' =>
    rcases touched_about f t with ⟨o', t⟩ | t
    · unfold home at t
      split_ifs at t
      · exact e (f.trans (congrArg some (Cell.copy.inj t).1.symm))
      · cases t
    · cases t
  | none =>
    cases x with
    | enter a' π R =>
      rcases t with ⟨o', t⟩ | t
      · unfold Mode.target at t
        split_ifs at t
        · exact n ((Cell.copy.inj t).1 ▸ h.1)
        · cases t
      · cases t
    | key => exact t
    | nonce => cases t
    | block => cases t
    | showNonce => cases t
    | showBlock => cases t
    | _ => cases f
/-- Nor does it touch an original that `a` has read, or holds after the call. -/
theorem not_item {mode : ℕ → Mode} (h : s.Allows Q x) {a : Name} (e : about x ≠ some a) {y : Item p}
    (hy : (¬ Marks s x y ∧ s.hold y = .held a) ∨ ∃ c, s.hold y = .read a c) : ¬ Touched mode s x (.item y) := by
  intro t
  cases f : about x with
  | some a' =>
    have : a' = a := by
      rcases (touched_own h f t).2 with z | ⟨c, z⟩ <;> rcases hy with ⟨-, z'⟩ | ⟨c', z'⟩ <;> cases z.symm.trans z' <;> rfl
    exact e (this ▸ f)
  | none =>
    have m := (touched_other f t).1
    rcases hy with ⟨z, -⟩ | ⟨c, z⟩
    · exact z m
    · rcases marks_other h f m with z' | z' | ⟨_, z'⟩ <;> cases z.symm.trans z'

/-- `Waits` stays if the cells of the items that the attempt still holds stay. -/
theorem Waits.keep {c : Bool} {u v : Cells p} (w : Waits k c s u) (h : s.Allows Q x) (r : x.Shows)
    (e : ¬ ((∃ a π R, x = .enter a π R) ∧ s.count = k))
    (same : ∀ a o, (s.tries a).number = some k → ¬ Marks s x (itemAt (s.tries a).plan o) → s.hold (itemAt (s.tries a).plan o) = .held a →
      v (.item (itemAt (s.tries a).plan o)) = u (.item (itemAt (s.tries a).plan o)) ∧ v (.copy a o) = u (.copy a o)) :
    Waits k c (s.note x r) v := by
  intro a o n hy
  have n' := number_back r n e
  have ne : (s.tries a).number ≠ none := by rw [n']; nofun
  rw [(try_note h r ne).2] at hy ⊢
  obtain ⟨m, hy'⟩ := held_back h r ne hy
  rw [lawOf_note h r (by rw [hy']; nofun), (same a o n' m hy').1, (same a o n' m hy').2]
  exact w a o n' hy'

/-- The relation after attempt `k` has read the item at the place `o`. -/
theorem Rel.read {c c' : Bool} {u u' : (Name → Pair) × Cells p} (rel : Rel k c c' s u u') (w : s.Wf Q) (h : s.Allows Q x)
    (r : x.Shows) {a : Name} (n : (s.tries a).number = some k) {o : Pos p} {d : Chal} (ab : about x = some a)
    (mk : Marks s x (itemAt (s.tries a).plan o)) (nh : newHold x = .read a d) {v v' : Cells p}
    (hv : ∀ i, i ≠ .copy a o → i ≠ orig (s.tries a).plan o → v i = u.2 i)
    (hv' : ∀ i, i ≠ .copy a o → i ≠ orig (s.tries a).plan o → v' i = u'.2 i) :
    Rel k c c' (s.note x r) (u.1, v) (u'.1, v') := by
  have e : ¬ ((∃ a π R, x = .enter a π R) ∧ s.count = k) := by rintro ⟨⟨_, _, _, rfl⟩, -⟩; cases ab
  have n' := (try_note h r (by rw [n]; nofun)).1.trans n
  have keep {c : Bool} {u v : Cells p} (wt : Waits k c s u) (hv : ∀ i, i ≠ .copy a o → i ≠ orig (s.tries a).plan o → v i = u i) :
      Waits k c (s.note x r) v := wt.keep h r e fun a' o' m nm _ => by
    obtain rfl := w.unique a a' k n m
    have : o' ≠ o := fun z => nm (z ▸ mk)
    exact ⟨hv _ nofun fun z => this (orig_injective _ z), hv _ (fun z => this (copy_injective _ z)) nofun⟩
  refine ⟨rel.masks, fun i hi => ?_, fun z => ?_, keep rel.left hv, keep rel.right hv'⟩
  · have h1 : i ≠ .copy a o := fun z => hi ⟨a, n', .inl ⟨o, z⟩⟩
    have h2 : i ≠ orig (s.tries a).plan o := fun z => hi ⟨a, n', .inr ⟨_, d, z, by rw [hold_note, if_pos mk, nh]⟩⟩
    exact (hv i h1 h2).trans ((rel.agree i fun z => hi (z.note h r)).trans (hv' i h1 h2).symm)
  · exact absurd ((w.below a k n).trans_le ((count_le s x r).trans z)) (lt_irrefl k)

variable (g : Bytes → Out) (key : Key)
/-- A call that is neither the entry with the count `k` nor a later call for that attempt runs one code on both sides. -/
theorem Rel.other {c c' : Bool} {u u' : (Name → Pair) × Cells p} (rel : Rel k c c' s u u') (w : s.Wf Q) (h : s.Allows Q x)
    (e : ¬ ((∃ a π R, x = .enter a π R) ∧ s.count = k)) (e' : ∀ a, about x = some a → (s.tries a).number ≠ some k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel k c c' (s.note x r.1) r.2 r'.2) 1 0
      (onStore (fun _ => True) (code g key (modes k (.blind c)) (· = k)) x s u)
      (onStore (fun _ => True) (code g key (modes k (.blind c')) (· = k)) x s u') := by
  have ne {a} (n : (s.tries a).number = some k) : about x ≠ some a := fun z => e' a z n
  have same := code_congr (mode := modes k (.blind c')) (mode' := modes k (.blind c)) g key (· = k)
    (fun a π R f => modes_ne _ _ fun z => e ⟨⟨a, π, R, f⟩, z⟩) (fun a ab => exists_congr fun j => and_congr_right fun n => by
      rw [modes_ne _ (.blind c) fun z : j = k => e' a ab (z ▸ n)]) u.1
  have alive (i) (t : Touched (modes k (.blind c)) s x i) : ¬ Dead k s i := by
    rintro ⟨a, n, ⟨o, rfl⟩ | ⟨y, d, rfl, z⟩⟩
    · exact not_copy h (by rw [n]; nofun) (ne n) o t
    · exact not_item h (ne n) (.inr ⟨d, z⟩) t
  rw [onStore, onStore, ← rel.masks, same]
  refine Coupled.map ((coupled_support ((within_code g key _ _ x s u.1).agree _ fun i t => rel.agree i (alive i t))).mono ?_
    le_rfl le_rfl)
  rintro r r' ⟨⟨e1, e2, e3⟩, hr, -⟩
  refine ⟨congrArg (·.1) e1, congrArg (·.2) e1, fun i hi => ?_, fun z => ?_, ?_, ?_⟩
  · by_cases t : Touched (modes k (.blind c)) s x i
    · exact e2 i t
    · exact (e3 i t).1.trans ((rel.agree i fun z => hi (z.note h _)).trans (e3 i t).2.symm)
  · exact (rel.unread ((count_le s x _).trans z)).step g key _ (modes_below _) w h _ r hr z
  · exact rel.left.keep h _ e fun a o n m z =>
      ⟨(e3 _ (not_item h (ne n) (.inl ⟨m, z⟩))).1, (e3 _ (not_copy h (by rw [n]; nofun) (ne n) o)).1⟩
  · exact rel.right.keep h _ e fun a o n m z =>
      ⟨(e3 _ (not_item h (ne n) (.inl ⟨m, z⟩))).2, (e3 _ (not_copy h (by rw [n]; nofun) (ne n) o)).2⟩
end NunatakCores.Store
