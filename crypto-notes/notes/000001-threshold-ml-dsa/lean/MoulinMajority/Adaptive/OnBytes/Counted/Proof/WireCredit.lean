import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
/-! # The credit of the wire

Each link pays, when it is added, for the falls that reach its session, and each place pays at the start for its own fall. -/
open Cost
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Common
variable {G : Setup} {k : Kit G} {F : Finset (Party G)} {l : Link G} {s : Wires G} {h : Party G}

/-- The task with which the session of a link began. -/
def origin (l : Link G) : Task G := l.rid.elim l.task (·.1)
/-- The fees, the bound b on what a fall shows, and a credit for the places that stand and for each link. -/
structure Dues (G : Setup) extends Fees where
  (b ahead : ℕ) (base : Finset (Party G) → ℕ) (each : Finset (Party G) → Party G → Task G → ℕ)
  (le : ∀ F i t, (seats t).length ≤ 256 → each F i t ≤ ahead)
instance : CoeOut (Dues G) Fees := ⟨Dues.toFees⟩
def Dues.pot (φ : Dues G) (s : Wires G) : ℕ := φ.base s.fallen + (s.links.map fun l => φ.each s.fallen l.party (origin l)).sum
/-- A place of host h takes part in the task. -/
def Near (k : Kit G) (h : Party G) (t : Task G) : Prop := ∃ j ∈ seats t, k.host j = h
/-- Each committee bears the falls, and hosts fall whole. -/
def Firm (k : Kit G) (F : Finset (Party G)) : Prop := G.Bears F ∧ ∀ j ∈ F, k.host j ∈ F
/-- No credit. -/
def free (φ : Fees) (b : ℕ) : Dues G := ⟨φ, b, 0, 0, 0, fun _ _ _ _ => le_rfl⟩
/-- T steps for each place of the session that stands, the statements of later falls, and H steps for each place that stands. -/
def owed (φ : Fees) (b T H : ℕ) : Dues G where
  toFees := φ
  b := b
  ahead := 256 * (T + φ.sec) + (65 + 156 * 256) * φ.sec
  base F := #Fᶜ * H
  each F i t := (seats t).countP (· ∉ F) * (T + φ.sec) + if i ∈ F then 0 else (65 + 156 * (seats t).countP fun o => o ≠ i ∧ o ∉ F) * φ.sec
  le F i t e := by
    have := (List.countP_le_length (p := (· ∉ F))).trans e
    have := (List.countP_le_length (p := fun o => o ≠ i ∧ o ∉ F)).trans e
    split_ifs <;> gcongr; exact Nat.zero_le _
/-- The state after the fall of host h. -/
def dropped (k : Kit G) (h : Party G) (s : Wires G) : Wires G :=
  { s with fallen := s.fallen ∪ k.places h, links := s.links.map fun l : Link G => if l.party ∈ k.places h then { l with isOpen := false } else l }
theorem Firm.apart (f : Firm k F) (e : h ∉ F) {j : Party G} (m : j ∈ k.places h) : j ∉ F := fun u =>
  e ((mem_filter.1 m).2 ▸ f.2 j u)
theorem count_split {α : Type} {p q r : α → Bool} (e : ∀ x, (p x).toNat + (q x).toNat ≤ (r x).toNat) :
    ∀ L : List α, L.countP p + L.countP q ≤ L.countP r
  | [] => le_rfl
  | x :: L => by
    have := count_split e L; have := e x
    simp only [List.countP_cons]; revert this; cases p x <;> cases q x <;> cases r x <;> simp <;> omega
theorem touched_iff : Touched ((k.places h).sort (· ≤ ·)) l ↔ l.rid.isSome ∧ Near k h (origin l) := by
  unfold Touched Near origin; cases l.rid <;> simp [Kit.places, and_comm]
/-- What a link holds before the fall pays for its visit, for its statements and for what it holds after the fall. -/
theorem each_pays {φ : Fees} {b T H : ℕ} (f : Firm k F) (e : h ∉ F) : let P := (k.places h).sort (· ≤ ·)
    (owed φ b T H).each (F ∪ k.places h) l.party (origin l) + (if Near k h (origin l) then T else 0) +
      (if Touched P l then load F P l else 0) * φ.sec ≤ (owed φ b T H).each F l.party (origin l) := by
  intro P
  have out := @f.apart _ _ _ _ e
  have A := count_split (p := (· ∉ F ∪ k.places h)) (q := (· ∈ k.places h)) (r := (· ∉ F)) (fun j => by
    have := @out j; by_cases j ∈ F <;> by_cases j ∈ k.places h <;> simp_all) (seats (origin l))
  have B := count_split (p := fun o => o ≠ l.party ∧ o ∉ F ∪ k.places h) (q := fun o => o ≠ l.party ∧ o ∉ F ∧ o ∈ k.places h)
    (r := fun o => o ≠ l.party ∧ o ∉ F) (fun j => by by_cases j = l.party <;> by_cases j ∈ F <;> by_cases j ∈ k.places h <;> simp_all) (seats (origin l))
  have C : Near k h (origin l) → 1 ≤ (seats (origin l)).countP (· ∈ k.places h) := fun ⟨j, m, u⟩ =>
    List.countP_pos_iff.2 ⟨j, m, by simp [Kit.places, u]⟩
  have D : Touched P l → load F P l = 156 * (seats (origin l)).countP (fun o => o ≠ l.party ∧ o ∉ F ∧ l.party ∉ F ∧
      (l.party ∈ k.places h ∨ o ∈ k.places h)) + (if l.party ∈ k.places h then 65 else 0) + 1 := fun ⟨I, m, _⟩ => by
    simp [load, origin, Option.mem_def.1 m, P]
  simp only [owed, mem_union] at *
  by_cases t : Touched P l
  · have n := (touched_iff.1 t).2
    have := C n
    rw [if_pos n, if_pos t, D t]
    by_cases p : l.party ∈ k.places h
    · simp only [p, out p, or_true, true_or, if_true, if_false, not_false_eq_true, and_true]; nlinarith [Nat.zero_le T, Nat.zero_le φ.sec]
    · by_cases q : l.party ∈ F <;> simp only [p, q, or_false, false_or, if_true, if_false, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false,
        decide_false, List.countP_false, Function.const] <;> nlinarith [Nat.zero_le T, Nat.zero_le φ.sec]
  · rw [if_neg t]
    have C : (if Near k h (origin l) then T else 0) ≤ (seats (origin l)).countP (· ∈ k.places h) * T := by
      split_ifs with n; exacts [Nat.le_mul_of_pos_left _ (C n), Nat.zero_le _]
    generalize (if Near k h (origin l) then T else 0) = y at *
    split_ifs with u q q <;> first | exact (u (.inl q)).elim | nlinarith [Nat.zero_le T, Nat.zero_le φ.sec]
/-- The credit before the fall pays for the places, the visits and the statements. -/
theorem fall_pays {φ : Fees} {b T H : ℕ} (f : Firm k s.fallen) (e : h ∉ s.fallen) : let P := (k.places h).sort (· ≤ ·)
    (owed φ b T H).pot (dropped k h s) + (P.length * H + s.links.countP (fun l => Near k h (origin l)) * T +
      (((s.links.filter (·.attempts = 0)).filter (Touched P)).map (load s.fallen P)).sum * φ.sec) ≤ (owed φ b T H).pot s := by
  intro P
  have A : #(s.fallen ∪ k.places h)ᶜ + P.length ≤ #s.fallenᶜ := by
    rw [length_sort, ← card_union_of_disjoint (disjoint_left.2 fun j m u => by simp [u] at m)]
    exact card_le_card fun j m => by
      simp only [mem_union, mem_compl, not_or] at *; exact m.elim (·.1) (f.apart e)
  have B : ∀ L : List (Link G), ((L.map fun l : Link G => if l.party ∈ k.places h then { l with isOpen := false } else l).map fun l =>
      (owed φ b T H).each (s.fallen ∪ k.places h) l.party (origin l)).sum + L.countP (fun l => Near k h (origin l)) * T +
      (((L.filter (·.attempts = 0)).filter (Touched P)).map (load s.fallen P)).sum * φ.sec ≤
      (L.map fun l => (owed φ b T H).each s.fallen l.party (origin l)).sum := fun L => by
    induction L with
    | nil => simp
    | cons l L ih =>
      have := each_pays (l := l) (φ := φ) (b := b) (T := T) (H := H) f e
      have u (x : Link G) (y : x = l ∨ x = { l with isOpen := false }) : x.party = l.party ∧ origin x = origin l := by rcases y with rfl | rfl <;> exact ⟨rfl, rfl⟩
      obtain ⟨u, u'⟩ := u (if l.party ∈ k.places h then { l with isOpen := false } else l) (by split_ifs <;> simp)
      simp only [List.map_cons, List.sum_cons, List.countP_cons, u, u', decide_eq_true_eq, Nat.add_mul, ite_mul, one_mul, zero_mul] at this ⊢
      by_cases a : l.attempts = 0 <;> by_cases t : Touched P l <;> simp only [List.filter_cons, a, t, P, decide_true, decide_false, if_true, if_false,
        Bool.false_eq_true, List.map_cons, List.sum_cons, Nat.add_mul] at this ih t ⊢ <;> omega
  have := B s.links; have := Nat.mul_le_mul_right H A
  simp only [Dues.pot, dropped, Nat.add_mul] at *; simp only [owed] at *; omega
end MoulinMajority.Adaptive.OnBytes.Code.Wire
