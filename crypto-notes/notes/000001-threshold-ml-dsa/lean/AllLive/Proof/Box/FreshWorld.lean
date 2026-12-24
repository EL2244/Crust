import AllLive.Proof.Box.FreshCode
/-! # The two worlds of written points are the box of nonces with the whole table, reading old values or writing new ones -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge Fits run world isSet)
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem full_set {l : List (Held.Content r)} {m c} (h : l[m]? = some c) (c' : Held.Content r) :
    full C (l.set m c') + (if Full C c then 1 else 0) = full C l + if Full C c' then 1 else 0 := by
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases m with
    | zero => cases h; simp only [full, List.set_cons_zero, List.countP_cons, decide_eq_true_eq]; omega
    | succ m => have := ih (m := m) h; simp only [full, List.set_cons_succ, List.countP_cons] at this ⊢; omega
/-- A complete session holds the nonces of each honest party. -/
theorem full_le_count (l : List (Held.Content r)) {i : r.Party} (hi : i ∉ C) :
    full C l ≤ l.countP fun c => (c.y i).isSome :=
  List.countP_mono_left fun c _ h => by simpa using (of_decide_eq_true h) i hi

/-- The world's state is the table and a state of the box with no table and no written point. -/
abbrev Wst (r : Row) := Table × St r
def proj (s : Wst r) (T : Inner.Cover) : St r := { s.2 with g := some s.1, set := merge blank T }
def host : (x : Inner.Call r) → Wst r → Code (x.Reply × Wst r) :=
  fun x s => (fun y => (y.1, s.1, y.2)) <$> code C qs s.1 x s.2
def begin (σ : PMF (Start r)) : PMF (Inner.Shown r × Wst r) :=
  σ.bind fun k => (unif Table).map fun g => (k.shown C, g, (⟨k, none, [], blank⟩ : St r))
def J (s : Wst r) : Prop := s.2.set = blank ∧ (¬ s.2.k.lost → Good s.2.k.a.2)
def cap (s : Wst r) : ℕ := full C s.2.contents * r.K
end AllLive.Proof.Fresh
