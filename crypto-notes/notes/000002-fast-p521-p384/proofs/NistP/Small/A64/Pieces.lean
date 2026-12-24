/-! # A check of a list, piece by piece -/
namespace NistP.Small.A64

theorem all_cut {α} {l : List α} {t : α → Bool} (n : Nat) (a : (l.take n).all t = true) (b : (l.drop n).all t = true) : l.all t = true := by
  rw [← List.take_append_drop n l, List.all_append, a, b]; rfl

theorem all_cut' {α β} {g : List β} {l : List α} {t : β → α → Bool} (n : Nat) (a : (g.all fun m => (l.take n).all (t m)) = true) (b : (g.all fun m => (l.drop n).all (t m)) = true) :
    (g.all fun m => l.all (t m)) = true := List.all_eq_true.2 fun m h => all_cut n (List.all_eq_true.1 a m h) (List.all_eq_true.1 b m h)

end NistP.Small.A64
