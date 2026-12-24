import Block.Joined.Proof.Names.Eval
import Block.Joined.Proof.Names.RunTied
/-! # Each tie is solved for its own mask, in the order of the rounds -/
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function Block.Joined.Layout Shared.Games
open MoulinUnaided.Box hiding whole slots plain
variable {P : Placing} {V : View}
abbrev Cells := MoulinBlock.Engine.Spot → Moulin.Fp

def TiedAt (P : Placing) (V : View) (s : MoulinBlock.Engine.Spot) (m : Mask) : Prop := V.Shows (.tie m) ∧ P.spot (.mask m) = s
def solve (P : Placing) (V : View) (a : Cells) : ℕ → Cells
  | 0 => a
  | n + 1 => fun s => if h : ∃ m, TiedAt P V s m ∧ m.round V.k = n then
      ev V.k (solve P V a n ∘ P.spot) 0 (V.tiedTo h.choose) - V.tie h.choose else solve P V a n s
theorem solve_succ (a : Cells) (n s) : solve P V a (n + 1) s = if h : ∃ m, TiedAt P V s m ∧ m.round V.k = n then
    ev V.k (solve P V a n ∘ P.spot) 0 (V.tiedTo h.choose) - V.tie h.choose else solve P V a n s := by rw [solve]
theorem near_cells {a b : Cells} {n : ℕ} (lo lo') (h : ∀ x, x.Uses V.k → rank V.k x < n → a (P.spot x) = b (P.spot x)) :
    Near n V V.sh (ev V.k (a ∘ P.spot) lo) (ev V.k (b ∘ P.spot) lo') := by
  refine ⟨fun _ _ => rfl, (lift_one ..).trans (lift_one ..).symm, fun x hx => ?_, fun p _ h1 h2 => ?_⟩
  · rw [ev, ev, lift_atom, lift_atom]; dsimp only; split_ifs with hu; exacts [h x hu hx, rfl]
  · rw [ev, ev, prod, lift_atom, lift_atom]; dsimp only; split_ifs with hu
    exacts [congrArg₂ (· * ·) (h _ hu.1 h1) (h _ hu.2 h2), rfl]
theorem ev_cell {m : Mask} (hu : m.Uses V.k) (ν lo) : ev V.k ν lo (Layout.cell m) = ν (.mask m) := (lift_atom ..).trans (if_pos hu)
theorem solve_off (a : Cells) {s} (hs : ∀ m, ¬ TiedAt P V s m) : ∀ n, solve P V a n s = a s := fun n => by
  induction n with
  | zero => rfl
  | succ n ih => rw [solve_succ, dif_neg (not_exists.2 fun m h => hs m h.1), ih]
variable (hP : P.Ok V.k)
include hP
theorem tied_eq_of {x : Name} (hx : x.Uses V.k) {m} (h : TiedAt P V (P.spot x) m) : x = .mask m :=
  (hP.apart (show (Name.mask m).Uses V.k from h.1.1) hx h.2).symm
theorem solve_stay (a : Cells) {x : Name} (hx : x.Uses V.k) {n : ℕ} (hn : rank V.k x < n) :
    ∀ d, solve P V a (n + d) (P.spot x) = solve P V a n (P.spot x) := fun d => by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, solve_succ, dif_neg, ih]
    rintro ⟨m, h, e⟩
    rw [tied_eq_of hP hx h] at hn
    have : m.round V.k < n := hn
    omega
theorem solve_true (a : Cells) {m : Mask} (hm : V.Shows (.tie m)) {N : ℕ} (hN : m.round V.k < N) (lo) :
    V.tie m = ev V.k (solve P V a N ∘ P.spot) lo (V.told (.tie m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hN
  have hex : ∃ m', TiedAt P V (P.spot (.mask m)) m' ∧ m'.round V.k = m.round V.k := ⟨m, ⟨hm, rfl⟩, rfl⟩
  have hc : hex.choose = m := (Name.mask.inj (tied_eq_of hP (x := .mask m) hm.1 hex.choose_spec.1)).symm
  have e1 : solve P V a (m.round V.k + d + 1) (P.spot (.mask m)) =
      ev V.k (solve P V a (m.round V.k) ∘ P.spot) 0 (V.tiedTo m) - V.tie m := by
    rw [add_right_comm, solve_stay hP a (x := .mask m) (n := m.round V.k + 1) hm.1 (Nat.lt_succ_self _), solve_succ, dif_pos hex, hc]
  have e2 := (near_cells (P := P) lo 0 fun x hx hr => solve_stay hP a hx hr (d + 1)).tiedTo hm.1 hm.2.1 le_rfl
  rw [View.told, map_sub, ev_cell hm.1, comp_apply, e1, add_assoc, e2, sub_sub_cancel]
omit hP in
theorem tied_unique {a b : Cells} {lo lo'} (ha : ∀ m, V.Shows (.tie m) → V.tie m = ev V.k (a ∘ P.spot) lo (V.told (.tie m)))
    (hb : ∀ m, V.Shows (.tie m) → V.tie m = ev V.k (b ∘ P.spot) lo' (V.told (.tie m)))
    (hP : P.Ok V.k) (h : ∀ s, (∀ m, ¬ TiedAt P V s m) → a s = b s) : a = b := by
  have key (n : ℕ) : ∀ x, x.Uses V.k → rank V.k x < n → a (P.spot x) = b (P.spot x) := by
    induction n with
    | zero => exact fun _ _ h => nomatch h
    | succ n ih =>
      intro x hx hr
      by_cases ht : ∃ m, TiedAt P V (P.spot x) m
      · obtain ⟨m, hm⟩ := ht
        obtain rfl := tied_eq_of hP hx hm
        have e := (near_cells (P := P) lo lo' ih).tiedTo hm.1.1 hm.1.2.1 (Nat.le_of_lt_succ hr)
        have e' := (ha m hm.1).symm.trans (hb m hm.1)
        rw [View.told, map_sub, map_sub, e, ev_cell hm.1.1, ev_cell hm.1.1] at e'
        exact sub_right_injective e'
      · exact h _ (not_exists.1 ht)
  funext s
  by_cases ht : ∃ m, TiedAt P V s m
  · obtain ⟨m, hm, rfl⟩ := ht
    exact key _ (.mask m) hm.1 (Nat.lt_succ_self _)
  · exact h s (not_exists.1 ht)
end Block.Joined.Names
