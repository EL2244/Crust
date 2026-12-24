import Seed.Proof.EpochRealBase
/-! # Fresh seeds and tails are read by tests alone -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr]
theorem tests_step (b : w.Book) (x) : b.tailTests ⊆ (b.step Frame.Safe x).tailTests := by
  unfold Frame.Book.step
  split_ifs
  · cases x <;> simp only [Frame.Book.move] <;> (try split_ifs) <;> simp
  · rfl
theorem sStep_held (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (vk) (w') (z : Draws w Dg Y)
    (σ : State w' Dg) (y : SCall w Dg O Rn Sg) {r v} (h : σ.record r ≠ none ∧ (r, v) ∈ σ.book.tailTests) :
    (sStep sig vk w' z σ y).record r ≠ none ∧ (r, v) ∈ (sStep sig vk w' z σ y).book.tailTests := by
  rcases y with (y | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  · rw [sStep]
    split_ifs with c
    · exact h
    · cases y
      case round => exact absurd trivial c
      case fix => exact absurd trivial c
      case hash a => cases a <;> exact h
      case corrupt => exact ⟨h.1, tests_step _ _ h.2⟩
      case erase => exact ⟨h.1, tests_step _ _ h.2⟩
      case vote => exact ⟨h.1, tests_step _ _ h.2⟩
      case tail => exact ⟨h.1, tests_step _ _ h.2⟩
      case testSeed => exact ⟨h.1, tests_step _ _ h.2⟩
      case testTail => exact ⟨h.1, tests_step _ _ h.2⟩
      all_goals exact h
  case round =>
    rw [sStep]
    split
    · refine ⟨?_, h.2⟩
      dsimp only
      rw [if_neg fun c => h.1 c.2.2]
      exact h.1
    · exact h
  case fix => rw [sStep]; split_ifs <;> exact h
  all_goals exact h
theorem point_off {A : Kinds} {w : Frame p Pr A K G Col k} (z : Draws w Dg Y) (σ σ' : State w Dg) (real) {r j}
    (h : j ∉ p.committee r.1) : reply z σ real σ' (.tailPoint r j) = none := by
  rw [reply]
  rcases σ.record r with _ | D
  · rfl
  · exact if_neg fun a => h (mem_filter.1 a).1
end Seed.Session.Real

namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (XCall xAnswer sState sStep sAnswer expand)
variable {w : World}

abbrev FreshSeeds (w : World) := w.Run → w.U → w.Y
abbrev FreshTails (w : World) := w.Run → (v : w.V) → w.p.Tail v
/-- The draws with other fresh seeds and tails. -/
def redo (d : w.SeedDraws) (g : w.FreshSeeds) (ft : w.FreshTails) : w.SeedDraws :=
  (((d.1.1.1, { d.1.1.2 with freshSeed := g, freshTail := ft }), d.1.2), d.2)
abbrev seedsOf (d : w.SeedDraws) : w.FreshSeeds := d.1.1.2.freshSeed
abbrev tailsOf (d : w.SeedDraws) : w.FreshTails := d.1.1.2.freshTail
def isTest : w.SeedCall → Bool | .signed (.kem (.game (.testTail ..))) => true | _ => false
variable (pk : w.Pr → w.VK) (d : w.SeedDraws) (g : w.FreshSeeds) (ft : w.FreshTails)
abbrev stateAt (xs : List w.SeedCall) := sState (signing pk) w.kem (expand d) (xs.filterMap XCall.signed?)

theorem state_redo (ys) :
    sState (signing pk) w.kem (expand (redo d g ft)) ys = sState (signing pk) w.kem (expand d) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold sState at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, ih]
    rcases y with (y | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl
theorem left_redo (r xs) : left r pk (redo d g ft) xs = left r pk d xs := by
  unfold left
  rw [state_redo]
  rfl
theorem map_else {α β : Type} {c : Prop} [Decidable c] (h : ¬ c) {f : α → β} {a b} (e : b = f a) :
    (if c then none else some b) = Option.map f (if c then none else some a) := by rw [if_neg h, if_neg h, e]; rfl
theorem map_then {α β : Type} {c : Prop} [Decidable c] {a : β} {b : α} :
    (if c then some a else none) = Option.map (fun _ => a) (if c then some b else none) := by split_ifs <;> rfl
theorem answer_redo (real : Bool) (xs) (y : w.SeedCall) (hy : isTest y = false) :
    xAnswer (signing pk) false w.kem (redo d g ft) xs y =
      relay (some g) y (xAnswer (signing pk) real w.kem d xs y) := by
  unfold xAnswer
  rcases y with y | _ | _ | _ | _ | _ | _
  · dsimp only
    unfold sAnswer
    rw [state_redo]
    generalize sState (signing pk) w.kem (expand d) _ = σ
    rcases y with (y | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
    · cases y
      case testTail => cases hy
      case testSeed r u =>
        change (if _ then none else some _) = Option.map _ (if _ then none else some _)
        refine map_else (by exact id) ?_
        change Option.bind _ _ = Option.map _ (Option.bind _ _)
        rw [Option.map_bind]
        refine congrArg (Option.bind _) (funext fun D => ?_)
        exact map_then (a := g r u)
      case round => rfl
      case fix => rfl
      all_goals exact (if_neg id).trans ((congrArg some rfl).trans (if_neg id).symm)
    all_goals rfl
  all_goals (dsimp only; try rw [state_redo]); rfl
/-- The run has its record, and the row counts as tested. -/
def Held (r : w.Run) (v : w.V) (xs : List w.SeedCall) : Prop :=
  (stateAt pk d xs).record r ≠ none ∧ (r, v) ∈ (stateAt pk d xs).book.tailTests
theorem state_game (xs) (x : Session.Real.Call w.seed w.Dg) (hx : ¬ Session.Real.KCall.Bare (.game x)) :
    stateAt pk d (onGame x :: xs) =
      Session.Real.step ((expand d).1.2.to _) (stateAt pk d xs) Session.Frame.Safe (x.to _) := if_neg hx
theorem answer_test (real : Bool) (xs r v) : (Held pk d r v (onGame (.testTail r v) :: xs) ∧
    ∃ t, xAnswer (signing pk) real w.kem d xs (onGame (.testTail r v)) = some (some t) ∧
      (real = false → t = tailsOf d r v)) ∨ (¬ Held pk d r v (onGame (.testTail r v) :: xs) ∧
    xAnswer (signing pk) real w.kem d xs (onGame (.testTail r v)) = some none) := by
  unfold Held
  rw [state_game _ _ _ _ id]
  have e : xAnswer (signing pk) real w.kem d xs (onGame (.testTail r v)) = some (((stateAt pk d xs).record r).bind
      fun D => if (r, v) ∈ (Session.Real.step ((expand d).1.2.to _) (stateAt pk d xs) Session.Frame.Safe
        (.testTail r v)).book.tailTests then
      some (if real then (Session.Real.value (stateAt pk d xs) r D v 0).2 else tailsOf d r v) else none) := if_neg id
  rw [e]
  change ((stateAt pk d xs).record r ≠ none ∧ _) ∧ _ ∨ ¬ ((stateAt pk d xs).record r ≠ none ∧ _) ∧ _
  rcases (stateAt pk d xs).record r with _ | D
  · exact .inr ⟨fun c => c.1 rfl, rfl⟩
  · by_cases c : (r, v) ∈ (Session.Real.step ((expand d).1.2.to _) (stateAt pk d xs) Session.Frame.Safe
        (.testTail r v)).book.tailTests
    · exact .inl ⟨⟨nofun, c⟩, _, congrArg some (if_pos c), fun h => by simp [h]⟩
    · exact .inr ⟨fun h => c h.2, congrArg some (if_neg c)⟩
theorem held_redo (r v xs) : Held pk (redo d g ft) r v xs ↔ Held pk d r v xs := by
  unfold Held stateAt
  rw [state_redo]
theorem Held.cons {pk d r v xs} (h : Held (w := w) pk d r v xs) (y) : Held pk d r v (y :: xs) := by
  rcases y with y | _ | _ | _ | _ | _ | _
  rotate_left
  iterate 6 exact h
  exact Session.Real.sStep_held _ _ _ _ _ y h
end Seed.EpochReal.World
