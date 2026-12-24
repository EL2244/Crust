import Refine.Freshet.Statement.Prepare.Guards
/-! # A session stays on its group -/
noncomputable section
namespace Refine.Freshet.Prepare.Began
open Common Rust Spec Classical
variable {O : Oracles} {g : Group} {x : Checking}

theorem new {sh ls rs y} (e : Checking.new O g sh ls rs = .ok y) : y.1.Began g O := by
  unfold Checking.new at e
  dsimp only at e
  split_ifs at e
  cases e
  rfl
theorem take (h : x.Began g O) (i a b) : (x.take O g i a b).2.Began g O := by
  unfold Checking.take
  split <;> exact h
theorem hears (l : ℕ) (C : List ℕ) : ∀ (rest : Bytes) {x : Checking}, x.Began g O → (hear O g l C rest x).Began g O := by
  induction C with
  | nil => exact fun _ _ h => h
  | cons i C ih =>
    intro rest x h
    rw [hear]
    split_ifs
    exacts [ih _ h, ih _ h, h]
theorem judge (h : x.Began g O) (l v) : (x.judge O g l v).Began g O := by
  unfold Checking.judge
  dsimp only
  split_ifs
  exacts [hears _ _ _ h, h]
theorem count (h : x.Began g O) {salt y} (e : x.count O g salt = .ok y) : y.1.dealt.Began g O := by
  unfold Checking.count at e
  dsimp only at e
  split_ifs at e
  cases e
  exact h
theorem spares {x : Counted} {rs seed y} (h : x.dealt.Began g O) (e : x.spares O g rs seed = .ok y) : y.counted.dealt.Began g O := by
  unfold Counted.spares at e
  dsimp only at e
  split at e <;> cases e
  exact h
theorem settle {x : Judging} (h : x.counted.dealt.Began g O) (es l D w) : (x.settle O g es l D w).1.counted.dealt.Began g O := by
  unfold Judging.settle
  dsimp only
  split_ifs <;> exact h
theorem plan {x : Judging} {es seed y} (h : x.counted.dealt.Began g O) (e : x.plan O g es seed = .ok y) : y.1.counted.dealt.Began g O := by
  unfold Judging.plan at e
  dsimp only at e
  split_ifs at e
  cases e
  exact h
theorem opens {x : Planned} {rs seed y} (h : x.counted.dealt.Began g O) (e : x.open O g rs seed = .ok y) :
    y.planned.counted.dealt.Began g O := by
  unfold Planned.open at e
  dsimp only at e
  split at e
  · cases e
  split at e <;> cases e
  exact h
theorem _root_.Refine.Freshet.Prepare.begins (O : Oracles) (g : Group) : Begins O g :=
  ⟨fun _ _ _ _ => new, fun _ h => ⟨fun i a b => ⟨take h i a b, judge h i a, h⟩, fun _ _ => count h⟩, fun _ _ _ _ => spares,
    fun _ es h => ⟨settle h es, fun _ _ => plan h⟩, fun _ _ _ _ => opens⟩

end Refine.Freshet.Prepare.Began
