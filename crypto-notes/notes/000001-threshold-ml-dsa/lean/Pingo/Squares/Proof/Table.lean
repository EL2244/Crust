import Pingo.Squares.Proof.Bits

/-! # The two tables

Each part is computed once and kept as a number, so that later checks read it and do not compute it again. The kernel
checks each number against its program. -/
namespace Pingo.Squares.Bits
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def odd0 : {t : Nat // part 1 6430000 0 32 16 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def odd1 : {t : Nat // part 1 6430000 512 32 16 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def odd2 : {t : Nat // part 1 6430000 1024 32 16 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def odd3 : {t : Nat // part 1 6430000 1536 32 16 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def odd4 : {t : Nat // part 1 6430000 2048 32 16 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def even0 : {t : Nat // part 0 6430000 0 32 14 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def even1 : {t : Nat // part 0 6430000 448 32 14 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def even2 : {t : Nat // part 0 6430000 896 32 14 = t} := ⟨_, by conv_lhs => whnf⟩
noncomputable def even3 : {t : Nat // part 0 6430000 1344 32 15 = t} := ⟨_, by conv_lhs => whnf⟩

/-- The `i < 6,430,000` of the form `u² + v (v + 1)`. -/
noncomputable def odds : Nat := Nat.lor odd0.1 (Nat.lor odd1.1 (Nat.lor odd2.1 (Nat.lor odd3.1 odd4.1)))
/-- The `i < 6,430,000` of the form `u² + v²`. -/
noncomputable def evens : Nat := Nat.lor even0.1 (Nat.lor even1.1 (Nat.lor even2.1 even3.1))

theorem kept {c M a k n : Nat} (t : {t : Nat // part c M a k n = t}) : Sound c t.1 := t.2 ▸ part_sound c M a k n

theorem odds_sound : Sound 1 odds :=
  (kept odd0).lor ((kept odd1).lor ((kept odd2).lor ((kept odd3).lor (kept odd4))))
theorem evens_sound : Sound 0 evens :=
  (kept even0).lor ((kept even1).lor ((kept even2).lor (kept even3)))

end Pingo.Squares.Bits
