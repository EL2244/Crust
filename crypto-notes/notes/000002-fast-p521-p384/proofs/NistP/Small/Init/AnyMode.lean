import NistP.Small.Init.Sound
import NistP.Kernel.For.Paths
import NistP.Small.Text.Neon384
import NistP.Small.Text.Words384
import NistP.Small.Text.Sve384
import NistP.Small.Text.Neon521
import NistP.Small.Text.Sve521
/-! # On AArch64 the statements on init, keys and peers are the same for the dumps of all values of cpu -/
namespace NistP.Small.Init
open NistP.Small.Prep
set_option maxRecDepth 100000
variable {C : Curve} {X : Format C.p} {D : Dump} {k k' : List ℕ}

theorem prepares_set (e : Dump.consts { D with constants := k } = Dump.consts { D with constants := k' }) {P i} (h : Prepares C X { D with constants := k } P i) : Prepares C X { D with constants := k' } P i := by
  unfold Prepares Builds PreparesWith Prepared at h ⊢
  rw [← e]; exact h
theorem makes_set (e : Dump.consts { D with constants := k } = Dump.consts { D with constants := k' }) {P head known} (h : Makes C X { D with constants := k } P head known) : Makes C X { D with constants := k' } P head known := by
  unfold Makes Builds MakesWith Made at h ⊢
  rw [← e]; exact h
theorem consts_of {D D' : Dump} (e : D.key = D'.key) : D.consts = D'.consts := by rw [D.consts_key, D'.consts_key, e]

theorem consts_neon384 (cpu) : (Text.Neon384.dump 4).consts = (Text.Neon384.dump cpu).consts := consts_of any_rfl%
/-- STATUS: what holds for the dump of cpu 4 holds for all. -/
theorem any_neon384 (cpu) {P} : (∀ i, Prepares C X (Text.Neon384.dump 4) P i → Prepares C X (Text.Neon384.dump cpu) P i) ∧ ∀ head known, Makes C X (Text.Neon384.dump 4) P head known → Makes C X (Text.Neon384.dump cpu) P head known :=
  ⟨fun _ => prepares_set (consts_neon384 cpu), fun _ _ => makes_set (consts_neon384 cpu)⟩
theorem consts_words384 (cpu) : (Text.Words384.dump 268).consts = (Text.Words384.dump cpu).consts := consts_of any_rfl%
/-- STATUS: what holds for the dump of cpu 268 holds for all. -/
theorem any_words384 (cpu) {P} : (∀ i, Prepares C X (Text.Words384.dump 268) P i → Prepares C X (Text.Words384.dump cpu) P i) ∧ ∀ head known, Makes C X (Text.Words384.dump 268) P head known → Makes C X (Text.Words384.dump cpu) P head known :=
  ⟨fun _ => prepares_set (consts_words384 cpu), fun _ _ => makes_set (consts_words384 cpu)⟩
theorem consts_sve384 (cpu) : (Text.Sve384.dump 2052).consts = (Text.Sve384.dump cpu).consts := consts_of any_rfl%
/-- STATUS: what holds for the dump of cpu 2052 holds for all. -/
theorem any_sve384 (cpu) {P} : (∀ i, Prepares C X (Text.Sve384.dump 2052) P i → Prepares C X (Text.Sve384.dump cpu) P i) ∧ ∀ head known, Makes C X (Text.Sve384.dump 2052) P head known → Makes C X (Text.Sve384.dump cpu) P head known :=
  ⟨fun _ => prepares_set (consts_sve384 cpu), fun _ _ => makes_set (consts_sve384 cpu)⟩
theorem consts_neon521 (cpu) : (Text.Neon521.dump 4).consts = (Text.Neon521.dump cpu).consts := consts_of any_rfl%
/-- STATUS: what holds for the dump of cpu 4 holds for all. -/
theorem any_neon521 (cpu) {P} : (∀ i, Prepares C X (Text.Neon521.dump 4) P i → Prepares C X (Text.Neon521.dump cpu) P i) ∧ ∀ head known, Makes C X (Text.Neon521.dump 4) P head known → Makes C X (Text.Neon521.dump cpu) P head known :=
  ⟨fun _ => prepares_set (consts_neon521 cpu), fun _ _ => makes_set (consts_neon521 cpu)⟩
theorem consts_sve521 (cpu) : (Text.Sve521.dump 2052).consts = (Text.Sve521.dump cpu).consts := consts_of any_rfl%
/-- STATUS: what holds for the dump of cpu 2052 holds for all. -/
theorem any_sve521 (cpu) {P} : (∀ i, Prepares C X (Text.Sve521.dump 2052) P i → Prepares C X (Text.Sve521.dump cpu) P i) ∧ ∀ head known, Makes C X (Text.Sve521.dump 2052) P head known → Makes C X (Text.Sve521.dump cpu) P head known :=
  ⟨fun _ => prepares_set (consts_sve521 cpu), fun _ _ => makes_set (consts_sve521 cpu)⟩

end NistP.Small.Init
