import NistP.Small.Aeneas.Ways
import NistP.Small.Methods.Under
/-! # Keys and peers under the methods, and the numbers that name none -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

theorem works_with {cpu m} (h : 0 < m ∧ m ≤ 10) (a : ∀ D ∈ ways384 (kind384 cpu), Served ((at384 cpu).by cpu.val D)) (b : ∀ D ∈ ways521 (kind521 cpu), Served ((at521 cpu).by cpu.val D)) : WorksWith cpu m :=
  ⟨method_crate384 cpu h (a _ (way384 0 _ h).1), method_crate521 cpu h (b _ (way521 0 _ h).1)⟩

/-- The kept combs of keys and peers are those of K. -/
def Shared {C} (K : Kit C) (D : Dump) : Prop := D.form = K.D.form ∧ D.comb 0 = K.D.comb 0 ∧ D.comb 3 = K.D.comb 3
theorem kept_under {C} {K : Kit C} {D : Dump} (l : D.combs.length = 4) (h : Shared K D) (E) : Shared K (D.under E) :=
  ⟨h.1, by rw [comb_under l, if_pos (by decide), h.2.1], by rw [comb_under l, if_pos (by decide), h.2.2]⟩
theorem Shared.moved {C} {K : Kit C} {D : Dump} (h : Shared K D) {L T} (re cpu) (key : curve.Key T L) (peer : curve.Peer T L) (x y seed) :
    (Keyed (K.by cpu D) re key x y ↔ Keyed K re key x y) ∧ (Peered (K.by cpu D) re (L := L) peer x y seed ↔ Peered K re (L := L) peer x y seed) := by
  have f : (K.by cpu D).D.form = K.D.form := h.1
  have a : (K.by cpu D).D.comb 0 = K.D.comb 0 := h.2.1
  have b : (K.by cpu D).D.comb 3 = K.D.comb 3 := h.2.2
  simp only [Keyed, Peered, Combed, Tabled, Seam.words, Seam.entry, Seam.cells, Seam.size, f, a, b]
  exact ⟨.rfl, .rfl⟩
theorem kept384 (cpu k) : ∀ D ∈ ways384 k, Shared (kit384 cpu k) D := by
  cases k <;> simp only [ways384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case Ifma384 => have u := kept_under (K := kit384 cpu .Ifma384) (D := Lit.ifma384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Narrow384 => have u := kept_under (K := kit384 cpu .Narrow384) (D := Lit.ifma128384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Avx2384 => have u := kept_under (K := kit384 cpu .Avx2384) (D := Lit.avx2384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Mulx384 => have u := kept_under (K := kit384 cpu .Mulx384) (D := Lit.mulx384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Sve384 => have u := kept_under (K := kit384 cpu .Sve384) (D := Lit.sve384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Words384 => have u := kept_under (K := kit384 cpu .Words384) (D := Lit.words384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Neon384 => have u := kept_under (K := kit384 cpu .Neon384) (D := Lit.neon384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  all_goals (have u := kept_under (K := kit384 cpu .P384) (D := Lit.portable384) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩)
theorem kept521 (cpu k) : ∀ D ∈ ways521 k, Shared (kit521 cpu k) D := by
  cases k <;> simp only [ways521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case Ifma521 => have u := kept_under (K := kit521 cpu .Ifma521) (D := Lit.ifma521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Narrow521 => have u := kept_under (K := kit521 cpu .Narrow521) (D := Lit.ifma128521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Avx2521 => have u := kept_under (K := kit521 cpu .Avx2521) (D := Lit.avx2521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Mulx521 => have u := kept_under (K := kit521 cpu .Mulx521) (D := Lit.mulx521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Sve521 => have u := kept_under (K := kit521 cpu .Sve521) (D := Lit.sve521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  case Neon521 => have u := kept_under (K := kit521 cpu .Neon521) (D := Lit.neon521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩
  all_goals (have u := kept_under (K := kit521 cpu .P521) (D := Lit.portable521) (by decide +kernel) ⟨rfl, rfl, rfl⟩; exact ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _, u _⟩)

/-- STATUS: keys and peers serve the curves of a field whatever their methods. -/
theorem moved_with {L T} (re) (cpu) {m} (h : 0 < m ∧ m ≤ 10) (key : curve.Key T L) (peer : curve.Peer T L) (x y seed) :
    ((Keyed (with384 cpu m) re key x y ↔ Keyed (at384 cpu) re key x y) ∧ (Peered (with384 cpu m) re (L := L) peer x y seed ↔ Peered (at384 cpu) re (L := L) peer x y seed)) ∧
    ((Keyed (with521 cpu m) re key x y ↔ Keyed (at521 cpu) re key x y) ∧ (Peered (with521 cpu m) re (L := L) peer x y seed ↔ Peered (at521 cpu) re (L := L) peer x y seed)) :=
  ⟨(kept384 _ _ _ (way384 0 _ h).1).moved .., (kept521 _ _ _ (way521 0 _ h).1).moved ..⟩

/-- STATUS: Curve::with refuses a number whose low byte is above 10, or whose other bits are above 5. -/
theorem with_refuses (L words w cpu) (m : Usize) (h : 10 < m.val % 256 ∨ 5 < m.val / 256) : curve.Curve.with L words w cpu m ⦃ y => y.1 = .Err () ⦄ := by
  unfold curve.Curve.with
  refine spec_bind (Pₘ := fun i => i.val = m.val % 256) (by simp only [lift, spec_ok, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8) fun i0 z0 => ?_
  step as ⟨ch, _⟩
  have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  refine spec_bind (Pₘ := (· = false)) (by
    split
    · unfold curve.COMB_FOURS; step*; simp [*, Nat.shiftRight_eq_div_pow]; scalar_tac
    · exact (spec_ok _).2 rfl) ?_
  rintro _ rfl
  simp [curve.check, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end NistP.Small.Aeneas
