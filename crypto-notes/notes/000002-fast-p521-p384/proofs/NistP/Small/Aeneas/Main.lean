import NistP.Small.Aeneas.Exact
import NistP.Small.Aeneas.Glue.Checks
import NistP.Small.Aeneas.Layouts
import NistP.Small.Aeneas.Writers
import NistP.Small.Aeneas.Params
import NistP.Small.Aeneas.Portable
/-! # The results of the crate -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

theorem good384 (cpu) (s : Served (at384 cpu)) : @Kit.Good (exact P384) _ (at384 cpu) := by
  letI := exact P384
  have o : Offers (kind384 cpu) := offers ..
  unfold at384 at *
  generalize kind384 cpu = k at *
  refine ⟨ok384 _ k, ?_, lays384 _ k o, programs384 _ k, combs384 _ k, named384 _ k, fun q => ?_, fun z => absurd (method384 _ k) z⟩
  · rw [run_eq]; cases k
    case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact (s nofun nofun).1
    all_goals exact portable384 _ (ok384 _ .P384).1
  · rw [run_eq]; cases k
    case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact (s nofun nofun).2 q
    all_goals exact absurd q (by show ¬ (kit384 _ .P384).D.has 6 = true; rw [dump384]; exact (by decide +kernel : ¬ Lit.portable384.has 6 = true))

/-- STATUS: if the assembly of the chosen field obeys the contract (`Served`), P384::new makes a curve, and the functions of a curve that was made give the answers of the specification. -/
theorem crate384 (cpu) (s : Served (at384 cpu)) : Makes (at384 cpu) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (at384 cpu) c → Answers (at384 cpu) c :=
  let ⟨f, h⟩ := fine384 ..
  letI := exact P384
  ⟨makes (good384 cpu s) f h (.inl ⟨rfl, rfl, rfl⟩) ⟨method384 .., layout384 ..⟩ (params384' cpu), fun _ => answers (good384 cpu s) f h (method384 ..)⟩

theorem good521 (cpu) (s : Served (at521 cpu)) : @Kit.Good (exact P521) _ (at521 cpu) := by
  letI := exact P521
  have o : Offers (kind521 cpu) := offers ..
  unfold at521 at *
  generalize kind521 cpu = k at *
  refine ⟨ok521 _ k, ?_, lays521 _ k o, programs521 _ k, combs521 _ k, named521 _ k, fun q => ?_, fun z => absurd (method521 _ k) z⟩
  · rw [run_eq]; cases k
    case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact (s nofun nofun).1
    all_goals exact portable521 _ (ok521 _ .P521).1
  · rw [run_eq]; cases k
    case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact (s nofun nofun).2 q
    all_goals exact absurd q (by show ¬ (kit521 _ .P521).D.has 6 = true; rw [dump521]; exact (by decide +kernel : ¬ Lit.portable521.has 6 = true))

/-- STATUS: if the assembly of the chosen field obeys the contract (`Served`), P521::new makes a curve, and the functions of a curve that was made give the answers of the specification. -/
theorem crate521 (cpu) (s : Served (at521 cpu)) : Makes (at521 cpu) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (at521 cpu) c → Answers (at521 cpu) c :=
  let ⟨f, h⟩ := fine521 ..
  letI := exact P521
  ⟨makes (good521 cpu s) f h (.inr ⟨rfl, rfl, rfl⟩) ⟨method521 .., layout521 ..⟩ (params521' cpu), fun _ => answers (good521 cpu s) f h (method521 ..)⟩

/-- Both curves are made, and answer. -/
def Works (cpu : system.Cpu) : Prop :=
  (Makes (at384 cpu) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (at384 cpu) c → Answers (at384 cpu) c) ∧
  (Makes (at521 cpu) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (at521 cpu) c → Answers (at521 cpu) c)

theorem unassisted {cpu : system.Cpu} (h : ∀ i < 3, (cpu.val &&& arch.offered.val).testBit i = false) : Works cpu := by
  have a : kind384 cpu = .P384 := by simp only [kind384, chosen, h 0, h 1, h 2, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one]; rfl
  have b : kind521 cpu = .P521 := by simp only [kind521, chosen, h 0, h 1, h 2, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one]; rfl
  exact ⟨crate384 cpu (by simp only [at384, a]; exact fun a => absurd rfl a), crate521 cpu (by simp only [at521, b]; exact fun _ a => absurd rfl a)⟩

/-- STATUS: in a build without assembly, both curves are made and answer. -/
theorem crate_portable (o : arch.offered.val = 0) (cpu) : Works cpu := unassisted (by simp [o])

/-- STATUS: a key or a peer serves all curves with the same field, whatever else their processors differ in. -/
theorem moved {L T} (re) (a b k) (key : curve.Key T L) (peer : curve.Peer T L) (x y seed) :
    ((Keyed (kit384 a k) re key x y ↔ Keyed (kit384 b k) re key x y) ∧ (Peered (kit384 a k) re (L := L) peer x y seed ↔ Peered (kit384 b k) re (L := L) peer x y seed)) ∧
    ((Keyed (kit521 a k) re key x y ↔ Keyed (kit521 b k) re key x y) ∧ (Peered (kit521 a k) re (L := L) peer x y seed ↔ Peered (kit521 b k) re (L := L) peer x y seed)) := by
  cases k <;> exact ⟨⟨.rfl, .rfl⟩, .rfl, .rfl⟩

end NistP.Small.Aeneas
