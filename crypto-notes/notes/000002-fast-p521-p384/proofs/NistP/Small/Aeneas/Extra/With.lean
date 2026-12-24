import NistP.Small.Aeneas.Extra.Main
import NistP.Small.Aeneas.Ways.Works
/-! # The further calls on a curve that Curve::with made -/
set_option exponentiation.threshold 1200
set_option maxRecDepth 20000
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} {D E : Dump}

section
variable (l : D.combs.length = 4)
include l

theorem further_run : ∀ i ∈ 98 :: further, (D.under E).run i = D.run i := by
  have c : (D.under E).cells = D.cells := by funext x; cases x <;> rfl
  have p (l n) : (D.under E).places n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have k (j) (hj : j < 4) : (D.under E).comb j = D.comb j := by rw [comb_under l, if_pos hj]
  have m (j x y) (o : Option ℕ) (u v w s) (hj : 20 ≤ j ∨ j = 7 ∨ j = 9) (ho : o.all (· < 4)) : (D.under E).make j x y o u v w s = D.make j x y o u v w s := by
    have t : (D.under E).tablesGiven = D.tablesGiven := rfl
    have q : j < 20 → (D.under E).programs.getD ((D.under E).place j) [] = D.programs.getD (D.place j) [] := fun _ => program_other (by rcases hj with hj | rfl | rfl <;> first | omega | (simp [Dump.place]; decide))
    cases o <;> simp only [Dump.make, c, p, if_ctx_congr Iff.rfl q fun _ => rfl, t, Option.map_some, Option.map_none] <;> [rfl; (rw [k _ (by simpa using ho)]; rfl)]
  have n : (D.under E).points = D.points := by simp only [Dump.points, k 0 (by decide)]
  have b (j) : (D.under E).batch j = D.batch j := by
    have e (x y u v w s) := m 99 x y none u v w s (by decide) rfl
    delta Dump.batch; simp only [e, c]; rfl
  have f (j x) : (D.under E).lift j x = D.lift j x := by
    have e (x y u v w s) := m 99 x y none u v w s (by decide) rfl
    delta Dump.lift; simp only [e]; rfl
  simp only [further, List.range', List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Dump.run, Dump.plain, b, f, c, n]
  and_intros <;> first | trivial | (rw [m _ _ _ _ _ _ _ _ (by decide) (by decide)] <;> rfl) | rfl

theorem consts_under : (D.under E).consts = { D.consts with
    shape := fun j => if j < 4 then D.consts.shape j else ((D.under E).comb j).shape, offset := fun j => if j < 4 then D.consts.offset j else D.constant ((D.under E).comb j).offset,
    method := E.method, extra := (D.under E).consts.extra } := by
  simp only [Dump.consts, divides_under]; congr 1 <;> funext j <;> rw [comb_under l] <;> split <;> rfl

theorem further_says (ι) : ∀ i ∈ 98 :: further, Says C (D.under E).consts ι i = Says C D.consts ι i := by
  rw [consts_under l]
  simp only [further, List.range', List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> rfl

theorem Performs.under {X run free i} (hi : i ∈ 98 :: further) (h : Performs C D X run free i) : Performs C (D.under E) X run free i := by
  unfold Performs Meets at *
  simp only [further_run l i hi, further_says l _ i hi]
  exact fun prog m t a b out ι q => h prog m t a b out ι ⟨q.1, q.2, q.3, q.4, q.5, q.6⟩
theorem Further.under {X run free} (h : Further C D X run free) : Further C (D.under E) X run free :=
  ⟨fun i hi => (h.runs i hi).under l (.tail _ hi), fun n hn => (h.digests n hn).under (D := { D with stride := n }) l (.head _)⟩

theorem MoreOk.under (h : MoreOk C D) : MoreOk C (D.under E) := by
  obtain ⟨a, b, d, e, g, i⟩ := h
  refine ⟨by simp only [lifting, Dump.lift] at a ⊢; exact a, ?_, ⟨by rw [comb_under l]; exact d.1, d.2⟩, by rw [consts_under l]; exact e, g, i⟩
  simp only [fineHalf, Bool.and_eq_true, List.all_eq_true] at b ⊢
  exact ⟨fun x hx => further_run l x.1 (by revert x; decide) ▸ b.1 x hx, fun x hx => by rw [further_run l x.1 (by revert x; decide), program_other (by revert x; decide)]; exact b.2 x hx⟩
theorem extraOk_under {f} (h : Shadow.extraOk f D) : Shadow.extraOk f (D.under E) := by
  have k (j) (hj : j < 4) : (D.under E).comb j = D.comb j := by rw [comb_under l, if_pos hj]
  simp only [Shadow.extraOk, Shadow.shapeOf, k 0 (by decide), k 1 (by decide), k 2 (by decide)] at h ⊢
  exact h
end

theorem Roomy.by [Routines] {K : Kit C} (r : Roomy K) (cpu) (f : D.form = K.D.form) : Roomy (K.by cpu D) := by
  have e : (K.by cpu D).D.form = K.D.form := f
  obtain ⟨⟨a, b⟩, c⟩ := r
  refine ⟨⟨?_, ?_⟩, e ▸ ‹_›, e ▸ ‹_›, e ▸ ‹_›⟩ <;> simp only [Roomed, e] at a b ⊢
  exacts [a, b]

/-- The dump of a field before a method changes it -/
def base384 : field.Kind → Dump
  | .Ifma384 => Lit.ifma384 | .Narrow384 => Lit.ifma128384 | .Avx2384 => Lit.avx2384 | .Mulx384 => Lit.mulx384 | .Sve384 => Lit.sve384 | .Words384 => Lit.words384 | .Neon384 => Lit.neon384 | _ => Lit.portable384
theorem under384 (k) : (base384 k).combs.length = 4 ∧ ∀ D ∈ ways384 k, ∃ E, D = (base384 k).under E := by
  cases k <;> refine ⟨by decide +kernel, ?_⟩ <;> simp only [ways384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;> and_intros <;> exact ⟨_, rfl⟩
theorem fittedBy384 (cpu k E) : Fitted ((kit384 cpu k).by cpu ((base384 k).under E)) := by
  have l := (under384 k).1
  have le := le384 cpu k
  cases k
  case Ifma384 => exact .of ((more384 Lit.ifma384 (by simp)).under l) (extraOk_under l Shadow.extra_ifma384) rfl (show 1 = Lit.ifma384.form.unit by decide +kernel) rfl le
  case Narrow384 => exact .of ((more384 Lit.ifma128384 (by simp)).under l) (extraOk_under l Shadow.extra_ifma128384) rfl (show 1 = Lit.ifma128384.form.unit by decide +kernel) rfl le
  case Avx2384 => exact .of ((more384 Lit.avx2384 (by simp)).under l) (extraOk_under l Shadow.extra_avx2384) rfl (show 1 = Lit.avx2384.form.unit by decide +kernel) rfl le
  case Mulx384 => exact .of ((more384 Lit.mulx384 (by simp)).under l) (extraOk_under l Shadow.extra_mulx384) rfl (show 6 = Lit.mulx384.form.unit by decide +kernel) rfl le
  case Sve384 => exact .of ((more384 Lit.sve384 (by simp)).under l) (extraOk_under l Shadow.extra_sve384) rfl (show 8 = Lit.sve384.form.unit by decide +kernel) rfl le
  case Words384 => exact .of ((more384 Lit.words384 (by simp)).under l) (extraOk_under l Shadow.extra_words384) rfl (show 6 = Lit.words384.form.unit by decide +kernel) rfl le
  case Neon384 => exact .of ((more384 Lit.neon384 (by simp)).under l) (extraOk_under l Shadow.extra_neon384) rfl (show 8 = Lit.neon384.form.unit by decide +kernel) rfl le
  all_goals exact .of ((more384 Lit.portable384 (by simp)).under l) (extraOk_under l Shadow.extra_portable384) rfl (show 6 = Lit.portable384.form.unit by decide +kernel) (by cases cpu <;> rfl) le

/-- STATUS: `further_calls384` under each method from 1 to 10. -/
theorem further_method384 (cpu) {m} (h : 0 < m ∧ m ≤ 10) (s : Served (with384 cpu m)) (t : ServedMore (with384 cpu m)) : Extensible (with384 cpu m) 48#usize := by
  letI := exact P384
  have o : Offers (kind384 cpu) := offers ..
  unfold with384 at384 at *
  generalize kind384 cpu = k at *
  obtain ⟨mem, -, p⟩ := way384 cpu.val k h
  obtain ⟨g, f, c⟩ := sound384 _ k o mem p s
  obtain ⟨E, e⟩ := (under384 k).2 _ mem
  rw [e] at g f c t ⊢
  refine extensible g f c (fittedBy384 ..) ((roomy384 _ k o).by _ (by cases k <;> rfl)) ?_ (.inl ⟨rfl, rfl⟩) (by cases k <;> simp only [Kit.by, kit384] <;> rfl)
  rw [run_eq]; cases k
  case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact t nofun nofun
  all_goals
    have z := further384 cpu.val (ok384 _ .P384).1
    simp only [kit384, show setOf .P384 cpu.val = 0 by simp [setOf]] at z
    have l : (forCpu ((base384 .P384).chosen 0) cpu.val).combs.length = 4 := (under384 .P384).1
    exact Further.under l z

/-- The dump of a field before a method changes it -/
def base521 : field.Kind → Dump
  | .Ifma521 => Lit.ifma521 | .Narrow521 => Lit.ifma128521 | .Avx2521 => Lit.avx2521 | .Mulx521 => Lit.mulx521 | .Sve521 => Lit.sve521 | .Neon521 => Lit.neon521 | _ => Lit.portable521
theorem under521 (k) : (base521 k).combs.length = 4 ∧ ∀ D ∈ ways521 k, ∃ E, D = (base521 k).under E := by
  cases k <;> refine ⟨by decide +kernel, ?_⟩ <;> simp only [ways521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;> and_intros <;> exact ⟨_, rfl⟩
theorem fittedBy521 (cpu k E) : Fitted ((kit521 cpu k).by cpu ((base521 k).under E)) := by
  have l := (under521 k).1
  have le := le521 cpu k
  cases k
  case Ifma521 => exact .of ((more521 Lit.ifma521 (by simp)).under l) (extraOk_under l Shadow.extra_ifma521) rfl (show 1 = Lit.ifma521.form.unit by decide +kernel) rfl le
  case Narrow521 => exact .of ((more521 Lit.ifma128521 (by simp)).under l) (extraOk_under l Shadow.extra_ifma128521) rfl (show 1 = Lit.ifma128521.form.unit by decide +kernel) rfl le
  case Avx2521 => exact .of ((more521 Lit.avx2521 (by simp)).under l) (extraOk_under l Shadow.extra_avx2521) rfl (show 1 = Lit.avx2521.form.unit by decide +kernel) rfl le
  case Mulx521 => exact .of ((more521 Lit.mulx521 (by simp)).under l) (extraOk_under l Shadow.extra_mulx521) rfl (show 12 = Lit.mulx521.form.unit by decide +kernel) rfl le
  case Sve521 => exact .of ((more521 Lit.sve521 (by simp)).under l) (extraOk_under l Shadow.extra_sve521) rfl (show 9 = Lit.sve521.form.unit by decide +kernel) rfl le
  case Neon521 => exact .of ((more521 Lit.neon521 (by simp)).under l) (extraOk_under l Shadow.extra_neon521) rfl (show 9 = Lit.neon521.form.unit by decide +kernel) rfl le
  all_goals exact .of ((more521 Lit.portable521 (by simp)).under l) (extraOk_under l Shadow.extra_portable521) rfl (show 9 = Lit.portable521.form.unit by decide +kernel) (by cases cpu <;> rfl) le

/-- STATUS: `further_calls521` under each method from 1 to 10. -/
theorem further_method521 (cpu) {m} (h : 0 < m ∧ m ≤ 10) (s : Served (with521 cpu m)) (t : ServedMore (with521 cpu m)) : Extensible (with521 cpu m) 66#usize := by
  letI := exact P521
  have o : Offers (kind521 cpu) := offers ..
  unfold with521 at521 at *
  generalize kind521 cpu = k at *
  obtain ⟨mem, -, p⟩ := way521 cpu.val k h
  obtain ⟨g, f, c⟩ := sound521 _ k o mem p s
  obtain ⟨E, e⟩ := (under521 k).2 _ mem
  rw [e] at g f c t ⊢
  refine extensible g f c (fittedBy521 ..) ((roomy521 _ k o).by _ (by cases k <;> rfl)) ?_ (.inr ⟨rfl, rfl⟩) (by cases k <;> simp only [Kit.by, kit521] <;> rfl)
  rw [run_eq]; cases k
  case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact t nofun nofun
  all_goals
    have z := further521 cpu.val (ok521 _ .P521).1
    simp only [kit521, show setOf .P521 cpu.val = 0 by simp [setOf]] at z
    have l : (forCpu ((base521 .P521).chosen 0) cpu.val).combs.length = 4 := (under521 .P521).1
    exact Further.under l z

/-- Both curves can be extended under the method m. -/
def WorksFurtherWith (cpu : system.Cpu) (m : ℕ) : Prop := Extensible (with384 cpu m) 48#usize ∧ Extensible (with521 cpu m) 66#usize

theorem further_with {cpu m} (h : 0 < m ∧ m ≤ 10) (a : ∀ D ∈ ways384 (kind384 cpu), Served ((at384 cpu).by cpu.val D)) (b : ∀ D ∈ ways521 (kind521 cpu), Served ((at521 cpu).by cpu.val D))
    (c : ServedMore ((at384 cpu).by cpu.val (base384 (kind384 cpu)))) (d : ServedMore ((at521 cpu).by cpu.val (base521 (kind521 cpu)))) : WorksFurtherWith cpu m := by
  refine ⟨further_method384 cpu h (a _ (way384 0 _ h).1) fun x y => ?_, further_method521 cpu h (b _ (way521 0 _ h).1) fun x y => ?_⟩
  · obtain ⟨E, e⟩ := (under384 _).2 _ (way384 0 (kind384 cpu) h).1
    have l : ((at384 cpu).by cpu.val (base384 (kind384 cpu))).D.combs.length = 4 := (under384 _).1
    rw [with384, e]; exact Further.under l (c x y)
  · obtain ⟨E, e⟩ := (under521 _).2 _ (way521 0 (kind521 cpu) h).1
    have l : ((at521 cpu).by cpu.val (base521 (kind521 cpu))).D.combs.length = 4 := (under521 _).1
    rw [with521, e]; exact Further.under l (d x y)

/-- STATUS: in a build without assembly, no premise is left. -/
theorem further_method_portable (o : arch.offered.val = 0) (cpu) {m} (h : 0 < m ∧ m ≤ 10) : WorksFurtherWith cpu m := by
  have a : kind384 cpu = .P384 := by simp [kind384, chosen, o]
  have b : kind521 cpu = .P521 := by simp [kind521, chosen, o]
  refine further_with h ?_ ?_ ?_ ?_ <;> simp only [at384, at521, a, b]
  exacts [fun _ _ a => absurd rfl a, fun _ _ _ a => absurd rfl a, fun a => absurd rfl a, fun _ a => absurd rfl a]

end NistP.Small.Aeneas
