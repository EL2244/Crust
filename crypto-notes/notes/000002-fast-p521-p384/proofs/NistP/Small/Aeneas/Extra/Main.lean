import NistP.Small.Aeneas.Main
import NistP.Small.Aeneas.Extra.Calls
import NistP.Small.Aeneas.Extra.Extend
import NistP.Small.Aeneas.Extra.Secret
import NistP.Small.Aeneas.Extra.Decompress
import NistP.Small.Aeneas.Extra.Verifies
import NistP.Small.Aeneas.Extra.Claims
import NistP.Small.Aeneas.Extra.Portable
import NistP.Small.Aeneas.Extra.WritesIfma384
import NistP.Small.Aeneas.Extra.WritesIfma128384
import NistP.Small.Aeneas.Extra.WritesAvx2384
import NistP.Small.Aeneas.Extra.WritesMulx384
import NistP.Small.Aeneas.Extra.WritesSve384
import NistP.Small.Aeneas.Extra.WritesWords384
import NistP.Small.Aeneas.Extra.WritesNeon384
import NistP.Small.Aeneas.Extra.WritesIfma521
import NistP.Small.Aeneas.Extra.WritesIfma128521
import NistP.Small.Aeneas.Extra.WritesAvx2521
import NistP.Small.Aeneas.Extra.WritesMulx521
import NistP.Small.Aeneas.Extra.WritesSve521
import NistP.Small.Aeneas.Extra.WritesNeon521
import NistP.Small.Aeneas.Extra.WritesPortable384
import NistP.Small.Aeneas.Extra.WritesPortable521
/-! # The results of the further calls -/
set_option exponentiation.threshold 1200
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

/-- The checks on a dump -/
def MoreOk (C : Curve) (D : Dump) : Prop := lifting D ∧ fineHalf D ∧ ((D.comb 2).offset < 17 ∧ modular D) ∧ (D.consts.Far C ∧ Expect.begun D.consts = 0) ∧ fineBatch C D ∧ D.form.unit ≤ 12 ∧ ∀ j ∈ [0, 5, 6], D.extras.getD j [] ≠ []
instance (C D) : Decidable (MoreOk C D) := by unfold MoreOk fineBatch; infer_instance

theorem MoreOk.cpu {C D} (h : MoreOk C D) (w cpu) : MoreOk C (forCpu (D.chosen w) cpu) := by
  have c (i) : (forCpu (D.chosen w) cpu).constant i = D.constant i := Param.constant_cpu ..
  have p : ∀ i ∈ [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 97, 46], ((forCpu (D.chosen w) cpu).run i).prog = (D.run i).prog := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  obtain ⟨a, b, d, e, g, i⟩ := h
  have q : (forCpu (D.chosen w) cpu).constants.getD 49 0 = D.constants.getD 49 0 := by simp [forCpu, Dump.chosen, List.getD_eq_getElem?_getD, List.getElem?_set_ne]
  refine ⟨a, ?_, ⟨d.1, by unfold modular; simp only [c, q]; exact d.2⟩, by simp only [Consts.Far, Expect.begun, Expect.across, Consts.across, Dump.consts, c] at e ⊢; exact e, ⟨g.1, by have := g.2; simp only [Dump.consts, c] at this ⊢; exact this⟩, i⟩
  simp only [fineHalf, Bool.and_eq_true, List.all_eq_true] at b ⊢
  exact ⟨fun x hx => p x.1 (by revert x; decide) ▸ b.1 x hx, fun x hx => p x.1 (by revert x; decide) ▸ b.2 x hx⟩

structure Fitted {C} (K : Kit C) : Prop where
  more : MoreOk C K.D
  writes : WritesExtra K
  unit : K.f.unit.val = K.D.form.unit
  le : Rising K

theorem Fitted.of {C} {K : Kit C} {D : Dump} {f w cpu} (h : MoreOk C D) (x : Shadow.extraOk f D) (e : K.D = forCpu (D.chosen w) cpu) (u : K.f.unit.val = D.form.unit) (a : Shadow.abs K.f = f)
    (le : Rising K := by first | exact le384 .. | exact le521 ..) : Fitted K := ⟨e ▸ h.cpu w cpu, Shadow.extra (by rw [a, e]; exact x), by rw [u, e]; rfl, le⟩

theorem extensible [Routines] {C} {K : Kit C} {L : Usize} (g : K.Good) (f : Fine K) (h : checked K.D) (t : Fitted K) (r : Roomy K) (o : Further C K.D K.X (system.Field.run K.f) K.free)
    (c : L.val = 48 ∧ C = P384 ∨ L.val = 66 ∧ C = P521) (R : K.R = 2 ^ (64 * ((L.val + 7) / 8))) : Extensible K L := by
  simp only [checked, Bool.and_eq_true] at h
  obtain ⟨a, b, d, e, j, u, n⟩ := t.more
  have sz : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66 := by rcases c with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  refine ⟨fun _ m => extend_spec g.ok f.bits d.1 t.writes (c.imp (·.2) (·.2)) m, fun x m => ?_⟩
  have H : Halving K x := ⟨g, f, h.1.1.1, h.1.1.2, b, e.1, e.2, sz.imp (·.1) (·.1), o, m⟩
  have V := verifies H ⟨c, d.2, R, a⟩
  exact ⟨multiplies g f ⟨sz, ⟨t.unit, u⟩, n⟩ o m h.1.1.1 h.2, decompresses g f o a (by rcases c with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [rooted384, rooted521]) m,
    V, check_claims_spec H c r t.le j V.check_claim⟩

theorem more384 : ∀ D ∈ [Lit.ifma384, Lit.ifma128384, Lit.avx2384, Lit.mulx384, Lit.sve384, Lit.words384, Lit.neon384, Lit.portable384], MoreOk P384 D := by decide +kernel
theorem fitted384 (cpu k) : Fitted (kit384 cpu k) := by
  cases k
  case Ifma384 => exact .of (more384 Lit.ifma384 (by simp)) Shadow.extra_ifma384 rfl (show 1 = Lit.ifma384.form.unit by decide +kernel) rfl
  case Narrow384 => exact .of (more384 Lit.ifma128384 (by simp)) Shadow.extra_ifma128384 rfl (show 1 = Lit.ifma128384.form.unit by decide +kernel) rfl
  case Avx2384 => exact .of (more384 Lit.avx2384 (by simp)) Shadow.extra_avx2384 rfl (show 1 = Lit.avx2384.form.unit by decide +kernel) rfl
  case Mulx384 => exact .of (more384 Lit.mulx384 (by simp)) Shadow.extra_mulx384 rfl (show 6 = Lit.mulx384.form.unit by decide +kernel) rfl
  case Sve384 => exact .of (more384 Lit.sve384 (by simp)) Shadow.extra_sve384 rfl (show 8 = Lit.sve384.form.unit by decide +kernel) rfl
  case Words384 => exact .of (more384 Lit.words384 (by simp)) Shadow.extra_words384 rfl (show 6 = Lit.words384.form.unit by decide +kernel) rfl
  case Neon384 => exact .of (more384 Lit.neon384 (by simp)) Shadow.extra_neon384 rfl (show 8 = Lit.neon384.form.unit by decide +kernel) rfl
  all_goals exact .of (more384 Lit.portable384 (by simp)) Shadow.extra_portable384 rfl (show 6 = Lit.portable384.form.unit by decide +kernel) (by cases cpu <;> rfl)

/-- STATUS: if the assembly of the chosen field obeys both contracts, a curve P-384 that was made can be extended, and the further calls give the answers of the specification. -/
theorem further_calls384 (cpu) (s : Served (at384 cpu)) (t : ServedMore (at384 cpu)) : Extensible (at384 cpu) 48#usize := by
  letI := exact P384
  obtain ⟨f, h⟩ := fine384 cpu (kind384 cpu)
  refine extensible (good384 cpu s) f h (fitted384 ..) (roomy384 _ _ (offers ..)) ?_ (.inl ⟨rfl, rfl⟩) (by unfold at384; cases kind384 cpu <;> simp only [kit384] <;> rfl)
  unfold at384 at *
  generalize kind384 cpu = k at *
  rw [run_eq]; cases k
  case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact t nofun nofun
  all_goals exact further384 _ (ok384 _ .P384).1

theorem more521 : ∀ D ∈ [Lit.ifma521, Lit.ifma128521, Lit.avx2521, Lit.mulx521, Lit.sve521, Lit.neon521, Lit.portable521], MoreOk P521 D := by decide +kernel
theorem fitted521 (cpu k) : Fitted (kit521 cpu k) := by
  cases k
  case Ifma521 => exact .of (more521 Lit.ifma521 (by simp)) Shadow.extra_ifma521 rfl (show 1 = Lit.ifma521.form.unit by decide +kernel) rfl
  case Narrow521 => exact .of (more521 Lit.ifma128521 (by simp)) Shadow.extra_ifma128521 rfl (show 1 = Lit.ifma128521.form.unit by decide +kernel) rfl
  case Avx2521 => exact .of (more521 Lit.avx2521 (by simp)) Shadow.extra_avx2521 rfl (show 1 = Lit.avx2521.form.unit by decide +kernel) rfl
  case Mulx521 => exact .of (more521 Lit.mulx521 (by simp)) Shadow.extra_mulx521 rfl (show 12 = Lit.mulx521.form.unit by decide +kernel) rfl
  case Sve521 => exact .of (more521 Lit.sve521 (by simp)) Shadow.extra_sve521 rfl (show 9 = Lit.sve521.form.unit by decide +kernel) rfl
  case Neon521 => exact .of (more521 Lit.neon521 (by simp)) Shadow.extra_neon521 rfl (show 9 = Lit.neon521.form.unit by decide +kernel) rfl
  all_goals exact .of (more521 Lit.portable521 (by simp)) Shadow.extra_portable521 rfl (show 9 = Lit.portable521.form.unit by decide +kernel) (by cases cpu <;> rfl)

/-- STATUS: if the assembly of the chosen field obeys both contracts, a curve P-521 that was made can be extended, and the further calls give the answers of the specification. -/
theorem further_calls521 (cpu) (s : Served (at521 cpu)) (t : ServedMore (at521 cpu)) : Extensible (at521 cpu) 66#usize := by
  letI := exact P521
  obtain ⟨f, h⟩ := fine521 cpu (kind521 cpu)
  refine extensible (good521 cpu s) f h (fitted521 ..) (roomy521 _ _ (offers ..)) ?_ (.inr ⟨rfl, rfl⟩) (by unfold at521; cases kind521 cpu <;> simp only [kit521] <;> rfl)
  unfold at521 at *
  generalize kind521 cpu = k at *
  rw [run_eq]; cases k
  case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact t nofun nofun
  all_goals exact further521 _ (ok521 _ .P521).1

/-- Both curves can be extended. -/
def WorksFurther (cpu : system.Cpu) : Prop := Extensible (at384 cpu) 48#usize ∧ Extensible (at521 cpu) 66#usize

theorem further_unassisted {cpu : system.Cpu} (h : ∀ i < 3, (cpu.val &&& arch.offered.val).testBit i = false) : WorksFurther cpu := by
  have a : kind384 cpu = .P384 := by simp only [kind384, chosen, h 0, h 1, h 2, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one]; rfl
  have b : kind521 cpu = .P521 := by simp only [kind521, chosen, h 0, h 1, h 2, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one]; rfl
  exact ⟨further_calls384 cpu (by simp only [at384, a]; exact fun a => absurd rfl a) (by simp only [at384, a]; exact fun a => absurd rfl a),
    further_calls521 cpu (by simp only [at521, b]; exact fun _ a => absurd rfl a) (by simp only [at521, b]; exact fun _ a => absurd rfl a)⟩

/-- STATUS: in a build without assembly, the further calls answer with no premise. -/
theorem further_portable (o : arch.offered.val = 0) (cpu) : WorksFurther cpu := further_unassisted (by simp [o])

end NistP.Small.Aeneas
