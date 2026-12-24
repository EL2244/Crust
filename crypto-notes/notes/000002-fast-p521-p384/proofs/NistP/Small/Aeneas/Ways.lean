import NistP.Small.Aeneas.Ways.Ifma384
import NistP.Small.Aeneas.Ways.Ifma128384
import NistP.Small.Aeneas.Ways.Avx2384
import NistP.Small.Aeneas.Ways.Mulx384
import NistP.Small.Aeneas.Ways.Sve384
import NistP.Small.Aeneas.Ways.Words384
import NistP.Small.Aeneas.Ways.Neon384
import NistP.Small.Aeneas.Ways.Portable384
import NistP.Small.Aeneas.Ways.Ifma521
import NistP.Small.Aeneas.Ways.Ifma128521
import NistP.Small.Aeneas.Ways.Avx2521
import NistP.Small.Aeneas.Ways.Mulx521
import NistP.Small.Aeneas.Ways.Sve521
import NistP.Small.Aeneas.Ways.Neon521
import NistP.Small.Aeneas.Ways.Portable521
import NistP.Small.Aeneas.Portable.Methods
import NistP.Small.Aeneas.Main
/-! # The results of the crate under the methods of Curve::with -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Param

section
variable [Routines] {C : Curve} {K : Kit C} {L : Usize} (g : K.Good) (f : Fine K) (h : checked K.D)
include g f h
theorem answers_with (fw : fineWindows K.D) (z : K.D.method ≠ 0) (t3 : K.D.has 3 = false) {c : curve.Curve L} (m : Made K c) : Answers K c := by
  simp only [checked, Bool.and_eq_true] at h
  obtain ⟨⟨⟨fc, fp⟩, fq⟩, fs⟩ := h
  exact ⟨public_key_spec g f fs m, ecdh_windows g f fs fc fw z t3 m, sign_spec g f fs m, verify_spec g f fc fp m, fun _ => prepare_key_spec g f fc fq m.ready,
    fun _ => verify_prepared_spec g f fc fp m, fun _ => prepare_peer_spec g f fc fq m.ready, fun _ => ecdh_prepared_spec g f fs m⟩
theorem makes_with {cpu} {bits : Usize} (hL : L.val = 48 ∧ bits.val = 384 ∧ C = P384 ∨ L.val = 66 ∧ bits.val = 521 ∧ C = P521)
    (small : K.D.method ≤ 10 ∧ K.layout ≤ 5) (p : ∀ m : Usize, m.val = K.D.method + 256 * K.layout → curve.Parameters.new bits cpu m ⦃ c => Params K c ⦄) : MakesWith K L cpu := by
  simp only [checked, Bool.and_eq_true] at h
  exact with_spec g f h.1.1.1 h.1.2 hL small p
end

theorem way384 (cpu k) {m} (h : 0 < m ∧ m ≤ 10) : let D := (ways384 k).getD (m - 1) default; D ∈ ways384 k ∧ D.method = m ∧ Passes (kit384 cpu k) params384 D := by
  have q {l : List Dump} {p : Dump → Prop} (n : l.length = 10) (a : ∀ x ∈ l.zipIdx, x.1.method = x.2 + 1 ∧ p x.1) : let D := l.getD (m - 1) default; D ∈ l ∧ D.method = m ∧ p D := by
    have lt : m - 1 < l.length := by omega
    have := a (l[m - 1], m - 1) (List.mem_zipIdx_iff_getElem?.2 (by simp [lt]))
    rw [List.getD_eq_getElem _ _ lt]; exact ⟨List.getElem_mem _, by simp only at this; omega, this.2⟩
  cases k
  case Ifma384 => exact q rfl Ways.ifma384
  case Narrow384 => exact q rfl Ways.ifma128384
  case Avx2384 => exact q rfl Ways.avx2384
  case Mulx384 => exact q rfl Ways.mulx384
  case Sve384 => exact q rfl Ways.sve384
  case Words384 => exact q rfl Ways.words384
  case Neon384 => exact q rfl Ways.neon384
  all_goals exact q rfl Ways.portable384

theorem sound384 (cpu k) (o : Offers k) {D} (mem : D ∈ ways384 k) (p : Passes (kit384 cpu k) params384 D) (s : Served ((kit384 cpu k).by cpu D)) : @Kit.Good (exact P384) _ ((kit384 cpu k).by cpu D) ∧ Fine ((kit384 cpu k).by cpu D) ∧ checked ((kit384 cpu k).by cpu D).D := by
  letI := exact P384
  obtain ⟨⟨mm, al, ⟨sa, sw, sh, ec⟩, fw, -, pr⟩, fi, cb⟩ := p
  have z : setOf .P384 cpu = 0 := by simp [setOf]
  have bits : (kit384 cpu k).f.bits = 384#usize := by cases k <;> rfl
  have hw : ((kit384 cpu k).by cpu D).f.bits.val / 521 = 0 := by show (kit384 cpu k).f.bits.val / 521 = 0; rw [bits]; decide
  obtain ⟨f, c⟩ : Fine ((kit384 cpu k).by cpu D) ∧ checked ((kit384 cpu k).by cpu D).D :=
    Fine.of (w := 0) (k := .P384) (D := D) (cpu := cpu) (by rw [z]; rfl) (by rw [z]; exact al) (by cases k <;> simp [Kit.by, kit384]) (by rw [z]; rfl) hw (by decide) (by cases k <;> rfl)
      (by cases k <;> rfl) (by cases k <;> simp [Kit.by, kit384])
  have w := Shadow.Ok.writes (K := (kit384 cpu k).by cpu D) ⟨pr, cb⟩ rfl (layout384 ..)
  have g : ((kit384 cpu k).by cpu D).Good := by
    refine ⟨ok_cpu fi 0 _, ?_, laysBy384 _ k o (D := forCpu (D.chosen 0) cpu) sa sh ec, w.1, w.2, Param.named (w := 0) (s := 0) hw (by decide) rfl (by decide) rfl, fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen]),
      fun _ => laysBy384 _ k o (D := (forCpu (D.chosen 0) cpu).swap) sw sh ec⟩
    rw [run_eq]; cases k
    case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact (s nofun nofun).1
    all_goals exact portableX384 _ mem (fine_cpu fi 0 _)
  exact ⟨g, f, c⟩

/-- STATUS: under each method from 1 to 10, if the assembly of the chosen field obeys the contract, P384::with makes a curve, and its functions give the answers of the specification. -/
theorem method_crate384 (cpu) {m} (h : 0 < m ∧ m ≤ 10) (s : Served (with384 cpu m)) : (with384 cpu m).D.method = m ∧
    MakesWith (with384 cpu m) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (with384 cpu m) c → Answers (with384 cpu m) c := by
  letI := exact P384
  have o : Offers (kind384 cpu) := offers ..
  have ch := choose384 cpu
  unfold with384 at384 at *
  generalize kind384 cpu = k at *
  obtain ⟨mem, me, p⟩ := way384 cpu.val k h
  obtain ⟨g, f, c⟩ := sound384 _ k o mem p s
  obtain ⟨⟨mm, -, -, fw, ⟨l, hl, fit⟩, -⟩, -⟩ := p
  generalize (ways384 k).getD (m - 1) default = D at *
  have bits : (kit384 cpu.val k).f.bits = 384#usize := by cases k <;> rfl
  have hw : ((kit384 cpu.val k).by cpu.val D).f.bits.val / 521 = 0 := by show (kit384 cpu.val k).f.bits.val / 521 = 0; rw [bits]; decide
  refine ⟨me, makes_with g f c (.inl ⟨rfl, rfl, rfl⟩) ⟨mm.2, (layout384 _ k).trans_le (by decide)⟩ (bits := 384#usize) fun way e' => ?_, fun _ => answers_with g f c fw mm.1.ne' (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩
  have e : way.val = D.method := by rw [e', show ((kit384 cpu.val k).by cpu.val D).layout = 0 from layout384 ..]; rfl
  exact Param.new_spec _ D params384 _ _ (.inl rfl) rfl rfl (spec_mono ch fun _ q => by rw [q, if_neg (e ▸ mm.1.ne')]; rfl) bits (by cases k <;> rfl) (by cases k <;> exact Nat.le_of_ble_eq_true rfl)
    (by cases k <;> exact Nat.le_of_ble_eq_true rfl) (best _ hl (e ▸ mm.2)) rfl fit (choice_spec (w := 0) (s := 0) hw (by decide) rfl (by decide)) ⟨e', mm.2⟩

theorem way521 (cpu k) {m} (h : 0 < m ∧ m ≤ 10) : let D := (ways521 k).getD (m - 1) default; D ∈ ways521 k ∧ D.method = m ∧ Passes (kit521 cpu k) params521 D := by
  have q {l : List Dump} {p : Dump → Prop} (n : l.length = 10) (a : ∀ x ∈ l.zipIdx, x.1.method = x.2 + 1 ∧ p x.1) : let D := l.getD (m - 1) default; D ∈ l ∧ D.method = m ∧ p D := by
    have lt : m - 1 < l.length := by omega
    have := a (l[m - 1], m - 1) (List.mem_zipIdx_iff_getElem?.2 (by simp [lt]))
    rw [List.getD_eq_getElem _ _ lt]; exact ⟨List.getElem_mem _, by simp only at this; omega, this.2⟩
  cases k
  case Ifma521 => exact q rfl Ways.ifma521
  case Narrow521 => exact q rfl Ways.ifma128521
  case Avx2521 => exact q rfl Ways.avx2521
  case Mulx521 => exact q rfl Ways.mulx521
  case Sve521 => exact q rfl Ways.sve521
  case Neon521 => exact q rfl Ways.neon521
  all_goals exact q rfl Ways.portable521

theorem sound521 (cpu k) (o : Offers k) {D} (mem : D ∈ ways521 k) (p : Passes (kit521 cpu k) params521 D) (s : Served ((kit521 cpu k).by cpu D)) : @Kit.Good (exact P521) _ ((kit521 cpu k).by cpu D) ∧ Fine ((kit521 cpu k).by cpu D) ∧ checked ((kit521 cpu k).by cpu D).D := by
  letI := exact P521
  obtain ⟨⟨mm, al, ⟨sa, sw, sh, ec⟩, fw, -, pr⟩, fi, cb⟩ := p
  have z : setOf .P384 cpu = 0 := by simp [setOf]
  have bits : (kit521 cpu k).f.bits = 521#usize := by cases k <;> rfl
  have hw : ((kit521 cpu k).by cpu D).f.bits.val / 521 = 1 := by show (kit521 cpu k).f.bits.val / 521 = 1; rw [bits]; decide
  obtain ⟨f, c⟩ : Fine ((kit521 cpu k).by cpu D) ∧ checked ((kit521 cpu k).by cpu D).D :=
    Fine.of (w := 1) (k := .P384) (D := D) (cpu := cpu) (by rw [z]; rfl) (by rw [z]; exact al) (by cases k <;> simp [Kit.by, kit521]) (by rw [z]; rfl) hw (by decide) (by cases k <;> rfl)
      (by cases k <;> rfl) (by cases k <;> simp [Kit.by, kit521])
  have w := Shadow.Ok.writes (K := (kit521 cpu k).by cpu D) ⟨pr, cb⟩ rfl (layout521 ..)
  have g : ((kit521 cpu k).by cpu D).Good := by
    refine ⟨ok_cpu fi 0 _, ?_, laysBy521 _ k o (D := forCpu (D.chosen 0) cpu) sa sh ec, w.1, w.2, Param.named (w := 1) (s := 0) hw (by decide) rfl (by decide) rfl, fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen]),
      fun _ => laysBy521 _ k o (D := (forCpu (D.chosen 0) cpu).swap) sw sh ec⟩
    rw [run_eq]; cases k
    case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact (s nofun nofun).1
    all_goals exact portableX521 _ mem (fine_cpu fi 0 _)
  exact ⟨g, f, c⟩

/-- STATUS: under each method from 1 to 10, if the assembly of the chosen field obeys the contract, P521::with makes a curve, and its functions give the answers of the specification. -/
theorem method_crate521 (cpu) {m} (h : 0 < m ∧ m ≤ 10) (s : Served (with521 cpu m)) : (with521 cpu m).D.method = m ∧
    MakesWith (with521 cpu m) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (with521 cpu m) c → Answers (with521 cpu m) c := by
  letI := exact P521
  have o : Offers (kind521 cpu) := offers ..
  have ch := choose521 cpu
  unfold with521 at521 at *
  generalize kind521 cpu = k at *
  obtain ⟨mem, me, p⟩ := way521 cpu.val k h
  obtain ⟨g, f, c⟩ := sound521 _ k o mem p s
  obtain ⟨⟨mm, -, -, fw, ⟨l, hl, fit⟩, -⟩, -⟩ := p
  generalize (ways521 k).getD (m - 1) default = D at *
  have bits : (kit521 cpu.val k).f.bits = 521#usize := by cases k <;> rfl
  have hw : ((kit521 cpu.val k).by cpu.val D).f.bits.val / 521 = 1 := by show (kit521 cpu.val k).f.bits.val / 521 = 1; rw [bits]; decide
  refine ⟨me, makes_with g f c (.inr ⟨rfl, rfl, rfl⟩) ⟨mm.2, (layout521 _ k).trans_le (by decide)⟩ (bits := 521#usize) fun way e' => ?_, fun _ => answers_with g f c fw mm.1.ne' (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩
  have e : way.val = D.method := by rw [e', show ((kit521 cpu.val k).by cpu.val D).layout = 0 from layout521 ..]; rfl
  exact Param.new_spec _ D params521 _ _ (.inr rfl) rfl rfl (spec_mono ch fun _ q => by rw [q, if_neg (e ▸ mm.1.ne')]; rfl) bits (by cases k <;> rfl) (by cases k <;> exact Nat.le_of_ble_eq_true rfl)
    (by cases k <;> exact Nat.le_of_ble_eq_true rfl) (best _ hl (e ▸ mm.2)) rfl fit (choice_spec (w := 1) (s := 0) hw (by decide) rfl (by decide)) ⟨e', mm.2⟩

/-- Both curves are made under method m, and answer. -/
def WorksWith (cpu : system.Cpu) (m : ℕ) : Prop :=
  ((with384 cpu m).D.method = m ∧ MakesWith (with384 cpu m) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (with384 cpu m) c → Answers (with384 cpu m) c) ∧
  ((with521 cpu m).D.method = m ∧ MakesWith (with521 cpu m) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (with521 cpu m) c → Answers (with521 cpu m) c)

/-- STATUS: in a build without assembly, no premise is left. -/
theorem method_portable (o : arch.offered.val = 0) (cpu) {m} (h : 0 < m ∧ m ≤ 10) : WorksWith cpu m := by
  have a : kind384 cpu = .P384 := by simp [kind384, chosen, o]
  have b : kind521 cpu = .P521 := by simp [kind521, chosen, o]
  exact ⟨method_crate384 cpu h (by simp only [with384, at384, a]; exact fun a => absurd rfl a), method_crate521 cpu h (by simp only [with521, at521, b]; exact fun _ a => absurd rfl a)⟩

end NistP.Small.Aeneas
