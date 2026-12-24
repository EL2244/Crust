import NistP.Small.Aeneas.Ways
import NistP.Small.Aeneas.Laid.Port
import NistP.Small.Aeneas.Laid.Ifma384
import NistP.Small.Aeneas.Laid.Ifma128384
import NistP.Small.Aeneas.Laid.Avx2384
import NistP.Small.Aeneas.Laid.Mulx384
import NistP.Small.Aeneas.Laid.Sve384
import NistP.Small.Aeneas.Laid.Words384
import NistP.Small.Aeneas.Laid.Neon384
import NistP.Small.Aeneas.Laid.Portable384
import NistP.Small.Aeneas.Laid.Ifma521
import NistP.Small.Aeneas.Laid.Ifma128521
import NistP.Small.Aeneas.Laid.Avx2521
import NistP.Small.Aeneas.Laid.Mulx521
import NistP.Small.Aeneas.Laid.Sve521
import NistP.Small.Aeneas.Laid.Neon521
import NistP.Small.Aeneas.Laid.Portable521
/-! # The crate under the layouts of Curve::with -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Param Layout Port
set_option exponentiation.threshold 600

theorem nth {l : List Dump} {p : Dump × ℕ → Prop} {y} (h : 0 < y ∧ y ≤ 5) (n : l.length = 5) (a : ∀ x ∈ l.zipIdx 1, p x) : l.getD (y - 1) default ∈ l ∧ p (l.getD (y - 1) default, y) := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact ⟨List.getElem_mem _, a (_, y) (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨h.1, List.getElem?_eq_getElem _⟩)⟩

theorem lie384 (cpu k) {y} (h : 0 < y ∧ y ≤ 5) : let D := (lies384 k).getD (y - 1) default; D ∈ lies384 k ∧ Lies (kit384 cpu k) params384 y D ∧ D.Fine P384 (kit384 cpu k).R := by
  cases k
  case Ifma384 => exact (nth h rfl Laid.ifma384 :)
  case Narrow384 => exact (nth h rfl Laid.ifma128384 :)
  case Avx2384 => exact (nth h rfl Laid.avx2384 :)
  case Mulx384 => exact (nth h rfl Laid.mulx384 :)
  case Sve384 => exact (nth h rfl Laid.sve384 :)
  case Words384 => exact (nth h rfl Laid.words384 :)
  case Neon384 => exact (nth h rfl Laid.neon384 :)
  all_goals exact (nth h rfl Laid.portable384 :)

theorem portableY384 (cpu) {D} (h : D ∈ lies384 .P384) (ok : (forCpu (D.chosen 0) cpu).Fine P384 (2 ^ 384)) : Obeys P384 (forCpu (D.chosen 0) cpu) format384 words.run384 [119] := by
  obtain ⟨s, pl, z, c⟩ := (by decide +kernel : ∀ D ∈ lies384 .P384, Static P384 D 6 (2 ^ 384) ∧ Port.Plain D ∧ D.method = 0 ∧ D.choice = 0 ∧ D.constants.set 169 0 = D.constants) D h
  rw [unchosen c] at ok ⊢
  exact obeys arith384 total384 (fun _ _ _ h => h.2) (s.cpu cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl (absurd z)
    (fun i q => runOk_cpu D cpu ▸ (Port.laid384 D h).1 i (List.mem_range.2 (q.resolve_right fun c => c.1 z))) (writerOk_cpu D cpu ▸ (Port.laid384 D h).2)

/-- STATUS: under each layout from 1 to 5, if the assembly of the chosen field obeys the contract, P384::with makes a curve, and its functions give the answers of the specification; keys and peers of another layout are refused. -/
theorem layout_crate384 (cpu) {y} (h : 0 < y ∧ y ≤ 5) (s : Served (laid384 cpu y)) : (laid384 cpu y).D.method = 0 ∧
    MakesWith (laid384 cpu y) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (laid384 cpu y) c → Answers (laid384 cpu y) c := by
  letI := exact P384
  have o : Offers (kind384 cpu) := offers ..
  have ch := choose384 cpu
  unfold laid384 at384 at *
  generalize kind384 cpu = k at *
  obtain ⟨mem, ⟨me, al, ⟨sa, sh, ec⟩, fit, wr⟩, fi⟩ := lie384 cpu.val k h
  generalize (lies384 k).getD (y - 1) default = D at *
  have z : setOf .P384 cpu.val = 0 := by simp [setOf]
  have bits : (kit384 cpu.val k).f.bits = 384#usize := by cases k <;> rfl
  have hw : ((kit384 cpu.val k).laid cpu.val y D).f.bits.val / 521 = 0 := by show (kit384 cpu.val k).f.bits.val / 521 = 0; rw [bits]; decide
  obtain ⟨f, c⟩ : Fine ((kit384 cpu.val k).laid cpu.val y D) ∧ checked ((kit384 cpu.val k).laid cpu.val y D).D :=
    Fine.of (w := 0) (k := .P384) (D := D) (cpu := cpu.val) (by rw [z]; rfl) (by rw [z]; exact al) (by cases k <;> simp [Kit.laid, Kit.by, kit384]) (by rw [z]; rfl) hw (by decide) (by cases k <;> rfl)
      (by cases k <;> rfl) (by cases k <;> simp [Kit.laid, Kit.by, kit384])
  have w := Shadow.Ok.writes (K := (kit384 cpu.val k).laid cpu.val y D) wr rfl
  have g : ((kit384 cpu.val k).laid cpu.val y D).Good := by
    refine ⟨ok_cpu fi 0 _, ?_, laysBy384 _ k o (D := forCpu (D.chosen 0) cpu.val) sa sh ec, w.1, w.2, Param.named (w := 0) (s := 0) hw (by decide) rfl (by decide) rfl,
      fun h => absurd h (by simp [Kit.laid, Kit.by, forCpu, Dump.has, Dump.chosen]), absurd me⟩
    rw [run_eq]; cases k
    case Ifma384 | Narrow384 | Avx2384 | Mulx384 | Sve384 | Words384 | Neon384 => exact (s nofun nofun).1
    all_goals exact portableY384 _ mem (fine_cpu fi 0 _)
  refine ⟨me, makes_with g f c (.inl ⟨rfl, rfl, rfl⟩) ⟨me.trans_le (by decide), h.2⟩ (bits := 384#usize) fun way e' => ?_, fun _ => answers g f c me⟩
  have e : way.val = 256 * y := by rw [e', show ((kit384 cpu.val k).laid cpu.val y D).D.method = 0 from me]; exact Nat.zero_add _
  exact Param.new_spec _ D params384 _ _ (.inl rfl) rfl rfl (spec_mono ch fun _ q => by rw [q, if_neg (by omega)]; rfl) bits (by cases k <;> rfl) (by cases k <;> exact Nat.le_of_ble_eq_true rfl)
    (by cases k <;> exact Nat.le_of_ble_eq_true rfl) (gives _ (.inl (congrArg (·.val) bits)) h e) rfl fit (choice_spec (w := 0) (s := 0) hw (by decide) rfl (by decide)) ⟨e', me.trans_le (by decide)⟩

theorem lie521 (cpu k) {y} (h : 0 < y ∧ y ≤ 5) : let D := (lies521 k).getD (y - 1) default; D ∈ lies521 k ∧ Lies (kit521 cpu k) params521 y D ∧ D.Fine P521 (kit521 cpu k).R := by
  cases k
  case Ifma521 => exact (nth h rfl Laid.ifma521 :)
  case Narrow521 => exact (nth h rfl Laid.ifma128521 :)
  case Avx2521 => exact (nth h rfl Laid.avx2521 :)
  case Mulx521 => exact (nth h rfl Laid.mulx521 :)
  case Sve521 => exact (nth h rfl Laid.sve521 :)
  case Neon521 => exact (nth h rfl Laid.neon521 :)
  all_goals exact (nth h rfl Laid.portable521 :)

theorem portableY521 (cpu) {D} (h : D ∈ lies521 .P521) (ok : (forCpu (D.chosen 0) cpu).Fine P521 (2 ^ 576)) : Obeys P521 (forCpu (D.chosen 0) cpu) format521 words.run521 [119] := by
  obtain ⟨s, pl, z, c⟩ := (by decide +kernel : ∀ D ∈ lies521 .P521, Static P521 D 9 (2 ^ 576) ∧ Port.Plain D ∧ D.method = 0 ∧ D.choice = 0 ∧ D.constants.set 169 0 = D.constants) D h
  rw [unchosen c] at ok ⊢
  exact obeys arith521 total521 (fun _ _ _ h => h.2) (s.cpu cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl (absurd z)
    (fun i q => runOk_cpu D cpu ▸ (Port.laid521 D h).1 i (List.mem_range.2 (q.resolve_right fun c => c.1 z))) (writerOk_cpu D cpu ▸ (Port.laid521 D h).2)

/-- STATUS: under each layout from 1 to 5, if the assembly of the chosen field obeys the contract, P521::with makes a curve, and its functions give the answers of the specification; keys and peers of another layout are refused. -/
theorem layout_crate521 (cpu) {y} (h : 0 < y ∧ y ≤ 5) (s : Served (laid521 cpu y)) : (laid521 cpu y).D.method = 0 ∧
    MakesWith (laid521 cpu y) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (laid521 cpu y) c → Answers (laid521 cpu y) c := by
  letI := exact P521
  have o : Offers (kind521 cpu) := offers ..
  have ch := choose521 cpu
  unfold laid521 at521 at *
  generalize kind521 cpu = k at *
  obtain ⟨mem, ⟨me, al, ⟨sa, sh, ec⟩, fit, wr⟩, fi⟩ := lie521 cpu.val k h
  generalize (lies521 k).getD (y - 1) default = D at *
  have z : setOf .P521 cpu.val = 0 := by simp [setOf]
  have bits : (kit521 cpu.val k).f.bits = 521#usize := by cases k <;> rfl
  have hw : ((kit521 cpu.val k).laid cpu.val y D).f.bits.val / 521 = 1 := by show (kit521 cpu.val k).f.bits.val / 521 = 1; rw [bits]; decide
  obtain ⟨f, c⟩ : Fine ((kit521 cpu.val k).laid cpu.val y D) ∧ checked ((kit521 cpu.val k).laid cpu.val y D).D :=
    Fine.of (w := 1) (k := .P521) (D := D) (cpu := cpu.val) (by rw [z]; rfl) (by rw [z]; exact al) (by cases k <;> simp [Kit.laid, Kit.by, kit521]) (by rw [z]; rfl) hw (by decide) (by cases k <;> rfl)
      (by cases k <;> rfl) (by cases k <;> simp [Kit.laid, Kit.by, kit521])
  have w := Shadow.Ok.writes (K := (kit521 cpu.val k).laid cpu.val y D) wr rfl
  have g : ((kit521 cpu.val k).laid cpu.val y D).Good := by
    refine ⟨ok_cpu fi 0 _, ?_, laysBy521 _ k o (D := forCpu (D.chosen 0) cpu.val) sa sh ec, w.1, w.2, Param.named (w := 1) (s := 0) hw (by decide) rfl (by decide) rfl,
      fun h => absurd h (by simp [Kit.laid, Kit.by, forCpu, Dump.has, Dump.chosen]), absurd me⟩
    rw [run_eq]; cases k
    case Ifma521 | Narrow521 | Avx2521 | Mulx521 | Sve521 | Neon521 => exact (s nofun nofun).1
    all_goals exact portableY521 _ mem (fine_cpu fi 0 _)
  refine ⟨me, makes_with g f c (.inr ⟨rfl, rfl, rfl⟩) ⟨me.trans_le (by decide), h.2⟩ (bits := 521#usize) fun way e' => ?_, fun _ => answers g f c me⟩
  have e : way.val = 256 * y := by rw [e', show ((kit521 cpu.val k).laid cpu.val y D).D.method = 0 from me]; exact Nat.zero_add _
  exact Param.new_spec _ D params521 _ _ (.inr rfl) rfl rfl (spec_mono ch fun _ q => by rw [q, if_neg (by omega)]; rfl) bits (by cases k <;> rfl) (by cases k <;> exact Nat.le_of_ble_eq_true rfl)
    (by cases k <;> exact Nat.le_of_ble_eq_true rfl) (gives _ (.inr (congrArg (·.val) bits)) h e) rfl fit (choice_spec (w := 1) (s := 0) hw (by decide) rfl (by decide)) ⟨e', me.trans_le (by decide)⟩

/-- Both curves are made under layout y, and answer. -/
def WorksLaid (cpu : system.Cpu) (y : ℕ) : Prop :=
  ((laid384 cpu y).D.method = 0 ∧ MakesWith (laid384 cpu y) 48#usize cpu ∧ ∀ c : curve.Curve 48#usize, Made (laid384 cpu y) c → Answers (laid384 cpu y) c) ∧
  ((laid521 cpu y).D.method = 0 ∧ MakesWith (laid521 cpu y) 66#usize cpu ∧ ∀ c : curve.Curve 66#usize, Made (laid521 cpu y) c → Answers (laid521 cpu y) c)

theorem works_laid {cpu y} (h : 0 < y ∧ y ≤ 5) (a : ∀ D ∈ lies384 (kind384 cpu), Served ((at384 cpu).laid cpu.val y D)) (b : ∀ D ∈ lies521 (kind521 cpu), Served ((at521 cpu).laid cpu.val y D)) : WorksLaid cpu y :=
  ⟨layout_crate384 cpu h (a _ (lie384 0 _ h).1), layout_crate521 cpu h (b _ (lie521 0 _ h).1)⟩

/-- STATUS: what a curve has prepared under one layout is foreign to the curves of another. -/
theorem foreign_layout {C T} {K K' : Kit C} (h : K.layout ≠ K'.layout) {re} {c : curve.Comb T} {n i t rest} (k : Combed K re c n i t rest) : Foreign K' re c n :=
  let ⟨⟨_, e⟩, _, s, q, _⟩ := k; ⟨s, q, .inr (.inr (e ▸ h))⟩

/-- STATUS: the numbers of the layouts. -/
theorem layouts_named : [curve.COMB_START, curve.COMB_EIGHT, curve.COMB_TOP, curve.COMB_SUMS, curve.COMB_FOURS].map (·.val) = (List.range' 1 5).map (256 * ·) := by simp only [global_simps]; rfl

/-- STATUS: in a build without assembly, no premise is left. -/
theorem layout_portable (o : arch.offered.val = 0) (cpu) {y} (h : 0 < y ∧ y ≤ 5) : WorksLaid cpu y := by
  have a : kind384 cpu = .P384 := by simp [kind384, chosen, o]
  have b : kind521 cpu = .P521 := by simp [kind521, chosen, o]
  exact ⟨layout_crate384 cpu h (by simp only [laid384, at384, a]; exact fun a => absurd rfl a), layout_crate521 cpu h (by simp only [laid521, at521, b]; exact fun _ a => absurd rfl a)⟩

end NistP.Small.Aeneas
