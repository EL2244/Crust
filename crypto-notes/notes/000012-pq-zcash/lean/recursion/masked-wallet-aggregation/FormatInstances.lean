import HidingJoin.HidingAllFormats
import TowerProofs.PlaceWords
import FormatTable
/-! The hypotheses of Vs.safeX and Vs.zk hold in all 19 formats of the seal, for a small slot program. -/
open TowerProofs ReferenceVerifier KeccakPrograms
set_option maxRecDepth 100000
namespace MaskedSeal

/-- A level and its advice, in the form that the verifier reads. -/
def Level.lu (l : Level) : VO.Lu × LvC :=
  (⟨l.R, l.nv, l.np, l.k, l.t, l.N - 1, l.gq, l.gf, l.r⟩, ⟨4, 0, 0, 0, 0, 0, 0, 0, 0, 0, l.a, l.j, l.D, l.L, [l.u]⟩)

/-- With a the first input lane of call 0 and b its first output lane: a·a + b is public word 0, and public word 1 is 0. -/
def small : Prog :=
  ⟨1, #[Array.ofFn (n := 128) fun z => Q.of (2 ^ z.1)],
    #[.view 0 [0] [], .view 0 [1] [], .pub 0, .pub 1, .sum 0 [(1, 1), (1, 2)] [(0, 0)]], [4, 3], []⟩

/-- The program in the layout of format F: 23 tiles of live sites, 25 in all, one stage with one product. -/
def Format.vs (F : Format) : Vs :=
  let no := 4294967295; let g := lg F.n - 3
  { k := { f := ⟨g, 4, max 1 (F.n / 128), F.top.nv - 9, 23, 25, 0, 3 * 2 ^ (g + 4), 0, false, [], cbQ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, id, id, id, [], [], []⟩
           P := small, key := #[[0, 0, no, no, no], [0, 1, no, no, no], [], [], []], fx := #[], DM := 1, LC := 5, NRB := 14
           ord := [0, 1, 2, 3, 4]
           cov := fun l j => if l = 1 then [#[4], #[0], #[0, 1], #[0], #[4]].getD j #[] else #[] }
    hb := F.hb, NU := (positions + 2 ^ (5 + F.hb) - 1) / 2 ^ (5 + F.hb), PB := 15
    PS := fun i => if i < positions then some i else none, KA := fun _ => 0 }

instance (s : Vs) (L) : Decidable (s.Geo L) := by unfold Vs.Geo; infer_instance

/-- The parameter tests of all 70 levels, the sizes of the table and the number of slots. -/
theorem levels_pass : formats.length = 19 ∧ ∀ F ∈ formats, let s := F.vs; let L := F.top.lu
    ((VO.Cm s.k.f L.1 L.2 ∧ L.1.nv = s.k.f.LN + 9 ∧ VO.Cs s.k.f F.last.lu.1 F.last.lu.2) ∧
      VO.Up s.k.f F.last.lu.1 L.1 (F.next.lu :: F.mid.map Level.lu)) ∧ s.NumJ ∧ s.Geo L.1 ∧
    s.N0 + 2 ^ s.ub * (s.blk * s.NU) ≤ 128 * L.1.k ∧ min (128 * s.blk) (2 ^ s.LN) = F.n := by
  decide +kernel

theorem core (F) (m : F ∈ formats) : F.vs.CoreJ := by
  have : ∀ F ∈ formats, let k := F.vs.k; k.schedB = true ∧ F.vs.Bd ∧ (k.f.X ≤ 12 ∧ k.f.gg + 3 + k.NRB ≤ 32 ∧ k.f.neu ≤ k.f.nU ∧
      k.f.gg + 1 ≤ k.f.LN ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4) ∧ 0 < k.f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length) := by decide +kernel
  obtain ⟨a, b, c⟩ := this F m
  refine ⟨⟨rfl, Vk.sched_of _ a, c⟩, (levels_pass.2 F m).2.1, b, fun i y e => ?_⟩
  simp only [Format.vs, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2 ▸ e.1.trans (show positions < 2 ^ 15 by decide)

/-- The hypothesis of Vs.safeX. -/
theorem good (F) (m : F ∈ formats) : F.vs.GoodX (fun _ => F.vs) F.top.lu F.next.lu F.last.lu (F.mid.map Level.lu) :=
  ⟨fun _ => ⟨core F m, rfl⟩, (levels_pass.2 F m).1⟩

/-- What Vs.safeX concludes of the lanes ln of all slots, at the public words w. -/
def Format.Holds (F : Format) (w : ℕ → Q) (ln : ℕ → ℕ → TowerField.K) : Prop := ∀ J < F.n,
  small.Sat (ln J) (Vk.pubK w (3 * J)) (F.vs.k.wval (ln J) (Vk.pubK w (3 * J))) ∧
  ∀ u < 64 * 23, (gate (ln J) u).2 = KeccakPerm.f (gate (ln J) u).1

theorem ni (F : Format) : F.vs.k.ni = 3 := Nat.mul_div_cancel _ (Nat.two_pow_pos _)

variable (dK : List TowerField.K → ℕ → Q) (nx : ℕ)
/-- In each format, with challenges read from the cells of the seal's hash, every round errs with probability at most 2^-132. -/
theorem sound (F) (m : F ∈ formats) : let s := F.vs; let r := F.mid.map Level.lu
    IOP.Safe (1 / 2 ^ 132) (fun T o => F.Holds (tr dK nx o.1) (s.exX (coin0 1024) dK (fun _ => s) nx F.top.lu F.next.lu F.last.lu r T o))
      (s.VX (coin0 1024) dK (fun _ => s) nx F.top.lu F.next.lu F.last.lu r) [] :=
  (Vs.safeX dK (good F m) (c := coin0 1024) (by show 4096 ≤ 1 + 4 * 1024; omega)).mono le_rfl fun _ _ _ h J l => by
    have := (levels_pass.2 F m).2.2.2.2
    have e := h J (by omega) (by omega); rw [ni] at e; exact e

/-- The conclusion can fail: no lanes serve a statement whose word 1 is not 0. -/
theorem no_witness (F) (m : F ∈ formats) {w ln} (h : Vk.pubK w 0 1 ≠ 0) : ¬ F.Holds w ln := fun H => by
  have n : ∀ F ∈ formats, 0 < F.n := by decide
  obtain ⟨⟨a, b, -⟩, -⟩ := H 0 (n F m)
  have e := (a 3 _ rfl).symm.trans (b 3 (by simp [small]))
  exact h ((SlotProgramsModel.lo_q2 _ 0).symm.trans (congrArg (BitVec.extractLsb' 0 64) e))

/-- It can hold: the table 0 is a witness when word 0 of each slot is the first lane of Keccak-f(0). -/
theorem witness (F) (m : F ∈ formats) : ∃ x, F.vs.Hon (fun _ => 0) x := by
  refine ⟨fun i => SlotProgramsModel.q2 (F.vs.ln (fun _ => 0) (i / 6) 1) 0, fun J _ _ => ?_⟩
  have z : F.vs.ln (fun _ => 0) J 0 = 0 := by simp [Vs.ln, Vs.inL, Vs.Wb, Format.vs, positions, Nat.ofBits]; decide
  have v : ∀ y, SlotProgramsModel.ap small.mp 0 y = y := fun y =>
    (Q.apl_congr y 128 fun i l => by simp [small, l]).trans (Q.apl_id y)
  rw [ni]; generalize hl : F.vs.ln (fun _ => 0) J = ln at z ⊢
  generalize hp : Vk.pubK _ (3 * J) = pub
  obtain ⟨p0, p1⟩ : pub 0 = ln 1 ∧ pub 1 = 0 := by
    simp [← hp, ← hl, Vk.pubK, KeccakPrograms.lo, KeccakPrograms.hi, SlotProgramsModel.lo_q2, SlotProgramsModel.hi_q2, show 2 * (3 * J) / 6 = J by omega]
  have q0 : SlotProgramsModel.q2 0#64 0#64 = 0 := by decide
  refine Prog.sat_wval (val := fun i => if i = 1 ∨ i = 2 then SlotProgramsModel.q2 (ln 1) 0 else 0) (core F m).k.sch ⟨fun i x e => ?_, by simp [Format.vs, small], by simp [Format.vs, small]⟩
  have l : i < 5 := (Array.getElem?_eq_some_iff.1 e).1
  unfold small at v
  interval_cases i <;> cases e <;> simp [Format.vs, small, wv, v, xs, z, p0, p1, q0, SlotProgramsModel.dotV, CharTwo.add_self_eq_zero]

open Classical in
/-- A verifier that reads the statement and accepts is not safe for this relation, whatever its extractor. -/
theorem accept_all_fails (F) (m : F ∈ formats) {ε : ℝ} (e : ε < 1) (ex : _ → _ → _) :
    ¬ IOP.Safe (Msg := ℕ → Q) (Cell := GSeal.Cell) ε (fun T x => F.Holds x (ex T x))
      (.commit 0 (.coin 0 fun _ => .commit 1 (.read 1 0 .ret))) [] := fun h => by
  have := h fun _ => none
  rw [IOP.Safe, Finset.filter_true_of_mem, Finset.card_univ] at this
  swap; exact fun _ _ s => no_witness F m (w := fun _ => Q.of (2 ^ 64)) (by decide) (s (fun _ => some fun _ => Q.of (2 ^ 64)) _ rfl)
  have : (0 : ℝ) < Fintype.card GSeal.Cell := Nat.cast_pos.2 Fintype.card_pos
  nlinarith
end MaskedSeal
