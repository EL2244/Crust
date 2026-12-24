import WordProgramProof.SlotEmbedding
import TowerProofs.LeafVerifierTranscript
/-! Rows without a link, the S side of a slot: r row programs and r SHA3 calls stand in U; row 1 starts from a constant, row r ends in the A of all calls. -/
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel
/-- public words 4..7 are the constant z -/
def Prog.fix (P : Prog) (z : ℕ → K) : Prog := { P with w := P.w.map fun | .pub k => if 4 ≤ k ∧ k < 8 then .sum (SlotProgramsModel.q2 (z k) 0) [] [] else .pub k | x => x }
theorem Sub.fix {U P : Prog} {z ln pub l} (s : Sub U (P.fix z) ln pub l) : Sub U P ln (fun k => if 4 ≤ k ∧ k < 8 then z k else pub k) l := ⟨s.1.imp fun _ x => ⟨fun i w u => (x.1 i _ ((Array.getElem?_map ..).trans (congrArg _ u))).trans (by
  cases w <;> try rfl
  dsimp only; split; exacts [congrArg (SlotProgramsModel.q2 · 0) (if_pos ‹_›).symm, congrArg (SlotProgramsModel.q2 · 0) (if_neg ‹_›).symm]), x.2⟩, s.2⟩
/-- the fixed rows from f on, lane by lane -/
def Prog.hv (U : Prog) (f : ℕ) : List (List ℕ × K) := (U.fx.drop f).flatMap fun x => [(x.1, lo x.2.2), (x.2.1, hi x.2.2)]
theorem Prog.hv_ok {U : Prog} {f ln pub val} (s : U.Sat ln pub val) : ∀ y ∈ U.hv f, xs ln y.1 = y.2 := List.forall_mem_flatMap.2 fun x m => have e := s.2.2 x (List.mem_of_mem_drop m)
  List.forall_mem_cons.2 ⟨(lo_q2 ..).symm.trans (congrArg lo e), List.forall_mem_singleton.2 ((hi_q2 ..).symm.trans (congrArg hi e))⟩
end TowerProofs.KeccakPrograms
namespace TowerProofs.SlotPrograms
open KeccakPrograms Leaf
/-- the input state of SHA3-256 on 131 bytes: 16 lanes, then j (2 bytes), n (1 byte) -/
def shaJ (l : List TowerField.K) (j : BitVec 16) (n : ℕ) : KeccakPerm.S := fun i => if i.1 < 16 then l.getD i 0 else if i.1 = 16 then j.setWidth 64 ^^^ .ofNat 64 (n <<< 16) ^^^ 0x8000000006000000#64 else 0
def dg (y : KeccakPerm.S) : Dg := ⟨y 0, y 1, y 2, y 3⟩
/-- shaP's wires, and the last rate lane of the first call is fixed above its two low bytes -/
def shaQ (r : ℕ) : KeccakPrograms.Prog := let P := shaP []; ⟨r, P.mp.push (ReferenceVerifier.mat fun i => if 15 < i then Q.of (2 ^ i) else 0), P.w ++ [Wire.view 1 [32] [], .sum (SlotProgramsModel.q2 0x8000000006010000#64 0) [(1, 12)] []], P.az ++ [13], []⟩
theorem shaQ_ok {r l val pub} (s : (shaQ r).Sat l pub val) : (∀ k < 4, l (2 * k + 1) = pub k) ∧ l 32 = ((l 32).setWidth 16).setWidth 64 ^^^ 0x8000000006010000#64 := by
  obtain ⟨w, z, -⟩ := s
  refine ⟨fun k u => ?_, BitVec.eq_of_getLsbD_eq fun j u => ?_⟩
  · have a := w (3 * k) (.view 0 [2 * k + 1] []) (by interval_cases k <;> rfl); have b := w (3 * k + 1) (.pub k) (by interval_cases k <;> rfl)
    have c := w (3 * k + 2) (.sum 0 [(1, 3 * k), (1, 3 * k + 1)] []) (by interval_cases k <;> rfl)
    rw [z _ (show _ ∈ [2, 5, 8, 11, 13] by interval_cases k <;> decide)] at c
    replace a : _ = SlotProgramsModel.q2 (l (2 * k + 1)) 0 := a.trans (((Q.apl_congr _ _ fun i u => by simp [shaQ, shaP, ReferenceVerifier.mat, u]).trans (Q.apl_id _)).trans (by simp [xs]))
    simp only [wv, List.map_cons, List.map_nil, SlotProgramsModel.dotV, one_mul, a, b, add_zero, eq_comm (a := (0 : Q)), CharTwo.add_eq_zero] at c
    exact (q2_inj c).1
  have c := w 13 (.sum (SlotProgramsModel.q2 0x8000000006010000#64 0) [(1, 12)] []) rfl; rw [z _ (show _ ∈ [2, 5, 8, 11, 13] by decide)] at c
  simp only [wv, List.map_cons, List.map_nil, SlotProgramsModel.dotV, one_mul, w 12 (.view 1 [32] []) rfl, eq_comm (a := (0 : Q)), CharTwo.add_eq_zero] at c
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases v : j < 16
  · rw [(by decide : ∀ j < 16, (0x8000000006010000#64).getLsbD j = false) j v, decide_eq_true u, decide_eq_true v]; simp
  have := apl_sel (j := j) (s := j) (m := fun i => if 15 < i then Q.of (2 ^ i) else 0) (SlotProgramsModel.q2 (l 32) 0) 128 ((by decide +kernel : ∀ j < 64, ¬ j < 16 → ∀ i < 128, (if 15 < i then Q.of (2 ^ i) else 0).bit j = decide (i = j)) j u v)
  rw [← Q.apl_congr (m := fun i => ((shaQ r).mp.getD 1 #[]).getD i 0) _ _ fun i u => by simp [shaQ, shaP, ReferenceVerifier.mat, u], show Q.apl _ (SlotProgramsModel.q2 (l 32) 0) 128 = _ from (congrArg (SlotProgramsModel.ap _ 1) (by simp [xs])).trans c] at this
  simpa [KL.q2_bit, u, v, show j < 128 by omega] using this.symm
/-- advice: the programs, their places (em r: the calls), the lanes of c_1..c_r and rw = c_(r+1) -/
structure Lp where
  PR : ℕ → KeccakPrograms.Prog
  em : ℕ → Emb
  car : ℕ → ℕ
namespace Lp
variable (k : Lp) (U : KeccakPrograms.Prog) (r : ℕ) (lab : List TowerField.K) (z : Dg)
def at' (n i : ℕ) : ℕ := if i < 4 then 50 * ((k.em r).c0 + n) + 2 * i + 1 else k.car (if i < 12 then 4 * n + (i - 4) else 4 * (r + 1) + (i - 12))
/-- THE TEST of the wires -/
def ok : Bool := let q := (k.em r).c0; let H := U.hv (k.em r).f0
  ((lab.length = 8 ∧ 0 < r) && (List.range 4).all fun i => k.car (4 * r + i) = 50 * q + 2 * (8 + i)) && sub U (shaQ r) 0 0 (k.em r) id &&
  ((List.range r).all fun n => (List.range 25).all fun l => let d := 50 * (q + n) + 2 * l
    if 7 < l ∧ l < 17 then n = 0 ∨ ([d, 50 * q + 2 * l], if l = 16 then .ofNat 64 ((n + 1) <<< 16) ^^^ 0x10000#64 else 0) ∈ H else ([d], lab.getD l 0) ∈ H) &&
  sub U ((k.PR 0).fix fun i => z.l.getD (i - 4) 0) 8 16 (k.em 0) (k.at' r 0) && (List.range r).all fun n => n = 0 || sub U (k.PR n) 0 16 (k.em n) (k.at' r n)
def c (ln : ℕ → TowerField.K) (n : ℕ) : Dg := if n = 0 then z else d4 (ln ∘ k.car) (4 * n)
variable {k U r lab z}
theorem sound (h : k.ok U r lab z = true) {ln val} {y : Dg} (s : U.Sat ln (y.l.getD · 0) val) : ∃ (q : ℕ) (tx : Dg) (j : BitVec 16), y = dg (gate ln q).2 ∧ ∀ n < r, q + n < U.ncall ∧
    (gate ln (q + n)).1 = shaJ (lab ++ (k.c z ln r).l ++ tx.l) j (n + 1) ∧ ∃ l, Sub U (k.PR n) ln (((dg (gate ln (q + n)).2).l ++ (k.c z ln n).l ++ (k.c z ln (n + 1)).l ++ (k.c z ln (r + 1)).l).getD · 0) l := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨n8, r0⟩, ca⟩, sh⟩, fx⟩, p0⟩, pn⟩ := h
  have nc : (k.em r).c0 + r ≤ U.ncall := by simp only [KeccakPrograms.sub, Emb.ok, Bool.and_eq_true, decide_eq_true_eq] at sh; exact sh.2.2.2.2
  obtain ⟨l, ⟨⟨_, x⟩, -⟩, w⟩ := sub_ok sh s; obtain ⟨o, pd⟩ := shaQ_ok x
  replace w : ∀ i < 50, l i = ln (50 * (k.em r).c0 + i) := fun i u => (w i (u.trans_le (Nat.le_mul_of_pos_right 50 r0))).trans (by rw [add_comm])
  rw [w 32 (by omega)] at pd; generalize e : (k.em r).c0 = q at *
  have ey : y = dg (gate ln q).2 := (D.ext ((w 1 (by omega)).symm.trans (o 0 (by omega))) ((w 3 (by omega)).symm.trans (o 1 (by omega))) ((w 5 (by omega)).symm.trans (o 2 (by omega))) ((w 7 (by omega)).symm.trans (o 3 (by omega)))).symm
  refine ⟨q, ⟨ln (50 * q + 24), ln (50 * q + 26), ln (50 * q + 28), ln (50 * q + 30)⟩, (ln (50 * q + 32)).setWidth 16, ey, fun n u => ⟨by omega, funext fun i => ?_, ?_⟩⟩
  · have f := fx n u i i.2; show ln (50 * (q + n) + 2 * i) = _
    split at f
    · replace f : ln (50 * (q + n) + 2 * i) = ln (50 * q + 2 * i) ^^^ if i.1 = 16 then .ofNat 64 ((n + 1) <<< 16) ^^^ 0x10000#64 else 0 := (of_decide_eq_true f).elim (by rintro rfl; split <;> simp) fun m => by
        rw [← show xs ln [_, _] = ite _ _ _ from KeccakPrograms.Prog.hv_ok s _ m]; exact (by intro a b; rw [BitVec.xor_zero, BitVec.xor_comm a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] : ∀ a b : TowerField.K, a = b ^^^ (a ^^^ (b ^^^ 0#64))) _ _
      rw [f, shaJ, c, if_neg r0.ne', List.append_assoc]; obtain ⟨i, _⟩ := i; dsimp only at *
      by_cases t : i = 16
      · subst t; rw [if_pos rfl, if_neg (by omega), if_pos rfl]; nth_rw 1 [pd]; rw [show 0x8000000006010000#64 = 0x8000000006000000#64 ^^^ 0x10000#64 by decide]; ext i; simp only [BitVec.getElem_xor]; generalize (BitVec.setWidth 64 _)[i] = a, (BitVec.ofNat 64 ((n + 1) <<< 16))[i] = b, (0x8000000006000000#64)[i] = c, (0x10000#64)[i] = d; revert a b c d; decide
      rw [if_neg t, if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), n8]; simp only [d4, Function.comp, ca _ (by omega : 1 < 4), ca _ (by omega : 2 < 4), ca _ (by omega : 3 < 4), show k.car (4 * r) = _ from ca 0 (by omega)]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      all_goals exact BitVec.xor_zero
    · refine (BitVec.xor_zero.symm.trans (KeccakPrograms.Prog.hv_ok s _ (of_decide_eq_true f))).trans ?_
      rw [shaJ, List.append_assoc]; split
      · exact (List.getD_append _ _ _ _ (by omega)).symm
      · rw [if_neg (by omega)]; exact List.getD_eq_default _ _ (by omega)
  obtain rfl | n0 := eq_or_ne n 0
  · refine (sub_ok p0 s).imp fun l x => ?_
    convert x.1.fix using 2 with i; rw [add_zero, ← ey]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl | i + 16 => rw [if_neg (by omega), if_neg (by omega)]; rfl
  refine (sub_ok ((pn n u).resolve_left n0) s).imp fun l x => ?_
  convert x.1 using 2 with i; rw [c, if_neg n0, ← e]
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl | i + 16 => rw [if_neg (by omega)]; rfl
#print axioms sound
end Lp
end TowerProofs.SlotPrograms
