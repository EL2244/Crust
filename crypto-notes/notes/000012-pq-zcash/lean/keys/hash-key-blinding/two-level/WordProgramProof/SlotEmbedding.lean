import TowerProofs.ProgramEmbedding
import WordProgramProof.LedgerInterfaceWords
/-! The S side of a slot: L's program, r copies of the row's program and one SHA3 call stand in U; their public words are lanes of U. -/
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel
/-- public words a..b-1 are read from the lanes 2^20 + k -/
def Prog.hole (P : Prog) (a b : ℕ) : Prog := { P with w := P.w.map fun | .pub k => if a ≤ k ∧ k < b then .view 0 [2 ^ 20 + k] [] else .pub k | x => x }
def Emb.at (e : Emb) (car : ℕ → ℕ) : Emb := { e with hl := fun l => if 2 ^ 20 ≤ l then car (l - 2 ^ 20) else e.hl l }
variable (U P : Prog) (a b : ℕ) (e : Emb) (car : ℕ → ℕ)
/-- P stands in U, its public word k on the lane car k (a <= k < b) or on U's word k < 4 -/
def sub : Bool := (50 * P.ncall ≤ 2 ^ 20 && (List.range 128).all fun i => (P.mp.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && (e.at car).ok U (P.hole a b) 0
/-- lanes l meet P's rows on pub, and their calls are calls of ln in U -/
def Sub (ln pub l : ℕ → K) : Prop := (∃ val, P.Sat l pub val) ∧ ∀ c < P.ncall, ∃ d < U.ncall, gate l c = gate ln d
variable {U P a b e car}
theorem sub_okSat (h : sub U P a b e car = true) {ln pub val} (s : U.Sat ln pub val) : ∃ l, Sub U P ln (fun k => if a ≤ k ∧ k < b then ln (car k) else pub k) l ∧ (∀ k < 50 * P.ncall, l k = ln (k + 50 * e.c0)) ∧ ∀ k, l (2 ^ 20 + k) = ln (car k) := by
  simp only [sub, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨x, y⟩ := Emb.sat h.2 s (pub' := pub) fun k _ => by simp
  have z : ∀ k, (ln ∘ (e.at car).lam (P.hole a b)) (2 ^ 20 + k) = ln (car k) := fun k => congrArg ln ((if_neg (by have : (P.hole a b).ncall = P.ncall := rfl; omega)).trans ((if_pos (Nat.le_add_right ..)).trans (by rw [Nat.add_sub_cancel_left])))
  have v : ∀ k < 50 * P.ncall, (ln ∘ (e.at car).lam (P.hole a b)) k = ln (k + 50 * e.c0) := fun k u => congrArg ln (if_pos u)
  generalize ln ∘ _ = l at *
  refine ⟨l, ⟨⟨_, fun i w u => (x.1 i _ ((Array.getElem?_map ..).trans (congrArg _ u))).trans ?_, x.2⟩, fun c u => ⟨_, (y c u).1, (y c u).2⟩⟩, v, z⟩
  cases w <;> try rfl
  dsimp only; split; swap; exact congrArg (SlotProgramsModel.q2 · 0) (if_neg ‹_›).symm
  exact ((Q.apl_congr _ _ h.1.2).trans (Q.apl_id _)).trans (by simp only [xs, wv, z, if_pos ‹_›]; simp)
theorem sub_ok (h : sub U P a b e car = true) {ln pub val} (s : U.Sat ln pub val) : ∃ l, Sub U P ln (fun k => if a ≤ k ∧ k < b then ln (car k) else pub k) l ∧ ∀ k < 50 * P.ncall, l k = ln (k + 50 * e.c0) := (sub_okSat h s).imp fun _ x => ⟨x.1, x.2.1⟩
/-- a zero test 'lane x + lane y' -/
def Prog.tie (P : Prog) (x y : ℕ) : Bool := P.az.any fun z => match P.w[z]? with
  | some (.sum c [(u, i), (v, j)] []) => (c = 0 ∧ u = 1 ∧ v = 1) && match P.w[i]?, P.w[j]? with | some (.view 0 [p] []), some (.view 0 [q] []) => p = x ∧ q = y | _, _ => false
  | _ => false
theorem Prog.tie_ok {x y l pub val} (h : P.tie x y = true) (i0 : ∀ i < 128, (P.mp.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) (s : P.Sat l pub val) : SlotProgramsModel.q2 (l x) 0 = SlotProgramsModel.q2 (l y) 0 := by
  obtain ⟨z, m, h⟩ := List.any_eq_true.1 h
  split at h; swap; cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
  split at h; swap; cases h
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true h; rename_i e _ _ _ _ a b _
  have v : ∀ {i p}, P.w[i]? = some (.view 0 [p] []) → val i = SlotProgramsModel.q2 (l p) 0 := fun e => (s.1 _ _ e).trans (((Q.apl_congr _ _ i0).trans (Q.apl_id _)).trans (by simp [xs]))
  have c := s.1 _ _ e; rw [s.2.1 _ m] at c
  simpa only [wv, List.map_cons, List.map_nil, dotV, one_mul, v a, v b, add_zero, eq_comm (a := (0 : Q)), CharTwo.add_eq_zero] using c
theorem Sub.calls {ln pub l} (s : Sub U P ln pub l) {B : _ → Prop} (g : ∀ c < U.ncall, B (gate ln c)) : ∀ c < P.ncall, B (gate l c) := fun c u => have ⟨d, v, w⟩ := s.2 c u; w ▸ g d v
end TowerProofs.KeccakPrograms
namespace TowerProofs.SlotPrograms
open KeccakPrograms Leaf
/-- the call: label, eight free lanes, pad; its first four lanes are the public words -/
def shaP (lab : List TowerField.K) : KeccakPrograms.Prog := let c := fun i => SlotProgramsModel.q2 (lab.getD i 0) (lab.getD (i + 1) 0); let z := SlotProgramsModel.q2 0 0
  ⟨1, #[ReferenceVerifier.mat fun i => Q.of (2 ^ i)], ([0, 1, 2, 3].flatMap fun k => [.view 0 [2 * k + 1] [], .pub k, .sum 0 [(1, 3 * k), (1, 3 * k + 1)] []]).toArray, [2, 5, 8, 11],
    [([0], [2], c 0), ([4], [6], c 2), ([8], [10], c 4), ([12], [14], c 6), ([32], [34], SlotProgramsModel.q2 0x8000000000000006#64 0), ([36], [38], z), ([40], [42], z), ([44], [46], z), ([48], [], z)]⟩
theorem q2_inj {a b c d : TowerField.K} (h : SlotProgramsModel.q2 a b = SlotProgramsModel.q2 c d) : a = c ∧ b = d := ⟨(SlotProgramsModel.lo_q2 ..).symm.trans ((congrArg lo h).trans (SlotProgramsModel.lo_q2 ..)), (SlotProgramsModel.hi_q2 ..).symm.trans ((congrArg hi h).trans (SlotProgramsModel.hi_q2 ..))⟩
theorem sha_out {lab l val pub} (s : (shaP lab).Sat l pub val) : ∀ k < 4, l (2 * k + 1) = pub k := fun k u => by
  obtain ⟨w, z, -⟩ := s
  have a := w (3 * k) (.view 0 [2 * k + 1] []) (by interval_cases k <;> rfl); have b := w (3 * k + 1) (.pub k) (by interval_cases k <;> rfl)
  have c := w (3 * k + 2) (.sum 0 [(1, 3 * k), (1, 3 * k + 1)] []) (by interval_cases k <;> rfl)
  rw [z _ (show _ ∈ [2, 5, 8, 11] by interval_cases k <;> decide)] at c
  replace a : _ = SlotProgramsModel.q2 (l (2 * k + 1)) 0 := a.trans (((Q.apl_congr _ _ fun i u => by simp [shaP, ReferenceVerifier.mat, u]).trans (Q.apl_id _)).trans (by simp [xs]))
  simp only [wv, List.map_cons, List.map_nil, SlotProgramsModel.dotV, one_mul, a, b, add_zero, eq_comm (a := (0 : Q)), CharTwo.add_eq_zero] at c
  exact (q2_inj c).1
theorem sha_in {lab l val pub} (n : lab.length = 8) (s : (shaP lab).Sat l pub val) : (gate l 0).1 = shaIn (lab ++ [l 16, l 18, l 20, l 22] ++ [l 24, l 26, l 28, l 30]) := funext fun i => by
  have f := s.2.2; clear s
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, lab = [a, b, c, d, e, f, g, h] := by clear f; exact match lab, n with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  dsimp only [shaP] at f
  simp only [List.forall_mem_cons, show ∀ a b c d, SlotProgramsModel.q2 a b = SlotProgramsModel.q2 c d ↔ a = c ∧ b = d from fun _ _ _ _ => ⟨q2_inj, fun h => by rw [h.1, h.2]⟩,
    xs, BitVec.xor_zero, BitVec.ofNat_eq_ofNat, List.getD_cons_zero, List.getD_cons_succ] at f
  fin_cases i <;> simp [KeccakPrograms.gate, shaIn, f]
/-- advice: the two programs, their places in U, the lanes of the chain words (word k of c_n on car (4 n + k); c_(r+1) is the label rw) -/
structure Lk where
  (PL PR : KeccakPrograms.Prog)
  em : ℕ → Emb
  car : ℕ → ℕ
namespace Lk
variable (k : Lk) (U : KeccakPrograms.Prog) (r : ℕ) (lab : List TowerField.K)
/-- THE TEST of the wires; L shows (c_r, c_0), its words 4..7 are the lanes 2^20 + 4.. of PL -/
def ok : Bool := ((lab.length = 8 && (List.range 4).all fun i => k.car i = 16 + 2 * i + 50 * (k.em (r + 1)).c0) && sub U (shaP lab) 0 0 (k.em (r + 1)) id) && (sub U k.PL 0 4 (k.em 0) (fun i => k.car (if i < 4 then 4 * r + i else i - 4)) && (List.range 4).all fun i => k.PL.tie (16 + 2 * i) (2 ^ 20 + (4 + i))) && (List.range r).all fun n => sub U k.PR 4 16 (k.em (n + 1)) fun i => k.car (if i < 12 then 4 * n + (i - 4) else 4 * (r + 1) + (i - 12))
def c (ln : ℕ → TowerField.K) (n : ℕ) : Dg := d4 (ln ∘ k.car) (4 * n)
variable {k U r lab}
theorem sound (h : k.ok U r lab = true) {ln val} {y : Dg} (s : U.Sat ln (y.l.getD · 0) val) : (∃ tx : Dg, ∃ d < U.ncall, let g := gate ln d; g.1 = shaIn (lab ++ (k.c ln 0).l ++ tx.l) ∧ y = ⟨g.2 0, g.2 1, g.2 2, g.2 3⟩) ∧
    (∃ l, Sub U k.PL ln ((k.c ln r).l.getD · 0) l ∧ k.c ln 0 = ⟨l 16, l 18, l 20, l 22⟩) ∧ ∀ n < r, ∃ l, Sub U k.PR ln ((y.l ++ (k.c ln n).l ++ (k.c ln (n + 1)).l ++ (k.c ln (r + 1)).l).getD · 0) l := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨?_, (sub_okSat h.1.2.1 s).imp fun l x => ⟨?_, ?_⟩, fun n u => (sub_ok (h.2 n u) s).imp fun l x => ?_⟩
  · obtain ⟨l, ⟨⟨_, x⟩, z⟩, w⟩ := sub_ok h.1.1.2 s
    obtain ⟨d, u, v⟩ := z 0 one_pos; have o := sha_out x
    have t : ∀ i < 4, l (16 + 2 * i) = ln (k.car i) := fun i u => (w _ (by omega : _ < 50)).trans (congrArg ln (h.1.1.1.2 i u).symm)
    exact ⟨⟨l 24, l 26, l 28, l 30⟩, d, u, v ▸ ⟨(sha_in h.1.1.1.1 x).trans (by rw [t 0 (by omega), t 1 (by omega), t 2 (by omega), t 3 (by omega)]; rfl), (D.ext (o 0 (by omega)) (o 1 (by omega)) (o 2 (by omega)) (o 3 (by omega))).symm⟩⟩
  · convert x.1 using 2 with i; match i with | 0 | 1 | 2 | 3 => rfl | i + 4 => rw [if_neg (by omega)]; rfl
  · obtain ⟨⟨⟨_, y⟩, -⟩, -, z⟩ := x; have i0 := h.1.2.1; simp only [KeccakPrograms.sub, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at i0
    have t : ∀ i < 4, l (16 + 2 * i) = ln (k.car i) := fun i u => (q2_inj (KeccakPrograms.Prog.tie_ok (h.1.2.2 i u) i0.1.2 y)).1.trans ((z _).trans (by rw [if_neg (by omega), Nat.add_sub_cancel_left]))
    exact (D.ext (t 0 (by omega)) (t 1 (by omega)) (t 2 (by omega)) (t 3 (by omega))).symm
  · convert x.1 using 2 with i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl | i + 16 => rw [if_neg (by omega)]; rfl
#print axioms sound
end Lk
end TowerProofs.SlotPrograms
