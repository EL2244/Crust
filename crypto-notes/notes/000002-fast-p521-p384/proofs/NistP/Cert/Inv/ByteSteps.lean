import NistP.Cert.Inv.ByteDefs
import NistP.Cert.Inv.NeonGroup
import NistP.Inversion.PackedMore
/-! # The steps with the counter in a byte follow the rule of period three -/
namespace NistP.Cert.Inv.Byte
open Isa NistP.Inversion
open NistP.Cert.Inv.Neon (c1 c1_toNat mux mux_bool chained_sat nodes)

def bz (a i : W) : W := a &&& (Op.eval .shl 1 (c1 i 0 8) 0 - 1)
def below (a b : W) : W := Op.eval (.borrow 8) a b 0

def stepW (k : Nat) (a i h y n : W) : List W :=
  let n := if k = 1 then n else y ^^^ (-1)
  let y' := if k = 2 then y else y + (-1)
  let g := if k = 2 then h + bz a i else h - bz a i
  if k = 0 then [mux (below i y) a h, g, mux (below i y) y' n, n] else [mux (below y i) h a, g, mux (below y i) n y', n]

theorem next_eval (F : Calls) {k : Nat} (h : k < 3) (x : List W) :
    (next k).eval F x = stepW k (x.getD 0 0) (x.getD 1 0) (sar (x.getD 1 0) 1) (x.getD 2 0) (x.getD 3 0) := by
  interval_cases k <;> kernel_rfl
theorem first_eval (F : Calls) {k : Nat} (h : k < 3) (x : List W) :
    (first k).eval F x = stepW k (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0) 0 := by
  interval_cases k <;> kernel_rfl

/-- The registers before step k. -/
def Rep (k : Nat) (a y n : W) (s : State) : Prop :=
  a = word (64 * s.f) ∧ ((y.toNat % 256 : Nat) : Int) = ((if k % 3 = 0 then 128 else 127) - s.y) % 256 ∧
    (k % 3 = 1 → 0 ≤ s.y → ((n.toNat % 256 : Nat) : Int) = (127 + s.y) % 256)

theorem bz_eq (a : W) {i : W} {g : Int} (hi : ((i.toNat % 256 : Nat) : Int) = 128 * g % 256) : bz a i = if g % 2 = 1 then a else 0 := by
  have e : (c1 i 0 8).toNat = i.toNat % 256 := by rw [c1_toNat _ _ (by omega)]; simp
  simp only [bz, Op.eval, e]
  split
  · rw [if_neg (by omega), show i.toNat % 256 = 0 by omega]; simp
  · rw [if_pos (by omega)]; exact BitVec.and_allOnes

theorem not_byte (y : W) : (y ^^^ (-1)).toNat % 256 = 255 - y.toNat % 256 := by
  rw [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not]; have := y.isLt; omega
theorem down_byte (y : W) : (y + (-1)).toNat % 256 = (y.toNat + 255) % 256 := by
  rw [BitVec.toNat_add, show (-1 : W).toNat = 2 ^ 64 - 1 from rfl]; omega
theorem below_eq (a b : W) : below a b = W.ofBool (decide (a.toNat % 256 < b.toNat % 256)) := rfl

/-- One step, with the index word i and the halved word h. -/
theorem step_rep {k : Nat} {a i h y n : W} {s : State} (r : Rep k a y n s) (hi : ((i.toNat % 256 : Nat) : Int) = 128 * s.g % 256) (hh : h = word (64 * s.g))
    (ho : s.f % 2 = 1) (hy : |s.y| ≤ 126) : ∃ a' y' n', stepW (k % 3) a i h y n = [a', word (128 * (Inversion.step (periodThree k) s).g), y', n'] ∧
      Rep (k + 1) a' y' n' (Inversion.step (periodThree k) s) := by
  obtain ⟨rfl, ry, rn⟩ := r
  subst hh
  rw [abs_le] at hy
  have c := step_cases (periodThree k) s ho
  have nb := not_byte y
  have db := down_byte y
  generalize Inversion.step (periodThree k) s = s' at c ⊢
  have g (add : Bool) : (if add then word (64 * s.g) + bz (word (64 * s.f)) i else word (64 * s.g) - bz (word (64 * s.f)) i) =
      word (64 * (s.g + if s.g % 2 = 1 then sign add * s.f else 0)) := by
    rw [bz_eq _ hi]; cases add <;> by_cases o : s.g % 2 = 1 <;> simp [o, word_add, word_sub, Inversion.sign, mul_add, mul_sub, ← sub_eq_add_neg]
  have g0 := g false; have g1 := g true
  have pick (b : Prop) [Decidable b] (u v : Int) : (if b then word u else word v) = word (if b then u else v) := by split <;> rfl
  simp only [Bool.false_eq_true, reduceIte, Inversion.sign] at g0 g1
  obtain h3 | h3 | h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  all_goals
    simp only [periodThree, h3, publicKind, Inversion.sign, Inversion.bit, Bool.false_eq_true, reduceIte] at c
    simp only [h3, reduceIte, Nat.reduceEqDiff, forall_const, false_imp_iff] at ry rn
    simp only [h3, stepW, reduceIte, Nat.reduceEqDiff, g0, g1, below_eq, mux_bool, decide_eq_true_eq, pick, List.cons.injEq, and_true]
    refine ⟨_, _, _, ⟨rfl, congrArg word (by split <;> omega), rfl, rfl⟩, congrArg word (by split <;> omega), ?_, fun _ _ => ?_⟩
    · split <;> split <;> omega
    · omega

theorem incs_le (r : Rule) {a b : Nat} (h : a ≤ b) : r.incs a ≤ r.incs b := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (r.incs_mono _)

theorem y_le (k : Nat) (s : State) (n : Nat) : |(run (periodThree.drop k) s n).y| ≤ |s.y| + (periodThree.drop k).incs n :=
  ((show Shadow ((periodThree.drop k).incs n + 1) 0 s.y s.y from .inl ⟨rfl, rfl⟩).run _ (fun j => by unfold Rule.drop periodThree; split <;> rfl) s.f s.g n (by omega)).2.2.2.2

/-- STATUS: a first step number k by the function f, then t steps: the registers hold the state after t + 1 steps of the rule. -/
theorem steps_rep {F : Calls} (hF : ∀ j < 3, ∀ x, F.fn j x = (next j).eval F x) {f k t : Nat} {x : List W} {s : State} (hs : s.Fits (2 ^ 56))
    (hy : |s.y| + (periodThree.drop k).incs t ≤ 126) (lx : x.length = 4)
    (hf : ∃ a y n, F.fn f x = [a, word (128 * (Inversion.step (periodThree k) s).g), y, n] ∧ Rep (k + 1) a y n (Inversion.step (periodThree k) s)) :
    let s' := run (periodThree.drop k) s (t + 1)
    ∃ a y n, (steps f (k + 1) t).eval F x = [a, word (128 * s'.g), y, n] ∧ Rep (k + t + 1) a y n s' := by
  have w : ∀ (l : List Nat) i, 4 ≤ i → wfBody i (Neon.chained 4 l i (nodes (i - 4) 4)) = true := fun l => by
    induction l with
    | nil => intros; rfl
    | cons d l ih => intro i hi; simp only [Neon.chained, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]; exact ⟨by simp [nodes, Atom.lt]; omega, by simpa using ih (i + 4) (by omega)⟩
  have sat := (steps f (k + 1) t).nodes_sat F x (w _ 4 le_rfl)
  have i0 := (steps f (k + 1) t).nodes_in F x
  rw [Fn.eval]
  generalize (steps f (k + 1) t).nodes F.fn x = σ at sat i0
  have := (chained_sat (C := F) (σ := σ) (k := 4) (rest := []) (fun j w => if j = 0 then w = x else
      ∃ a y n, w = [a, word (128 * (run (periodThree.drop k) s j).g), y, n] ∧ Rep (k + j) a y n (run (periodThree.drop k) s j))
    ((List.range' (k + 1) t).map (· % 3)) f 4 0 (nodes 0 4) (by rw [List.append_nil]; exact sat) (fun j d w hj hw => ?_) ?_).1
  · simpa [steps, Nat.add_assoc] using this
  · simp only [Nat.zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at hw ⊢
    rcases j with _ | j
    · cases hj; rw [if_pos rfl] at hw; subst hw
      obtain ⟨a, y, n, e, r⟩ := hf
      exact ⟨a, y, n, by rw [e]; rfl, r⟩
    · rw [if_neg (by omega)] at hw
      obtain ⟨a, y, n, rfl, r⟩ := hw
      simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨m, hm, rfl⟩ := hj
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hm
      simp only [List.length_range'] at lt
      have fit := hs.run (by norm_num) (periodThree.drop k) (j + 1)
      have yl := y_le k s (j + 1)
      have := incs_le (periodThree.drop k) (show j + 1 ≤ t by omega)
      obtain ⟨a', y', n', e, r'⟩ := step_rep r (i := word (128 * (run (periodThree.drop k) s (j + 1)).g)) (index_word _) rfl fit.1 (by omega)
      rw [List.getElem_range', hF _ (by omega), next_eval _ (by omega)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [(scaled_facts (.inl rfl) fit.2.2.2.1 fit.2.2.2.2).1, show (k + 1 + 1 * j) % 3 = (k + (j + 1)) % 3 by omega, e]
      exact ⟨_, _, _, rfl, r'⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, x = [a, b, c, d] := match x, lx with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
    simp [nodes, List.range_succ, Atom.eval, i0 0 (show 0 < 4 by decide), i0 1 (show 1 < 4 by decide), i0 2 (show 2 < 4 by decide), i0 3 (show 3 < 4 by decide)]

/-! ## The cut -/

def cutW (y r : W) : W × W × W :=
  let y := Op.eval (.sext 8) y 0 0
  let z := r + (y ^^^ sar y 63)
  let c := mux (Op.eval (.ovfSub 64) z 64 0 ^^^ c1 (z - 64) 63 1) 64 z
  (sar y 63, c, z - c)

theorem less_eq {z : Int} (h : |z| < 2 ^ 62) (a b : W) : mux (Op.eval (.ovfSub 64) (word z) 64 0 ^^^ c1 (word z - 64) 63 1) a b = if z < 64 then a else b := by
  rw [abs_lt] at h
  have o : Op.eval (.ovfSub 64) (word z) 64 0 = 0 := by
    have := word_toNat z
    have a : W.sval (word z) 64 = z := by simp only [W.sval]; split <;> omega
    simp only [Op.eval, a, show W.sval 64 64 = 64 by decide]
    rw [decide_eq_false (by simp; omega), decide_eq_false (by simp; omega)]; rfl
  rw [o, show ∀ u : W, 0 ^^^ u = u from fun _ => BitVec.zero_xor, Neon.sign_bit, show (64 : W) = word 64 from rfl, word_sub, word_toInt (by omega) (by omega), mux_bool]
  simp only [decide_eq_true_eq]; congr 1; apply propext; omega

/-- The byte b − y, for b = 127 or 128, is cut: the mask tells the half in which it lies, and the size and the rest keep their sum. -/
theorem cut_eq {y : W} {v d : Int} (hv : ((y.toNat % 256 : Nat) : Int) = v) (hd : |d| < 2 ^ 60) :
    let z := (if v < 128 then v else 255 - v) - d
    cutW y (word (-d)) = (word (if v < 128 then 0 else -1), word (max z 64), word (z - max z 64)) := by
  intro z
  rw [abs_lt] at hd
  have e : Op.eval (.sext 8) y 0 0 = word (if v < 128 then v else v - 256) := by
    simp only [Op.eval, W.sval]; change word _ = _; congr 1; split <;> split <;> omega
  have s : sar (word (if v < 128 then v else v - 256)) 63 = word (if v < 128 then 0 else -1) := by
    split; exacts [sar_63_nonneg (by omega) (by omega), sar_63_neg (by omega) (by omega)]
  have x : word (-d) + (word (if v < 128 then v else v - 256) ^^^ word (if v < 128 then 0 else -1)) = word z := by
    simp only [z]; split <;> simp only [xor_word_zero, xor_word_ones, word_add] <;> congr 1 <;> omega
  have m : (if z < 64 then (64 : W) else word z) = word (max z 64) := by split <;> [rw [max_eq_right (by omega)]; rw [max_eq_left (by omega)]] ; rfl
  simp only [cutW, e, s, x, less_eq (z := z) (by simp only [z]; rw [abs_lt]; split <;> omega), m, word_sub]

/-- STATUS: the cut after a batch of divsteps restores the margin. -/
theorem clamp_rep (F : Calls) {y : W} {m d c Y : Int} (hy : ((y.toNat % 256 : Nat) : Int) = (128 - c) % 256) (h : Shadow m d c Y) (hm : 0 < m) (hc : |c| ≤ 126) (hY : |Y| < 2 ^ 40) :
    ∃ y' c' d', clamp.eval F [y, word (-d)] = [y', word (-d')] ∧ ((y'.toNat % 256 : Nat) : Int) = (128 - c') % 256 ∧ |c'| ≤ 64 ∧ Shadow 63 d' c' Y := by
  have e : clamp.eval F [y, word (-d)] = [(cutW y (word (-d))).2.1 ^^^ (cutW y (word (-d))).1, (cutW y (word (-d))).2.2] := by kernel_rfl
  rw [abs_le] at hc; rw [abs_lt] at hY
  unfold Shadow at h ⊢
  rw [e, cut_eq hy (by rw [abs_lt]; omega)]
  generalize hz : (if (128 - c) % 256 < 128 then (128 - c) % 256 else 255 - (128 - c) % 256) - d = z
  refine ⟨_, if 0 < c then 128 - max z 64 else max z 64 - 127, max z 64 - z, by rw [neg_sub], ?_, ?_⟩
  · split <;> simp only [xor_word_zero, xor_word_ones, index_word] <;> split_ifs at * <;> omega
  · rw [abs_le]; split_ifs at * <;> omega

/-- STATUS: the last step of a pass with the cut. -/
theorem last_rep (F : Calls) {k : Nat} (hk : k % 3 = 2) {a y n : W} {s : State} (r : Rep k a y n s) (hs : s.Fits (2 ^ 56)) {m d Y : Int}
    (h : Shadow m d s.y Y) (hm : 0 < m) (hc : |s.y| ≤ 126) (hY : |Y| < 2 ^ 40) :
    let s' := Inversion.step (periodThree 2) s
    ∃ y' c' d', last.eval F [a, word (128 * s.g), y, word (-d)] = [word (64 * s'.f), word (128 * s'.g), y', word (-d')] ∧
      ((y'.toNat % 256 : Nat) : Int) = (128 - c') % 256 ∧ |c'| ≤ 64 ∧ Shadow 62 d' c' (Inversion.step (periodThree 2) ⟨Y, s.f, s.g⟩).y := by
  intro s'
  have e (g : W) : last.eval F [a, g, y, word (-d)] = [mux (below y g) (sar g 1) a, bz a g + sar g 1,
      (cutW y (word (-d))).1 ^^^ (0 - 0 - (below y g &&& 1)) ^^^ (cutW y (word (-d))).2.1, (cutW y (word (-d))).2.2] := by kernel_rfl
  obtain ⟨a', y', n', e1, r1⟩ := step_rep r (index_word (128 * s.g)) rfl hs.1 hc
  have i := index_word (128 * s.g)
  obtain ⟨rfl, ry, -⟩ := r
  simp only [hk, stepW, reduceIte, Nat.reduceEqDiff, List.cons.injEq, show periodThree k = periodThree 2 by simp [periodThree, hk]] at e1 r1 ry
  rw [abs_le] at hc; rw [abs_lt] at hY
  have c := step_cases (periodThree 2) ⟨Y, s.f, s.g⟩ hs.1
  unfold Shadow at h ⊢
  rw [e, (scaled_facts (.inl rfl) hs.2.2.2.1 hs.2.2.2.2).1, e1.1, r1.1, BitVec.add_comm, e1.2.1, cut_eq ry (by rw [abs_lt]; omega), below_eq]
  generalize hz : (if (127 - s.y) % 256 < 128 then (127 - s.y) % 256 else 255 - (127 - s.y) % 256) - d = z
  generalize (Inversion.step (periodThree 2) ⟨Y, s.f, s.g⟩) = t at c
  simp only [periodThree, publicKind, Inversion.bit, reduceIte, Nat.reduceMod] at c
  have m0 : (0 : W) - 0 - (W.ofBool false &&& 1) = word 0 := rfl
  have m1 : (0 : W) - 0 - (W.ofBool true &&& 1) = word (-1) := rfl
  have x0 (u : W) : word 0 ^^^ u = u := BitVec.zero_xor
  have x1 (u : Int) : word (-1) ^^^ word u = word (-u - 1) := by rw [BitVec.xor_comm, xor_word_ones]
  have x2 : word (-1) ^^^ word (-1) = word 0 := rfl
  simp only [Bool.false_eq_true, reduceIte, sub_zero] at c
  refine ⟨_, if 0 ≤ s.y ∧ s.g % 2 = 0 then 128 - max z 64 else max z 64 - 127, max z 64 - z, by rw [neg_sub], ?_, ?_⟩
  · clear c h
    by_cases b : y.toNat % 256 < (word (128 * s.g)).toNat % 256 <;> simp only [b, decide_true, decide_false, m0, m1] <;>
      split <;> (try rw [x2]) <;> (try rw [xor_word_zero]) <;> simp only [x0, x1, index_word] <;> split_ifs <;> omega
  · rw [abs_le]; clear ry i; split_ifs at hz ⊢ <;> omega

end NistP.Cert.Inv.Byte
