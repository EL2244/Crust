import Potluck.Quantum.SignWorld
import Potluck.Tight.EarlyClash
import Faest.QProof.QSanityExt
/-! Two presignatures rarely share their second challenge. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Ctx Sim Tight.Early
variable {C : Ctx} {m : Nat}

namespace Leaf

def mixT (T : Query → Bool) (G H : Fn m) : Fn m := fun q => if T q then G q else H q

/-- `collide`, for any set `T` of points. -/
theorem collideT {L} {T : Query → Bool} {Z Z' : Fn m → Query} (h : ∀ H, Z H ∈ L ∧ T (Z H) = true ∧ ∀ G, Z (mixT T G H) = Z H)
    (h' : ∀ H G, Z' (mixT T G H) = Z' H) {n} (hn : n ≤ m) (H0) :
    Es L (fun H => ind ((H (Z H)).setWidth n = (H (Z' H)).setWidth n)) H0 ≤ Es L (fun H => ind (Z H = Z' H)) H0 + 1 / 2 ^ n := by
  rw [← Es_const L (1 / 2 ^ n) H0, ← Es_add, Es_filter L T, Es_filter L T]
  refine Es_mono fun H => ?_
  have fix : ∀ F : Query → Query → Fn m → Rat, Es (L.filter T) (fun G => F (Z G) (Z' G) G) H =
      Es (L.filter T) (F (Z H) (Z' H)) H := fun F => Es_congr_on fun G hG => by
    have e : G = mixT T G H := funext fun q => by
      unfold mixT; split
      · rfl
      · exact hG q (by simp [*])
    rw [← (h H).2.2 G, ← h' H G, ← e]
  rw [fix fun z z' G => ind ((G z).setWidth n = (G z').setWidth n), fix fun z z' _ => ind (z = z') + 1 / 2 ^ n, Es_const]
  by_cases e : Z H = Z' H
  · rw [ind_true e]
    exact Es_le fun _ => Rat.le_trans (ind_le_one _) (by simpa [Rat.add_zero] using Rat.add_le_add_left (c := 1).2 (Rat.le_of_lt (inv_pow_pos n)))
  · rw [Es_read (x := Z H) (List.mem_filter.2 ⟨(h H).1, (h H).2.1⟩) fun y G => ind (y.setWidth n = (G (Z' H)).setWidth n),
      ← Es_avg, ind_false e, Rat.zero_add]
    simp only [upd_ne _ _ (Ne.symm e), avg_ind_setWidth_eq hn, Es_const]; exact Rat.le_refl

variable (pk : PK C.P)

def comsV (H : Fn C.P.M) (x : C.Key × BitVec 128) : List (List C.Com) :=
  let iv := ivV H x.2 (lblV H pk)
  (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j => (C.leafAt (C.uhV H iv) iv (C.fullKeys iv x.1) i j).2

theorem coms_eq (H k x) : (preV H k pk x).pub.coms = comsV pk H x := leaves_coms_eq ..

def outer (H : Fn C.P.M) (x : C.Key × BitVec 128) : Query :=
  ⟨.H1, bitsL ((comsV pk H x).map fun l => (H ⟨.H1, bitsL l⟩).setWidth (2 * C.P.lam))⟩
def inner (H : Fn C.P.M) (x : C.Key × BitVec 128) : Query := ⟨.H1, bitsL ((comsV pk H x).headD [])⟩

theorem coms_mix {T : Query → Bool} (hT : ∀ q, T q = true → q.tag = .H1) (G H x) : comsV pk (mixT T G H) x = comsV pk H x := by
  have e : ∀ t i, t ≠ Tag.H1 → mixT T G H ⟨t, i⟩ = H ⟨t, i⟩ := fun t i h => ite_eq_right fun k => h (hT _ k)
  simp only [comsV, ivV, lblV, uhV, e _ _ (show Tag.H4 ≠ .H1 by decide), e _ _ (show Tag.H0 ≠ .H1 by decide),
    e _ _ (show Tag.Hlbl ≠ .H1 by decide)]

theorem coms_cons (hP : ParamsOK C.P) (H x) : ∃ l, comsV pk H x = (comsV pk H x).headD [] :: l ∧
    ((comsV pk H x).headD []).length = C.P.N 0 ∧ ∃ l', (comsV pk H x).headD [] =
      firstLeaf C (ivV H x.2 (lblV H pk)) (C.uhV H (ivV H x.2 (lblV H pk))) x.1 :: l' := by
  obtain ⟨t, ht⟩ : ∃ t, C.P.tau = t + 1 := ⟨C.P.tau - 1, by have := hP.tau_ge; omega⟩
  obtain ⟨n, hn⟩ : ∃ n, C.P.N 0 = n + 1 := ⟨C.P.N 0 - 1, by have := Nat.two_pow_pos (C.P.d 0); unfold Params.N; omega⟩
  simp only [comsV]
  rw [show List.range C.P.tau = List.range (t + 1) by rw [ht], List.range_succ_eq_map, List.map_cons, List.headD_cons]
  refine ⟨_, rfl, by simp, ?_⟩
  rw [show List.range (C.P.N 0) = List.range (n + 1) by rw [hn], List.range_succ_eq_map, List.map_cons]
  exact ⟨_, rfl⟩

theorem fresh {L t} {Z : Fn m → Query} (h : Blind L t Z) (F : BitVec m → Fn m → Rat) (hF : ∀ y G H, F y (mix t G H) = F y H) (H0) :
    Es L (fun H => F (H (Z H)) H) H0 = Es L (fun H => avg fun y => F y H) H0 := by
  rw [Es_filter L (·.tag = t), Es_filter L (·.tag = t)]
  refine Es_congr fun H => ?_
  rw [Es_congr_on (g := fun G => F (G (Z H)) H) fun G hG => by rw [← (h H).2.2 G, ← hF _ G H, ← same_mix hG],
    Es_congr_on (f := fun G => avg fun y => F y G) (g := fun _ => avg fun y => F y H) fun G hG => by
      rw [same_mix hG]; simp only [hF],
    Es_read (x := Z H) (List.mem_filter.2 ⟨(h H).1, by simpa using (h H).2.1⟩) fun y _ => F y H]
  simp only [Es_const]

theorem leaf_avg {L} (hL : Covers L (128 + 2 * C.P.lam)) (hl : 128 ≤ C.P.lam) (p) (g : BitVec 128 → BitVec (3 * C.P.lam) → Rat)
    (hg : C.P.em = true → ∀ iv uh, g iv uh = g iv 0) (H0 : Fn C.P.M) :
    Es L (fun H => g (ivV H p (lblV H pk)) (C.uhV H (ivV H p (lblV H pk)))) H0 = avg fun iv => avg (g iv) := by
  have a := fresh (L := L) (t := .H0) (Z := fun H => ⟨.H0, toBits (ivV H p (lblV H pk))⟩)
    (fun H => ⟨hL _ (by simp), rfl, fun _ => rfl⟩)
    (fun y H => g (ivV H p (lblV H pk)) (if C.P.em then 0 else y.setWidth _)) (fun _ _ _ => rfl) H0
  have b := fresh (L := L) (t := .H4) (Z := fun H => ⟨.H4, C.zH4 p (lblV H pk)⟩)
    (fun H => ⟨hL _ (by simp [zH4]), rfl, fun _ => rfl⟩) (fun y _ => avg (g (y.setWidth _))) (fun _ _ _ => rfl) H0
  rw [Es_const, Reg.setWidth (n := 128) (by unfold Params.M; omega) fun iv => avg (g iv)] at b
  refine a.trans (Eq.trans (Es_congr fun H => ?_) b)
  split
  · rename_i e; exact (avg_const _).trans ((avg_congr (hg e _)).trans (avg_const _)).symm
  · exact Reg.setWidth (by unfold Params.M; omega) _

theorem pair_le (hP : ParamsOK C.P) {L} (hL : Covers L (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam)))
    (k) (x y : C.Key × BitVec 128) (H0) :
    Es L (fun H => ind ((preV H k pk x).pub.ch2 = (preV H k pk y).pub.ch2)) H0 ≤
      ind (x.2 = y.2) * (Es L (fun H => ind (firstLeaf C (ivV H x.2 (lblV H pk)) (C.uhV H (ivV H x.2 (lblV H pk))) x.1 =
        firstLeaf C (ivV H x.2 (lblV H pk)) (C.uhV H (ivV H x.2 (lblV H pk))) y.1)) H0 + 2 * (1 / 2 ^ (2 * C.P.lam)))
      + 2 * (1 / 2 ^ (3 * C.P.lam + 64)) := by
  have b1 : ∀ x, Blind L .H21 fun H => z1Of H pk (preV H k pk x).pub := fun x H =>
    ⟨z1Of_mem (hL.mono (by omega)) .., rfl, fun G => by dsimp only; rw [← z_mix G H]; simp only [z1Of, lbl_mix, com_mix]⟩
  have b2 : ∀ x, Blind L .H22 fun H => z2Of H pk (preV H k pk x).pub := fun x H =>
    ⟨hL _ (by simp only [z2Of, z2_length]; omega), rfl, fun G => by
      simp only [preV, keyedD, finD, z1Of, z2Of, ch1V, lblV, ivV, uhV, comV, pairsV, mix_mk, reduceCtorEq, ite_false]⟩
  have c2 : ∀ H x, (preV H k pk x).pub.ch2 = (H (z2Of H pk (preV H k pk x).pub)).setWidth _ := fun H x => by
    simp only [preV, keyedD, finD, z2Of, z1Of, ch2V, ch1V]
  have h1 := collide (b1 x) (b1 y) (n := 8 * C.P.lam + 64) (Nat.le_refl _) H0
  have h2 := collide (b2 x) (b2 y) (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) H0
  have h3 : Es L (fun H => ind (z1Of H pk (preV H k pk x).pub = z1Of H pk (preV H k pk y).pub)) H0 ≤
      ind (x.2 = y.2) * Es L (fun H => ind ((H (outer pk H x)).setWidth (2 * C.P.lam) = (H (outer pk H y)).setWidth _)) H0 := by
    rw [← Es_mul_left]
    refine Es_mono fun H => ?_
    rw [← ind_and]
    refine ind_mono fun e => ?_
    have := z1_inj (Query.mk.inj e).2
    rw [coms_eq, coms_eq] at this
    exact ⟨this.2.2.2.2, this.2.1⟩
  have len : ∀ H x, (outer pk H x).inp.length = C.P.tau * (2 * C.P.lam) := fun H x => by simp [outer, comsV]
  have bo : ∀ x H G, outer pk (mixT (fun q => q.tag = .H1 && q.inp.length = C.P.tau * (2 * C.P.lam)) G H) x = outer pk H x := fun x H G => by
    unfold outer
    rw [coms_mix pk fun q h => by simp at h; exact h.1]
    refine congrArg (fun l => (⟨.H1, bitsL l⟩ : Query)) (List.map_congr_left fun l hl => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := hP.com_ne i (List.mem_range.1 hi)
    rw [mixT, ite_eq_right]
    simp only [bitsL_length, List.length_map, List.length_range, decide_true, Bool.true_and, decide_eq_true_eq]
    rwa [Nat.mul_comm, Nat.mul_comm C.P.tau]
  have h4 := collideT (L := L) (Z := (outer pk · x)) (Z' := (outer pk · y)) (fun H => ⟨hL _ (by rw [len]; omega), by simp [len]; rfl, bo x H⟩)
    (bo y) (n := 2 * C.P.lam) (by unfold Params.M; omega) H0
  have bi : ∀ x H G, inner pk (mixT (·.tag = .H1) G H) x = inner pk H x := fun x H G => by
    unfold inner; rw [coms_mix pk fun q h => by simpa using h]
  have h5 := collideT (L := L) (Z := (inner pk · x)) (Z' := (inner pk · y)) (fun H => ⟨hL _ (by
      obtain ⟨_, -, e, -⟩ := coms_cons pk hP H x
      simp only [inner, bitsL_length, e]; omega), rfl, bi x H⟩) (bi y) (n := 2 * C.P.lam) (by unfold Params.M; omega) H0
  have h6 : Es L (fun H => ind (outer pk H x = outer pk H y)) H0 ≤
      Es L (fun H => ind ((H (inner pk H x)).setWidth (2 * C.P.lam) = (H (inner pk H y)).setWidth _)) H0 :=
    Es_mono fun H => ind_mono fun e => by
      obtain ⟨_, a, -⟩ := coms_cons pk hP H x
      obtain ⟨_, b, -⟩ := coms_cons pk hP H y
      have e := (Query.mk.inj e).2
      rw [a, b, List.map_cons, List.map_cons, bitsL_cons, bitsL_cons] at e
      exact (toBits_append_inj e).1
  have h21 : Es L (fun H => ind (z2Of H pk (preV H k pk x).pub = z2Of H pk (preV H k pk y).pub)) H0 ≤ _ :=
    Rat.le_trans (Es_mono fun H => ind_mono fun h => (z2_inj (Query.mk.inj h).2).1) h1
  simp only [← c2] at h2
  have u := inv_pow_le (a := 3 * C.P.lam + 64) (b := 8 * C.P.lam + 64) (by omega)
  by_cases e : x.2 = y.2
  · have h7 : Es L (fun H => ind (inner pk H x = inner pk H y)) H0 ≤ Es L (fun H =>
        ind (firstLeaf C (ivV H x.2 (lblV H pk)) (C.uhV H (ivV H x.2 (lblV H pk))) x.1 =
          firstLeaf C (ivV H x.2 (lblV H pk)) (C.uhV H (ivV H x.2 (lblV H pk))) y.1)) H0 := Es_mono fun H => ind_mono fun h => by
      obtain ⟨_, -, -, _, a⟩ := coms_cons pk hP H x
      obtain ⟨_, -, -, _, b⟩ := coms_cons pk hP H y
      have h := (Query.mk.inj h).2
      rw [a, b, bitsL_cons, bitsL_cons, ← e] at h
      exact (toBits_append_inj h).1
    rw [ind_true e, Rat.one_mul] at h3 ⊢
    have ar : ∀ {a b c d e f g h u v w : Rat}, a ≤ b + u → b ≤ c + v → v ≤ u → c ≤ d → d ≤ e + w → e ≤ f → f ≤ g + w → g ≤ h →
        a ≤ h + 2 * w + 2 * u := by clear h1 h2 h3 h4 h5 h6 h7 h21 u b1 b2 c2 bo bi len; grind
    exact ar h2 h21 u h3 h4 h6 h5 h7
  · rw [ind_false e, Rat.zero_mul] at h3 ⊢
    have ar : ∀ {a b c u v : Rat}, a ≤ b + u → b ≤ c + v → v ≤ u → c ≤ 0 → a ≤ 0 + 2 * u := by
      clear h1 h2 h3 h4 h5 h6 h21 u b1 b2 c2 bo bi len; grind
    exact ar h2 h21 u h3

theorem clash_eq : leafClash C = avg fun iv => avg fun uh => avg fun r => avg fun r' =>
    ind (firstLeaf C iv uh r = firstLeaf C iv uh r') := by
  simp only [leafClash, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_pure, beq_iff_eq]

end Leaf
open Leaf

variable (k : C.Key) (pk : PK C.P)

theorem leafClash_range : 1 / 2 ^ C.P.lam ≤ leafClash C ∧ leafClash C ≤ 1 := by
  rw [clash_eq]
  refine ⟨?_, avg_le fun _ => avg_le fun _ => avg_le fun _ => avg_le fun _ => ind_le_one _⟩
  rw [← avg_const (α := BitVec 128) (1 / _)]; refine avg_mono fun iv => ?_
  rw [← avg_const (α := BitVec (3 * C.P.lam)) (1 / _)]; refine avg_mono fun uh => ?_
  rw [← avg_const (α := C.Key) (1 / _)]; refine avg_mono fun r => ?_
  have := avg_ind_eq r
  rw [card_bitVec, Rat.natCast_pow] at this
  exact Rat.le_trans (Std.le_of_eq this.symm) (avg_mono fun r' => ind_mono fun e => by rw [e])

theorem blockClash_le (hP : Ctx.ParamsOK C.P) : blockClash k pk ≤ 2 * leafClash C / 2 ^ 128 := by
  rw [blockClash, ← probQROM_ofProg]
  obtain ⟨L, -, hL, w, -⟩ := exists_list (QProg.ofProg (d := 1) (m := C.P.M) ((C.freshPresig k pk).bind fun p =>
    (C.freshPresig k pk).bind fun p' => .pure (p.pub.ch2 == p'.pub.ch2))) (QProg.pure (d := 1) ())
    (C.z1Len + C.z2Len + C.P.N 0 * C.P.ncom + C.P.tau * (2 * C.P.lam))
  rw [probQROM_eq w]
  simp only [run_ofProg, ev_bind, ev_fresh, ev_pure, b2r_eq, beq_iff_eq, show qnorm (qinit 1) = 1 by decide +kernel, Rat.mul_one, E0, Es_avg]
  refine Rat.le_trans (avg_mono fun x => avg_mono fun y => pair_le pk hP hL k x y _) ?_
  have em : C.P.em = true → ∀ iv uh r, firstLeaf C iv uh r = firstLeaf C iv 0 r := fun e iv uh r => by
    simp only [firstLeaf, leafCommit, e, ite_true]
  simp only [fun p r r' => leaf_avg pk (hL.mono (by unfold z1Len; omega)) hP.lam_ge p (fun iv uh => ind (firstLeaf C iv uh r = firstLeaf C iv uh r'))
    fun e iv uh => by rw [em e iv uh, em e iv uh]]
  have p : ∀ v : BitVec 128, avg (fun w => ind (v = w)) = 1 / 2 ^ 128 := fun v => by
    have := avg_ind_eq v
    rw [card_bitVec, Rat.natCast_pow] at this
    exact (avg_congr fun w => ind_congr eq_comm).trans this
  simp only [avg_prod, avg_add, avg_const, avg_mul_right, p, avg_mul_left]
  have e : (avg fun r => avg fun r' => avg fun iv => avg fun uh => ind (firstLeaf C iv uh r = firstLeaf C iv uh r')) = leafClash C := by
    rw [clash_eq]
    simp only [avg_comm (α := C.Key) (β := BitVec 128), avg_comm (α := C.Key) (β := BitVec (3 * C.P.lam))]
  rw [e]
  have l := hP.lam_ge
  have a := inv_pow_add C.P.lam 2
  have b := inv_pow_le (a := C.P.lam + 2) (b := 2 * C.P.lam) (by omega)
  have c := inv_pow_le (a := C.P.lam + 2 + 128) (b := 3 * C.P.lam + 64) (by omega)
  have d := inv_pow_add (C.P.lam + 2) 128
  have g := (leafClash_range (C := C)).1
  have ar : ∀ {x u v w y z : Rat}, 2 ^ 2 * v = u → w ≤ v → y ≤ z → 2 ^ 128 * z = v → u ≤ x →
      1 / 2 ^ 128 * (x + 2 * w) + 2 * y ≤ 2 * x / 2 ^ 128 := by clear a b c d g e p em w hL; grind
  exact ar a b c d g

end Faest.Quantum.Sign
