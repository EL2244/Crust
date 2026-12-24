import Moulin.Proof.Chain.OneKey
import MoulinHelped.Proof.Simulation.ShapeLin
import MoulinHelped.Witness.NonzeroKey.Plan
import MoulinHelped.Witness.Runs.RestCoin
import MoulinHelped.Witness.Runs.RestKey
open _root_.Common Moulin.Engine Moulin.Proof.OneKey MoulinMajority MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s : Pair}

def tritFor (s : Pair) (j : ℕ) : Fin 3 := let d := (flat s (j / 2) + 4).toNat; .ofNat 3 (if j % 2 = 0 then d / 3 else d % 3)
def sgKey (s : Pair) (n : ℕ) : Moulin.Fp :=
  if n < 30984 then (if n < 30720 ∧ n % 20 = 19 then sqrtLow 1 else -sqrtLow 1) else omega ^ (tritFor s (n - 30984) - 1).val * 1
def qm₁ : Moulin.Proof.Quotient := fun _ => ⟨2 ^ 19, by norm_num⟩

theorem sgKey_ne (n : ℕ) : sgKey s n ≠ 0 := by
  have o : omega ≠ 0 := fun h => by have := omega_cube; rw [h] at this; simp at this
  unfold sgKey
  split_ifs
  exacts [coin_root_ne, neg_ne_zero.2 coin_root_ne, mul_ne_zero (pow_ne_zero _ o) one_ne_zero]
theorem flat_four (hs : InRange s) (n : ℕ) : |flat s n| ≤ 4 := by
  simp only [flat, nth_eq]
  split_ifs
  exacts [size_le.1 hs.1 _, size_le.1 hs.2 _, by norm_num]

attribute [local irreducible] keygenProgram Num.less keyTest in
theorem program_sure_key (t : Task G) (ρ : ℕ) (htm : t = .keygen ρ) (o : Party G → PartyState G)
    (hsg : ∀ n < 36616, seen (Find.totals t o) n = sgKey s n) : ProgramSure t o := by
  intro r hr
  have e : Task.plan t = ⟨30984, 6151, 13171, 2741, 44305, 5665, fun e _ => keygenProgram t.row (cell true) e⟩ := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [e]
  show Find.Sure _ ((Task.plan t).program _ _)
  rw [e]
  refine Find.sure_of_sureW (making_sure' t.row _ (fun c hc j hj => ?_) fun j hj => ?_)
  · have hn2 : 30720 + 44 * c + j < 30984 := by omega
    have h := hsg (30720 + 44 * c + j) (by omega)
    rw [seen_sign _ hn2, sgKey, if_pos hn2, if_neg (by omega)] at h
    rw [read_bit, read_smul]
    show (2 : Moulin.Fp)⁻¹ * (1 + (sqrtLow (r.sum _).1)⁻¹ * Find.totals t o false _) = 0
    rw [(hr _ (by rw [hsig]; exact hn2)).1, h, sign_neg_root]
    ring
  · have h := hsg (30984 + j) (by omega)
    rw [seen_cube] at h
    rw [h]; exact sgKey_ne _

section
variable {y : Vals} {v : Dealt} (hv : ∀ n < 36616, seen v n = sgKey s n)
include hv
theorem qmNat_key (hy : ∀ n < 30984, (y n).1 = v false n ^ 2) {c : ℕ} (hc : c < 1536) : qmNat y v c = 2 ^ 19 := by
  have b (j : ℕ) (hj : j < 20) : bitNat y v (20 * c + j) = if j = 19 then 1 else 0 := by
    have hn : 20 * c + j < 30984 := by omega
    have h := hv (20 * c + j) (by omega)
    rw [seen_sign _ hn, sgKey, if_pos hn] at h
    have e : makeSignAt y v (20 * c + j) = (sqrtLow (y (20 * c + j)).1)⁻¹ * v false (20 * c + j) := rfl
    rw [bitNat, e, hy _ hn, h]
    by_cases k : j = 19
    · rw [if_pos (show 20 * c + j < 30720 ∧ (20 * c + j) % 20 = 19 by omega), sq, coin_root_sq, inv_mul_cancel₀ coin_root_ne,
        if_pos rfl, if_pos k]
    · rw [if_neg (show ¬ (20 * c + j < 30720 ∧ (20 * c + j) % 20 = 19) by omega), sign_neg_root, if_neg neg_one_ne_one, if_neg k]
  rw [qmNat, sum_eq_single 19 (fun j hj k => by rw [b j (mem_range.1 hj), if_neg k, mul_zero]) (by simp), b 19 (by norm_num)]
  rfl
theorem keyAt_key (hs : InRange s) : keyAt y v = s := by
  have h (j : ℕ) (hj : j < 5632) : digit3 (v true (33 + j)) = tritFor s j := by
    have := hv (30984 + j) (by omega)
    rw [seen_cube, sgKey, if_neg (by omega), Nat.add_sub_cancel_left] at this
    rw [this, digit3_move one_ne_zero, digit3_one, add_sub_cancel]
  have d (i : ℕ) (hi : i < 2816) : ((digit9 v i).val : ℤ) - 4 = flat s i := by
    have := abs_le.1 (flat_four hs i)
    simp only [digit9, h _ (show 2 * i < 5632 by omega), h _ (show 2 * i + 1 < 5632 by omega), tritFor,
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      show ¬ (2 * i + 1) % 2 = 0 by omega, if_true, if_false, Fin.val_ofNat]
    omega
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := i.2
    exact (d i (by omega)).trans (by rw [flat, if_pos (by omega), nth_fin])
  · have := i.2
    exact (d (1280 + i) (by omega)).trans (by rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin])
end

structure KeyKeep (t : Task G) (own : Party G → OutputShares) (s : Pair) : Prop where
  key : OnCurve t (fun i => own i .key) fun c => ∀ k, (c k).1 = (keyAndGram t.row s k).1
  qm : OnCurve t (fun i => own i .quotient) fun c => ∀ k : Fin (6 * 256), (c k).1 = ((qm₁ k).val : Moulin.Fp)
  bits : OnCurve t (fun i => own i .testBits) fun c => (c 0).1 = 1 ∧ (c 1).1 = 1
  om : OnCurve t (fun i => own i .seedCoin) fun _ => True
  mb : OnCurve t (fun i => own i .tieMask) fun _ => True
  guard : OnCurve t (fun i => own i .macKeys) fun _ => True
  test : OnCurve t (fun i => own i .tagTest) fun _ => True
  pad : ∑ j ∈ t.dealers.toFinset, own j .pad = 0
  wide : ∀ j ∈ t.parties, own j .wideMask = 0

attribute [local irreducible] keygenProgram in
theorem key_out {t : Task G} {ρ : ℕ} {o : Party G → PartyState G} {l : List (Broadcast G)} {i : Party G} {κ : PrepResult G} {pad : Party G → Vals}
    {own : Party G → OutputShares} (hG : G.Ok) (htm : t = .keygen ρ) (ht : t.Ok) (hA : Find.Agree t o) (hR : Find.Replies t o l)
    (hd : after t i l = .done κ) (hs : InRange s) (hb' : bits t.row s = (true, true))
    (hsg : ∀ n < 36616, seen (Find.totals t o) n = sgKey s n) (hpad : ∑ j ∈ t.dealers.toFinset, pad j = 0)
    (hown : ∀ j ∈ t.parties, own j = κ.out j (o j) + Pi.single .pad (pad j)) : KeyKeep t own s := by
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have e : Task.plan t = ⟨30984, 6151, 13171, 2741, 44305, 5665, fun e _ => keygenProgram t.row (cell true) e⟩ := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [e]
  have hrun : ∀ a b, t.plan.program a b = keygenProgram t.row (cell true) a := fun a b => by rw [e]
  obtain ⟨r₂, out, -, rfl, hsq, hb, hgives, hsem⟩ := pass_sem planned hG ht hn hA hR hd
  rw [hsig] at hsq
  rw [hrun] at hgives hsem
  have hy : ∀ n < 30984, (r₂.sum n).1 = Find.totals t o false n ^ 2 := fun n hn => (hsq n hn).1
  have hroot : Rooted r₂.sum (Find.totals t o) := fun n hn =>
    ⟨by rw [hy n hn]; exact pow_ne_zero 2 (hsq n hn).2, by rw [hy n hn, sq]⟩
  obtain ⟨ys, P, hP, -, hval⟩ := hsem _ (semMake (G.params t.committee) r₂.sum (Find.totals t o))
  have hval := (hval hroot).2 hP
  obtain ⟨hw, hp⟩ := hgives _ (making_bare _ _ _)
  have hf : ∀ x, x ≠ Output.pad → ∀ j ∈ t.parties, own j x = (t.plan.ended t out r₂).out j (o j) x := fun x hx j hj => by
    rw [hown j hj, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
  have hc := ended_on_curve hG ht hn hA r₂ hb
  have hkey : keyAt r₂.sum (Find.totals t o) = s := keyAt_key hsg hs
  refine ⟨(hc .key).of (hf _ (by intro h; cases h)) fun c h k => ?_, (hc .quotient).of (hf _ (by intro h; cases h)) fun c h k => ?_,
    (hc .testBits).of (hf _ (by intro h; cases h)) fun c h => ?_, (hc .seedCoin).of (hf _ (by intro h; cases h)) fun _ _ => trivial,
    (hc .tieMask).of (hf _ (by intro h; cases h)) fun _ _ => trivial, (hc .macKeys).of (hf _ (by intro h; cases h)) fun _ _ => trivial,
    (hc .tagTest).of (hf _ (by intro h; cases h)) fun _ _ => trivial, ?_, fun j hj => ?_⟩
  · rw [h, hval]
    show (MoulinMajority.cut (2944, 0) (keyAndGram t.row (keyAt _ _)) k).1 = _
    rw [hkey, cut_fst, plain_fst]
    split_ifs <;> rfl
  · rw [h, hval]
    show nth (fun c : Fin 1536 => ((qmNat _ _ c : ℕ) : Moulin.Fp)) k = _
    rw [nth_eq, dif_pos (show k.val < 1536 from k.2)]
    exact congrArg (Nat.cast : ℕ → Moulin.Fp) (qmNat_key hsg hy k.2)
  · rw [h, h, hval, hval]
    simp only [withSpare, idealVal, hkey, show bits (G.params t.committee).row s = (true, true) from hb']
    exact ⟨by simp [nth], by simp [nth]⟩
  · rw [← hpad]
    refine sum_congr rfl fun j hj => ?_
    rw [hown j (dealers_subset t hj), Pi.add_apply, Pi.single_eq_same]
    have h0 : (t.plan.ended t out r₂).out j (o j) .pad = 0 := funext fun k => by
      show (t.plan.eval t j (o j) (out.shared .pad k), (0 : Fq)) = 0
      rw [hp]; rfl
    rw [h0, zero_add]
  · rw [hf _ (by intro h; cases h) j hj]
    funext k
    show (t.plan.eval t j (o j) (out.shared .wideMask k), (0 : Fq)) = 0
    rw [hw]; rfl

theorem small_cast {x : ℤ} (h : |x| ≤ 10 ^ 6) : ((x : Moulin.Fp)).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := abs_le.1 h; constructor <;> simp only [Moulin.P] <;> push_cast <;> omega⟩
theorem tie_short (w : Weights) (mv B : Vals) (short : ∀ k < 1280, |(mv k).1.valMinAbs| ≤ 4) {S : Vals}
    (hS : S = MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • mv)) (l : Fin 21) : let y := cat (2, 0) B (rowsOn w mv)
    ((((y (2 + l)).1 - (S (1280 + l)).1).valMinAbs - weigh w (fun k => (S k).1.valMinAbs) l : ℤ) : Fq) = (y l).2 + (rowsOn w S l).2 := by
  have hl := l.2
  have S1 (k) (hk : k < 1301) : (S k).1 = (mv k).1 := by simp [hS, MoulinMajority.cut, hk]
  have S2 (k) (hk : k < 1301) : (S k).2 = -(mv k).2 := by simp [hS, MoulinMajority.cut, hk]
  have dq (k : Fin (5 * 256)) : (S k).1.valMinAbs = (mv k).1.valMinAbs := by rw [S1 k (by have := k.2; omega)]
  have gs (i : Fin (5 * 256)) : |((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs| ≤ 512 := by
    have h1 := short i i.2
    have h2 : |((w l i).val - 128 : ℤ)| ≤ 128 := by have := (w l i).2; rw [abs_le]; omega
    rw [abs_mul]; nlinarith [abs_nonneg ((w l i).val - 128 : ℤ), abs_nonneg (mv i).1.valMinAbs]
  have sum : |∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs| ≤ 655360 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => gs i).trans (by simp))
  have row (v : Vals) : rowsOn w v l = ∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) • v i + v (1280 + l) := by
    have e : Fin.ofNat 21 l.val = l := Fin.ext (Nat.mod_eq_of_lt hl)
    simp only [rowsOn, MoulinMajority.cut, hl, if_true, e]
  have row1 (v : Vals) : (rowsOn w v l).1 = ∑ i : Fin (5 * 256), (((w l i).val - 128 : ℤ) : Moulin.Fp) * (v i).1 + (v (1280 + l)).1 := by
    rw [row, Prod.fst_add, Prod.fst_sum]; simp only [Prod.smul_fst]; simp only [zsmul_eq_mul]
  have row2 (v : Vals) : (rowsOn w v l).2 = ∑ i : Fin (5 * 256), (((w l i).val - 128 : ℤ) : Fq) * (v i).2 + (v (1280 + l)).2 := by
    rw [row, Prod.snd_add, Prod.snd_sum]; simp only [Prod.smul_snd]; simp only [zsmul_eq_mul]
  intro y
  have y1 : (y (2 + l)).1 - (S (1280 + l)).1 = ((∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs : ℤ) : Moulin.Fp) := by
    rw [show (y (2 + l)).1 = (rowsOn w mv l).1 by simp [y, cat, show ¬ 2 + l.val < 2 by omega], row1, S1 _ (by omega)]
    push_cast [ZMod.coe_valMinAbs]; ring
  rw [y1, small_cast (sum.trans (by norm_num)), weigh, show (y l).2 = (rowsOn w mv l).2 by simp [y, cat], row2, row2]
  have s2 (i : Fin (5 * 256)) : (S i).2 = -(mv i).2 := S2 i (by have := i.2; omega)
  simp only [dq, s2, S2 _ (show 1280 + l.val < 1301 by omega), mul_neg, sum_neg_distrib, sub_self, Int.cast_zero]
  ring
theorem tz_value (A : Mat) {r : Row} {o : OutputShares} (hk : ∀ k, (o .key k).1 = (keyAndGram r s k).1)
    (hq : ∀ k : Fin (6 * 256), (o .quotient k).1 = ((qm₁ k).val : Moulin.Fp)) (c : Fin (6 * 256)) : (publicVectorShares A o c).1 = opened A s qm₁ c := by
  have h1 (i : Fin (5 * 256)) : (o .key i).1 = (s.1 i : Moulin.Fp) := by
    have := i.2
    rw [hk, plain_fst, if_pos (by omega), if_pos (by omega), flat, if_pos (by omega), nth_fin]
  have h2 (i : Fin (6 * 256)) : (o .key (1280 + i)).1 = (s.2 i : Moulin.Fp) := by
    have := i.2
    rw [hk, plain_fst, if_pos (by omega), if_pos (by omega), flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
  simp only [publicVectorShares, ofP, both, h1, h2, hq, opened, nth_fin]
  simp [ringMul, apply_ite (Int.cast : ℤ → Moulin.Fp)]
theorem opened_lt (A : Mat) (hs : InRange s) (c : Fin (6 * 256)) : (opened A s qm₁ c).val < 2 ^ 20 * q := by
  have e : ((opened A s qm₁ c).val : ℤ) = (OneKey.wide A s c + q * (qm₁ c).val) % Moulin.P := ZMod.val_intCast _
  have := abs_le.1 (wide_le A hs c)
  have h : ((opened A s qm₁ c).val : ℤ) < 2 ^ 20 * q := by
    rw [show (qm₁ c).val = 2 ^ 19 from rfl] at e
    push_cast at *
    omega
  exact_mod_cast h
def keyAnd (a b : Vals) : OutputShares := fun | .key => a | .quotient => b | _ => 0

variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)
open MoulinHelped.Fast.Witness in
theorem tag_passes (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hz : KeyKeep t own s) {c1 c3 : ℕ → Vals}
    {oa : Party G → ℕ → Vals} (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (ha : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 i).2 = some (oa i))
    (h3 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3)
    (hreq : ∀ i, KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 i).1) :
    ∃ c4 c5 c6 c7, ∀ j, TagFits g t S own D₀ j c4 c5 c6 c7 := by
  have hte : t.testers = t.parties := if_pos hn
  have hdg := degree_true t ht hn
  obtain ⟨K, hK, -⟩ := hz.key
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  obtain ⟨Gd, hGd, -⟩ := hz.guard
  obtain ⟨Ts, hTs, -⟩ := hz.test
  set C := tagCurve K Mb Gd Ts
  have hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i)) := fun i hi => same_curve (hK i hi) (hMb i hi) (hGd i hi) (hTs i hi)
  have hwalk (n : ℕ) (i : Party G) : lq g t S own (keyQ t D₀) n i =
      (walkLog g (keyQ t D₀ i) ((List.range n).map fun m => heardAt g t S own (keyQ t D₀) m i)).2 := by
    show (lateAt g t S own (keyQ t D₀) n i).2 = _; rw [lateAt_walk]
  have e0 (i j : Party G) : heardAt g t S own (keyQ t D₀) 0 i = heardAt g t S own (keyQ t D₀) 0 j :=
    heard_same g t S own _ 0 (not_spread_key g t S own D₀ 0 rfl) i j
  obtain ⟨i₀⟩ : Nonempty (Party G) := ⟨(ht.2.1.choose)⟩
  set R := (heardAt g t S own (keyQ t D₀) 0 i₀).1.sum
  have hR (i : Party G) : (heardAt g t S own (keyQ t D₀) 0 i).1.sum = R := by rw [e0 i i₀]
  have hts : skip (1301, 1301) R = tagRelations (C 0) := tag_sum g t S own D₀ hG ht hn hk hC hz.pad i₀
  have l4 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 4 j).2 i = entryCoin 6 (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 4 (fun i o => if i ∈ t.testers then entryCoin 6 o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi])
    rw [hwalk]; exact walk_four_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i)
  obtain ⟨c4, hf4, hv4⟩ := fit_aff t own hG ht hC (lin_entryCoin 6).aff (fun _ _ h => entryCoin_same h 6) (l4 i₀)
  have h4 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 4 j).2 = some c4 := by
    rw [hte, hdg, ← hf4]; exact fit_congr _ _ _ (fun i hi => (l4 j i hi).trans (l4 i₀ i hi).symm)
  have l5 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 5 j).2 i = entryKey (keyTagged R) 0 (MoulinMajority.wide (c4 0)) (own i) :=
    fun i hi => by
      refine (heard_of_fly g t D₀ S own 5 (fun i o => if i ∈ t.testers then
        entryKey (keyTagged (heardAt g t S own (keyQ t D₀) 0 i).1.sum) 0 (MoulinMajority.wide (c4 0)) o else 0) (fun i => ?_) j i hi).trans
        (by rw [hte, if_pos hi, hR])
      rw [hwalk]; exact walk_five_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ (h4 i)
  obtain ⟨c5, hf5, hv5⟩ := fit_aff t own hG ht hC (aff_entryKey (aff_keyTagged R) ⟨Lin.zero', fun _ => by simp⟩)
    (fun _ _ h => entryKey_same h R _) (l5 i₀)
  have h5 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 5 j).2 = some c5 := by
    rw [hte, hdg, ← hf5]; exact fit_congr _ _ _ (fun i hi => (l5 j i hi).trans (l5 i₀ i hi).symm)
  set s := skip (4253, 2597) R
  have l6 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 6 j).2 i =
      entryGap (keyTagged R) s (MoulinMajority.wide (c4 0)) (c5 0) (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 6 (fun i o => if i ∈ t.testers then entryGap (keyTagged (heardAt g t S own (keyQ t D₀) 0 i).1.sum)
      (skip (4253, 2597) (heardAt g t S own (keyQ t D₀) 0 i).1.sum) (MoulinMajority.wide (c4 0)) (c5 0) o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi, hR])
    rw [hwalk]; exact walk_six_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ _ (h4 i) (h5 i)
  obtain ⟨c6, hf6, hv6⟩ := fit_aff t own hG ht hC (aff_entryGap (aff_keyTagged R) s (c5 0))
    (fun _ _ h => entryGap_same h R s (c5 0) _) (l6 i₀)
  have h6 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 6 j).2 = some c6 := by
    rw [hte, hdg, ← hf6]; exact fit_congr _ _ _ (fun i hi => (l6 j i hi).trans (l6 i₀ i hi).symm)
  have htrue : TrueTags (keyTagged R (C 0)) := by
    have := (keyTagged_parts R (C 0)).2.2
    rw [hts, sub_self, show MoulinMajority.cut (2952, 1296) (0 : Vals) = 0 from map_zero (cutL _), neg_zero] at this
    exact this
  have hs : s = triples (C 0) := by
    rw [show s = skip (2952, 1296) (skip (1301, 1301) R) by rw [skip_skip]; rfl, hts, tagRelations, skip_cat]
  have hy : MoulinMajority.wide (c6 0) = 0 - element (C 0 .tagTest) 4 := by
    rw [hv6, entryGap_true (keyTagged R) s (C 0) (by rw [hv5]; exact entryKey_zero _ _ _)
      (by rw [hv5]; exact entryKey_one _ _ _), htrue.gap, hs, sub_self]
    ring
  have l7 (j : Party G) : ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 7 j).2 i = entryTest s (MoulinMajority.wide (c6 0)) (own i) := fun i hi => by
    refine (heard_of_fly g t D₀ S own 7 (fun i o => if i ∈ t.testers then
      entryTest (skip (4253, 2597) (heardAt g t S own (keyQ t D₀) 0 i).1.sum) (MoulinMajority.wide (c6 0)) o else 0) (fun i => ?_) j i hi).trans
      (by rw [hte, if_pos hi, hR])
    rw [hwalk]; exact walk_seven_list g t D₀ i _ _ _ _ (h1 i) (ha i) (h3 i) (hreq i) _ _ _ (h4 i) (h5 i) (h6 i)
  obtain ⟨c7, hf7, hv7⟩ := fit_aff t own hG ht hC (aff_entryTest s (MoulinMajority.wide (c6 0))) (fun _ _ h => entryTest_same h s _) (l7 i₀)
  have h7 (j : Party G) : fit G.point t.testers (t.degree true) (heardAt g t S own (keyQ t D₀) 7 j).2 = some c7 := by
    rw [hte, hdg, ← hf7]; exact fit_congr _ _ _ (fun i hi => (l7 j i hi).trans (l7 i₀ i hi).symm)
  refine ⟨c4, c5, c6, c7, fun j => ⟨h4 j, h5 j, h6 j, h7 j, ?_⟩⟩
  rw [hv7, hy, entryTest_true s (C 0) 0, hs, sub_self, mul_zero, zero_add]
theorem key_lists (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hS : S.Nonempty) (hs : InRange s) (hz : KeyKeep t own s) :
    ∃ c1 c3 c4 c5 c6 c7 : ℕ → Vals, (∀ j, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 j).2 = some c1 ∧
      (∃ oa, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 j).2 = some oa) ∧
      fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 j).2 = some c3 ∧ KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 j).1 ∧
      TagFits g t S own D₀ j c4 c5 c6 c7) ∧
      (fun c : Fin (6 * 256) => (MoulinMajority.cut (1536, 0) (fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) c).1) =
        opened (g (Ora.a (rhoOf fun l => (c1 0 l).1))) s qm₁ := by
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Qc, hQ, hQ0⟩ := hz.qm
  obtain ⟨Bc, hB, hB0⟩ := hz.bits
  obtain ⟨Om, hOm, -⟩ := hz.om
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  beta_reduce at hK hQ hB hOm hMb
  obtain ⟨i₀, -⟩ := ht.2.1
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := ((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 ha
  have h128 : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hcard : t.f + 1 ≤ #t.parties := by
    have := card_le_card (dealers_subset t)
    rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_gt hG ht; omega
  obtain ⟨c1, hc1⟩ := fit_one_curve g t S own D₀ ⟨Om, hOm⟩ i₀
  have h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1 := fun i => by
    rw [heard_same g t S own _ 1 (not_spread_key g t S own D₀ 1 rfl) i i₀]; exact hc1
  obtain ⟨A, hA⟩ : ∃ A, A = g (Ora.a (rhoOf fun l => (c1 0 l).1)) := ⟨_, rfl⟩
  obtain ⟨X, hX, hX0⟩ : ∃ X : ℕ → Vals, (∀ i ∈ t.parties, publicVectorShares A (own i) = curve t.f X (G.point i)) ∧
      ∀ c : Fin (6 * 256), (X 0 c).1 = opened A s qm₁ c := by
    refine ⟨fun m => publicVectorShares A (keyAnd (K m) (Qc m)), fun i hi => ?_, tz_value A hK0 hQ0⟩
    refine Eq.trans ?_ (map_curve ((lin_tzPoints A).mk' _) t.f (fun m => keyAnd (K m) (Qc m)) (G.point i))
    have e1 : curve t.f (fun m => keyAnd (K m) (Qc m)) (G.point i) .key = own i .key := by
      rw [hK i hi]; simp [curve, Finset.sum_apply, keyAnd]
    have e2 : curve t.f (fun m => keyAnd (K m) (Qc m)) (G.point i) .quotient = own i .quotient := by
      rw [hQ i hi]; simp [curve, Finset.sum_apply, keyAnd]
    simp only [IsLinearMap.mk'_apply, publicVectorShares, e1, e2]
  have h2 : ∀ j, ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 2 j).2 i =
      curve t.f (fun m => codeword t.f (MoulinMajority.cut (1536, 0) (X m)) (G.point j)) (G.point i) := fun j i hi => by
    rw [heard_two_of g t S own D₀ hS h1 j i, ← hA, hX i hi, symbols_curve]
  choose oa hoa using fun j => fit_of_curve (h2 j)
  have hY : ∀ i, oa i 0 = codeword t.f (MoulinMajority.cut (1536, 0) (X 0)) (G.point i) := fun i =>
    fit_unique hinj h128 hcard (hoa i) (h2 i) 0 (Nat.zero_le _)
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  obtain ⟨c3, hc3⟩ := fit_three_curve g t D₀ S own h1 hoa (fun i _ => (hY i).trans (symbols_eq _ _ _)) hB hK hMb i₀
  have h3 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3 := fun i => by
    rw [heard_same g t S own _ 3 (not_spread_key g t S own D₀ 3 rfl) i i₀]; exact hc3
  obtain ⟨hTz, hy⟩ := spread_list hinj h128 hc3 subset_rfl hcard (1536, 0) (MoulinMajority.cut (1536, 0) (X 0))
    (fun m => cat (2, 0) (Bc m) (rowsOn (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedL (K m, Mb m))))
    fun i hi => by
      rw [heard_three g t D₀ S own h1 hoa i₀ i hi, hY i, hB i hi, hM i hi, rowsOn_eq, map_curve (rowsRawL _),
        map_curve (cutL _), cat_curve]
      rfl
  have hTz' : (MoulinMajority.cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) = MoulinMajority.cut (1536, 0) (MoulinMajority.cut (1536, 0) (X 0)) := hTz
  have val (c : ℕ) (hc : c < 1536) : (MoulinMajority.cut (1536, 0) (MoulinMajority.cut (1536, 0) (X 0)) c).1 = opened A s qm₁ ⟨c, hc⟩ := by
    rw [cut_fst, if_pos hc, cut_fst, if_pos hc]; exact hX0 ⟨c, hc⟩
  have hreq : ∀ j, KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 j).1 := fun j => by
    rw [keyReq_congr g t D₀ (r0' := { (heardAt g t S own (keyQ t D₀) 0 j).1 with
      sum := MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • movedL (K 0, Mb 0)) }) (by
        rw [sum_moved g t S own D₀ hG ht hM hz.pad hz.wide j]
        show _ = MoulinMajority.cut (1301, 1301) (MoulinMajority.cut (1301, 1301) _); rw [cut_cut]; rfl)]
    simp only [KeyReq, hTz']
    dsimp only at hy
    rw [hy]
    refine ⟨⟨hB0.1, hB0.2, fun c hc => ?_⟩, tie_short _ _ _ (fun k hk => ?_) rfl⟩
    · rw [val c hc]; exact opened_lt A hs _
    · have e : (movedL (K 0, Mb 0) k).1 = ((flat s k : ℤ) : Moulin.Fp) := by
        show (cat (1280, 0) (K 0) (Mb 0) k).1 = _
        rw [cat, if_pos hk, hK0, plain_fst, if_pos (by omega), if_pos (by omega)]
      rw [e, small_cast ((flat_four hs k).trans (by norm_num))]; exact flat_four hs k
  obtain ⟨c4, c5, c6, c7, htag⟩ := tag_passes g t S own D₀ hG ht hn hk hz h1 hoa h3 hreq
  exact ⟨c1, c3, c4, c5, c6, c7, fun j => ⟨h1 j, ⟨oa j, hoa j⟩, h3 j, hreq j, htag j⟩, funext fun c => by rw [hTz', ← hA]; exact val c c.2⟩

theorem key_stored (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hS : S.Nonempty) (hs : InRange s) (hz : KeyKeep t own s) :
    (∀ n < 9, ∀ j, lq g t S own (keyQ t D₀) n j ≠ .fail) ∧ ∃ key : KeyInfo, key.committee = t.committee ∧
      Common.image (g (Ora.a key.rho)) s = key.t ∧ (∀ j, ∃ sh, Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) 8 j).1) ∧
      ∀ j, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) 9 j).1 := by
  obtain ⟨c1, c3, c4, c5, c6, c7, hgo, hTz⟩ := key_lists g t S own D₀ hG ht hn hk hS hs hz
  refine ⟨KeyGoes.nofail (show KeyGoes g t S own D₀ from ⟨c1, c3, c4, c5, c6, c7, hgo⟩), keyMade t c1 c3, rfl, ?_,
    fun j => ⟨keyTagged (heardAt g t S own (keyQ t D₀) 0 j).1.sum, ?_⟩, fun j => ?_⟩
  · obtain ⟨φ, main, -⟩ := opened_live (g (Ora.a (rhoOf fun l => (c1 0 l).1))) hs
    exact (main qm₁ (opened_lt _ hs)).1.symm.trans (congrArg reduced hTz.symm)
  all_goals
    obtain ⟨h1, ⟨oa, ha⟩, h3, hreq, h4, h5, h6, h7, hz⟩ := hgo j
    have hw := walk_eight g t D₀ j _ _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6 h7 hz
    rw [lateAt_walk]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
  · rw [hw.1]; exact List.mem_singleton_self _
  · rw [hw.2.2]; exact List.mem_singleton_self _

theorem key_shared (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (hs : InRange s) (hz : KeyKeep t own s) :
    ∃ c : ℕ → Vals, MoulinMajority.cut (2944, 1280) (c 0) = keyAndGram t.row s ∧ TrueTags (c 0) ∧
      ∀ j ∈ t.parties, shareOf (firstLate g t S own D₀) (own j) = curve t.f c (G.point j) := by
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  obtain ⟨Gd, hGd, -⟩ := hz.guard
  obtain ⟨Ts, hTs, -⟩ := hz.test
  beta_reduce at hK hMb hGd hTs
  obtain ⟨i₀, -⟩ := ht.2.1
  set C := tagCurve K Mb Gd Ts
  have hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i)) := fun i hi =>
    same_curve (hK i hi) (hMb i hi) (hGd i hi) (hTs i hi)
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  have hsum := sum_moved g t S own D₀ hG ht hM hz.pad hz.wide i₀
  have htag := tag_sum g t S own D₀ hG ht hn hk hC hz.pad i₀
  change MoulinMajority.cut (1301, 1301) (firstLate g t S own D₀).sum = _ at hsum
  change skip (1301, 1301) (firstLate g t S own D₀).sum = _ at htag
  generalize firstLate g t S own D₀ = r at hsum htag
  refine ⟨fun k => if k = 0 then keyTagged r.sum (C 0) else keyTaggedLin r.sum (C k), ?_, ?_, fun j hj => ?_⟩
  · simp only [if_true]
    rw [cut_keyTagged]
    funext k
    refine Prod.ext (by
      rw [cut_fst]; show (if k < 2944 then (K 0 k).1 else 0) = _
      rw [hK0, plain_fst]; split_ifs <;> rfl) ?_
    by_cases hk : k < 1280
    · have h2 : k < 1301 := by omega
      have e₀ : r.sum k = ((movedL (K 0, Mb 0) k).1, -(movedL (K 0, Mb 0) k).2) := by
        have := congrFun hsum k; simpa [MoulinMajority.cut, h2] using this
      have e : (r.sum k).1 = ((flat s k : ℤ) : Moulin.Fp) := by
        have : (K 0 k).1 = ((flat s k : ℤ) : Moulin.Fp) := by rw [hK0, plain_fst, if_pos (by omega), if_pos (by omega)]
        simp [e₀, movedL, cat, hk, this]
      have e2 : (r.sum k).2 = -(Mb 0 k).2 := by simp [e₀, movedL]
      simp only [MoulinMajority.cut, keyAndGram, hk, if_true, e, e2, small_cast ((flat_four hs k).trans (by norm_num)), show k < 2816 by omega, C,
        tagCurve]
      simp
    · simp [MoulinMajority.cut, keyAndGram, hk]
  · simp only [if_true]
    have := (keyTagged_parts r.sum (C 0)).2.2
    rw [htag, sub_self, show MoulinMajority.cut (2952, 1296) (0 : Vals) = 0 from map_zero (cutL _), neg_zero] at this
    exact this
  · rw [shareOf, keyTagged_same (hC j hj), (aff_keyTagged r.sum).curve]

theorem key_made : KeyMade := by
  intro g s hs hb
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts (sgKey s) sgKey_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_key t 0 htm _ hT
  have hold : mk0.parties = univ := trio_on_zero
  have hz : KeyKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) s := key_out (i := ⟨0, by decide⟩) (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hs hb hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hs hz
  obtain ⟨c, hc0, tags, hc⟩ := key_shared g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl hs hz
  exact ⟨T, δ, keyR, N, _, _, key, he, key_late_of' (fun _ => wide_zero _) hnf (fun j => ⟨8, by omega, hst j⟩)
    (fun j => ⟨9, le_rfl, hrep j⟩) hhome, hT0, c, hc0, tags, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
end MoulinHelped.Witness.Keyed
