import LedgerRules.WeightTables
/-! If all slices cancel, the test omOk holds. Both sides are read in the monoid algebra of (ℕ, ·) over GF(2). They have degree at most 1 in each of seven atoms and in two groups of atoms,
    so they agree if they agree at the points that the slices evaluate. -/
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
open TowerProofs LedgerRules.ChainCircuits.ChildWeights Finset MonoidAlgebra
open HiddenChild (srt)
open OmPolyForm (Po PA PR paired)
abbrev M := MonoidAlgebra (ZMod 2) ℕ
abbrev Val := ℕ → ℕ → M
theorem h2 (x : M) : x + x = 0 := by rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
noncomputable def AR {R} [CommRing R] (v : ℕ → ℕ → R) : Alg R := ⟨(· + ·), (· * ·), 0, 1, List.sum, fun s i e => v s i ^ e⟩
theorem look_eq {R} [CommRing R] (v w : ℕ → ℕ → R) (T) : (AR v).look w T = @OmTransport.prts _ (AR v).ops w 20 (srt T) := by
  have H : @OmTransport.Hom _ _ _ (AR v).ops ((AR v).tm w) := @OmTransport.Hom.mk _ _ _ (AR v).ops _ (fun _ _ => rfl) (fun a b c _ => by
    show (AR v).tm w ((a.zip b).foldr _ c) = (List.zipWith (· * ·) _ _).sum + _
    induction a generalizing b with
    | nil => exact (zero_add _).symm
    | cons x a ih => cases b with
      | nil => exact (zero_add _).symm
      | cons y b => exact (congrArg (_ + ·) (ih b)).trans (add_assoc ..).symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  have := tbl_ok; unfold Alg.look; generalize tbl = l at this
  induction l with
  | nil => rfl
  | cons x l ih =>
    have i := ih fun y m => this y (.tail _ m); dsimp only
    cases e : cmpLL x.1 T; exact i; swap; exact i
    rw [cmpLL_eq, cp, cmp_eq_eq_iff] at e; rw [← this x (.head _), ← e]; exact @OmTransport.Hom.prts _ _ _ (AR v).ops _ H _ _ _
/-! The polynomials of the test -/
def APo : Alg Po := ⟨(· + ·), (· * ·), 0, 1, OmPolyForm.sL, fun s i e => OmPolyForm.atm s i e⟩
noncomputable def sem (a : Po) : M := (List.map (single · 1) a).sum
noncomputable def v0 : Val := fun s i => single (PA.getD (32 * s + i) 0) 1
theorem sem_add (a b : Po) : sem (a + b) = sem a + sem b := (congrArg _ List.map_append).trans List.sum_append
theorem sem_mul : ∀ a b : Po, sem (a * b) = sem a * sem b
  | [], _ => (zero_mul _).symm
  | x :: a, b => (sem_add (List.map _ b) (@HMul.hMul Po Po Po _ a b)).trans (by
    rw [sem_mul a b, show sem (x :: a) = single x 1 + sem a from rfl, add_mul]
    exact congrArg (· + _) ((congrArg _ (List.map_map.trans (List.map_congr_left (g := fun y => single x 1 * single y 1) fun y _ => by rw [single_mul_single, mul_one]; rfl))).trans (List.sum_map_mul_left ..)))
theorem sem_hom : AH APo (AR v0) sem := ⟨sem_add, sem_mul, rfl, add_zero _, fun l => by
  induction l with | nil => rfl | cons a l ih => exact (sem_add a (OmPolyForm.sL l)).trans (congrArg _ ih), fun s i e => (add_zero _).trans (by rw [show (AR v0).atm s i e = single _ 1 ^ e from rfl, single_pow, one_pow])⟩
theorem nv_eq {α} (b op) : nvK (M := α) 228 b op = nv b op := by
  have n : ∀ k < 228, let h := 353 + k; (Nat.mod (ndW h) 1024 = (nd h).2.1 ∧ Nat.mod (Nat.div (ndW h) 1024) 1024 = (nd h).2.2.1 ∧ Nat.mod (Nat.div (ndW h) 1048576) 32 = (nd h).2.2.2) ∧
      (nd h).2.1 < h ∧ (nd h).2.2.1 < h ∧ (nd h).2.2.2 ∈ [7, 8, 12, 16] := by decide +kernel
  have z : ∀ h, h < 353 ∨ 580 < h → nv b op h = b h := fun h c => by
    rw [nv, dif_neg fun y => ?_]; obtain c | c := c; omega
    have := y.2.2.2; rw [nd, List.getD_eq_default _ _ (by rw [(by decide +kernel : nodes.length = 228)]; omega)] at this; simp at this
  have : ∀ f h, h < 353 + f ∨ 580 < h → nvK f b op h = nv b op h := fun f => by
    induction f with
    | zero => exact fun h c => (z h c).symm
    | succ f ih =>
      intro h c; show cond _ _ _ = _
      by_cases u : 353 ≤ h ∧ h ≤ 580
      · have := n (h - 353) (by omega); rw [show 353 + (h - 353) = h by omega] at this; dsimp only at this
        rw [Nat.ble_eq.mpr u.1, Nat.ble_eq.mpr u.2, this.1.1, this.1.2.1, this.1.2.2, nv, dif_pos ⟨by omega, this.2⟩, ← ih _ (by omega), ← ih _ (by omega)]; rfl
      · rw [z h (by omega), show (Nat.ble 353 h && Nat.ble h 580) = false from Bool.eq_false_iff.2 fun y => u (by simpa using y)]; rfl
  exact funext fun h => this _ h (by omega)
theorem sem_G : sem (OmPolyForm.OP S0 + OmPolyForm.SP) = (AR v0).G := by
  have a : OmPolyForm.OP S0 = APo.OP srt (fun v T => @OmTransport.prts _ APo.ops v 20 (srt T)) S0 := rfl
  have b : OmPolyForm.SP = APo.SP := by rw [Alg.SP]; delta Alg.hvP; rw [nv_eq]; rfl
  rw [sem_add, a, b, sem_hom.SP, sem_hom.OP _ _ (P' := fun v T => @OmTransport.prts _ (AR v0).ops v 20 (srt T)) fun v T => @OmTransport.Hom.prts _ _ APo.ops (AR v0).ops _ sem_hom.ops v _ _, Alg.G, ← srt1, funext₂ (look_eq v0)]; rfl
theorem paired_of : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ n, Even (l.count n)) → paired l = true
  | [], _, _ => rfl
  | [a], _, e => by simpa using e a
  | a :: b :: l, p, e => by
    have : a = b := by
      by_contra n
      have u : a < b := lt_of_le_of_ne (List.rel_of_pairwise_cons p (.head _)) n
      have := e a
      rw [List.count_cons_self, List.count_eq_zero.2 fun m => (List.mem_cons.1 m).elim n fun m => (u.trans_le (List.rel_of_pairwise_cons p.of_cons m)).false] at this; simp at this
    subst this; rw [paired, if_pos rfl]
    exact paired_of l p.of_cons.of_cons fun n => by have := e n; simp only [List.count_cons] at this; split at this <;> grind
theorem count_sem (n) : ∀ l : List ℕ, (sem l).coeff n = l.count n
  | [] => rfl
  | a :: l => by rw [show sem (a :: l) = single a 1 + sem l from rfl, coeff_add, Finsupp.add_apply, count_sem n l, List.count_cons, coeff_single_apply]; split <;> simp [*, add_comm]
def PL : List ℕ := eval% CompiledPolyTest.primes
theorem PR_eq : PR = PL := by
  refine Eq.trans (List.filter_congr (q := fun n => 2 ≤ n && (List.range 55).all fun m => m < 2 || n < m * m || n % m ≠ 0) fun n l => ?_) (by decide +kernel)
  have l := List.mem_range.1 l
  rw [Bool.eq_iff_iff]; simp only [Nat.prime_def_le_sqrt, Nat.le_sqrt, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ => ⟨fun h m _ => by have := h m; omega, fun h m a b => by have := h m (by nlinarith); omega⟩
theorem omOk_of (h : (AR v0).G = 0) : OmPolyForm.omOk S0 = true := by
  rw [← sem_G] at h
  refine Bool.and_eq_true_iff.2 ⟨by rw [PR_eq]; decide +kernel, paired_of _ ((List.pairwise_mergeSort (le := Nat.ble) (fun a b c p q => Nat.ble_eq.mpr ((Nat.ble_eq.mp p).trans (Nat.ble_eq.mp q))) (fun a b => by simpa [Nat.ble_eq] using le_total a b) _).imp fun h => Nat.ble_eq.mp h) fun n => ?_⟩
  exact ((List.mergeSort_perm _ _).count_eq n).symm ▸ ZMod.natCast_eq_zero_iff_even.1 ((count_sem n _).symm.trans (congrArg (·.coeff n) h))
/-! Terms with masks -/
noncomputable def tv (b : ℕ) (x : ℕ × ℕ) : M := if x.2.testBit b then single x.1 1 else 0
noncomputable def den (b : ℕ) (l : B) : M := (l.map (tv b)).sum
noncomputable def vp (keep : ℕ → ℕ → Bool) (b : ℕ) : Val := fun s i => if s = 0 ∧ 7 ≤ i ∧ i ≤ 13 then (if b.testBit (i - 7) then 1 else 0) else if keep s i then v0 s i else 0
variable {b : ℕ}
theorem den_cons (x l) : den b (x :: l) = tv b x + den b l := rfl
theorem den_app (a c) : den b (app a c) = den b a + den b c := by
  induction a with | nil => exact (zero_add _).symm | cons x a ih => exact (congrArg (_ + ·) ih).trans (add_assoc ..).symm
theorem tv_xor {x y : ℕ × ℕ} (e : x.1 = y.1) : tv b (x.1, Nat.xor x.2 y.2) = tv b x + tv b y := by
  simp only [tv, show Nat.xor x.2 y.2 = x.2 ^^^ y.2 from rfl, Nat.testBit_xor, e]; cases x.2.testBit b <;> cases y.2.testBit b <;> simp [h2]
theorem tv_self {x y : ℕ × ℕ} (e : Nat.beq x.1 y.1 = true) (f : Nat.beq x.2 y.2 = true) : tv b x + tv b y = 0 := by rw [show x = y from Prod.ext (Nat.eq_of_beq_eq_true e) (Nat.eq_of_beq_eq_true f), h2]
theorem den_ad : ∀ a c, den b (ad a c) = den b a + den b c
  | [], _ => (zero_add _).symm
  | [_], [] => (add_zero _).symm
  | [x], [y] => by
    show den b (cond _ (cond _ _ _) _) = (tv b x + 0) + (tv b y + 0); rw [add_zero, add_zero]
    cases e : Nat.beq x.1 y.1; exact congrArg _ (add_zero _)
    cases f : Nat.beq x.2 y.2; exacts [(add_zero _).trans (tv_xor (Nat.eq_of_beq_eq_true e)), (tv_self e f).symm]
  | [x], _ :: _ :: _ => congrArg (· + _) (add_zero _).symm
  | x :: y :: t, c => den_app (x :: y :: t) c
theorem den_mu (a c) : den b (mu a c) = den b a * den b c := by
  induction a with
  | nil => exact (zero_mul _).symm
  | cons x a ih =>
    rw [den_cons, add_mul, ← ih]; show den b (List.rec (mu a c) _ c) = _; generalize mu a c = r; clear ih
    induction c with
    | nil => simp [den]
    | cons y c ih =>
      have t : tv b (Nat.mul x.1 y.1, Nat.land x.2 y.2) = tv b x * tv b y := by
        simp only [tv, show Nat.land x.2 y.2 = x.2 &&& y.2 from rfl, Nat.testBit_and]; cases x.2.testBit b <;> cases y.2.testBit b <;> simp [single_mul_single]
      rw [den_cons, mul_add, add_assoc, ← ih, ← t]; show den b (cond _ _ _) = _
      cases e : Nat.beq (Nat.land x.2 y.2) 0; rfl
      rw [Nat.eq_of_beq_eq_true e]; simp [tv]
theorem den_cat (l) : den b (cat l) = (l.map (den b)).sum := by induction l with | nil => rfl | cons a l ih => exact (den_app ..).trans (congrArg _ ih)
theorem den_mrg (f) : ∀ a c, den b (mrg f a c) = den b a + den b c := by
  induction f with
  | zero => exact den_app
  | succ f ih =>
    rintro (_ | ⟨x, t⟩) c; exact (zero_add _).symm
    obtain _ | ⟨y, u⟩ := c; exact (add_zero _).symm
    show den b (cond _ (cond _ (mrg f _ _) (mrg f _ _)) (cond _ (_ :: mrg f _ _) (_ :: mrg f _ _))) = _
    cases e : Nat.beq x.1 y.1
    · cases Nat.ble x.1 y.1 <;> simp only [cond, den_cons, ih] <;> abel
    · cases g : Nat.beq x.2 y.2 <;> simp only [cond, den_cons, ih]
      · rw [tv_xor (Nat.eq_of_beq_eq_true e)]; abel
      · rw [add_add_add_comm, tv_self e g, zero_add]
theorem den_zero {l} (h : zeroB l = true) : den b l = 0 := by
  have p : ∀ l, ((pass l).map (den b)).sum = (l.map (den b)).sum := fun l => by
    unfold pass; rw [← zero_add (l.map _).sum]
    suffices ∀ o : Option B, ((List.rec (motive := fun _ => Option B → List B) (fun o => o.toList) (fun a _ r o => Option.rec (r (some a)) (fun c => mrg 1000000 c a :: r none) o) l o).map (den b)).sum = o.elim 0 (den b) + (l.map (den b)).sum from this none
    induction l with
    | nil => rintro (_ | _) <;> simp
    | cons a l ih => rintro (_ | c) <;> simp [ih, den_mrg, add_assoc]
  have q : ∀ n : ℕ, ((Nat.rec (motive := fun _ => List B) (l.map fun x => [x]) (fun _ r => pass r) n).map (den b)).sum = den b l := fun n => by
    induction n with | zero => simp [den, Function.comp_def] | succ n ih => exact (p _).trans ih
  rw [← q 20]; exact List.sum_eq_zero (List.forall_mem_map.2 fun a m => by rw [List.isEmpty_iff.1 (List.all_eq_true.1 h a m)]; rfl)
theorem den_hom (keep) (l : b < 128) : AH (AB keep) (AR (vp keep b)) (den b) := by
  have f : full.testBit b = true := (by decide +kernel : ∀ b < 128, full.testBit b = true) b l
  have o : den b [(1, full)] = 1 := by simp [den, tv, f, one_def]
  have p : ∀ k, pr k = PA.getD k 0 := fun k => by
    rw [PA, PR_eq, show PL.toArray.getD k 0 = PL.getD k 0 by simp]
    by_cases u : k < 430; exact (by decide +kernel : ∀ k < 430, pr k = PL.getD k 0) k u
    rw [List.getD_eq_default _ _ (by rw [(by decide +kernel : PL.length = 430)]; omega), pr]
    refine congrArg (· % 4096) (Nat.shiftRight_eq_zero _ _ (lt_of_lt_of_le (b := 2 ^ 5160) ?_ (Nat.pow_le_pow_right two_pos (by show _ ≤ 12 * k; omega))))
    decide +kernel
  refine ⟨den_ad, den_mu, rfl, o, den_cat, fun s i e => ?_⟩
  show den b (atmB keep s i e) = vp keep b s i ^ e; unfold atmB vp
  by_cases c : s = 0 ∧ 7 ≤ i ∧ i ≤ 13
  · rw [if_pos c, show (Nat.beq s 0 && (Nat.ble 7 i && Nat.ble i 13)) = true by simpa [Nat.ble_eq] using c]
    cases e; exact o.trans (pow_zero _).symm
    have := (by decide +kernel : ∀ j < 7, ∀ b < 128, (bms.getD j 0).testBit b = b.testBit j) (i - 7) (by omega) b l
    simp only [cond, Nat.beq, den, tv, List.map, List.sum_cons, List.sum_nil, this]; split <;> simp [one_def]
  · rw [if_neg c, show (Nat.beq s 0 && (Nat.ble 7 i && Nat.ble i 13)) = false from Bool.eq_false_iff.2 fun y => c (by simpa using y)]
    cases keep s i
    · cases e; exact o.trans (pow_zero _).symm
      simp [den, Nat.beq]
    · simp [den, tv, f, v0, single_pow, p]
theorem slice_zero {t u} (h : Slice t u) (l : b < 128) : (AR (vp (keepT t u) b)).G = 0 := ((den_hom _ l).G).symm.trans (den_zero h)
end CompiledCircuits.WeightIdentity
