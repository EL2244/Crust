import Faest.Proof.IdealGsEqA
import Faest.Proof.Padm
/-! Equal corrections with different seeds, and seeds with many preimages. -/
namespace Faest.Ideal.Gs
open Prog hiding pure bind
open Ctx
namespace Eq
variable {C : Ctx} {iv : BitVec 128}

def pairs {α β : Type} (ks : List α) (P : List β) : List (α × β) := ks.flatMap fun k => P.map fun x => (k, x)

theorem mem_pairs {α β : Type} {ks : List α} {P : List β} {k x} : (k, x) ∈ pairs ks P ↔ k ∈ ks ∧ x ∈ P := by
  simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, _, h', e, e'⟩ => e ▸ e' ▸ ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨_, h, _, h', rfl, rfl⟩⟩

theorem flat_length (l : List Nat) : (l.flatMap (pts iv)).length = l.length * 32 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, pts_length, List.length_cons]; omega

theorem pow_add' (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem all_length (n w w' : Nat) : ((List.range (n + 1) ++ [w]).flatMap (pts iv) ++ pts iv w').length = (n + 3) * 32 := by
  rw [List.length_append, flat_length, pts_length, List.length_append, List.length_range, List.length_singleton]; omega

theorem xor_solve {m : Nat} {a b c d x : BitVec m} (h : a ^^^ (x ^^^ b) = c ^^^ (0 ^^^ d)) : x = a ^^^ b ^^^ c ^^^ d := by
  have : x = a ^^^ b ^^^ (a ^^^ (x ^^^ b)) := by
    ext i; simp only [BitVec.getElem_xor]; cases a[i] <;> cases b[i] <;> simp
  rw [this, h]; simp [BitVec.xor_assoc]

theorem equal_gen (hP : ParamsOK C.P) (hL : (C.P.L + 3) * 32 ≤ 2 ^ 22) (hl : nblk C.P.lhat ≤ 32) (α : Nat) (r r' : C.Key) :
    icm (fun E : C.Ciph => ind (Equal (C.withE E) iv α r r')) ≤ 2 / 2 ^ C.P.ell := by
  obtain ⟨ks, hks⟩ : ∃ ks : List C.Key, ∀ k, k ∈ ks := ⟨_, Enum.complete⟩
  have c0 : (0 : Rat) < 2 ^ C.P.ell := Rat.pow_pos (by decide)
  have c1 : (0 : Rat) ≤ 1 / 2 ^ C.P.ell := by
    have := div_le_div_right' (Rat.le_of_lt c0) (show (0 : Rat) ≤ 1 by decide); simpa [Rat.div_def] using this
  have c2 : (2 : Rat) / 2 ^ C.P.ell = 2 * (1 / 2 ^ C.P.ell) := by simp [Rat.div_def]
  have hlt := hP.L_lt
  let P₁ := (List.range (C.P.L + 1) ++ [0 + 2 ^ 31]).flatMap (pts iv)
  let Q := pts iv (1 + 2 ^ 31)
  have hd : ∀ x ∈ P₁, x ∉ Q := fun x hx hq => by
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at ht
    have := pts_inj (by omega) (by omega) hx hq
    omega
  rw [← cexp_nil, ← cexp_const (WF.nil (κ := C.P.lam) (n := 128)) (2 / 2 ^ C.P.ell)]
  refine cexp_fix WF.nil (pairs ks P₁) fun t E₀ ht hin _ _ _ hE₀ => ?_
  rw [cexp_const ht]
  have same (E) (hE : Agrees E t) (u) (hu : u ≤ C.P.L ∨ u = 0 + 2 ^ 31) : Same iv E E₀ u := fun k x hx =>
    hE₀ E hE (k, x) (mem_pairs.2 ⟨hks k, List.mem_flatMap.2 ⟨u, by simp only [List.mem_append, List.mem_range, List.mem_singleton]; omega, hx⟩⟩)
  have sA (E) (hE : Agrees E t) (r) (i) (hi : i ≤ 1) : outAt (C.withE E) iv α r i = outAt (C.withE E₀) iv α r i := by
    refine List.map_congr_left fun j _ => ?_
    unfold leafAt
    rw [fullKeys_congr hP fun u hu => same E hE u (.inl hu)]
    exact seed_congr hP (fun u hu => same E hE u (.inl hu)) hi _
  have s1 (E) (hE : Agrees E t) (r) : seedsOut (C.withE E) iv α r = seedsOut (C.withE E₀) iv α r := sA E hE r 1 (Nat.le_refl _)
  have s0 (E) (hE : Agrees E t) (r) : xs (str (C.withE E) iv 0) (outAt (C.withE E) iv α r 0) =
      xs (str (C.withE E₀) iv 0) (outAt (C.withE E₀) iv α r 0) := by
    rw [sA E hE r 0 (by omega)]
    congr 1; funext sd
    exact congrArg _ (prg_congr hl (same E hE _ (.inr rfl) sd))
  by_cases hs : ∃ sd, (seedsOut (C.withE E₀) iv α r).count sd % 2 ≠ (seedsOut (C.withE E₀) iv α r').count sd % 2
  case neg =>
    refine cexp_le ht fun E _ hE => ?_
    rw [ind_false fun h => hs (by rw [← s1 E hE, ← s1 E hE]; exact h.2), c2]; grind
  obtain ⟨sd, hsd⟩ := hs
  rw [← cexp_const ht (2 / 2 ^ C.P.ell)]
  refine cexp_fix ht (pairs (ks.filter (· ≠ sd)) Q) fun t' E₁ ht' hin' hsub _ _ hE₁ => ?_
  rw [cexp_const ht']
  let f' : C.Key → BitVec C.P.ell := fun x => if x = sd then 0 else str (C.withE E₁) iv 1 x
  let a := xs (str (C.withE E₀) iv 0) (outAt (C.withE E₀) iv α r 0)
  let a' := xs (str (C.withE E₀) iv 0) (outAt (C.withE E₀) iv α r' 0)
  let l := seedsOut (C.withE E₀) iv α r
  let l' := seedsOut (C.withE E₀) iv α r'
  let c := if l.count sd % 2 = 1 then a ^^^ xs f' l ^^^ a' ^^^ xs f' l' else a' ^^^ xs f' l' ^^^ a ^^^ xs f' l
  refine Rat.le_trans (cexp_mono (g := fun E => ind ((join C.P.lhat 0 ((Q.map fun x => (sd, x)).map
    fun u => E.enc u.1 u.2)).setWidth C.P.ell = c)) fun E _ hE => ind_mono fun h => ?_) ?_
  · have hEt : Agrees E t := fun e he => hE e (hsub e he)
    have e := h.1
    have hf : (fun x => if x = sd then 0 else str (C.withE E) iv 1 x) = f' := by
      funext x
      by_cases hx : x = sd
      · simp [f', hx]
      · simp only [f', hx, ite_false]
        exact congrArg _ (prg_congr hl fun y hy =>
          hE₁ E hE (x, y) (mem_pairs.2 ⟨List.mem_filter.2 ⟨hks x, by simpa using hx⟩, hy⟩))
    rw [corr_eq (C := C.withE E), corr_eq (C := C.withE E), s0 E hEt, s0 E hEt, s1 E hEt, s1 E hEt,
      xs_split _ sd l, xs_split _ sd l', hf] at e
    have e2 : (join C.P.lhat 0 ((Q.map fun x => (sd, x)).map fun u => E.enc u.1 u.2)).setWidth C.P.ell =
        str (C.withE E) iv 1 sd := by
      rw [List.map_map]; exact congrArg _ (prg_join sd _ hl).symm
    rw [e2]
    by_cases h1 : l.count sd % 2 = 1
    · have h2 : ¬l'.count sd % 2 = 1 := fun h2 => hsd (h1.trans h2.symm)
      rw [ite_eq_left h1, ite_eq_right h2] at e
      simp only [c, ite_eq_left h1]; exact xor_solve e
    · have h2 : l'.count sd % 2 = 1 := by have : l.count sd % 2 ≠ l'.count sd % 2 := hsd; omega
      rw [ite_eq_right h1, ite_eq_left h2] at e
      simp only [c, ite_eq_right h1]; exact xor_solve e.symm
  have inP (e) (he : e ∈ t) : e.x ∈ P₁ := ((hin e he).resolve_left (by simp) |> mem_pairs.1).2
  refine Rat.le_trans (cexp_win ht' (P := P₁ ++ Q) (m := 2 ^ 22) (fun e he => ?_) ?_ (by decide) ?_ ?_ ?_
    (F := fun b => ind ((join C.P.lhat 0 b).setWidth C.P.ell = c)) fun _ => ind_nonneg _) ?_
  · rcases hin' e he with h | h
    · exact List.mem_append_left _ (inP e h)
    · exact List.mem_append_right _ (mem_pairs.1 h).2
  · exact Nat.le_trans (Nat.le_of_eq (all_length _ _ _)) hL
  · exact nodup_map_of_inj (pts_nodup (by decide)) fun _ _ h => (Prod.mk.inj h).2
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact List.mem_append_right _ hx
  · intro e he hu
    obtain ⟨x, hx, h⟩ := List.mem_map.1 hu
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hin' e he with h | h
    · exact hd _ (inP e h) (h2 ▸ hx)
    · simpa [h1] using (List.mem_filter.1 (mem_pairs.1 h).1).2
  · have hQ : (Q.map fun x => (sd, x)).length = 32 := by rw [List.length_map]; exact pts_length _
    rw [unif_join _ hQ hl fun v => ind (v.setWidth C.P.ell = c), hQ,
      avg_ind_setWidth_eq (by unfold Params.lhat; omega), c2]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans slack (by decide +kernel)) c1

theorem pow_mul' (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add', ih, Rat.pow_succ]

theorem heavy_gen (hP : ParamsOK C.P) (sd : C.Key) :
    icm (fun E : C.Ciph => ind (Heavy (C.withE E) iv sd)) ≤ 1 / 2 ^ (2 * C.P.lam + 130) := by
  have c0 (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have c1 (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by
    have := div_le_div_right' (Rat.le_of_lt (c0 n)) (show (0 : Rat) ≤ 1 by decide); simpa [Rat.div_def] using this
  rw [← cexp_nil]
  cases hem : C.P.em
  case true =>
    refine cexp_le WF.nil fun E _ _ => ?_
    rw [ind_false]; exact c1 _
    unfold Heavy mult pre seedOf leafCommit
    simp only [hem, ite_true, Nat.not_lt]
    have := List.nodup_iff_count.1 (Enum.nodup (α := C.Key)) sd
    exact Nat.le_trans (Nat.le_of_eq (List.countP_congr fun _ _ => by simp)) this
  have hL := hP.L_lt
  have h1 := hP.lam_ge
  have h2 := hP.lam_le
  have m := cexp_moment (κ := C.P.lam) WF.nil (P := pts iv (1 + C.P.L - 1)) (fun _ h => nomatch h) (m := 2 ^ 22)
    (by rw [pts_length]; decide) (by decide) (pts_nodup (by omega)) (fun _ h => h) (fun _ h => nomatch h)
    (fun _ l => (join (4 * C.P.lam) 0 l).extractLsb' 0 C.P.lam = sd) (p := 1 / 2 ^ C.P.lam) (z := 129) (by decide)
    fun _ => by
      rw [unif_join _ (pts_length _) (blk_le hP (Nat.le_refl _)) fun v => ind (decide (v.extractLsb' 0 C.P.lam = sd) = true)]
      simp only [decide_eq_true_eq]
      rw [(Reg.extract 0 C.P.lam (by omega)).ind_eq, card_bitVec, Rat.natCast_pow]
      exact Rat.le_refl
  rw [pts_length] at m
  refine Rat.le_trans (cexp_mono (g := fun E => 1 / 129 ^ 129 * (129 : Rat) ^ (Enum.elems : List C.Key).countP fun k =>
    (join (4 * C.P.lam) 0 ((pts iv (1 + C.P.L - 1)).map (E.enc k))).extractLsb' 0 C.P.lam = sd) fun E _ _ => ?_) ?_
  · refine ind_le_of (Rat.mul_nonneg (by decide +kernel) (Rat.pow_nonneg (by decide))) fun h => ?_
    unfold Heavy mult pre seedOf leafCommit at h
    simp only [hem, Bool.false_eq_true, ite_false, prg_join _ _ (blk_le hP (Nat.le_refl 4))] at h
    refine Rat.le_trans (by decide +kernel : (1 : Rat) ≤ 1 / 129 ^ 129 * 129 ^ 129) ?_
    exact Rat.mul_le_mul_of_nonneg_left (pi_pow_mono (by decide) h) (by decide +kernel)
  rw [cexp_mul_left]
  have s := slack
  have s0 : (0 : Rat) ≤ ((2 : Rat) ^ 128 / (2 ^ 128 - (2 ^ 22 : Nat))) ^ 32 := by decide +kernel
  generalize ((2 : Rat) ^ 128 / (2 ^ 128 - (2 ^ 22 : Nat))) ^ 32 = γ at *
  obtain ⟨j, hj⟩ : ∃ j, C.P.lam = j + 7 := ⟨C.P.lam - 7, by omega⟩
  have x0 := c1 C.P.lam
  have hx : ((2 ^ j : Nat) : Rat) * (129 * (1 / 2 ^ C.P.lam)) = 129 / 128 := by
    have := c0 j
    rw [hj, pow_add', Rat.natCast_pow]
    show (2 : Rat) ^ j * _ = _
    generalize (2 : Rat) ^ j = y at *
    grind
  have hγ : (129 - 1) * γ ≤ 129 := by
    have : (128 : Rat) * (1 + 1 / 2 ^ 100) ≤ 129 := by decide +kernel
    grind
  have b1 : (1 + (129 - 1) * γ * (1 / 2 ^ C.P.lam)) ^ 2 ^ C.P.lam ≤ (385 / 127 : Rat) ^ 128 := by
    have g0 : 0 ≤ (129 - 1) * γ * (1 / 2 ^ C.P.lam) := Rat.mul_nonneg (by grind) x0
    refine Rat.le_trans (pow_le_pow_of_le (b := 1 + 129 * (1 / 2 ^ C.P.lam)) (by grind)
      (by have := Rat.mul_le_mul_of_nonneg_right hγ x0; grind) _) ?_
    rw [show 2 ^ C.P.lam = 2 ^ j * 128 by rw [hj, Nat.pow_add], pow_mul']
    refine pow_le_pow_of_le (Rat.pow_nonneg (by grind)) ?_ _
    have := pow_le_pade (x := 129 * (1 / 2 ^ C.P.lam)) (by grind) (2 ^ j) (by rw [hx]; decide +kernel)
    rw [hx] at this
    exact Rat.le_trans this (by decide +kernel)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans m b1) (by decide +kernel)) ?_
  refine Rat.le_trans (by decide +kernel : _ ≤ 1 / (2 : Rat) ^ 642) ?_
  obtain ⟨i, hi⟩ : ∃ i, 642 = 2 * C.P.lam + 130 + i := ⟨512 - 2 * C.P.lam, by omega⟩
  have := pi_one_le_pow (by decide : (1 : Rat) ≤ 2) i
  have := c0 (2 * C.P.lam + 130)
  rw [hi, pow_add']
  generalize (2 : Rat) ^ (2 * C.P.lam + 130) = y at *
  generalize (2 : Rat) ^ i = w at *
  have e : 1 / y = 1 / (y * w) * w := by grind
  have p : 0 ≤ 1 / (y * w) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos ‹_› (by grind)))
  rw [e]
  have := Rat.mul_le_mul_of_nonneg_left ‹1 ≤ w› p
  grind

theorem sizes (s : ParamSet) : (s.params.L + 3) * 32 ≤ 2 ^ 22 ∧ nblk s.params.lhat ≤ 32 := by cases s <;> decide

end Eq
variable (s : ParamSet) (T : Tables s.params) (b : Bool) (iv : BitVec 128)

theorem equal_bound (α : Nat) (r r' : BitVec s.params.lam) :
    icm (fun E => ind (Equal ((faest s T b).withE E) iv α r r')) ≤ 2 / 2 ^ s.params.ell :=
  Eq.equal_gen (C := faest s T b) s.paramsOK (show (s.params.L + 3) * 32 ≤ 2 ^ 22 from (Eq.sizes s).1)
    (show nblk s.params.lhat ≤ 32 from (Eq.sizes s).2) α r r'

theorem heavy_bound (sd : BitVec s.params.lam) :
    icm (fun E => ind (Heavy ((faest s T b).withE E) iv sd)) ≤ 1 / 2 ^ (2 * s.params.lam + 130) :=
  Eq.heavy_gen (C := faest s T b) s.paramsOK sd

end Faest.Ideal.Gs
