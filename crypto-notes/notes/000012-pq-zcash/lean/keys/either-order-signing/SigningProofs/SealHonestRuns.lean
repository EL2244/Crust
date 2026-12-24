import SigningProofs.SealChain
/-! Honest runs of the seal's lane: if every row is true, there are messages under which every coin leaves a true claim. So the
    checks can be met and 'doomed' is not vacuous. -/
namespace EitherOrderSigning.SignatureRows
open OneMessageSigner hiding N
open DecisionTreeGames Round RoundByRound RingIntegerLemmas RoundingExtraction Polynomial Finset Function
theorem live {Ω : Type} [Fintype Ω] [Nonempty Ω] {g} {k : Ω → Prop} (h : ∀ c, ¬ k c) (l : g < 128 := by omega) : ¬ Coin g k :=
  (funext fun c => eq_false (h c) : k = _) ▸ coin_live l
section
variable {V F M : Type} [DecidableEq V] [CommRing F] {φ : Wo → F} {k : (V → F) → F → Prop}
def Onto (w : F → F × F) (d : ℕ) (up : F → F → M → F → F) : Prop :=
  ∀ c (a : ℕ → F), ∃ m, ∀ x, up ((w c).1 * a 0 + (w c).2 * ∑ i ∈ range (d + 1), a i) c m x = ∑ i ∈ range (d + 1), a i * x ^ i
theorem lrd2_onto : Onto pl 2 (lrd2 (F := F)) := fun _ a => ⟨(a 0, a 2), fun x => by simp [lrd2, pl, sum_range_succ]; ring⟩
theorem lrd3_onto : Onto pl 3 (lrd3 (F := F)) := fun _ a => ⟨(a 0, a 2, a 3), fun x => by simp [lrd3, pl, sum_range_succ]; ring⟩
theorem rounds_live {w d g f} {up : F → F → M → F → F} (ho : Onto w d up) (h : ∀ i, At i d f) (hk : ∀ y, ¬ k y (f y)) (l) (n : l.Nodup)
    (lg : g < 128 := by omega) : ∀ x v, v = op w f l x → ¬ rounds φ g up k l x v := by
  induction l with
  | nil => rintro x _ rfl; exact hk x
  | cons i l ih =>
    rintro x _ rfl r
    obtain ⟨ni, n⟩ := List.nodup_cons.1 n
    obtain ⟨p, a, b⟩ := (h i).op (w := w) l ni x
    obtain ⟨m, e⟩ := ho (x i) p.coeff
    refine live (fun c => ih n _ _ ?_) lg (r m)
    rw [op, b, b, b, eval_eq_sum_range' (Nat.lt_succ_of_le a) (φ c), ← e, eval_eq_sum_range' (Nat.lt_succ_of_le a) 1, ← coeff_zero_eq_eval_zero]; simp
variable [CharP F 2]
theorem crd_onto : Onto cr 2 (crd (F := F)) := fun c a => ⟨(a 1, a 2), fun x => by
  simp [crd, cr, sum_range_succ]; linear_combination (c * (a 1 + a 2)) * CharTwo.two_eq_zero (R := F)⟩
theorem quad_onto : Onto pl 2 (quad (F := F)) := fun _ a => ⟨(a 0, a 2), fun x => by
  simp [quad, pl, sum_range_succ]; linear_combination (x * (a 0 + a 2)) * CharTwo.two_eq_zero (R := F)⟩
theorem cub_onto : Onto pl 3 (cub (F := F)) := fun _ a => ⟨(a 0, a 2, a 3), fun x => by
  simp [cub, pl, sum_range_succ]; linear_combination (x * (a 0 + a 2 + a 3)) * CharTwo.two_eq_zero (R := F)⟩
omit [DecidableEq V] in
theorem fin_live {e v a b} {k : F → F → Prop} (h : v = e * a * b) (hk : ∀ t, ¬ k t ((1 - t) * a + t * b)) : ¬ fin φ e v k := fun r =>
  live (fun c => by rw [show a + φ c * (a + b) = (1 - φ c) * a + φ c * b by linear_combination (φ c * a) * CharTwo.two_eq_zero (R := F)]; exact hk _)
    (by omega) (r a b h)
theorem layers_live {us ord p leaf} (n : ∀ j, (us ++ pts p j).Nodup) (o : ∀ j, (ord j).Perm (us ++ pts p j)) (h) :
    ∀ j x v, (∀ y, ¬ k y (node us p leaf 0 (j + h) y)) → v = node us p leaf h j x → ¬ layers φ ord p k h j x v := by
  induction h with
  | zero => rintro j x _ hk rfl; exact hk x
  | succ h ih =>
    intro j x v hk ne
    have one : ∀ (T : ℕ → ℕ → F) i, At i 1 fun x => ml (us.map x) fun u => ml ((pts p j).map x) (T u) := fun T i =>
      (At.ml us fun u => At.ml (pts p j) fun a => .const (T u a)).mono (by simpa using List.nodup_iff_count.1 (n j) i)
    refine rounds_live crd_onto (fun i => (one (fun u a => tr (leaf u) h (2 * a)) i).mul (one (fun u a => tr (leaf u) h (2 * a + 1)) i))
      (fun y => fin_live (by rw [one_mul]) fun t => ih _ _ _ (by rwa [add_right_comm]) ?_) _ ((o j).nodup_iff.2 (n j)) (by omega) x v ?_
    · have q := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 (n (j + 1)))).1
      have m : ∀ l : List V, l ⊆ us ++ pts p j → l.map (update y (p j) t) = l.map y := fun l s =>
        List.map_congr_left fun a b => update_of_ne (fun e : a = p j => q (e ▸ s b)) ..
      simp only [node, pts, List.map_cons, update_self, m _ (List.subset_append_left ..), m _ (List.subset_append_right ..), ml_cons]
      simp only [ml.eq_1 (us.map y), mul_sum, ← sum_add_distrib, mul_add, mul_left_comm]
    · rwa [op_congr (f' := node us p leaf (h + 1) j) _ x fun y _ b => ?_, op_cr (f := node us p leaf (h + 1) j) (one _)]
      have c : ∀ l : List V, l ⊆ us ++ pts p j → ∃ a, ∀ T, ml (l.map y) T = T a := fun l s => ml_bool _ fun t m =>
        let ⟨a, q, e⟩ := List.mem_map.1 m; e ▸ b a ((o j).symm.subset (s q))
      obtain ⟨_, e⟩ := c _ (List.subset_append_left ..); obtain ⟨_, e'⟩ := c _ (List.subset_append_right ..)
      simp only [node, e, e', tr]
end
variable {Ce K' K : Type} [Fintype Ce] (I : Img Ce) (b : ℕ → ℕ → Bool) [CommRing K'] [CharP K' 2] [CommRing K] (F : Fld I.LN I.LW K' K)
omit [Fintype Ce] in
theorem tail_live {k} (hk : ∀ th cj rz rw, ¬ k th cj rz rw (lane I b (fun a => (F.lift a).eval₂ F.ι th) cj rz rw)) (ka y : ℕ → Fl) :
    ¬ tail I F k ka y (∑ j ∈ range I.n, y j * ∑ i ∈ range (2 ^ (6 + I.LW)), ka i * bit (b j i)) := by
  have two := CharTwo.two_eq_zero (R := K')
  have nd : ∀ {p p' : ℕ → Vr} (i j), Injective p → Injective p' → (∀ a c, p a ≠ p' c) → (pts p i ++ pts p' j).Nodup := fun i j a c d =>
    List.nodup_append.2 ⟨pts_nodup a _, pts_nodup c _, fun _ m _ m' => let ⟨_, _, e⟩ := mem_pts.1 m; let ⟨_, _, e'⟩ := mem_pts.1 m'; e ▸ e' ▸ d _ _⟩
  have nj := pts_nodup (p := Vr.cj) (fun _ _ => Vr.cj.inj) I.LN
  have nr := nd (p := .z) (p' := .w) 6 I.LW (fun _ _ => Vr.z.inj) (fun _ _ => Vr.w.inj) nofun
  let yn : ℕ → ℕ := fun j => if j < I.n then (y j).val else 0
  have yl : ∀ j, yn j < 2 ^ 127 := fun j => by simp only [yn]; split; exact (y j).val_lt.trans (by norm_num); norm_num
  let lA j i := leaf F.g (ka i).val (b j i)
  let lB t j : K' := 1 + bit ((yn j).testBit t) * (tr (lA j) (5 + I.LW + 1) 0 + 1)
  let cj := pts Vr.cj I.LN
  refine fun r => live (fun c => ?_) (by omega) (r (fun t => tr (lB t) I.LN 0) (by simp [tr_prod, lB, Nat.testBit_lt_two_pow (yl _), bit]) (Eq.trans ?_
    ((check_iff_mod_l (I := Fin (2 ^ (6 + I.LW))) (J := Fin (2 ^ I.LN)) F.g F.ord (fun i => (ka i).val) (fun j i => b j i) (fun j => yn j) (fun j => yl j) _).2
      ((ZMod.intCast_eq_intCast_iff _ _ _).1 ?_))))
  rotate_left
  · refine prod_congr rfl fun t m => ?_
    simp only [tr_prod, lB, lA, mul_zero, zero_add, Finset.prod_range, show 5 + I.LW + 1 = 6 + I.LW by omega]; rfl
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← sum_cut I.ok.1, Finset.sum_range]; push_cast
    refine sum_congr rfl fun j _ => ?_
    simp only [yn]; split
    · rw [Finset.sum_range, ZMod.natCast_zmod_val]; congr 1; exact sum_congr rfl fun i _ => by cases b j i <;> simp [bit]
    · simp
  refine layers_live (leaf := lB) (fun j => List.nodup_append.2 ⟨by decide, pts_nodup (fun _ _ => Vr.cj.inj) _,
    fun a m _ m' => let ⟨_, _, e'⟩ := mem_pts.1 m'; e' ▸ fun r => by simp [r, cbs] at m⟩) (fun j => (F.perm.1 j).1) _ _ _ _ (fun x => ?_)
    (by simp [node, pts, ml.eq_1 [], eqL])
  let e j := eqL (cj.map x) j * ml (cbs.map x) fun t => bit ((yn j).testBit t)
  refine rounds_live cub_onto (fun i => ((At.tab nj e i).mul (At.tab nj (fun j => tr (lA j) (5 + I.LW) 0) i)).mul
    (At.tab nj (fun j => tr (lA j) (5 + I.LW) 1) i)) (fun x => fin_live rfl fun t => ?_) _ (F.perm.2.1.nodup_iff.2 nj) (by omega) _ _ ?_
  swap
  · rw [op_perm F.perm.2.1, op_pl _ nj fun m => m e * m (fun j => tr (lA j) (5 + I.LW) 0) * m fun j => tr (lA j) (5 + I.LW) 1, pts_len]
    have : node cbs .cj lB 0 (0 + I.LN) x = 1 + ∑ j ∈ range (2 ^ I.LN), (e j * tr (lA j) (5 + I.LW) 0 * tr (lA j) (5 + I.LW) 1 + e j) := by
      simp only [node, tr, zero_add, ml_ml (cbs.map x), lB, ml_add, ml_mul, ml_const]
      rw [ml, List.length_map, pts_len]; exact congrArg _ (sum_congr rfl fun j _ => by simp only [e, cj]; ring)
    rw [this, sum_add_distrib]; linear_combination (1 + ∑ j ∈ range (2 ^ I.LN), e j) * two
  refine layers_live (leaf := lA) (fun j => nd _ _ (fun _ _ => Vr.cj.inj) (fun _ _ => Vr.cp.inj) nofun)
    (fun j => (F.perm.1 j).2) _ _ _ _ (fun x => ?_) (by
      rw [node, List.map_congr_left (f := Function.update x _ t) (g := x) fun a m => update_of_ne (by obtain ⟨_, _, rfl⟩ := mem_pts.1 m; nofun) ..]
      simp [pts, ml_cons, ml.eq_1 [], eqL, ml_add, mul_comm (1 - t), mul_comm t, ml_mul])
  let U : ℕ → K' := fun i => eqL ((pts Vr.cp (6 + I.LW)).map x) i * ((F.g ^ ((ka i).val : ℤ) : K'ˣ) + 1)
  refine rounds_live quad_onto (fun i => (At.tab nr (fun i => ml (cj.map x) fun j => bit (b j i)) i).mul (At.tab nr U i))
    (fun u r => ?_) _ (F.perm.2.2.nodup_iff.2 nr) (by omega) _ _ ?_
  swap
  · rw [op_perm F.perm.2.2, op_pl _ nr fun m => m (fun i => ml (cj.map x) fun j => bit (b j i)) * m U, List.length_append, pts_len, pts_len]
    have : node cj .cp lA 0 (1 + (5 + I.LW)) x = 1 + ∑ i ∈ range (2 ^ (6 + I.LW)), ml (cj.map x) (fun j => bit (b j i)) * U i := by
      simp only [node, tr, ml_ml (cj.map x), lA, leaf, ml_add, ml_mul, ml_const, show 1 + (5 + I.LW) = 6 + I.LW by omega]
      rw [ml, List.length_map, pts_len]; exact congrArg _ (sum_congr rfl fun j _ => by simp only [U, bit]; ring)
    rw [this]; linear_combination two
  refine live (fun c => ?_) (by split <;> omega) (r (lane I b F.lift (cj.map x) ((pts Vr.z 6).map u) ((pts Vr.w I.LW).map u)) (lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans (add_le_add (eqL_deg _ (fun p m => let ⟨_, _, e⟩ := List.mem_map.1 m; e ▸ (F.lr _).2) j)
      (natDegree_sum_le_of_forall_le (n := 126 + 126) _ _ fun w _ => natDegree_mul_le.trans (add_le_add (F.lr _).2
        (natDegree_sum_le_of_forall_le _ _ fun z _ => natDegree_mul_le.trans (by simpa [bit] using (F.lr _).2))))))
      (by simp only [List.length_map, cj, pts_len]; omega)) (congrArg (· * _) ?_))
  · rw [show eval₂ F.ι (F.φ c) _ = _ from lane_map I b (eval₂RingHom F.ι (F.φ c)) ..]; exact hk _ _ _ _
  · rw [lane_map, ml_ml, List.map_append]
    simp only [ml_append]
    simp only [lane, (F.lr _).1, List.map_id', ml, List.length_map, cj, pts_len]
variable {rho : Fin 8 → Fl} {rn rm ri : List Fl} {et : Fl} {e : ℕ → Fl}
theorem fRead_live {k} (sp : ∀ r, ¬ I.live r → e r = 0) (hk : ∀ ka y, ¬ k ka y (∑ j ∈ range I.n, y j * ∑ i ∈ range (2 ^ (6 + I.LW)), ka i * bit (b j i))) :
    ¬ fRead I rho rn rm ri et e (trRead I b rho rn rm ri et e) k := by
  have nd : (pts .inl I.lt ++ pts .inr I.LN : List (ℕ ⊕ ℕ)).Nodup := List.nodup_append.2 ⟨pts_nodup Sum.inl_injective _, pts_nodup Sum.inr_injective _,
    fun _ m _ m' => let ⟨_, _, e⟩ := mem_pts.1 m; let ⟨_, _, e'⟩ := mem_pts.1 m'; e ▸ e' ▸ nofun⟩
  let ta := tb I b (wa I rho rm) 0; let t2 := tb I b (wb I rn rm) 0; let tL := tb I b (wL I rho rn rm et) (cL I rho rn rm et); let tn := tb I b (wn I ri) 0
  refine rounds_live lrd3_onto (fun i => (At.tab nd e i).mul ((((At.tab nd ta i).mul (At.tab nd t2 i)).add ((At.tab nd tL i).mono one_le_two)).add
    ((At.const et).mul ((At.tab nd tn i).mul (At.tab nd tn i))))) (fun y r => live (fun c q => hk _ _ ((congrArg (k _ _) ?_).mp q)) (by omega)
      (r _ _ _ _ (by rw [List.map_append, sq]))) _ nd (by omega) _ _ ?_
  · rw [← affine I b _ _ (by simp [pts_len]) (by simp [pts_len]) _ (cL I rho rn rm et)]
    refine congrArg (· - _) (Eq.symm ?_)
    rw [mul_comm (rdl c), mul_comm (rdl c ^ 2), mul_comm (rdl c ^ 3), ← ml_mul, ← ml_mul, ← ml_mul, ← ml_add, ← ml_add, ← ml_add]
    refine congrArg _ (funext fun r => ?_)
    simp only [ta, t2, tL, tn, tb, fm]; split
    · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
    · simp
  · rw [op_pl _ nd fun m => m e * (m ta * m t2 + m tL + et * (m tn * m tn)), List.length_append, pts_len, pts_len, I.ok.2.2.1]
    refine sum_congr rfl fun r _ => ?_
    by_cases l : I.live r
    · simp only [ta, t2, tL, tn, tb, if_pos l, add_zero, sq]
    · simp [sp r l]
theorem n1_live {k} (z : ∀ r, e r * I.D b r = 0) (hk : ∀ ri et, ¬ k ri et (trRead I b rho rn rm ri et e)) : ¬ n1 (trRead I b rho rn rm [] 0 e) k := fun r => by
  have nd := pts_nodup (p := id) injective_id 12
  let Φ (m : (ℕ → Fl) → Fl) := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * (m (fun i => I.ap b (I.Xm i) r) * m fun i => I.ap b (I.Xm i) r)
  refine rounds_live lrd2_onto (f := fun y => Φ (ml ((vs 12).map y))) (fun i => .sum _ fun r => (At.const _).mul ((At.tab nd _ i).mul (At.tab nd _ i)))
    (fun y => live fun c q => hk _ _ ((congrArg (k _ _) (Eq.symm ?_)).mp q)) _ nd (by omega) _ _ ?_ (r (∑ r ∈ range (2 ^ (6 + I.LH)), e r * (I.B2 - I.ap b I.Nm r : Fl)))
  · simp only [trRead, Φ, mul_sum (range _), ← sum_add_distrib (s := range _)]
    refine sum_congr rfl fun r _ => ?_
    simp only [fm, wn, fm_ml, wL, cL, sub_mul, sum_sub_distrib, mul_assoc (_ ^ 2), ← mul_sum _ _ (_ ^ 2), Img.ap.eq_1 I b I.Nm]; push_cast; ring
  · rw [op_pl _ nd Φ, pts_len, sum_comm]
    exact sum_congr rfl fun r _ => by have := z r; simp only [Img.D, ← mul_sum, sq] at this ⊢; push_cast at this; linear_combination -this
omit [Fintype Ce] in
theorem Ph_bd' {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {E : I → J → K → L → ℤ} (hE : ∀ i j k l, |E i j k l| ≤ 2 ^ 29)
    (n : Fintype.card I * Fintype.card J * Fintype.card K * Fintype.card L ≤ 2 ^ 26) (a b c e) : Bd (Ph E a b c e) 60 (2 ^ 100) :=
  (Bd.sum fun l => Bd.mul (e l) (Bd.sum fun k => Bd.mul (c k) (Bd.sum fun j => Bd.mul (b j) (Bd.sum fun i => Bd.one (a i) (hE i j k l))))).imp_right
    fun h k => (h k).trans (by zify at n; linarith)
theorem head_live {k} (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51) (ok : ∀ r j i, I.live r → 8380417 ∣ I.E b r j i) (hk : ∀ e rho rn rm,
    (∀ r, ¬ I.live r → e r = 0) → ¬ k e rho rn rm (trRead I b rho rn rm [] 0 e)) : ¬ head I k := by
  let E' (s : Fin 64) (a : Fin (2 ^ I.LH)) j i := if I.live (64 * a + s) then I.E b (64 * a + s) j i / 8380417 else 0
  have nd := pts_nodup (p := id) injective_id 8
  have bd := Ph_bd' (E := E') (fun i j k l => by have := hE (64 * j + i) k l; simp only [E', abs_le] at *; split <;> omega) (by
    have := Nat.pow_le_pow_right two_pos I.ok.2.2.2; simp; omega)
  refine live fun ω r => live (fun c => ?_) (by omega) (r _ (bd ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  let x := rdl c
  let e r := if I.live r then bar x (ω.2.1 (.ofNat _ (r / 64))) * bar x (ω.1 (.ofNat _ r)) else 0
  let rho : Fin 8 → Fl := fun j => bar x (ω.2.2.1 j)
  let Eh (i : ℕ) : Fl := ∑ r ∈ range (2 ^ (6 + I.LH)), (∑ j, rho j * I.E b r j i) * e r
  refine rounds_live lrd2_onto (fun i => (At.tab nd (fun i => bar x (ω.2.2.2 i)) i).mul (At.tab nd Eh i)) (fun y r => ?_) _ nd (by omega) _ _ ?_
  swap
  · rw [op_pl _ nd fun m => m (fun i => bar x (ω.2.2.2 i)) * m Eh, pts_len, sum_N fun i => bar x (ω.2.2.2 i) *
      ∑ r ∈ range (2 ^ (6 + I.LH)), (∑ j, rho j * I.E b r j i) * e r]
    simp only [Ph, eval₂_finset_sum, eval₂_mul, eval₂_C]
    refine (mul_sum ..).trans (sum_congr rfl fun i _ => (mul_left_comm ..).trans (congrArg _ ?_))
    simp only [sum_mul]; rw [sum_comm (s := range _), mul_sum]
    refine sum_congr rfl fun j _ => (congrArg (fun t => 8380417 * (rho j * t)) (rows_sum I x ω.1 ω.2.1 fun r => I.E b r j i / 8380417).symm).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [e]; split
    · next l => obtain ⟨u, q⟩ := ok r j i l; rw [q, Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring
    · simp
  replace r := r _ rfl
  have ln : ((vs 8).map y).length = 8 := by simp [pts_len]
  generalize (vs 8).map y = rn at *
  let Φ (m : (ℕ → Fl) → Fl) := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * ((∑ j, rho j * m fun u => I.ap b (I.Tm j u) r) *
    (∑ d : N, m (fun u => h0 I rn (1 * u + d.val)) * I.ap b (I.Cm d) r) + m (fun u => if u = 0 then 1 else 0) *
    ∑ j, rho j * (ml rn (fun i => I.ap b (I.M j i) r) + ml rn fun i => I.M0 j i))
  refine rounds_live lrd2_onto (f := fun y => Φ (ml ((vs 8).map y))) (fun i => .sum _ fun r => (At.const _).mul
    (((At.sum _ fun j => (At.const _).mul (At.tab nd _ i)).mul (At.sum _ fun d => (At.tab nd _ i).mul (At.const _))).add
      (((At.tab nd _ i).mul (At.const _)).mono one_le_two))) (fun y q => hk e rho _ _ (fun r l => if_neg l)
        ((congrArg (k e rho rn _) (sum_congr rfl fun r _ => ?_ : trRead I b rho rn ((vs 8).map y) [] 0 e = Φ (ml ((vs 8).map y)))).mpr q)) _ nd (by omega) _ _ (Eq.symm ?_) r
  · have z : ∀ l : List Fl, ml l (fun u => if u = 0 then 1 else 0) = eqL l 0 := fun l => by simp [ml]
    simp only [fm, wa, wb, wL, cL, z, foldL_eq, ← fm_ml, zero_pow two_ne_zero, zero_mul, sub_zero, add_zero, mul_add, sum_add_distrib,
      Img.ap.eq_1 I b (I.Cm _), Int.cast_sum, Int.cast_mul, sum_mul (univ : Finset (Fin 8)), sum_mul (univ : Finset N) _ (Int.cast _), mul_assoc,
      sum_comm (s := (univ : Finset Ce)), ← mul_sum (univ : Finset Ce), e]
  · rw [op_pl _ nd Φ, pts_len, sum_comm, ml_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [ml_mul, mul_comm _ (e r), ← mul_sum, sum_add_distrib, ← sum_mul, sum_ite_eq', if_pos (by simp), one_mul, ml_sum]
    simp only [sum_mul (univ : Finset (Fin 8))]
    rw [sum_comm, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    have f4 := negacyclic_fold (I.Del : Fl) (fun i => eqL rn i.val) (fun d => I.ap b (I.Cm d) r) fun m => I.ap b (I.Tm j m) r
    simp only [mul_comm (rho j), ml_mul, Img.E, Int.cast_sub, Int.cast_add, Int.cast_mul, nm_cast, sub_eq_add_neg, ml_add, ← neg_mul, mul_right_comm _ (rho j),
      ← sum_mul, ← add_mul]
    refine congrArg (· * _) ((add_comm ..).trans (congrArg _ ?_))
    rw [ml, ln]
    refine ((sum_N' fun u m => (I.ap b (I.Tm j m) r : Fl) * ∑ d : N, h0 I rn (1 * u + d.val) * I.ap b (I.Cm d) r).trans ?_).trans
      (f4.symm.trans ?_)
    swap
    · rw [← sum_N' fun u i => eqL rn u * (-(I.Del : Fl) * nm (fun d => (I.ap b (I.Cm d) r : Fl)) (fun m => I.ap b (I.Tm j m) r) i)]
      simp only [Int.cast_neg]
    refine sum_congr rfl fun m _ => (mul_sum ..).trans (sum_congr rfl fun d _ => ?_)
    have := m.val_lt; have := d.val_lt
    rw [one_mul, h0, ZMod.val_add]; split
    · rw [Nat.mod_eq_of_lt ‹_›]; ring
    · rw [show (m.val + d.val) % 256 = m.val + d.val - 256 by omega]; ring
/-- all rows true: the run is not doomed, if the continuation is not doomed on the true claim -/
theorem honestMT {NRB k} (hk : ∀ th cj rz rw a mu, ¬ k th cj rz rw a mu (mu * lane I b (fun x => (F.lift x).eval₂ F.ι th) cj rz rw))
    (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51) (ok : ∀ r, I.live r → (∀ j i, 8380417 ∣ I.E b r j i) ∧ I.D b r = 0) :
    ¬ head I fun e rho rn rm v => n1 v fun ri et v => fRead I rho rn rm ri et e v (tail I F (drawStep I F NRB k)) :=
  head_live I b hE (fun r j i l => (ok r l).1 j i) fun _ _ _ _ sp => n1_live I b (fun r => by
    by_cases l : I.live r; simp [(ok r l).2]; simp [sp r l]) fun _ _ => fRead_live I b sp (tail_live I b F fun _ _ _ _ => live fun _ => hk _ _ _ _ _ _)
theorem honestML {NRB k} (hk : ∀ th cj rz rw a mu, ¬ k th cj rz rw a mu (mu * lane I b (fun x => (F.lift x).eval₂ F.ι th) cj rz rw))
    (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51) (ok : ∀ r j i, I.live r → 8380417 ∣ I.E b r j i) :
    ¬ head I fun e rho rn rm v => fRead I rho rn rm [] 0 e v (tail I F (drawStep I F NRB k)) :=
  head_live I b hE ok fun _ _ _ _ sp => fRead_live I b sp (tail_live I b F fun _ _ _ _ => live fun _ => hk _ _ _ _ _ _)
end EitherOrderSigning.SignatureRows
#print axioms EitherOrderSigning.SignatureRows.honestMT
#print axioms EitherOrderSigning.SignatureRows.honestML
