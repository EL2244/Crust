import SigningProofs.SealVerifierDefs
/-! Proofs of LaneOneSound and LaneManySound. -/
namespace EitherOrderSigning.SignatureRows
open DecisionTreeGames Round RoundByRound RingIntegerLemmas OneMessageSigner RoundingExtraction Polynomial Finset Function
section
variable {R S : Type} [CommRing R] [CommRing S]
theorem eqL_map (ψ : R →+* S) (l : List R) : ∀ i, ψ (eqL l i) = eqL (l.map ψ) i := by
  induction l with
  | nil => simp [eqL]
  | cons x l ih => intro i; simp only [eqL, List.map_cons, map_mul, ih]; split <;> simp
theorem eqL_deg (l : List R[X]) (h : ∀ p ∈ l, p.natDegree ≤ 126) : ∀ i, (eqL l i).natDegree ≤ 126 * l.length := by
  induction l with
  | nil => simp [eqL]
  | cons x l ih =>
    intro i
    have a := h x (.head _); have := ih (fun p m => h p (.tail _ m)) (i / 2)
    have : (if i % 2 = 1 then x else 1 - x).natDegree ≤ 126 := by split; exact a; exact (natDegree_sub_le ..).trans (by simpa using a)
    exact natDegree_mul_le.trans (by rw [List.length_cons]; omega)
theorem ml_add (l : List R) (T U) : ml l (fun i => T i + U i) = ml l T + ml l U := by simp only [ml, mul_add, sum_add_distrib]
theorem ml_mul (l : List R) (T c) : ml l (fun i => T i * c) = ml l T * c := by simp only [ml, sum_mul, mul_assoc]
theorem ml_sum {ι} (s : Finset ι) (l : List R) (T : ι → ℕ → R) : ml l (fun i => ∑ a ∈ s, T a i) = ∑ a ∈ s, ml l (T a) := by
  simp only [ml, mul_sum]; exact sum_comm
theorem ml_ml (l l' : List R) (T : ℕ → ℕ → R) : ml l (fun i => ml l' (T i)) = ml l' fun j => ml l (T · j) := by
  simp only [ml, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
theorem foldL_eq (l : List R) : ∀ s h d, foldL l s h d = ml l fun m => h (s * m + d) := by
  induction l with
  | nil => simp [foldL, ml, eqL]
  | cons x l ih =>
    intro s h d
    rw [foldL, ih, ml_cons, ml_add, mul_comm (1 - x), mul_comm x, ← ml_mul, ← ml_mul]
    congr 2 <;> funext m <;> rw [mul_comm] <;> congr 2 <;> ring
theorem sum_mul_range (A B : ℕ) (f : ℕ → R) : ∑ r ∈ range (B * A), f r = ∑ a ∈ range A, ∑ c ∈ range B, f (B * a + c) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem sum_N (f : N → R) : ∑ i ∈ range (2 ^ 8), f i = ∑ i, f i :=
  (Fin.sum_univ_eq_sum_range (fun i => f i) 256).symm.trans (sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val (n := 256) i))
theorem sum_N' (f : ℕ → N → R) : ∑ i ∈ range (2 ^ 8), f i i = ∑ i, f i.val i :=
  (sum_congr rfl fun (i : ℕ) m => congrArg (f · (i : N)) (ZMod.val_cast_of_lt (n := 256) (mem_range.1 m)).symm).trans (sum_N fun i => f i.val i)
theorem sum_cut {n m : ℕ} (h : n ≤ m) (f : ℕ → R) : ∑ i ∈ range m, (if i < n then f i else 0) = ∑ i ∈ range n, f i := by
  rw [← sum_filter]; congr 1; ext; simp; omega
end
theorem hit_l' (d g : ℕ) (h : 2 * (d + 1) ≤ 2 ^ g) : Hit rdl d (2 ^ g / 2 ^ 128) := Hit.mono (hit_rdl d) (by
  have : (2 * (d + 1) : ℝ) ≤ 2 ^ g := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
theorem poly3 {a b c d a' b' c' d' : Fl} (ne : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d')) :
    Pr (fun x => a + rdl x * b + rdl x ^ 2 * c + rdl x ^ 3 * d = a' + rdl x * b' + rdl x ^ 2 * c' + rdl x ^ 3 * d') ≤ 2 ^ 3 / 2 ^ 128 := by
  have dg : ∀ a b c d : Fl, (Polynomial.C a + Polynomial.X * Polynomial.C b + Polynomial.X ^ 2 * Polynomial.C c + Polynomial.X ^ 3 * Polynomial.C d).natDegree ≤ 3 :=
    fun _ _ _ _ => by compute_degree
  simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using root_le (hit_l' 3 3 (by norm_num)) (fun e => ne
    ⟨by simpa using congrArg (·.coeff 0) e, by simpa [coeff_X, coeff_C] using congrArg (·.coeff 1) e,
     by simpa [coeff_X, coeff_C] using congrArg (·.coeff 2) e, by simpa [coeff_X, coeff_C] using congrArg (·.coeff 3) e⟩) (dg a b c d) (dg a' b' c' d')
variable {Ce : Type} [Fintype Ce] (I : Img Ce) (b : ℕ → ℕ → Bool)
section
variable {K' K : Type} [CommRing K'] [IsDomain K'] [CharP K' 2] [CommRing K] [IsDomain K] (F : Fld I.LN I.LW K' K)
omit [Fintype Ce] [CharP K' 2] [IsDomain K'] in
theorem lane_map {R S} [CommRing R] [CommRing S] (ψ : R →+* S) (ph : K' → R) (cj rz rw) :
    ψ (lane I b ph cj rz rw) = lane I b (fun a => ψ (ph a)) cj rz rw := by
  simp only [lane, map_sum, map_mul, eqL_map, List.map_map, bit, map_natCast]; rfl
omit [Fintype Ce] in
theorem tail_ok {k} (hk : Next I b F k) {ka y : ℕ → Fl} {v1 : Fl}
    (ne : v1 ≠ ∑ j ∈ range I.n, y j * ∑ i ∈ range (2 ^ (6 + I.LW)), ka i * bit (b j i)) : tail I F k ka y v1 := by
  have hh : ∀ d g : ℕ, 2 * d ≤ 2 ^ g → Hit F.φ' d (2 ^ g / 2 ^ 128) := fun d g h => Hit.mono (F.hit' d) (by
    have : (2 * d : ℝ) ≤ 2 ^ g := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have two := CharTwo.two_eq_zero (R := K')
  have nd : ∀ {p p' : ℕ → Vr} (i j), Injective p → Injective p' → (∀ a c, p a ≠ p' c) → (pts p i ++ pts p' j).Nodup := fun i j a c d =>
    List.nodup_append.2 ⟨pts_nodup a _, pts_nodup c _, fun _ m _ m' => let ⟨_, _, e⟩ := mem_pts.1 m; let ⟨_, _, e'⟩ := mem_pts.1 m'; e ▸ e' ▸ d _ _⟩
  have nj := pts_nodup (p := Vr.cj) (fun _ _ => Vr.cj.inj) I.LN
  have nr := nd (p := .z) (p' := .w) 6 I.LW (fun _ _ => Vr.z.inj) (fun _ _ => Vr.w.inj) nofun
  unfold tail; intro cj nv B b1 chk
  set yn : ℕ → ℕ := fun j => if j < I.n then (y j).val else 0
  let lA j i := leaf F.g (ka i).val (b j i)
  let lB t j : K' := 1 + bit ((yn j).testBit t) * (tr (lA j) (5 + I.LW + 1) 0 + 1)
  obtain ⟨t, lt, nb⟩ : ∃ t < 127, B t ≠ tr (lB t) I.LN 0 := by
    by_contra h; push_neg at h
    have := (check_iff_mod_l (I := Fin (2 ^ (6 + I.LW))) (J := Fin (2 ^ I.LN)) F.g F.ord (fun i => (ka i).val) (fun j i => b j i) (fun j => yn j)
      (fun j => by simp only [yn]; split; exact (y j).val_lt.trans (by norm_num); norm_num) v1.val).1 (by
        rw [← chk]; refine prod_congr rfl fun t m => ?_
        simp only [h t (mem_range.1 m), tr_prod, lB, lA, mul_zero, zero_add, Finset.prod_range, show 5 + I.LW + 1 = 6 + I.LW by omega]; rfl)
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 this
    refine ne ?_
    rw [← sum_cut I.ok.1, Finset.sum_range, ← ZMod.natCast_zmod_val v1, ← Int.cast_natCast, ← this]; push_cast
    refine sum_congr rfl fun j _ => ?_
    simp only [yn]; split
    · rw [Finset.sum_range, ZMod.natCast_zmod_val]; congr 1; exact sum_congr rfl fun i _ => by cases b j i <;> simp [bit]
    · simp
  refine .of ((ml_sep (hh 1 1 le_rfl) (by positivity) 7 B (fun t => tr (lB t) I.LN 0) ⟨t, by omega, nb⟩).trans (by norm_num)) fun c q => ?_
  intro x0
  refine layers_ok (hh 1 1 le_rfl) (hh 2 2 le_rfl) (leaf := lB) (fun j => List.nodup_append.2 ⟨by decide, pts_nodup (fun _ _ => Vr.cj.inj) _,
    fun a m _ m' => let ⟨_, _, e'⟩ := mem_pts.1 m'; e' ▸ fun r => by simp [r, cbs] at m⟩) (fun j => (F.perm.1 j).1) _ _ _ _ (fun x v n => ?_)
    (by simp [node, pts, ml.eq_1 [], eqL, cbs, List.map_ofFn, -List.ofFn_succ]; exact q)
  intro e
  refine rounds_ok (hh 3 3 (by norm_num)) cub_form (fun i => ((At.tab nj e i).mul (At.tab nj (fun j => tr (lA j) (5 + I.LW) 0) i)).mul
    (At.tab nj (fun j => tr (lA j) (5 + I.LW) 1) i)) (fun x v n => fin_ok (hh 1 1 le_rfl) n fun t v n => ?_) _ (F.perm.2.1.nodup_iff.2 nj) _ _ fun r => n ?_
  swap
  · rw [op_perm F.perm.2.1, op_pl _ nj fun m => m e * m (fun j => tr (lA j) (5 + I.LW) 0) * m fun j => tr (lA j) (5 + I.LW) 1, pts_len] at r
    have : node cbs .cj lB 0 (0 + I.LN) x = 1 + ∑ j ∈ range (2 ^ I.LN), (e j * tr (lA j) (5 + I.LW) 0 * tr (lA j) (5 + I.LW) 1 + e j) := by
      simp only [node, tr, zero_add, ml_ml (cbs.map x), lB, ml_add, ml_mul, ml_const]
      rw [ml, List.length_map, pts_len]; exact congrArg _ (sum_congr rfl fun j _ => by simp only [e, cj]; ring)
    rw [this, sum_add_distrib, ← r]; linear_combination (-1 - ∑ j ∈ range (2 ^ I.LN), e j) * two
  refine layers_ok (hh 1 1 le_rfl) (hh 2 2 le_rfl) (leaf := lA) (fun j => nd _ _ (fun _ _ => Vr.cj.inj) (fun _ _ => Vr.cp.inj) nofun)
    (fun j => (F.perm.1 j).2) _ _ _ _ (fun x v n => ?_) (by
      rw [node, List.map_congr_left (g := x) fun a m => update_of_ne (by obtain ⟨_, _, rfl⟩ := mem_pts.1 m; nofun) ..]
      simpa [pts, ml_cons, ml.eq_1 [], eqL, ml_add, mul_comm (1 - t), mul_comm t, ml_mul] using n)
  set U : ℕ → K' := fun i => eqL ((pts Vr.cp (6 + I.LW)).map x) i * ((F.g ^ ((ka i).val : ℤ) : K'ˣ) + 1)
  refine rounds_ok (hh 2 2 le_rfl) quad_form (fun i => (At.tab nr (fun i => ml (cj.map x) fun j => bit (b j i)) i).mul (At.tab nr U i))
    (fun u v n V dv ck => ?_) _ (F.perm.2.2.nodup_iff.2 nr) _ _ fun r => n ?_
  swap
  · rw [op_perm F.perm.2.2, op_pl _ nr fun m => m (fun i => ml (cj.map x) fun j => bit (b j i)) * m U, List.length_append, pts_len, pts_len] at r
    have : node cj .cp lA 0 (1 + (5 + I.LW)) x = 1 + ∑ i ∈ range (2 ^ (6 + I.LW)), ml (cj.map x) (fun j => bit (b j i)) * U i := by
      simp only [node, tr, ml_ml (cj.map x), lA, leaf, ml_add, ml_mul, ml_const, show 1 + (5 + I.LW) = 6 + I.LW by omega]
      rw [ml, List.length_map, pts_len]; exact congrArg _ (sum_congr rfl fun j _ => by simp only [U, bit]; ring)
    rw [this, ← r]; linear_combination -two
  have L := I.ok
  obtain ⟨i, ni⟩ : ∃ i, V.coeff i ≠ (lane I b F.lift (cj.map x) ((pts Vr.z 6).map u) ((pts Vr.w I.LW).map u)).coeff i := by
    by_contra h; push_neg at h
    refine n (ck.trans (congrArg (· * _) ?_))
    rw [Polynomial.ext h, lane_map, ml_ml, List.map_append]
    simp only [ml_append]
    simp only [lane, (F.lr _).1, List.map_id', ml, List.length_map, cj, pts_len]
  refine .of ((root_map F.ι (F.hit (128 * nv - 1)) (fun e => ni (F.ι.injective e)) (by omega) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans ((add_le_add (eqL_deg _ (fun p m => let ⟨_, _, e⟩ := List.mem_map.1 m; e ▸ (F.lr _).2) j)
      (natDegree_sum_le_of_forall_le (n := 126 + 126) _ _ fun w _ => natDegree_mul_le.trans (add_le_add (F.lr _).2
        (natDegree_sum_le_of_forall_le _ _ fun z _ => natDegree_mul_le.trans (by simpa [bit] using (F.lr _).2))))).trans
      (by simp only [List.length_map, cj, pts_len]; omega)))).trans ?_) fun c q => hk _ _ _ _ _ fun r => q ?_
  · gcongr; exact_mod_cast show 128 * nv - 1 ≤ 2 ^ (if 16 < nv then 12 else 11) by split <;> omega
  · exact r.trans (lane_map I b (eval₂RingHom F.ι (F.φ c)) ..).symm
end
def fm (w : Ce → Fl) (r : ℕ) : Fl := ∑ c, w c * I.val b r c
def tb (w : Ce → Fl) (c0 : Fl) (r : ℕ) : Fl := if I.live r then fm I b w r + c0 else 0
theorem fm_ml (l : List Fl) (U : ℕ → Ce → ℤ) (r) : ∑ c, ml l (fun i => U i c) * I.val b r c = ml l fun i => I.ap b (U i) r := by
  simp only [Img.ap, Int.cast_sum, Int.cast_mul, ml_sum, ml_mul]
theorem affine (lo hi : List Fl) (hl : lo.length = I.lt) (hh : hi.length = I.LN) (w c0) :
    ml (lo ++ hi) (tb I b w c0) - (c0 - ∑ c, w c * I.off c) * (∑ s ∈ range I.T, eqL lo s) * ∑ j ∈ range I.n, eqL hi j =
    ∑ j ∈ range I.n, eqL hi j * ∑ i ∈ range (2 ^ (6 + I.LW)), (∑ s ∈ range I.T, eqL lo s * ∑ c, w c * I.wt s c i) * bit (b j i) := by
  have : ∀ j, ml lo (fun s => tb I b w c0 (2 ^ lo.length * j + s)) = if j < I.n then (∑ i ∈ range (2 ^ (6 + I.LW)),
      (∑ s ∈ range I.T, eqL lo s * ∑ c, w c * I.wt s c i) * bit (b j i)) + (c0 - ∑ c, w c * I.off c) * ∑ s ∈ range I.T, eqL lo s else 0 := fun j => by
    rw [ml, hl, sum_congr rfl (g := fun s => if j < I.n then if s < I.T then eqL lo s * (∑ i ∈ range (2 ^ (6 + I.LW)),
      (∑ c, w c * I.wt s c i) * bit (b j i) + (c0 - ∑ c, w c * I.off c)) else 0 else 0) fun s m => by
        have m := mem_range.1 m
        simp only [tb, fm, Img.live, Img.val, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod, Nat.div_eq_of_lt m, Nat.mod_eq_of_lt m,
          add_zero, ← ite_and, mul_ite, mul_zero, bit]
        congr 2; push_cast; simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]; rw [sum_comm]; ring]
    split
    · rw [sum_cut I.ok.2.1]; simp only [mul_add, sum_add_distrib, mul_sum (range _), sum_mul (range _), mul_assoc]; rw [sum_comm]; simp only [mul_comm]
    · simp
  rw [ml_append, ml, hh]; simp only [this, mul_ite, mul_zero, sum_cut I.ok.1, mul_add, sum_add_distrib, ← sum_mul]; ring
variable {rho : Fin 8 → Fl} {rn rm ri : List Fl} {et v : Fl} {e : ℕ → Fl}
variable (rho rn rm ri et e) in
def trRead : Fl := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * (fm I b (wa I rho rm) r * fm I b (wb I rn rm) r +
  (fm I b (wL I rho rn rm et) r + cL I rho rn rm et) + et * fm I b (wn I ri) r ^ 2)
theorem fRead_ok {k} (sp : ∀ r, ¬ I.live r → e r = 0) (ne : v ≠ trRead I b rho rn rm ri et e) (hk : ∀ ka y v1,
    v1 ≠ ∑ j ∈ range I.n, y j * ∑ i ∈ range (2 ^ (6 + I.LW)), ka i * bit (b j i) → k ka y v1) : fRead I rho rn rm ri et e v k := by
  have nd : (pts .inl I.lt ++ pts .inr I.LN : List (ℕ ⊕ ℕ)).Nodup := List.nodup_append.2 ⟨pts_nodup Sum.inl_injective _, pts_nodup Sum.inr_injective _,
    fun _ m _ m' => let ⟨_, _, e⟩ := mem_pts.1 m; let ⟨_, _, e'⟩ := mem_pts.1 m'; e ▸ e' ▸ nofun⟩
  let ta := tb I b (wa I rho rm) 0; let t2 := tb I b (wb I rn rm) 0; let tL := tb I b (wL I rho rn rm et) (cL I rho rn rm et); let tn := tb I b (wn I ri) 0
  refine rounds_ok (hit_l' 3 3 (by norm_num)) lrd3_form (fun i => (At.tab nd e i).mul ((((At.tab nd ta i).mul (At.tab nd t2 i)).add
    ((At.tab nd tL i).mono one_le_two)).add ((At.const et).mul ((At.tab nd tn i).mul (At.tab nd tn i))))) (fun y v n => ?_) _ nd _ _ fun r => ne ?_
  · intro lo hi a a' L m ck
    rw [List.map_append] at n
    refine .of (poly3 (a := L) (b := a) (c := a') (d := m) (a' := ml (lo ++ hi) tL) (b' := ml (lo ++ hi) ta) (c' := ml (lo ++ hi) t2)
      (d' := ml (lo ++ hi) tn) fun ⟨p, q, r, s⟩ => n (by rw [ck, p, q, r, s, sq])) fun c q => hk _ _ _ fun r => q ?_
    rw [← affine I b lo hi (by simp [lo, pts_len]) (by simp [hi, pts_len]) _ (cL I rho rn rm et), sub_left_inj] at r
    rw [r, mul_comm (rdl c), mul_comm (rdl c ^ 2), mul_comm (rdl c ^ 3), ← ml_mul, ← ml_mul, ← ml_mul, ← ml_add, ← ml_add, ← ml_add]
    refine congrArg _ (funext fun r => ?_)
    simp only [ta, t2, tL, tn, tb, fm]; split
    · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
    · simp
  · rw [r, op_pl _ nd fun m => m e * (m ta * m t2 + m tL + et * (m tn * m tn)), List.length_append, pts_len, pts_len, I.ok.2.2.1]
    refine sum_congr rfl fun r _ => ?_
    by_cases l : I.live r
    · simp only [ta, t2, tL, tn, tb, if_pos l, add_zero, sq]
    · simp [sp r l]
theorem n1_ok {k} (ne : v ≠ trRead I b rho rn rm [] 0 e ∨ ∑ r ∈ range (2 ^ (6 + I.LH)), e r * I.D b r ≠ 0)
    (hk : ∀ ri et v, v ≠ trRead I b rho rn rm ri et e → k ri et v) : n1 v k := fun u0 => by
  have nd := pts_nodup (p := id) injective_id 12
  let Φ (m : (ℕ → Fl) → Fl) := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * (m (fun i => I.ap b (I.Xm i) r) * m fun i => I.ap b (I.Xm i) r)
  let u1 := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * (I.B2 - I.ap b I.Nm r : Fl)
  have key : ∀ ri u, ¬ (v = trRead I b rho rn rm [] 0 e ∧ u = Φ (ml ri) ∧ u0 = u1) → Coin 3 fun c => k ri (rdl c) (v + rdl c * u + rdl c ^ 2 * u0) :=
    fun ri u n => .of (poly3 (d := 0) (d' := 0) fun h => n ⟨h.1, h.2.1, h.2.2.1⟩) fun c q => hk _ _ _ fun r => q (by
      simp only [r, mul_zero, add_zero, trRead, Φ, u1, mul_sum (range _), ← sum_add_distrib (s := range _)]
      refine sum_congr rfl fun r _ => ?_
      simp only [fm, wn, fm_ml, wL, cL, sub_mul, sum_sub_distrib, mul_assoc (_ ^ 2), ← mul_sum _ _ (_ ^ 2), Img.ap.eq_1 I b I.Nm]; push_cast; ring)
  by_cases c : v = trRead I b rho rn rm [] 0 e ∧ u0 = u1
  · refine rounds_ok (hit_l' 2 3 (by norm_num)) lrd2_form (f := fun y => Φ (ml ((vs 12).map y))) (fun i => .sum _ fun r =>
      (At.const _).mul ((At.tab nd _ i).mul (At.tab nd _ i))) (fun y u n => key _ _ fun h => n h.2.1) _ nd _ _ fun r => ne.resolve_left (· c.1) ?_
    rw [op_pl _ nd Φ, c.2, pts_len, sum_comm, eq_comm, ← sub_eq_zero, ← sum_sub_distrib] at r
    exact (sum_congr rfl fun r _ => by simp only [Img.D, ← mul_sum, sq]; push_cast; ring).trans r
  · exact rounds_any _ (fun y u => key _ _ fun h => c ⟨h.1, h.2.2⟩) _ _
theorem avg_prod {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (f : Ω × Λ → ℝ) : avg f = avg fun a => avg fun b => f (a, b) := by
  simp only [avg, ← sum_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]
omit [Fintype Ce] in
theorem rows_sum (x : Fl) (el : Fin 64 → Wd) (eh : Fin (2 ^ I.LH) → Wd) (Y : ℕ → ℤ) :
    ∑ r ∈ range (2 ^ (6 + I.LH)), (if I.live r then bar x (eh (.ofNat _ (r / 64))) * bar x (el (.ofNat _ r)) else 0) * Y r =
    ∑ a, bar x (eh a) * ∑ s, bar x (el s) * ((if I.live (64 * a + s) then Y (64 * a + s) else 0 : ℤ) : Fl) := by
  rw [pow_add, sum_mul_range, Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [show 2 ^ 6 = 64 from rfl, Finset.sum_range, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [show Fin.ofNat _ ((64 * a.val + s) / 64) = a from Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt] <;> omega),
    show Fin.ofNat 64 (64 * a.val + s) = s from Fin.ext (by rw [Fin.val_ofNat]; omega)]
  split <;> simp [mul_assoc]
omit [Fintype Ce] in
theorem live_idx {r} (l : I.live r) : ∃ (s : Fin 64) (a : Fin (2 ^ I.LH)), 64 * a.val + s.val = r := by
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (l.1.trans_le I.ok.1)
  rw [← pow_add, add_comm, I.ok.2.2.1, pow_add] at this
  exact ⟨⟨r % 64, by omega⟩, ⟨r / 64, by omega⟩, Nat.div_add_mod ..⟩
theorem f1 {R : Type} [CommRing R] [IsDomain R] {φ : Wd → R} (inj : Injective φ) {H} (E : Fin 64 → Fin H → Fin 8 → N → R) (ne : ∃ i j k l, E i j k l ≠ 0) :
    Pr (fun ω : (Fin 64 → Wd) × (Fin H → Wd) × (Fin 8 → Wd) × (N → Wd) =>
      ∑ l, φ (ω.2.2.2 l) * ∑ k, φ (ω.2.2.1 k) * ∑ j, φ (ω.2.1 j) * ∑ i, φ (ω.1 i) * E i j k l = 0) ≤ 2 ^ 2 / 2 ^ 128 := by
  have := lin4 inj E ne
  rw [show (Fintype.card Wd : ℝ) = 2 ^ 128 by simp; norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num] at this
  simp only [Pr, avg_prod] at this ⊢; convert this
theorem head_D {k} (hD : ∀ r, |I.D b r| ≤ 2 ^ 65) (ne : ∃ r, I.live r ∧ I.D b r ≠ 0) (hk : ∀ (e : ℕ → Fl) rho rn rm v, (∀ r, ¬ I.live r → e r = 0) →
    ∑ r ∈ range (2 ^ (6 + I.LH)), e r * I.D b r ≠ 0 → k e rho rn rm v) : head I k := by
  let D' (s : Fin 64) (a : Fin (2 ^ I.LH)) := if I.live (64 * a + s) then I.D b (64 * a + s) else 0
  refine .of (f1 (φ := bp) (fun _ _ e => bp_inj (congrArg _ e)) (fun s a _ _ => Polynomial.C (D' s a)) (by
    obtain ⟨r, l, n⟩ := ne; obtain ⟨s, a, rfl⟩ := live_idx I l; exact ⟨s, a, 0, 0, C_ne_zero.2 (by rwa [show D' s a = _ from if_pos l])⟩)) fun ω q V _ => ?_
  have bd := Bd.sum fun a => Bd.mul (ω.2.1 a) (Bd.sum fun s => Bd.one (ω.1 s) (show |D' s a| ≤ 2 ^ 65 by simp only [D']; split; exact hD _; norm_num))
  obtain ⟨i, ni⟩ : ∃ i, (∑ a, bp (ω.2.1 a) * ∑ s, bp (ω.1 s) * Polynomial.C (D' s a)).coeff i ≠ 0 := by
    by_contra h; push_neg at h; exact q (by rw [Polynomial.ext (q := 0) h]; simp)
  refine .of (root_map (Int.castRingHom Fl) (hit_l' 30 7 (by norm_num)) (q := 0) (i := i) (fun e => ni (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ 127 - 1)).1 (by simpa only [eq_intCast, coeff_zero, Int.cast_zero] using e)) ((bd.2 i).trans_lt ?_))) bd.1 (by simp))
    fun c q => rounds_any _ (fun y v a _ => rounds_any _ (fun y' v => hk _ _ _ _ _ (fun r l => if_neg l) fun z => q ?_) _ _) _ _
  · have : (2 : ℤ) ^ I.LH ≤ 2 ^ 9 := pow_le_pow_right₀ one_le_two I.ok.2.2.2
    simp only [Fintype.card_fin]; push_cast; omega
  · rw [rows_sum] at z; simp only [eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_zero]; exact z
theorem head_E {k} (hE : ∀ r j i, |I.E b r j i| ≤ 2 ^ 51) (ne : ∃ r j i, I.live r ∧ ¬ 8380417 ∣ I.E b r j i) (hk : ∀ e rho rn rm v,
    (∀ r, ¬ I.live r → e r = 0) → v ≠ trRead I b rho rn rm [] 0 e → k e rho rn rm v) : head I k := by
  let E' (s : Fin 64) (a : Fin (2 ^ I.LH)) j i := if I.live (64 * a + s) then I.E b (64 * a + s) j i else 0
  have nd := pts_nodup (p := id) injective_id 8
  refine .of (f1 bp_inj (fun s a j i => Polynomial.C (E' s a j i : Fq)) (by
    obtain ⟨r, j, i, l, n⟩ := ne; obtain ⟨s, a, rfl⟩ := live_idx I l
    exact ⟨s, a, j, i, C_ne_zero.2 fun e => n (by rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, show E' s a j i = _ from if_pos l] at e)⟩)) fun ω q V hV =>
    .of ((lane_check_modq (Ph_bd (E := E') (fun _ _ _ _ => by simp only [E']; split; exact hE ..; norm_num) (by
      have := Nat.pow_le_pow_right two_pos I.ok.2.2.2; simp; omega) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) hV
      fun z => q (by simp only [Ph, Polynomial.map_sum, Polynomial.map_mul, map_C] at z; exact z)).trans (by norm_num)) fun c q => ?_
  intro x e
  set rho : Fin 8 → Fl := fun j => bar x (ω.2.2.1 j)
  let Eh (i : ℕ) : Fl := ∑ r ∈ range (2 ^ (6 + I.LH)), (∑ j, rho j * I.E b r j i) * e r
  refine rounds_ok (hit_l' 2 3 (by norm_num)) lrd2_form (fun i => (At.tab nd (fun i => bar x (ω.2.2.2 i)) i).mul (At.tab nd Eh i))
    (fun y v n a ck => ?_) _ nd _ _ fun r => q ?_
  swap
  · rw [r, op_pl _ nd fun m => m (fun i => bar x (ω.2.2.2 i)) * m Eh, pts_len, sum_N fun i => bar x (ω.2.2.2 i) *
      ∑ r ∈ range (2 ^ (6 + I.LH)), (∑ j, rho j * I.E b r j i) * e r]
    simp only [Ph, eval₂_finset_sum, eval₂_mul, eval₂_C]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    simp only [sum_mul]; rw [sum_comm (s := range _)]
    refine sum_congr rfl fun j _ => (congrArg _ (rows_sum I x ω.1 ω.2.1 fun r => I.E b r j i).symm).trans ?_
    rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [mul_assoc, mul_comm _ (e r)]; rfl
  have ln : ((vs 8).map y).length = 8 := by simp [pts_len]
  generalize (vs 8).map y = rn at *
  let Φ (m : (ℕ → Fl) → Fl) := ∑ r ∈ range (2 ^ (6 + I.LH)), e r * ((∑ j, rho j * m fun u => I.ap b (I.Tm j u) r) *
    (∑ d : N, m (fun u => h0 I rn (1 * u + d.val)) * I.ap b (I.Cm d) r) + m (fun u => if u = 0 then 1 else 0) *
    ∑ j, rho j * (ml rn (fun i => I.ap b (I.M j i) r) + ml rn fun i => I.M0 j i))
  refine rounds_ok (hit_l' 2 3 (by norm_num)) lrd2_form (f := fun y => Φ (ml ((vs 8).map y))) (fun i => .sum _ fun r => (At.const _).mul
    (((At.sum _ fun j => (At.const _).mul (At.tab nd _ i)).mul (At.sum _ fun d => (At.tab nd _ i).mul (At.const _))).add
      (((At.tab nd _ i).mul (At.const _)).mono one_le_two))) (fun y v n => hk _ _ _ _ _ (fun r l => if_neg l) fun r => n (r.trans
        (sum_congr rfl fun r _ => ?_))) _ nd _ _ fun r => n (ck.trans (congrArg _ ?_))
  · have z : ∀ l : List Fl, ml l (fun u => if u = 0 then 1 else 0) = eqL l 0 := fun l => by simp [ml]
    simp only [fm, wa, wb, wL, cL, z, foldL_eq, ← fm_ml, zero_pow two_ne_zero, zero_mul, sub_zero, add_zero, mul_add, sum_add_distrib,
      Img.ap.eq_1 I b (I.Cm _), Int.cast_sum, Int.cast_mul, sum_mul (univ : Finset (Fin 8)), sum_mul (univ : Finset N) _ (Int.cast _), mul_assoc,
      sum_comm (s := (univ : Finset Ce)), ← mul_sum (univ : Finset Ce), e]
  · rw [r, op_pl _ nd Φ, pts_len, sum_comm, ml_sum]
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
theorem lane_one_sound : LaneOneSound := fun _ _ I b _ _ _ _ _ _ _ F _ hk hE ne =>
  head_E I b hE ne fun _ _ _ _ _ sp n => fRead_ok I b sp n fun _ _ _ => tail_ok I b F hk
theorem lane_many_sound : LaneManySound := fun _ _ I b _ _ _ _ _ _ _ F _ hk hE hD ne => ne.elim
  (fun ne => head_E I b hE ne fun _ _ _ _ _ sp n => n1_ok I b (.inl n) fun _ _ _ n => fRead_ok I b sp n fun _ _ _ => tail_ok I b F hk)
  fun ne => head_D I b hD ne fun _ _ _ _ _ sp n => n1_ok I b (.inr n) fun _ _ _ n => fRead_ok I b sp n fun _ _ _ => tail_ok I b F hk
end EitherOrderSigning.SignatureRows
#print axioms EitherOrderSigning.SignatureRows.lane_one_sound
#print axioms EitherOrderSigning.SignatureRows.lane_many_sound
