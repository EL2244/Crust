import SigningProofs.SealLaneProofs
/-! Instances: the fields K', K with their round orders; the image of the many-message class, word by word.
    A row that misses R leaves the verifier doomed. -/
namespace EitherOrderSigning.SignatureRows
open DecisionTreeGames Round RoundByRound RingIntegerLemmas RoundingExtraction Polynomial Finset Function
abbrev N := OneMessageSigner.N
noncomputable def P7 : (ZMod 2)[X] := X ^ 127 + X + 1
noncomputable def P8 : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1
theorem m7 : P7.Monic ∧ P7.natDegree = 127 := ⟨by unfold P7; monicity!, by unfold P7; compute_degree!⟩
theorem m8 : P8.Monic ∧ P8.natDegree = 128 := ⟨by unfold P8; monicity!, by unfold P8; compute_degree!⟩
theorem e78 {R} [CommRing R] (g : ZMod 2 →+* R) (x) : eval₂ g x P7 = x ^ 127 + x + 1 ∧ eval₂ g x P8 = x ^ 128 + x ^ 7 + x ^ 2 + x + 1 := by
  unfold P7 P8; simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one, and_self]
def kCols := BinaryFields.adjoin P7 126 m7.1 m7.2 (BinaryFields.order127 ((e78 ..).1.symm.trans (AdjoinRoot.eval₂_root _)))
def kIv := BinaryFields.adjoin P8 127 m8.1 m8.2 (BinaryFields.order128 ((e78 ..).2.symm.trans (AdjoinRoot.eval₂_root _)))
instance : IsDomain (AdjoinRoot P7) := kCols.1.isDomain
instance : IsDomain (AdjoinRoot P8) := kIv.1.isDomain
instance : CharP (AdjoinRoot P7) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
instance : CharP (AdjoinRoot P8) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
theorem unit7 : IsUnit (AdjoinRoot.root P7) := (orderOf_pos_iff.1 (kCols.2.2 ▸ by norm_num)).isUnit
noncomputable def fld (LN LW : ℕ) : Fld LN LW (AdjoinRoot P7) (AdjoinRoot P8) where
  g := unit7.unit
  ord := orderOf_units.symm.trans kCols.2.2
  φ' c := BinaryFields.ev (.root P7) c
  φ c := BinaryFields.ev (.root P8) c
  hit' := hit_K' _ m7.1 m7.2
  hit := hit_K _ m8.1 m8.2
  red := AdjoinRoot.mk P7
  lift := AdjoinRoot.modByMonicHom m7.1
  lr a := ⟨AdjoinRoot.mk_leftInverse m7.1 a, AdjoinRoot.induction_on _ a fun p => Nat.le_of_lt_succ
    ((natDegree_modByMonic_lt p m7.1 fun e => by simpa [e] using m7.2).trans_eq m7.2)⟩
  ι := algebraMap _ _
  oB j := pts .cj j ++ cbs
  oA k := let kb := if k = LW + 4 then 4 else if k = LW + 5 then min (LN - 3) 6 else 0; let l := pts Vr.cj LN
    (l.drop 3).take kb ++ (pts .cp k ++ (l.take 3 ++ (l.drop 3).drop kb))
  oC := pts .cj LN
  oS := (pts Vr.z 6 ++ pts Vr.w LW).reverse
  perm := ⟨fun _ => ⟨List.perm_append_comm, (List.perm_append_comm_assoc ..).trans (List.perm_append_comm.trans (.append_right _
    ((List.perm_append_comm_assoc ..).trans (by simp only [List.take_append_drop]; rfl))))⟩, .refl _, List.reverse_perm _⟩

section
variable {Ce : Type} [Fintype Ce] [DecidableEq Ce]
def mat (f : (Ce → ℤ) → ℤ) (c : Ce) : ℤ := f fun j => if c = j then 1 else 0
theorem ap_mat (I : Img Ce) (b r) {f} (h : ∀ u v, f (u + v) = f u + f v) : I.ap b (mat f) r = f (I.val b r) :=
  ((LinearMap.pi_apply_eq_sum_univ (AddMonoidHom.mk' f h).toIntLinearMap _).trans (sum_congr rfl fun _ _ => mul_comm ..)).symm
/-- bit q of cell c of row s sits at place pos s c q and weighs ws c q -/
def lay (ws : Ce → List ℤ) (pos : ℕ → Ce → ℕ → ℕ) (s : ℕ) (c : Ce) (i : ℕ) : ℤ := ∑ q ∈ range (ws c).length, if pos s c q = i then (ws c).getD q 0 else 0
omit [Fintype Ce] [DecidableEq Ce] in
theorem val_lay (I : Img Ce) {ws pos} (e : I.wt = lay ws pos) (b r c) : I.val b r c = wsum (ws c)
    (fun q => pos (r % 2 ^ I.lt) c q < 2 ^ (6 + I.LW) && b (r / 2 ^ I.lt) (pos (r % 2 ^ I.lt) c q)) - I.off c := by
  simp only [Img.val, e, lay, sum_mul, wsum]; rw [sum_comm]
  refine congrArg (· - _) (sum_congr rfl fun q _ => ?_)
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]; split <;> cases b _ _ <;> simp [*, bit]
end
theorem nmul_add (a x y : N → ℤ) (i) : nmul a (fun m => x m + y m) i = nmul a x i + nmul a y i := by simp only [nmul, mul_add, sum_add_distrib]
theorem row_bound {J} [Fintype J] (a z : J → N → ℤ) {B : ℤ} (h : ∀ j m, |z j m| ≤ B) (b0 : 0 ≤ B) (i) :
    |∑ j, nmul (a j) (z j) i| ≤ (∑ j, ∑ m, |a j m|) * B :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => nmul_bound _ _ _ B b0 le_rfl (h j) _).trans_eq (sum_mul ..).symm)

namespace ManyImage
inductive Ce | x (p : Fin 16) (m : N) | w (k : Fin 6) (m : N) | t (k : Fin 6) (m : N) | z (u : N) | s (a : Fin 2) (m : N) | n
  deriving DecidableEq, Fintype
/-- class data and load tests -/
structure Par where
  A : Fin 6 → Fin 10 → N → ℤ
  b0 : Fin 6 → N → ℤ
  S : Fin 2 → N → N → ℤ
  (Del gam T1 B2 : ℤ)
  (n T lt LN LH : ℕ)
  ok : n ≤ 2 ^ LN ∧ T ≤ 2 ^ lt ∧ lt + LN = 6 + LH ∧ LH ≤ 9
  load : |Del| < 2 ^ 10 ∧ |gam| < 2 ^ 15 ∧ (2 ^ 16 ≤ T1 ∧ T1 < 2 ^ 17) ∧ (0 ≤ B2 ∧ B2 < 2 ^ 63) ∧
    (∀ k, ∑ p, ∑ m, |A k p m| + ∑ m, |b0 k m| < 2 ^ 34) ∧ ∀ a i, T1 + (∑ u, |S a i u|) * 8 < 8380417
variable (p : Par)
def ws : Ce → List ℤ
  | .x j _ => bin (if j < 10 then 17 else 18) | .w .. => bin 8 | .t .. => bin 14 | .z _ => bin 3 ++ [-8]
  | .s .. => bin 17 ++ [2 * p.T1 + 1 - 2 ^ 17] | .n => bin 64
def off : Ce → ℤ | .x j _ => if j < 10 then 2 ^ 16 else 2 ^ 17 | _ => 0
def pos0 : Ce → ℕ → ℕ
  | .x j m, q => let i := 256 * j + m.val; if q < 16 then 16 * i + q else if q = 16 then 64 * 1024 + i else 64 * 1088 + (i - 2560)
  | .w k m, q => 64 * 1112 + 8 * (256 * k + m.val) + q
  | .t k m, q => 64 * (1304 + 32 * ((6 * q + k) / 8) + m.val / 8) + 8 * (m.val % 8) + (6 * q + k) % 8
  | .z u, q => 64 * 1656 + 256 * q + u.val
  | .s a m, q => let i := 256 * a + m.val; if q < 16 then 64 * 1672 + 16 * i + q else 64 * 1800 + 512 * (q - 16) + i
  | .n, q => 64 * 1816 + q
def pos (s : ℕ) (c : Ce) (q : ℕ) : ℕ := 64 * 1824 * s + pos0 c q
def ring (v : Ce → ℤ) (k : Fin 6) (i : N) : ℤ := ∑ j : Fin 10, nmul (p.A k j) (fun m => v (.x (j.castAdd 6) m)) i +
  nmul (p.b0 k) (fun u => v (.z u)) i + v (.x (k.natAdd 10) i) - p.gam * v (.w k i)
def form (v : Ce → ℤ) (a : Fin 2) (i : N) : ℤ := ∑ u, p.S a i u * v (.z u)
def img : Img Ce := { p with
  LW := 11 + p.lt, wt := lay (ws p) pos, off
  M := Fin.append (m := 6) (n := 2) (fun k i => mat (ring p · k i)) fun a i => mat fun v => form p v a i - v (.s a i)
  M0 := Fin.append (m := 6) (n := 2) (fun _ _ => 0) fun _ _ => p.T1
  Tm := Fin.append (m := 6) (n := 2) (fun k m => mat (· (.t k m))) fun _ _ => mat fun _ => 0
  Cm u := mat (· (.z u)), Xm i := mat (· (.x (.ofNat _ (i / 256)) i)), Nm := mat (· .n) }
/-- R' on the values of a row; the parity line is bit0 -/
structure R' (v : Ce → ℤ) : Prop where
  eq : ∀ k i, 8380417 ∣ ring p v k i - p.Del * nmul (fun u => v (.z u)) (fun m => v (.t k m)) i
  sp : ∀ a i, |form p v a i| ≤ p.T1
  norm : ∑ j, ∑ m, v (.x j m) ^ 2 ≤ p.B2
variable (b : ℕ → ℕ → Bool) (r : ℕ)
/-- ranges, for ALL bits -/
theorem rng : let v := (img p).val b r; (∀ j m, -off (.x j m) ≤ v (.x j m) ∧ v (.x j m) < off (.x j m)) ∧ (∀ k m, 0 ≤ v (.w k m) ∧ v (.w k m) ≤ 255) ∧
    (∀ k m, 0 ≤ v (.t k m) ∧ v (.t k m) < 2 ^ 14) ∧ (∀ u, -8 ≤ v (.z u) ∧ v (.z u) ≤ 7) ∧ (∀ a m, 0 ≤ v (.s a m) ∧ v (.s a m) ≤ 2 * p.T1) ∧
    0 ≤ v .n ∧ v .n < 2 ^ 64 := by
  have h : ∀ c {lo hi}, Reach (ws p c) lo hi → lo - off c ≤ (img p).val b r c ∧ (img p).val b r c ≤ hi - off c := fun c _ _ h => by
    rw [val_lay _ rfl]; exact ((h _).1 ⟨_, rfl⟩).imp (sub_le_sub_right · _) (sub_le_sub_right · _)
  have t := p.load.2.2.1
  refine ⟨fun j m => ?_, fun k m => h (.w k m) (bin_reach 8), fun k m => ?_, fun u => h (.z u) ((bin_reach 3).snoc _ (by decide)), fun a m => ?_, ?_⟩
  · have := h (.x j m) (bin_reach _); simp only [off] at *; split at this <;> simp only [*, if_true, if_false] <;> omega
  · have := h (.t k m) (bin_reach 14); simp only [off] at this; omega
  · have := h (.s a m) ((bin_reach 17).snoc _ (by rw [abs_le]; omega)); simp only [off] at this; omega
  · have := h .n (bin_reach 64); simp only [off] at this; omega
/-- z0 mod 2 is the bit in words 1656-1659, the Out lanes of H's last call -/
theorem bit0 (u : N) : (img p).val b r (.z u) % 2 = (b (r / 2 ^ p.lt) (64 * (1824 * (r % 2 ^ p.lt) + 1656) + u.val)).toInt := by
  have := Nat.mod_lt r (Nat.two_pow_pos p.lt); have := u.val_lt
  have e : pos (r % 2 ^ p.lt) (.z u) 0 = 64 * (1824 * (r % 2 ^ p.lt) + 1656) + u.val := by simp only [pos, pos0]; omega
  rw [val_lay _ rfl, ← e]
  have l : pos (r % 2 ^ p.lt) (.z u) 0 < 2 ^ (6 + (11 + p.lt)) := by rw [e, ← add_assoc, pow_add]; omega
  simp only [wsum, show ws p (.z u) = [1, 2, 4, -8] from rfl, img, off, List.length_cons, List.length_nil, sum_range_succ, range_zero, sum_empty, l]
  cases b _ (pos _ _ 0) <;> simp <;> omega
/-- places are distinct, so every value in range has bits -/
theorem pos_inj {c c' q q'} (h : q < (ws p c).length) (h' : q' < (ws p c').length) (e : pos0 c q = pos0 c' q') : c = c' ∧ q = q' ∧ pos0 c q < 64 * 1824 := by
  have v : ∀ {m m' : N}, m = m' ↔ m.val = m'.val := (ZMod.val_injective 256).eq_iff.symm
  have lt : ∀ c : Ce, match c with | .x _ m | .w _ m | .t _ m | .z m | .s _ m => m.val < 256 | .n => True := fun c => by
    cases c <;> first | exact ZMod.val_lt _ | trivial
  have a := lt c; have a' := lt c'
  cases c <;> cases c' <;> simp only [ws, bin, pos0, List.length_map, List.length_range, List.length_append, List.length_singleton, Fin.lt_def,
    Ce.x.injEq, Ce.w.injEq, Ce.t.injEq, Ce.z.injEq, Ce.s.injEq, reduceCtorEq, false_and, true_and, v, Fin.ext_iff,
    show (10 : Fin 16).val = 10 from rfl] at h h' e a a' ⊢ <;> (try split_ifs at h h' e ⊢) <;> omega
theorem E_eq : let v := (img p).val b r; (∀ (k : Fin 6) i, (img p).E b r (k.castAdd 2) i =
      ring p v k i - p.Del * nmul (fun u => v (.z u)) (fun m => v (.t k m)) i) ∧
    (∀ (a : Fin 2) i, (img p).E b r (a.natAdd 6) i = form p v a i - v (.s a i) + p.T1) ∧
    (img p).D b r = ∑ j, ∑ m, v (.x j m) ^ 2 + v .n - p.B2 := by
  have e : ∀ c, (img p).ap b (mat (· c)) r = (img p).val b r c := fun c => ap_mat _ b r fun _ _ => rfl
  refine ⟨fun k i => ?_, fun a i => ?_, ?_⟩
  · rw [← ap_mat _ b r (f := (ring p · k i)) fun u v => by simp only [ring, Pi.add_apply, nmul_add, sum_add_distrib]; ring]
    simp only [← e]; simp only [Img.E, img, Fin.append_left, add_zero]
  · rw [← ap_mat _ b r (f := fun v => form p v a i - v (.s a i)) fun u v => by simp only [form, Pi.add_apply, mul_add, sum_add_distrib]; ring]
    simp only [Img.E, img, Fin.append_right, ap_mat _ b r (f := fun _ => 0) fun _ _ => rfl, nmul, mul_zero, sum_const_zero, sub_zero]
  · rw [Img.D, show (img p).ap b (img p).Nm r = _ from e _, show 2 ^ 12 = 2 ^ 8 * 16 from rfl, sum_mul_range, Finset.sum_range]
    refine congrArg (· + _ - _) (sum_congr rfl fun j _ => (sum_congr rfl fun m l => ?_).trans (sum_N _))
    have := mem_range.1 l
    rw [show (img p).ap b ((img p).Xm _) r = _ from e _, show Fin.ofNat 16 ((2 ^ 8 * j.val + m) / 256) = j from Fin.ext (by rw [Fin.val_ofNat]; omega),
      (ZMod.natCast_eq_natCast_iff' _ m 256).2 (by omega)]
/-- lane_many_sound on the image's words -/
theorem lane_many_words {k} (hk : Next (img p) b (fld _ _) k) (bad : ∃ r, (img p).live r ∧ ¬ R' p ((img p).val b r)) :
    head (img p) fun e rho rn rm v => n1 v fun ri et v => fRead (img p) rho rn rm ri et e v (tail (img p) (fld _ _) k) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := p.load
  have fb : ∀ r a i, |form p ((img p).val b r) a i| ≤ (∑ u, |p.S a i u|) * 8 := fun r a i => (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 (by have := (rng p b r).2.2.2.1 u; omega)) (abs_nonneg _)).trans_eq (sum_mul ..).symm)
  refine lane_many_sound _ _ b _ _ _ k hk (fun r j i => ?_) (fun r => ?_) ?_
  · obtain ⟨x, w, t, z, s, _⟩ := rng p b r
    refine Fin.addCases (m := 6) (n := 2) (fun j => ?_) (fun a => ?_) j
    · have a1 := row_bound (p.A j) (fun c m => (img p).val b r (.x (c.castAdd 6) m)) (B := 2 ^ 16)
        (fun c m => by have := x (c.castAdd 6) m; rw [off, if_pos (show _ < (10 : Fin 16) from c.2)] at this; rw [abs_le]; omega) (by norm_num) i
      have a2 := nmul_bound (p.b0 j) (fun u => (img p).val b r (.z u)) _ (2 ^ 16) (by norm_num) le_rfl (fun u => by have := z u; rw [abs_le]; omega) i
      have a3 := nmul_bound (fun u => (img p).val b r (.z u)) (fun m => (img p).val b r (.t j m)) 2048 (2 ^ 14) (by norm_num)
        ((sum_le_card_nsmul _ _ 8 fun u _ => by have := z u; rw [abs_le]; omega).trans_eq (by simp)) (fun m => by have := t j m; rw [abs_le]; omega) i
      have a4 := (abs_mul ..).trans_le (mul_le_mul l1.le a3 (abs_nonneg _) (by norm_num))
      have a5 := (abs_mul ..).trans_le (mul_le_mul l2.le (show |(img p).val b r (.w j i)| ≤ 255 by have := w j i; rw [abs_le]; omega) (abs_nonneg _) (by norm_num))
      have a6 : |(img p).val b r (.x (j.natAdd 10) i)| ≤ 2 ^ 17 := by have := x (j.natAdd 10) i; simp only [off, abs_le] at *; omega
      rw [(E_eq p b r).1, ring]; rw [abs_le] at a1 a2 a4 a5 a6 ⊢; constructor <;> linarith [l5 j, a1.1, a2.1, a4.1, a5.1, a6.1, a1.2, a2.2, a4.2, a5.2, a6.2]
    · have := s a i; have := fb r a i; have := l6 a i
      rw [(E_eq p b r).2.1]; simp only [abs_le] at *; omega
  · obtain ⟨x, _, _, _, _, n⟩ := rng p b r
    have a0 : ∀ j m, (img p).val b r (.x j m) ^ 2 ≤ (2 ^ 17) ^ 2 := fun j m => by
      have := x j m; simp only [off] at this; exact sq_le_sq' (by omega) (by omega)
    have a1 : ∑ j, ∑ m, (img p).val b r (.x j m) ^ 2 ≤ 2 ^ 46 := (sum_le_sum fun j _ => sum_le_sum fun m _ => a0 j m).trans_eq (by simp)
    have : 0 ≤ ∑ j, ∑ m, (img p).val b r (.x j m) ^ 2 := by positivity
    rw [(E_eq p b r).2.2, abs_le]; omega
  · obtain ⟨r, l, n⟩ := bad
    by_contra h; push_neg at h
    obtain ⟨e1, e2, e3⟩ := E_eq p b r
    refine n ⟨fun k i => e1 k i ▸ h.1 r _ i l, fun a i => ?_, by have := h.2 r l; have := (rng p b r).2.2.2.2.2; omega⟩
    have := (rng p b r).2.2.2.2.1 a i; have := abs_le.1 (fb r a i); have := l6 a i
    have := Int.eq_zero_of_abs_lt_dvd (e2 a i ▸ h.1 r _ i l) (by rw [abs_lt]; omega)
    rw [abs_le]; omega
end ManyImage
end EitherOrderSigning.SignatureRows
#print axioms EitherOrderSigning.SignatureRows.fld
#print axioms EitherOrderSigning.SignatureRows.ManyImage.rng
#print axioms EitherOrderSigning.SignatureRows.ManyImage.bit0
#print axioms EitherOrderSigning.SignatureRows.ManyImage.pos_inj
#print axioms EitherOrderSigning.SignatureRows.ManyImage.lane_many_words
