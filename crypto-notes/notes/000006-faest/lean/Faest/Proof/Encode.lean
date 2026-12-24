import Faest.Spec.Reductions
import Faest.Proof.Bits
/-! Lengths, injectivity and parsing of the hash inputs. -/
namespace Faest

theorem vec_toList_inj {α : Type} {n : Nat} {a b : Vector α n} (h : a.toList = b.toList) : a = b :=
  Vector.toList_inj.1 h

theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ## Splitting bit lists -/

theorem exists_toBits_append {n : Nat} {l : Bits} (h : n ≤ l.length) :
    ∃ (x : BitVec n) (r : Bits), l = toBits x ++ r ∧ r.length = l.length - n :=
  ⟨ofBits n l, l.drop n, by rw [toBits_ofBits_take h, List.take_append_drop], by simp⟩

theorem exists_toBits {n : Nat} {l : Bits} (h : l.length = n) : ∃ x : BitVec n, l = toBits x :=
  ⟨ofBits n l, (toBits_ofBits h).symm⟩

theorem exists_bitsL_list_append {n : Nat} (m : Nat) {l : Bits} (h : m * n ≤ l.length) :
    ∃ (xs : List (BitVec n)) (r : Bits), xs.length = m ∧ l = bitsL xs ++ r ∧
      r.length = l.length - m * n := by
  induction m generalizing l with
  | zero => exact ⟨[], l, rfl, by simp, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨x, r, h1, h2⟩ := exists_toBits_append (n := n) (l := l) (by omega)
    obtain ⟨xs, r', h3, h4, h5⟩ := ih (l := r) (by omega)
    refine ⟨x :: xs, r', by simp [h3], ?_, by rw [Nat.succ_mul]; omega⟩
    rw [bitsL_cons, List.append_assoc, ← h4, ← h1]

theorem exists_bitsL_append {n : Nat} (m : Nat) {l : Bits} (h : m * n ≤ l.length) :
    ∃ (v : Vector (BitVec n) m) (r : Bits), l = bitsL v.toList ++ r ∧ r.length = l.length - m * n := by
  obtain ⟨xs, r, h1, h2, h3⟩ := exists_bitsL_list_append m h
  exact ⟨⟨xs.toArray, by simpa using h1⟩, r, by simpa using h2, h3⟩

theorem exists_bitsK_list_append {n : Nat} (m : Nat) {l : Bits} (h : m * n ≤ l.length) :
    ∃ (xs : List (GF n)) (r : Bits), xs.length = m ∧ l = bitsK xs ++ r ∧
      r.length = l.length - m * n := by
  obtain ⟨xs, r, h1, h2, h3⟩ := exists_bitsL_list_append m h
  refine ⟨xs.map (⟨·⟩), r, by simpa using h1, ?_, h3⟩
  rw [bitsK_eq_bitsL, List.map_map]; simpa [Function.comp_def] using h2

theorem exists_bitsK_append {n : Nat} (m : Nat) {l : Bits} (h : m * n ≤ l.length) :
    ∃ (v : Vector (GF n) m) (r : Bits), l = bitsK v.toList ++ r ∧ r.length = l.length - m * n := by
  obtain ⟨xs, r, h1, h2, h3⟩ := exists_bitsK_list_append m h
  exact ⟨⟨xs.toArray, by simpa using h1⟩, r, by simpa using h2, h3⟩

theorem toBits_isPrefixOf_append {n : Nat} (a b : BitVec n) (r : Bits) :
    (toBits a).isPrefixOf (toBits b ++ r) = true ↔ a = b := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht⟩; exact (toBits_append_inj ht).1
  · rintro rfl; exact List.prefix_append _ _

theorem toBits_isPrefixOf_iff {n : Nat} (a : BitVec n) (l : Bits) :
    (toBits a).isPrefixOf l = true ↔ n ≤ l.length ∧ ofBits n l = a := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨by simp, ofBits_toBits_append _ _⟩
  · rintro ⟨h, rfl⟩; rw [toBits_ofBits_take h]; exact List.take_prefix _ _

namespace Ctx
variable (C : Ctx)

/-! ## Lengths -/

def z1Len : Nat := 4 * C.P.lam + (C.P.tau - 1) * C.P.ell + 10 * C.P.nmult + 128
def z2Len : Nat := 8 * C.P.lam + 64 + 8 * C.P.lam + C.P.ell
def z3Len : Nat := 3 * C.P.lam + 64 + 7 * C.P.lam + 32

theorem skPrefix_length (x : BitVec C.P.nx) :
    (C.skPrefix x).length = if C.skWithX then C.P.nx else 0 := by unfold skPrefix; split <;> simp
theorem zH3_length (x k mu rho) : (C.zH3 x k mu rho).length =
    (if C.skWithX then C.P.nx else 0) + 4 * C.P.lam := by simp [zH3, skPrefix_length]; omega
theorem h5Input_length (iv e lab) : (C.h5Input iv e lab).length = 160 + C.P.lam := by
  simp [h5Input]; omega
theorem z1_length (mu com c cmult ivpre) : (C.z1 mu com c cmult ivpre).length = C.z1Len := by
  simp [z1, z1Len]; omega
theorem z2_length (ch1 ut vt d) : (C.z2 ch1 ut vt d).length = C.z2Len := by
  simp [z2, z2Len]; omega
theorem z3_length (ch2 a ctr) :
    (C.z3 ch2 a ctr).length = 3 * C.P.lam + 64 + a.length * C.P.lam + 32 := by simp [z3]; omega
theorem z3_length7 (ch2 ctr) {a : List C.K} (h : a.length = 7) : (C.z3 ch2 a ctr).length = C.z3Len := by
  rw [z3_length, h, z3Len]

variable {C}

/-! ## Injectivity -/

theorem z0_inj {pk pk' : PK C.P} {m m' : Bits} (h : C.z0 pk m = C.z0 pk' m') : pk = pk' ∧ m = m' := by
  unfold z0 at h; simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := toBits_append_inj h
  cases pk; cases pk'; simp_all

theorem zH3_inj {x k k' mu mu' rho rho'} (h : C.zH3 x k mu rho = C.zH3 x k' mu' rho') :
    k = k' ∧ mu = mu' ∧ rho = rho' := by
  unfold zH3 at h; simp only [List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := toBits_append_inj h
  exact ⟨h1, h2, toBits_injective h⟩

theorem zH4_inj {p p' mu mu'} (h : C.zH4 p mu = C.zH4 p' mu') : p = p' ∧ mu = mu' := by
  obtain ⟨h1, h⟩ := toBits_append_inj h
  exact ⟨h1, toBits_injective h⟩

theorem h5Input_inj' {iv iv' e e' l l'} (h : C.h5Input iv e l = C.h5Input iv' e' l') :
    iv = iv' ∧ BitVec.ofNat 32 e = BitVec.ofNat 32 e' ∧ l = l' := by
  unfold h5Input at h; simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := toBits_append_inj h
  exact ⟨h1, h2, toBits_injective h⟩

theorem h5Input_inj {iv iv' e e' l l'} (he : e < 2 ^ 32) (he' : e' < 2 ^ 32)
    (h : C.h5Input iv e l = C.h5Input iv' e' l') : iv = iv' ∧ e = e' ∧ l = l' :=
  have := h5Input_inj' h; ⟨this.1, ofNat32_inj he he' this.2.1, this.2.2⟩

theorem z1_inj {mu mu' com com' c c' cm cm' p p'} (h : C.z1 mu com c cm p = C.z1 mu' com' c' cm' p') :
    mu = mu' ∧ com = com' ∧ c = c' ∧ cm = cm' ∧ p = p' := by
  unfold z1 at h; simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := toBits_append_inj h
  obtain ⟨h3, h⟩ := bitsL_vec_append_inj h
  obtain ⟨h4, h⟩ := bitsL_vec_append_inj h
  exact ⟨h1, h2, h3, h4, toBits_injective h⟩

theorem z2_inj {ch ch' ut ut' vt vt' d d'} (h : C.z2 ch ut vt d = C.z2 ch' ut' vt' d') :
    ch = ch' ∧ ut = ut' ∧ vt = vt' ∧ d = d' := by
  unfold z2 at h; simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := bitsK_vec_append_inj h
  obtain ⟨h3, h⟩ := bitsK_vec_append_inj h
  exact ⟨h1, h2, h3, toBits_injective h⟩

theorem z3_inj {ch ch' ctr ctr'} {a a' : List C.K} (hl : a.length = a'.length)
    (h : C.z3 ch a ctr = C.z3 ch' a' ctr') : ch = ch' ∧ a = a' ∧ ctr = ctr' := by
  unfold z3 at h; simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := bitsK_append_inj hl h
  exact ⟨h1, h2, toBits_injective h⟩

theorem z3_vec_inj {ch ch' ctr ctr'} {a0 a0' : C.K} {a a' : Vector C.K 6}
    (h : C.z3 ch (a0 :: a.toList) ctr = C.z3 ch' (a0' :: a'.toList) ctr') :
    ch = ch' ∧ a0 = a0' ∧ a = a' ∧ ctr = ctr' := by
  obtain ⟨h1, h2, h3⟩ := z3_inj (by simp) h
  rw [List.cons.injEq] at h2
  exact ⟨h1, h2.1, vec_toList_inj h2.2, h3⟩

/-! ## Prefixes -/

theorem isPrefixOf_z2 (c ch ut vt d) : (toBits c).isPrefixOf (C.z2 ch ut vt d) = true ↔ c = ch := by
  unfold z2; simp only [List.append_assoc]; exact toBits_isPrefixOf_append _ _ _
theorem isPrefixOf_z3 (c ch a ctr) : (toBits c).isPrefixOf (C.z3 ch a ctr) = true ↔ c = ch := by
  unfold z3; simp only [List.append_assoc]; exact toBits_isPrefixOf_append _ _ _
theorem ofBits_z1 (mu com c cm p) : ofBits _ (C.z1 mu com c cm p) = mu := by
  unfold z1; simp only [List.append_assoc]; exact ofBits_toBits_append _ _
theorem ofBits_z2 (ch ut vt d) : ofBits _ (C.z2 ch ut vt d) = ch := by
  unfold z2; simp only [List.append_assoc]; exact ofBits_toBits_append _ _
theorem ofBits_z3 (ch a ctr) : ofBits _ (C.z3 ch a ctr) = ch := by
  unfold z3; simp only [List.append_assoc]; exact ofBits_toBits_append _ _
/-- The component `c` of `z1` is determined by the string. -/
theorem z1_c_eq {mu mu' com com' c c' cm cm' p p'}
    (h : C.z1 mu com c cm p = C.z1 mu' com' c' cm' p') : c = c' := (z1_inj h).2.2.1

/-! ## Parsing in `candidates` -/

theorem parse_h5_iv (iv e lab) : ofBits 128 (C.h5Input iv e lab) = iv := by
  unfold h5Input; rw [List.append_assoc]; exact ofBits_toBits_append _ _
theorem parse_h5_e' (iv e lab) : ofBits 32 ((C.h5Input iv e lab).drop 128) = BitVec.ofNat 32 e :=
  ofBits_drop_append _ _ _ (by simp)
theorem parse_h5_e (iv lab) {e : Nat} (he : e < 2 ^ 32) :
    (ofBits 32 ((C.h5Input iv e lab).drop 128)).toNat = e := by
  rw [parse_h5_e', BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
theorem parse_h5_lab (iv e lab) : ofBits C.P.lam ((C.h5Input iv e lab).drop 160) = lab := by
  have := ofBits_drop_append (toBits iv ++ toBits (BitVec.ofNat 32 e)) lab [] (k := 160) (by simp)
  rwa [List.append_nil] at this
theorem parse_zH3 (x k mu rho) :
    ofBits C.P.lam ((C.zH3 x k mu rho).drop (if C.skWithX then C.P.nx else 0)) = k := by
  unfold zH3; rw [List.append_assoc]; exact ofBits_drop_append _ _ _ (skPrefix_length C x)

theorem mem_candidates_iff {log : List Query} {ms : List (Masks C)} {k : C.Key} :
    k ∈ C.candidates log ms ↔ ∃ q ∈ log,
      (q.tag = .H3 ∧ k = ofBits _ (q.inp.drop (if C.skWithX then C.P.nx else 0))) ∨
      (q.tag = .H5 ∧ ∃ m ∈ ms, m.iv = ofBits 128 q.inp ∧
        k = ofBits _ (q.inp.drop 160) ^^^ m.vals.getD (ofBits 32 (q.inp.drop 128)).toNat 0) := by
  unfold candidates; rw [List.mem_flatMap]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  obtain ⟨t, inp⟩ := q
  cases t
  case H3 => simp only [List.mem_singleton, true_and, reduceCtorEq, false_and, or_false]
  case H5 =>
    simp only [List.mem_map, List.mem_filter, beq_iff_eq, true_and, reduceCtorEq, false_and,
      false_or, and_assoc]
    exact exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  all_goals simp only [List.not_mem_nil, reduceCtorEq, false_and, or_self]

theorem mem_candidates_H3 {log : List Query} (ms : List (Masks C)) {x k mu rho}
    (h : (⟨.H3, C.zH3 x k mu rho⟩ : Query) ∈ log) : k ∈ C.candidates log ms :=
  mem_candidates_iff.2 ⟨_, h, .inl ⟨rfl, (parse_zH3 x k mu rho).symm⟩⟩

theorem mem_candidates_H5 {log : List Query} {ms : List (Masks C)} {m : Masks C} {e : Nat} {lab}
    (he : e < 2 ^ 32) (hm : m ∈ ms) (h : (⟨.H5, C.h5Input m.iv e lab⟩ : Query) ∈ log) :
    lab ^^^ m.vals.getD e 0 ∈ C.candidates log ms :=
  mem_candidates_iff.2 ⟨_, h, .inr ⟨rfl, m, hm, (parse_h5_iv _ _ _).symm, by
    simp only [parse_h5_lab, parse_h5_e _ _ he]⟩⟩

theorem candidates_mono {log log' : List Query} {ms ms' : List (Masks C)} (hl : log ⊆ log')
    (hm : ms ⊆ ms') : C.candidates log ms ⊆ C.candidates log' ms' := by
  intro k hk
  obtain ⟨q, hq, h⟩ := mem_candidates_iff.1 hk
  refine mem_candidates_iff.2 ⟨q, hl hq, ?_⟩
  rcases h with h | ⟨h1, m, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, m, hm h2, h3⟩

end Ctx

/-! ## Signatures -/

theorem Signature.toBits_length {P : Params} (s : Signature P) : s.toBits.length =
    (P.tau - 1) * P.ell + 10 * P.nmult + 4 * P.lam + P.ell + 6 * P.lam + P.tau * P.ncom
      + P.Topen * P.lam + P.lam + 128 + 32 := by
  simp [Signature.toBits]; omega

theorem Signature.toBits_surjective {P : Params} {l : Bits} (h : l.length =
    (P.tau - 1) * P.ell + 10 * P.nmult + 4 * P.lam + P.ell + 6 * P.lam + P.tau * P.ncom
      + P.Topen * P.lam + P.lam + 128 + 32) : ∃ s : Signature P, s.toBits = l := by
  obtain ⟨c, r1, rfl, h1⟩ := exists_bitsL_append (n := P.ell) (P.tau - 1) (l := l) (by omega)
  obtain ⟨cm, r2, rfl, h2⟩ := exists_bitsL_append (n := P.nmult) 10 (l := r1) (by omega)
  obtain ⟨ut, r3, rfl, h3⟩ := exists_bitsK_append (n := P.lam) 4 (l := r2) (by omega)
  obtain ⟨d, r4, rfl, h4⟩ := exists_toBits_append (n := P.ell) (l := r3) (by omega)
  obtain ⟨a, r5, rfl, h5⟩ := exists_bitsK_append (n := P.lam) 6 (l := r4) (by omega)
  obtain ⟨cs, r6, rfl, h6⟩ := exists_bitsL_append (n := P.ncom) P.tau (l := r5) (by omega)
  obtain ⟨ns, r7, rfl, h7⟩ := exists_bitsL_append (n := P.lam) P.Topen (l := r6) (by omega)
  obtain ⟨ch, r8, rfl, h8⟩ := exists_toBits_append (n := P.lam) (l := r7) (by omega)
  obtain ⟨p, r9, rfl, h9⟩ := exists_toBits_append (n := 128) (l := r8) (by omega)
  obtain ⟨ct, rfl⟩ := exists_toBits (n := 32) (l := r9) (by omega)
  exact ⟨⟨c, cm, ut, d, a, cs, ns, ch, p, ct⟩, by simp [Signature.toBits]⟩

end Faest
