import Frm.SelVec
namespace Frm.Vec
open Skel Frm.Pre Standards Standards.Rfc8554 Standards.Fips180 Sha

theorem vec_inj {n x y : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n) : vec n x = vec n y ↔ x = y :=
  ⟨fun e => by have := nat_vec n x; rw [e, nat_vec, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this.symm, congrArg _⟩
theorem len_append (a b : Bytes) : (a ++ b).len = a.len + b.len := rfl
theorem list_append (a b : Bytes) : (a ++ b).list = a.list ++ b.list := bytes_ext (by simp [length_list, len_append]) (by
  have := Nat.mod_lt b.val (Nat.two_pow_pos (8 * b.len))
  rw [← natOfBitsMsb_bitsOfBytesMsb, ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_append, nat_append, nat_list, nat_list, nat_list,
    length_bitsOfBytesMsb, length_list, len_append, Nat.mul_add, Nat.pow_add, Nat.mul_comm (2 ^ _), Nat.mod_mul,
    show (a ++ b).val = a.val * 2 ^ (8 * b.len) + b.val % 2 ^ (8 * b.len) by rw [Nat.pow_mul]; rfl,
    Nat.mul_add_mod_self_right, Nat.mod_mod, Nat.add_comm (a.val * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt this, Nat.zero_add, Nat.add_comm, Nat.mul_comm])
theorem first_drop (a : Bytes) {i s : Nat} (h) (hi : i + s ≤ a.len) : first s (a.list.drop i) h = vec s (a.get i s) :=
  Vector.toList_inj.1 (bytes_ext (by simp [length_list]; omega) (by
    rw [nat_vec, toList_first, ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bitsOfBytesMsb_drop,
      nat_part _ (by simp [length_list]; omega), nat_list, length_bitsOfBytesMsb, length_list, Bytes.get, Nat.mod_mod,
      show 8 * a.len - 8 * i - 8 * s = 8 * (a.len - i - s) by omega, show 8 * a.len = 8 * (a.len - i - s) + 8 * (i + s) by omega,
      Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)), Nat.pow_mul, Nat.pow_mul]))
theorem get_lt (a : Bytes) (i s : Nat) : a.get i s < 256 ^ s := Nat.mod_lt _ (Nat.pow_pos (by omega))
theorem sha_vec {a : Bytes} {X : Standards.Bytes} (h) (e : X = a.list) : SHA256.bytes X h = vec 32 (sha256 a) := by
  subst e; rw [sha256, digest, dif_pos h]; exact (vec_nat _).symm
theorem sha_lt (a : Bytes) : sha256 a < 256 ^ 32 := by
  unfold sha256 digest; split
  · exact Nat.lt_of_lt_of_eq (bytes_lt _) (by rw [Vector.length_toList])
  · decide
theorem u8 (x h) : u8str x h = vec 1 x := by rw [u8str, vec, BitVec.ofNatLT_eq_ofNat]
theorem u16 (x h) : u16str x h = vec 2 x := by rw [u16str, vec, BitVec.ofNatLT_eq_ofNat]
theorem u32 (x h) : u32str x h = vec 4 x := by rw [u32str, vec, BitVec.ofNatLT_eq_ofNat]
theorem str (a : Bytes) (i : Nat) : (strTou32 (vec 4 (a.get i 4))).val = a.get i 4 := by
  have := get_lt a i 4
  rw [strTou32, val_mod, nat_vec]; omega
theorem list_foldl {ι : Type} (y : ι → Nat) (l : List ι) : ∀ b : Bytes,
    (l.foldl (fun a i => a ++ ⟨32, y i⟩) b).list = b.list ++ l.flatMap fun i => (vec 32 (y i)).toList := by
  induction l with
  | nil => simp
  | cons i l ih => intro b; rw [List.foldl_cons, ih, list_append, List.flatMap_cons, List.append_assoc]; rfl
theorem toList_flatten {α : Type} {m n : Nat} (f : Fin n → Vector α m) :
    (Vector.ofFn f).flatten.toList = (List.finRange n).flatMap fun i => (f i).toList := by
  simp [Vector.flatten, Vector.toList, Vector.ofFn, List.flatMap, List.finRange, Function.comp_def]

abbrev ots := LMOTS.LMOTS_SHA256_N32_W2
abbrev tree := LMS.LMS_SHA256_M32_H5
theorem ots_H {a : Bytes} {X} (h) (e : X = a.list) : LMOTS.H (P := ots) X h = vec 32 (sha256 a) :=
  sha_vec (Nat.lt_of_lt_of_le h (by decide)) e
theorem tree_H {a : Bytes} {X} (h) (e : X = a.list) : LMS.H (P := tree) X h = vec 32 (sha256 a) :=
  sha_vec (Nat.lt_of_lt_of_le h (by decide)) e
attribute [local irreducible] sha256 vec LMS.H LMOTS.H LMOTS.Cksm coef first strTou32

theorem climb_eq (I j : Nat) (hj : j < 32) (a : Nat → Nat) (z : Nat) (path : Vector (Vector Byte 32) 5)
    (hp : ∀ l (h : l < 5), path[l] = vec 32 (a l)) : ∀ d l (e : l + d = 5) hn,
    @LMS.candidate.while tree (vec 16 I) path (2 ^ d + j / 2 ^ l) l (vec 32 ((lms ⟨16, I⟩).climb j a z l)) hn =
      vec 32 ((lms ⟨16, I⟩).climb j a z 5)
  | 0, l, e, hn => by
    obtain rfl : l = 5 := e
    unfold LMS.candidate.while
    exact dif_neg (by omega)
  | d + 1, l, e, hn => by
    have := Nat.two_pow_pos d
    have n : (2 ^ (d + 1) + j / 2 ^ l) / 2 = 2 ^ d + j / 2 ^ (l + 1) := by rw [Nat.pow_succ 2 l, ← Nat.div_div_eq_div_mul]; omega
    unfold LMS.candidate.while
    refine (dif_pos (Nat.lt_add_right _ (Nat.one_lt_two_pow (by omega)))).trans ?_
    rw [← climb_eq I j hj a z path hp d (l + 1) (by omega) (by
      have := Nat.mul_le_mul_right (2 ^ l) (Nat.div_mul_le_self (2 ^ (d + 1) + j / 2 ^ l) 2); rw [← n]; grind)]
    dsimp only
    congr 1
    rw [Lms.climb]
    obtain rfl : d = 4 - l := by omega
    split
    · rw [if_neg (by omega)]; exact tree_H _ (by simp only [list_append, u16, u32, n, hp, Vector.toList_append]; rfl)
    · rw [if_pos (by omega)]; exact tree_H _ (by simp only [list_append, u16, u32, n, hp, Vector.toList_append]; rfl)

theorem top_lt (I σ y) : (lms I).top σ y < 256 ^ 32 := by unfold Lms.top Lms.climb; split <;> exact sha_lt _
theorem chain_eq (L : Lms 5 133 3 Nat Bytes Bytes Nat) (j i y) {a : Nat} {d : Fin 4} (e : a = d) {f s} (hs : s = vec 32 y)
    (hf : ∀ x b, f (vec 32 b) x = vec 32 (L.step j i x.val b)) : (between a 2).foldl f s = vec 32 (L.chain j i d (3 - d) y) := by
  subst e
  exact foldl_between (fun k s => s = vec 32 (L.chain j i d (k - d) y)) f (by omega) (by rw [hs, Nat.sub_self]; rfl) fun k h s e => by
    rw [e, hf, show k + 1 - d = k - d + 1 by omega, L.chain_add, show d + (k - d) = k by omega]; rfl
theorem ots_eq (I : Nat) (m : Bytes) (hm) (S : Standards.Bytes) (q : Fin (2 ^ 32)) (α : Nat) (y : Nat → Nat) (l : S.length = 4292)
    (t : ∀ h, strTou32 (first 4 S h) = 2) (c : ∀ h, first 32 (S.drop 4) h = vec 32 α)
    (hy : ∀ i h, first 32 (S.drop (4 + 32 * (i + 1))) h = vec 32 (y i)) :
    LMOTS.candidate (P := ots) S m.list (vec 16 I) q hm =
      let L := lms ⟨16, I⟩; let Q := sha256 (L.pt 0 q α m)
      some (vec 32 (sha256 ((List.finRange 133).foldl (fun a i => a ++ ⟨32, L.chain q i (L.dig Q i) (3 - L.dig Q i) (y i)⟩)
        ((⟨16, I⟩ : Bytes) ++ ⟨4, q⟩ ++ ⟨2, D_PBLC⟩)))) := by
  unfold LMOTS.candidate
  refine (dif_neg (by omega)).trans ((if_neg (by rw [t]; decide)).trans ((dif_neg (by rw [l]; decide)).trans ?_))
  refine congrArg some (ots_H _ ?_)
  have hQ : ∀ h, LMOTS.H (P := ots) ((vec 16 I).toList ++ (vec 4 q).toList ++ (vec 2 D_MESG).toList ++ (vec 32 α).toList ++ m.list) h =
      vec 32 (sha256 ((lms ⟨16, I⟩).pt 0 q α m)) := fun h => ots_H h (by simp only [lms, list_append]; rfl)
  generalize sha256 (Lms.pt ..) = Q at hQ ⊢
  dsimp only [LMOTS.ParameterSet.n, LMOTS.ParameterSet.w, LMOTS.ParameterSet.p]
  simp only [list_foldl, list_append, toList_flatten, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, hy, c, u32, u16, u8, hQ]
  refine congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun i => congrArg _ ?_))
  refine chain_eq _ _ _ _ ?_ (by simp) fun x b => ots_H _ (by simp only [lms, list_append]; rfl)
  simp only [lms, c, u32, u16, hQ, Vector.toList_append]

/-- **The verifier is that of RFC 8554.** For each key and signature with the lengths and typecodes of these parameter sets and each
message that is not too long, it answers as Algorithm 6 does. -/
theorem rfc8554_verify (pk m σ : Bytes) (hk : pk.len = 56 ∧ pk.get 0 4 = 5 ∧ pk.get 4 4 = 2)
    (hσ : σ.len = 4460 ∧ σ.get 4 4 = 2 ∧ σ.get 4296 4 = 5) (hm : m.list.length < limit) :
    Gives sha256 (lmsBytes pk m σ) (LMS.verify LMOTS.Table1 LMS.Table2 pk.list σ.list m.list hm) := by
  have lk := length_list pk
  have lσ := length_list σ
  have f0 (a : Bytes) (h) (hi : 4 ≤ a.len) : first 4 a.list h = vec 4 (a.get 0 4) := first_drop a (i := 0) h (by omega)
  have val {a : Bytes} {i n : Nat} {c : Typecode} (h : a.get i 4 = n) (e : n = c.val) : strTou32 (vec 4 (a.get i 4)) = c :=
    Fin.ext ((str a i).trans (h.trans e))
  have c : @LMS.candidate tree LMOTS.Table1 σ.list m.list (vec 16 (pk.get 8 16)) 2 hm = if σ.get 0 4 < 32 then some (vec 32
      ((lms ⟨16, pk.get 8 16⟩).top ⟨σ.get 0 4, σ.get 8 32, fun i => σ.get (40 + 32 * i) 32, fun l => σ.get (4300 + 32 * l) 32⟩
        (sha256 ((lms ⟨16, pk.get 8 16⟩).pt 0 (σ.get 0 4) (σ.get 8 32) m)))) else none := by
    obtain ⟨q, e⟩ : ∃ q, strTou32 (vec 4 (σ.get 0 4)) = q := ⟨_, rfl⟩
    rw [← str σ 0, e]
    unfold LMS.candidate
    refine (dif_neg (by omega)).trans ?_
    simp only [f0 σ _ (by omega), e, first_drop σ (i := 4) (s := 4) _ (by omega), val hσ.2.1 (c := 2) rfl, ne_eq, not_true, if_false,
      show LMOTS.Table1.find? (·.type = 2) = some ots from rfl]
    refine (dif_neg (show ¬ σ.list.length < 4300 by omega)).trans ((if_neg (not_not_intro
      ((congrArg strTou32 (first_drop σ (i := 4296) (s := 4) (by simp; omega) (by omega))).trans (val hσ.2.2 rfl)))).trans ?_)
    by_cases c : q.val < 32
    · have sub (k s h) (hk : k + s ≤ 4292) : first s (((σ.list.drop 4).take 4292).drop k) h = vec s (σ.get (4 + k) s) := by
        rw [← first_drop σ (by rw [List.length_drop]; omega) (by omega)]
        exact Vector.toList_inj.1 (by
          rw [toList_first, toList_first, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)])
      refine (dif_neg (show ¬ (q.val ≥ 32 ∨ ¬ σ.list.length = 4460) by omega)).trans (.trans ?_ (if_pos c).symm)
      rw [show (bytes σ.list 4 _ _).toList = (σ.list.drop 4).take 4292 from toList_first ..,
        ots_eq _ m hm ((σ.list.drop 4).take 4292) q (σ.get 8 32) (fun i => σ.get (40 + 32 * i) 32) (by simp; omega)
          (fun h => (congrArg strTou32 (sub 0 4 h (by omega))).trans (val hσ.2.1 rfl)) (fun h => sub 4 32 h (by omega))
          fun i h => (sub _ 32 h (by simp at h; omega)).trans (by congr 2; omega)]
      refine congrArg some (.trans ?_ (climb_eq _ q c _ _ (.ofFn fun i => vec 32 (σ.get (4300 + 32 * i) 32))
        (fun l h => by rw [Vector.getElem_ofFn, dif_pos h]) 5 0 rfl (by show _ < 64; omega)))
      congr 1
      · exact congrArg Vector.ofFn (funext fun i : Fin 5 => first_drop σ _ (by show 4300 + 32 * i.val + 32 ≤ _; omega))
      · exact congrArg _ (Nat.div_one _).symm
      · exact tree_H _ (by simp only [list_append, u32, u16]; rfl)
    · exact (dif_pos (show q.val ≥ 32 ∨ _ by omega)).trans (if_neg c).symm
  unfold LMS.verify
  rw [lmsBytes, if_pos ⟨hk.2.1, hk.2.2, hσ.2⟩]
  simp only [Lms.verify, gives_ask, gives_ret]
  simp only [show ¬ pk.list.length < 8 by omega, dite_false, f0 pk _ (by omega), first_drop pk (i := 4) (s := 4) _ (by omega),
    val hk.2.1 (c := 5) rfl, val hk.2.2 (c := 2) rfl, show LMS.Table2.find? (·.type = 5) = some tree from rfl,
    first_drop pk (i := 8) (s := 16) _ (by omega), c, show ¬ pk.list.length ≠ 24 + @LMS.m tree by show ¬ _ ≠ 56; omega]
  split <;> rename_i h
  · split at h <;> cases h
    rename_i hj
    have : ∀ h, first (@LMS.m tree) (pk.list.drop 24) h = vec 32 (pk.get 24 32) := fun h => first_drop pk h (by show 24 + 32 ≤ _; omega)
    simp only [this, vec_inj (top_lt ..) (get_lt pk 24 32), hj, true_and]
    split <;> rename_i t
    · exact @decide_eq_true _ (_) t
    · exact @decide_eq_false _ (_) t
  · exact @decide_eq_false _ (_) fun c => h _ (if_pos c.1)
/-- The vectors with these typecodes meet the premises. -/
theorem rfc8554_premises : (lmsKey.len = 56 ∧ lmsKey.get 0 4 = 5 ∧ lmsKey.get 4 4 = 2) ∧ ∀ v ∈ [lmsValid, lmsMessage, lmsSignature],
    (v.2.len = 4460 ∧ v.2.get 4 4 = 2 ∧ v.2.get 4296 4 = 5) ∧ v.1.list.length < limit := by
  decide +kernel

end Frm.Vec
