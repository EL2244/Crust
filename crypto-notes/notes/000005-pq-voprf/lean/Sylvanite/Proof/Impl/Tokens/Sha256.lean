import Sylvanite.Gen.Tokens.Sha256
import Sylvanite.Proof.Impl.Tokens.Bytes
import Sylvanite.Proof.Math.Tokens.Sha256
/-! sha256.rs computes SHA-256. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

/-- Machine words of 32 bits. -/
def w32V (l : List U32) : List Sha.W := l.map (·.bv)

theorem w32V_get (a : List U32) (i : ℕ) : (w32V a)[i]! = (a[i]!).bv := by
  by_cases h : i < a.length
  · simp [w32V, h]
  · simp [w32V, h]; rfl

@[step] theorem pad_spec (m : Slice U8) (h : m.length + 72 ≤ Usize.max) :
    sha256.pad m ⦃ p => bytesV p.val = Sha.pad (bytesV m.val) ⦄ := by
  unfold sha256.pad
  step with to_vec_spec as ⟨p, hp⟩
  step*
  have e : p2.val = m.val ++ [128#u8] ++ List.replicate ((119 - m.val.length % 64) % 64) 0#u8 := by
    rw [p2_post, p1_post, hp, List.resize]
    have : i6.val = m.val.length + 1 + (119 - m.val.length % 64) % 64 := by scalar_tac
    simp [this, List.take_of_length_le]
  have e8 : bytesV s.val = be 8 (8 * m.val.length % 2 ^ 64) := by
    rw [s_post]; simp only [Array.val_to_slice, a_post]
    refine ((bytesV_mk _).trans (be_u64 _)).trans (congrArg _ ?_)
    have : i8.val = m.val.length := by
      rw [i8_post, UScalar.cast_val_eq]
      have := Usize.bounds_eq
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; scalar_tac)
    rw [i9_post, UScalar.bv_toNat]
    simp [core.num.U64.wrapping_mul, this, mul_comm, U64.size, U64.numBits]
  rw [p_post, bytesV_app, e8, e, Sha.pad]
  simp [bytesV]

theorem word_eq (a b c d : BitVec 8) :
    a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16 ||| c.setWidth 32 <<< 8 ||| d.setWidth 32 = a ++ b ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append (x := a ++ b ++ c), BitVec.getLsbD_append (x := a ++ b), BitVec.getLsbD_append]
  interval_cases i <;> simp

@[step] theorem load_spec (p : Slice U8) (j : Usize) (h : j.val + 64 ≤ p.length) :
    sha256.load p j ⦃ w => (w32V w.val).take 16 = Sha.schedule (bytesV p.val) j.val 0 ⦄ := by
  unfold sha256.load sha256.load_loop
  apply loop.spec_decr_nat (fun (x : Array U32 64#usize × Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧ ∀ k < x.2.val, (x.1.val[k]!).bv = Sha.word (bytesV p.val) (j.val + 4 * k))
  · rintro ⟨w, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sha256.load_loop.body
    split
    · step*
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      by_cases e : k = i.val
      · subst e
        have : (a.val[i.val]!) = i18 := by rw [a_post]; simp_lists
        rw [this, Sha.word, ← word_eq]
        simp only [bytesV_get]
        have q : ∀ (n : ℕ) (u : Usize) (hu : u.val < p.val.length), u.val = n → p.val[n]! = p.val[u.val] := by
          rintro _ u hu rfl; exact getElem!_pos ..
        rw [q _ j (by scalar_tac) (by scalar_tac), q _ i5 (by scalar_tac) (by scalar_tac), q _ i10 (by scalar_tac) (by scalar_tac), q _ i15 (by scalar_tac) (by scalar_tac),
          ← i2_post, ← i6_post, ← i11_post, ← i16_post]
        simp only [U32.bv] at *
        simp only [*]
        rfl
      · rw [← h2 k (by scalar_tac), a_post]; simp_lists
    · simp only [WP.spec_ok]
      apply List.ext_getElem (by simp [w32V, Sha.schedule])
      intro k h3 h4
      have hk : k < 16 := by simpa [Sha.schedule] using h4
      simp only [Sha.schedule, List.getElem_map, List.getElem_range, List.getElem_take, w32V]
      rw [← h2 k (by scalar_tac), getElem!_pos w.val k (by scalar_tac)]
  · simp

theorem expand_spec (p : Bytes) (j : ℕ) (w : Array U32 64#usize) (h : (w32V w.val).take 16 = Sha.schedule p j 0) :
    sha256.expand w ⦃ w' => w32V w'.val = Sha.schedule p j 48 ⦄ := by
  unfold sha256.expand sha256.expand_loop
  apply loop.spec_decr_nat (fun (x : Array U32 64#usize × Usize) => 64 - x.2.val)
    (fun x => ∃ n ≤ 48, x.2.val = 16 + n ∧ (w32V x.1.val).take (16 + n) = Sha.schedule p j n)
  · rintro ⟨w, i⟩ ⟨n, h0, h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sha256.expand_loop.body
    split
    · step*
      refine ⟨⟨n + 1, by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
      have g : ∀ k < 16 + n, (Sha.schedule p j n)[k]! = (w.val[k]!).bv := by
        intro k hk; rw [← h2, ← w32V_get]; simp_lists
      have q : ∀ (k : ℕ) (u : Usize) (hu : u.val < w.val.length), u.val = k → w.val[k]! = w.val[u.val] := by
        rintro _ u hu rfl; exact getElem!_pos ..
      have e : i17.bv = Sha.s1 (Sha.schedule p j n)[n + 14]! + (Sha.schedule p j n)[n + 9]! +
          Sha.s0 (Sha.schedule p j n)[n + 1]! + (Sha.schedule p j n)[n]! := by
        rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), q _ i2 (by scalar_tac) (by scalar_tac),
          q _ i11 (by scalar_tac) (by scalar_tac), q _ i1 (by scalar_tac) (by scalar_tac), q _ i15 (by scalar_tac) (by scalar_tac),
          ← x_post, ← y_post, ← i12_post, ← i16_post]
        have e0 : s0.bv = Sha.s0 x.bv := by
          refine s0_post1.trans ?_
          simp only [U32.bv] at *
          rw [i5_post1, i6_post1, i3_post, i4_post]; rfl
        have e1 : s1.bv = Sha.s1 y.bv := by
          refine s1_post1.trans ?_
          simp only [U32.bv] at *
          rw [i9_post1, i10_post1, i7_post, i8_post]; rfl
        rw [← e0, ← e1, i17_post, i14_post, i13_post]; rfl
      have hn : 16 + n < (w32V w.val).length := by simp [w32V]; scalar_tac
      show _ = Sha.schedule p j n ++ [_]
      rw [← e, ← h2, a_post, Array.set_val_eq, h1, w32V, List.map_set, ← w32V, ← add_assoc,
        List.take_succ_eq_append_getElem (by simpa using hn), List.take_set_of_le (le_refl _)]
      simp
    · simp only [WP.spec_ok]
      have : n = 48 := by scalar_tac
      subst this
      rw [← h2, List.take_of_length_le (by simp [w32V])]
  · exact ⟨0, by omega, rfl, h⟩

@[step] theorem round_spec (s : Array U32 8#usize) (k w : U32) :
    sha256.round s k w ⦃ r => w32V r.val = Sha.round (w32V s.val) k.bv w.bv ⦄ := by
  unfold sha256.round
  simp only [lift, bind_tc_ok]
  step*
  have q : ∀ k (h : k < s.val.length), s.val[k]! = s.val[k] := fun k h => getElem!_pos ..
  simp only [Sha.round, w32V_get]
  rw [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7]
  subst_vars
  rfl

theorem K_eq : w32V sha256.K.val = Sha.K := by unfold sha256.K; rfl
theorem H0_eq : w32V sha256.H0.val = Sha.H0 := by unfold sha256.H0; rfl

@[step] theorem rounds_spec (h : Array U32 8#usize) (w : Array U32 64#usize) :
    sha256.rounds h w ⦃ r => w32V r.val =
      (List.range 64).foldl (fun s i => Sha.round s Sha.K[i]! (w32V w.val)[i]!) (w32V h.val) ⦄ := by
  unfold sha256.rounds sha256.rounds_loop
  apply loop.spec_decr_nat (fun (x : Array U32 8#usize × Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ w32V x.1.val =
      (List.range x.2.val).foldl (fun s i => Sha.round s Sha.K[i]! (w32V w.val)[i]!) (w32V h.val))
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sha256.rounds_loop.body
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, List.range_succ, List.foldl_append, ← h2, s1_post, List.foldl_cons, List.foldl_nil, ← K_eq,
        w32V_get, w32V_get, i1_post, i2_post, getElem!_pos sha256.K.val, getElem!_pos w.val]
    · simp only [WP.spec_ok]
      rwa [show i.val = 64 by scalar_tac] at h2
  · simp

theorem eight (l : List U32) (h : l.length = 8) :
    w32V l = [l[0].bv, l[1].bv, l[2].bv, l[3].bv, l[4].bv, l[5].bv, l[6].bv, l[7].bv] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

attribute [local irreducible] Sha.compress Sha.pad Sha.schedule Sha.round Sha.K in
@[step] theorem compress_spec (h : Array U32 8#usize) (p : Slice U8) (j : Usize) (hj : j.val + 64 ≤ p.length) :
    sha256.compress h p j ⦃ r => w32V r.val = Sha.compress (w32V h.val) (bytesV p.val) j.val ⦄ := by
  unfold sha256.compress
  step as ⟨w, hw⟩
  step with expand_spec _ _ _ hw as ⟨w1, hw1⟩
  step as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  step*
  have e : Sha.compress (w32V h.val) (bytesV p.val) j.val = List.zipWith (· + ·) (w32V h.val) (w32V s.val) := by
    rw [hs, hw1, Sha.compress]
  rw [e, eight h.val (by simp), eight s.val (by simp)]
  subst_vars
  rfl

theorem flatMap_be4 (l : List Sha.W) (i : ℕ) (hi : i < 4 * l.length) :
    (l.flatMap fun x => be 4 x.toNat)[i]! = BitVec.ofNat 8 ((l[i / 4]!).toNat / 256 ^ (3 - i % 4)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [List.flatMap_cons]
    by_cases h : i < 4
    · interval_cases i <;> simp [be, List.range_succ]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
      have := ih k (by simp at hi; omega)
      simp only [List.getElem!_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by simp), Nat.add_div_right _ (by omega), Nat.add_mod_right]
      simpa using this

theorem length_flatMap_be4 (l : List Sha.W) : (l.flatMap fun x => be 4 x.toNat).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons] at ih ⊢; omega

theorem length_sha256 (m : Bytes) : (Tok.sha256 m).length = 32 := by
  have c : ∀ h p j, h.length = 8 → (Sha.compress h p j).length = 8 := fun h p j e => by
    simp only [Sha.compress]
    rw [List.range_succ, List.foldl_append, List.length_zipWith, e]; rfl
  have : ∀ (l : List ℕ) (p : Bytes) (h : List Sha.W), h.length = 8 →
      (l.foldl (fun h i => Sha.compress h p (64 * i)) h).length = 8 := by
    intro l p; induction l with
    | nil => exact fun _ e => e
    | cons i l ih => exact fun h e => ih _ (c _ _ _ e)
  rw [sha256_eq, Sha.hash, length_flatMap_be4, this _ _ _ rfl]

@[step] theorem output_spec (h : Array U32 8#usize) :
    sha256.output h ⦃ r => bytesV r.val = (w32V h.val).flatMap fun x => be 4 x.toNat ⦄ := by
  unfold sha256.output sha256.output_loop
  have hl : (w32V h.val).length = 8 := by simp [w32V]
  apply loop.spec_decr_nat (fun (x : Array U8 32#usize × Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ k < x.2.val,
      (x.1.val[k]!).bv = ((w32V h.val).flatMap fun x => be 4 x.toNat)[k]!)
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sha256.output_loop.body
    split
    · step*
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      by_cases e : k = i.val
      · subst e
        have : (a.val[i.val]!) = i7 := by rw [a_post]; simp_lists
        rw [this, flatMap_be4 _ _ (by scalar_tac), w32V_get, ← i1_post, getElem!_pos h.val _ (by scalar_tac), ← i2_post]
        apply bv_of_val
        have : i5.val = 8 * (3 - i.val % 4) := by scalar_tac
        rw [i7_post, UScalar.cast_val_eq, i6_post, Nat.shiftRight_eq_div_pow, this, pow_mul]
        rfl
      · rw [← h2 k (by scalar_tac), a_post]; simp_lists
    · simp only [WP.spec_ok]
      apply List.ext_getElem (by rw [length_flatMap_be4, hl]; simp)
      intro k h3 h4
      have hk : k < 32 := by simpa using h3
      have := h2 k (by scalar_tac)
      rwa [← bytesV_get, getElem!_pos _ k h3, getElem!_pos _ k h4] at this
  · simp

attribute [local irreducible] Sha.compress Sha.pad in
@[step] theorem sha256_spec (m : Slice U8) (h : m.length + 72 ≤ Usize.max) :
    sha256.sha256 m ⦃ r => bytesV r.val = sha256 (bytesV m.val) ⦄ := by
  unfold sha256.sha256
  step as ⟨p, hp⟩
  have : sha256.sha256_loop p sha256.H0 0#usize ⦃ r => w32V r.val = (List.range (p.val.length / 64)).foldl
      (fun h i => Sha.compress h (bytesV p.val) (64 * i)) Sha.H0 ⦄ := by
    unfold sha256.sha256_loop
    apply loop.spec_decr_nat (fun (x : Array U32 8#usize × Usize) => p.val.length / 64 - x.2.val)
      (fun x => x.2.val ≤ p.val.length / 64 ∧ w32V x.1.val =
        (List.range x.2.val).foldl (fun h i => Sha.compress h (bytesV p.val) (64 * i)) Sha.H0)
    · rintro ⟨s, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold sha256.sha256_loop.body
      step*
      · have : p.deref.length = p.val.length := by simp [alloc.vec.Vec.deref]
        scalar_tac
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i4_post, List.range_succ, List.foldl_append, ← h2, h1_post, i3_post, List.foldl_cons, List.foldl_nil]
        simp [alloc.vec.Vec.deref]
    · exact ⟨by simp, H0_eq⟩
  step with this as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rw [hr, hs, sha256_eq, Sha.hash, ← hp, bytesV_len]

end Sylvanite.Impl.Tok
