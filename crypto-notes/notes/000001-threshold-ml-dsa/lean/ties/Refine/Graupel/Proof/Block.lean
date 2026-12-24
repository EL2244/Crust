import Refine.Graupel.Proof.Commit
/-! # B4: the seven attempts of one block -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)

/-- The Rust attempt number 7 j + k. -/
abbrev attemptOf (j k : ℕ) : Attempt := .ofNat 56 (7 * j + k)

/-- What the first k attempts of block j add to the lists of commitments and hidden values. -/
def Setting.commitsOf (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) : Bytes :=
  (List.range k).flatMap fun i => List.ofFn (C.commit string S rid (attemptOf j i) β).2.1
def Setting.hiddenOf (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) : Bytes :=
  (List.range k).flatMap fun i => pack (2 ^ 14) (vals (C.commit string S rid (attemptOf j i) β).2.2)

@[step] theorem nonce_const_spec : engine.NONCE ⦃ r => r.val = 2816 ⦄ := by
  have : graupel_fhe.kernel.ROW.val = 256 := by simp [graupel_fhe.kernel.ROW]
  have := usize_big
  unfold engine.NONCE; step*

theorem position_attemptOf {j k : ℕ} (hj : j < 8) (hk : k < 7) : (attemptOf j k).position = .ofNat 7 k := by
  apply Fin.ext
  simp only [Attempt.position, attemptOf, Fin.val_ofNat, Nat.mod_eq_of_lt (show 7 * j + k < 56 by omega)]
  omega

/-- The shares of attempt k of a block, cut from the shares of all seven. -/
theorem nonce_slice (xs : List U128) (first : Bool) (β : C.E.Block) (S : Finset Party)
    (hfirst : first = true ↔ IsLeast (S : Set Party) C.p.id)
    (hxs : Fractions (7 * 2816) xs fun n => readNonce (.ofNat 7 (n / 2816))
      (fun j => (C.E.ctNonce β j).2 * (lagrange S C.p.id • C.p.share) + if first then (C.E.ctNonce β j).1 else 0)
      (.ofNat _ (n % 2816)))
    (j k : ℕ) (hj : j < 8) (hk : k < 7) :
    Fractions 2816 (xs.slice (2816 * k) (2816 * (k + 1))) (C.nonceShare S (attemptOf j k) β) := by
  obtain ⟨hl, hv⟩ := hxs
  refine ⟨by simp [List.slice, hl]; omega, fun i hi => ?_⟩
  have e : (xs.slice (2816 * k) (2816 * (k + 1)))[i]! = xs[2816 * k + i]! := by
    simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    rw [if_pos (by omega)]
  rw [e, hv _ (by omega)]
  simp only [Setting.nonceShare, position_attemptOf hj hk]
  rw [show (2816 * k + i) / 2816 = k by omega, show (2816 * k + i) % 2816 = i by omega]
  have hf : (fun l => (C.E.ctNonce β l).2 * (lagrange S C.p.id • C.p.share) +
      if first = true then (C.E.ctNonce β l).1 else 0) = fun l => phaseShare C.p S (C.E.ctNonce β l) := by
    funext l
    rw [phaseShare]
    by_cases h : first = true
    · rw [if_pos h, if_pos (hfirst.1 h)]
    · rw [if_neg h, if_neg (mt hfirst.2 h)]
  rw [hf]

theorem commitsOf_succ (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) :
    C.commitsOf string S rid β j (k + 1) =
      C.commitsOf string S rid β j k ++ List.ofFn (C.commit string S rid (attemptOf j k) β).2.1 := by
  simp [Setting.commitsOf, List.range_succ, List.flatMap_append]
theorem hiddenOf_succ (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) :
    C.hiddenOf string S rid β j (k + 1) =
      C.hiddenOf string S rid β j k ++ pack (2 ^ 14) (vals (C.commit string S rid (attemptOf j k) β).2.2) := by
  simp [Setting.hiddenOf, List.range_succ, List.flatMap_append]
theorem commitsOf_length (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) :
    (C.commitsOf string S rid β j k).length = 64 * k := by
  induction k with
  | zero => simp [Setting.commitsOf]
  | succ k ih => rw [commitsOf_succ, List.length_append, ih, List.length_ofFn]; ring
theorem size_16383 : Nat.size 16383 = 14 :=
  le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num))
theorem hiddenOf_length (string : Seed) (S : Finset Party) (rid : Digest) (β : C.E.Block) (j k : ℕ) :
    (C.hiddenOf string S rid β j k).length = 2688 * k := by
  induction k with
  | zero => simp [Setting.hiddenOf]
  | succ k ih => rw [hiddenOf_succ, List.length_append, ih, pack_length, vals, List.length_ofFn]; norm_num [size_16383]; ring

theorem convert_block_spec (sg : party.Signer) (t : Task) (string : Seed) (batch : Str 64#usize) (blk : C.Blk)
    (β : C.E.Block) (own : alloc.vec.Vec (party.Own C.Eng C.Blk C.Att)) (ent : party.Entries) (j : ℕ)
    (hsg : C.HoldsSigner sg t string) (hb : C.law.Holds blk β 0) (hj : j < 8) (hown : own.length = 7 * j)
    (hl1 : ent.commitments.length ≤ 64 * 7 * j) (hl2 : ent.hidden.length ≤ 2688 * 7 * j) :
    @party.Signer.convert_block C.X _ _ _ C.I sg C.table.engine batch blk own ent ⦃ r =>
      r.2.1.length = 7 * (j + 1) ∧ (∀ i < 7 * j, r.2.1.val[i]? = own.val[i]?) ∧
      (∀ k < 7, C.HoldsOwn r.2.1.val string (attemptOf j k)
        (C.commit string t.signers (dig batch) (attemptOf j k) β).1) ∧
      bytes r.2.2.commitments.val = bytes ent.commitments.val ++ C.commitsOf string t.signers (dig batch) β j 7 ∧
      bytes r.2.2.hidden.val = bytes ent.hidden.val ++ C.hiddenOf string t.signers (dig batch) β j 7 ⦄ := by
  have hsg' := hsg
  obtain ⟨hT, hin, hpl, hnm, hkey, hkid, htab, hslots, hfirst, hpads, hcoin, hfresh⟩ := hsg'
  unfold party.Signer.convert_block
  simp only [sharing.Weighted.impl.slots, sharing.Weighted.impl.first, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok]
  step with C.law.nonce_shares blk β _ (lagrange t.signers C.p.id • C.p.share) sg.share.first hb
    (by rw [Rust.deref_val]; exact hslots) as ⟨xs, hxs⟩
  have hA : graupel_fhe.generator.ATTEMPTS.val = 7 := by simp [graupel_fhe.generator.ATTEMPTS]
  have hbig := usize_big
  unfold party.Signer.convert_block_loop
  refine index_loop _ (fun k (s : C.Blk × alloc.vec.Vec (party.Own C.Eng C.Blk C.Att) × party.Entries) =>
      k ≤ 7 ∧ C.law.Holds s.1 β k ∧ s.2.1.length = 7 * j + k ∧ (∀ i < 7 * j, s.2.1.val[i]? = own.val[i]?) ∧
      (∀ k' < k, C.HoldsOwn s.2.1.val string (attemptOf j k')
        (C.commit string t.signers (dig batch) (attemptOf j k') β).1) ∧
      bytes s.2.2.commitments.val = bytes ent.commitments.val ++ C.commitsOf string t.signers (dig batch) β j k ∧
      bytes s.2.2.hidden.val = bytes ent.hidden.val ++ C.hiddenOf string t.signers (dig batch) β j k)
    _ _ _ _ (by simp) ⟨by simp, hb, by simp [hown], fun i _ => rfl, fun k' hk' => absurd hk' (by simp),
      by simp [Setting.commitsOf], by simp [Setting.hiddenOf]⟩ ?_ ?_
  · rintro k it it' ⟨b, o, e⟩ hk hnx ⟨hk7, hbk, hol, hpre, hown', hcm, hhd⟩
    rw [hA] at hk
    simp only [party.Signer.convert_block_loop.body, hnx, bind_tc_ok]
    dsimp only at hbk hol hpre hown' hcm hhd ⊢
    step with C.law.attempt b β k ⟨k.val, hk⟩ rfl hbk as ⟨ct, b1, hct, hb1⟩
    have hcl : e.commitments.val.length = ent.commitments.val.length + 64 * k.val := by
      rw [← bytes_length, hcm, List.length_append, bytes_length, commitsOf_length]
    have hhl : e.hidden.val.length = ent.hidden.val.length + 2688 * k.val := by
      rw [← bytes_length, hhd, List.length_append, bytes_length, hiddenOf_length]
    have hav : (attemptOf j k.val).val = 7 * j + k.val := by
      simp only [attemptOf, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hns := nonce_slice C xs.val.val sg.share.first β t.signers hfirst hxs j k.val hj hk
    have hxl : xs.val.val.length = 7 * 2816 := hxs.1
    clear hxs
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨n1, hn1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨n2, hn2⟩
    step as ⟨i6, hi6⟩
    step as ⟨s, hs⟩
    have hsx : Fractions 2816 s.val (C.nonceShare t.signers (attemptOf j k.val) β) := by
      rw [hs, hi3, hi6, hn1, hn2, hi4]; exact hns
    step with convert_spec C sg t string batch (alloc.vec.Vec.len o) s ct e (attemptOf j k.val) β hsg
      (by simp only [alloc.vec.Vec.len_val]; rw [hav]; exact hol) hsx
      (by have : ent.commitments.val.length ≤ 64 * 7 * j := hl1
          show e.commitments.val.length ≤ _; omega)
      (by have : ent.hidden.val.length ≤ 2688 * 7 * j := hl2
          show e.hidden.val.length ≤ _; omega) as ⟨r1, hr, hry, hro, hrc, hrb, hrs, hrcm, hrhd⟩
    have hol' : o.val.length = 7 * j + k.val := hol
    apply spec_bind (alloc.vec.Vec.push_spec o r1 (by have := usize_big; show o.val.length < Usize.max; omega))
    intro own1 hown1
    refine ⟨(b1, own1, hr), rfl, by omega, hb1, ?_, fun i hi => ?_, fun k' hk' => ?_, ?_, ?_⟩
    · show own1.val.length = _; rw [hown1, List.length_append, hol']; rfl
    · show own1.val[i]? = _; rw [hown1, List.getElem?_append_left (by omega)]; exact hpre i hi
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · obtain ⟨x, hx, hx'⟩ := hown' k' hk'
        have hv : (attemptOf j k').val = 7 * j + k' := by
          simp only [attemptOf, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨x, ?_, hx'⟩
        show x ∈ own1.val[(attemptOf j k').val]?
        rw [hown1, List.getElem?_append_left (by rw [hv]; omega)]; exact hx
      · refine ⟨r1, ?_, hry, hro, ?_, hrs⟩
        · show r1 ∈ own1.val[(attemptOf j k.val).val]?
          rw [hown1, hav, ← hol', List.getElem?_concat_length]; rfl
        · rw [hrc, hrb, position_attemptOf hj hk]
          rwa [show (Fin.ofNat 7 k.val : Fin 7) = ⟨k.val, hk⟩ from Fin.ext (by simp [Nat.mod_eq_of_lt hk])]
    · rw [hrcm, hcm, commitsOf_succ, List.append_assoc]
    · rw [hrhd, hhd, hiddenOf_succ, List.append_assoc]
  · rintro it it' ⟨b, o, e⟩ hnx ⟨hk7, hbk, hol, hpre, hown', hcm, hhd⟩
    simp only [party.Signer.convert_block_loop.body, hnx, bind_tc_ok]
    rw [hA] at hol hown' hcm hhd
    exact ⟨_, rfl, by rw [hol]; ring, hpre, hown', hcm, hhd⟩
end Refine.Graupel
