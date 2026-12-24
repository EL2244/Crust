import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Pick
import Refine.Graupel.Proof.Shares
import Refine.Graupel.Proof.Calls
import Refine.Graupel.Proof.OpenCoin
/-! # B3 and B4: a party evaluates its blocks and commits to w -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

theorem fit_q : Fit q := by unfold Fit; norm_num [q]

theorem cm_vals_lt_q {n : ℕ} (u : Vec n Fq) : ∀ z ∈ vals u, z < q := fun z hz => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz; exact ZMod.val_lt _
theorem cm_lt_of_nats {n : ℕ} {l : List U64} {u : Vec n Fq} (h : nats l = vals u) : ∀ x ∈ l, x.val < q := fun x hx => by
  have : x.val ∈ nats l := List.mem_map_of_mem hx
  rw [h] at this; exact cm_vals_lt_q _ _ this
theorem cm_lt_of_vals {n m : ℕ} [NeZero m] {l : List U64} {u : Vec n (ZMod m)} (h : nats l = vals u) :
    ∀ x ∈ l, x.val < m := fun x hx => by
  have : x.val ∈ nats l := List.mem_map_of_mem hx
  rw [h] at this; obtain ⟨i, hi⟩ := List.mem_ofFn.1 this; rw [← hi]; exact ZMod.val_lt _
theorem cm_length_of_nats {n m : ℕ} {ty} {l : List (UScalar ty)} {u : Vec n (ZMod m)} (h : nats l = vals u) :
    l.length = n * 256 := by
  have := congrArg List.length h; simpa only [Rust.nats_length, vals, List.length_ofFn] using this

/-- A y + y' modulo q. -/
theorem commitment_share_spec (k : fips.PublicKey) (y : Slice U64) (y' : zeroize.Zeroizing (alloc.vec.Vec U64))
    (v : Vec 5 Fq) (v' : Vec 6 Fq) (hk : C.HoldsKey k) (hy : nats y.val = vals v) (hy' : nats y'.val.val = vals v') :
    party.commitment_share k y y' ⦃ w => nats w.val.val = vals (C.p.table.A.app v + v') ⦄ := by
  unfold party.commitment_share
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with times_a_spec C k y v hk hy as ⟨z, hz⟩
  step as ⟨iq, hiq⟩
  have h1 : nats y'.val.slice.val = vals v' := hy'
  have h2 : nats (alloc.vec.Vec.deref z.val).val = vals (C.p.table.A.app v) := by rw [Rust.deref_val]; exact hz
  step with add_all_spec y'.val.slice (alloc.vec.Vec.deref z.val) iq (by rw [hiq]; exact fit_q)
    (by simp only [Slice.length]; exact (cm_length_of_nats h1).trans (cm_length_of_nats h2).symm)
    (by rw [hiq]; exact cm_lt_of_nats h1) (by rw [hiq]; exact cm_lt_of_nats h2) as ⟨w, hw⟩
  show nats w.val = _
  rw [hw, h1, h2, hiq, add_comm]
  have hv : ∀ u : Vec 6 Fq, (vals u).take (6 * 256) = vals u := fun u =>
    List.take_of_length_le (by rw [vals, List.length_ofFn])
  have := zipWith_add_vals v' (C.p.table.A.app v) (6 * 256)
  rwa [hv, hv, hv] at this

/-- The hidden values plus the rounded w, modulo 2 ^ 14. -/
theorem add_rounded_spec (hidden w : Slice U64) (h : Rounded) (w' : Vec 6 Fq)
    (hh : nats hidden.val = vals h) (hw : nats w.val = vals w') :
    party.add_rounded hidden w ⦃ z => nats z.val = vals (h + round14 w') ⦄ := by
  have hlh := cm_length_of_nats hh
  have hlw := cm_length_of_nats hw
  have hget : ∀ {n m : ℕ} {ty} {l : List (UScalar ty)} {u : Vec n (ZMod m)}, nats l = vals u →
      ∀ j (hj : j < n * 256), (l[j]!).val = (u ⟨j, hj⟩).val := fun {n m ty l u} h j hj => by
    have hl := congrArg List.length h
    simp only [Rust.nats_length, vals, List.length_ofFn] at hl
    have := congrArg (·[j]!) h
    simp only [nats, vals] at this
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simpa [List.getElem?_ofFn, hj] using this
  have hlen : hidden.len.val = 6 * 256 := by simpa [Slice.len_val] using hlh
  unfold party.add_rounded party.add_rounded_loop
  refine index_loop _ (fun k (x : Slice U64) => x.val.length = 6 * 256 ∧
      (∀ j (hj : j < 6 * 256), j < k → (x.val[j]!).val = ((h + round14 w') ⟨j, hj⟩).val) ∧
      ∀ j, k ≤ j → x.val[j]! = hidden.val[j]!) _ _ _ _ (by simp) ⟨hlh, by simp, by simp⟩ ?_ ?_
  · rintro k it it' x hk hnx ⟨hxl, hxd, hxr⟩
    have hk' : k.val < 6 * 256 := by rw [← hlen]; exact hk
    simp only [party.add_rounded_loop.body, hnx, bind_tc_ok]
    have hx_k : (x.val[k.val]!).val = (h ⟨k, hk'⟩).val := by rw [hxr k le_rfl]; exact hget hh k hk'
    have hw_k : (w.val[k.val]!).val = (w' ⟨k, hk'⟩).val := hget hw k hk'
    have hwq : (w.val[k.val]!).val < q := by rw [hw_k]; exact ZMod.val_lt _
    have hxk : (x.val[k.val]!).val < 2 ^ 14 := by rw [hx_k]; exact ZMod.val_lt _
    have gs_ne : ∀ (l : List U64) (a b : ℕ) (v : U64), a ≠ b → (l.set a v)[b]! = l[b]! := fun l a b v h => by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
    have gs_self : ∀ (l : List U64) (a : ℕ) (v : U64), a < l.length → (l.set a v)[a]! = v := fun l a v h => by
      simp [List.getElem!_eq_getElem?_getD, h]
    have e1 : x.val[k.val]! = x.val[k.val]'(by omega) := getElem!_pos _ _ _
    have e2 : w.val[k.val]! = w.val[k.val]'(by omega) := getElem!_pos _ _ _
    step*
    have hi2 : i2.val < 2 ^ 14 := by rw [i2_post]; exact Nat.mod_lt _ (by norm_num)
    have hi : i.val < 2 ^ 14 := by rw [i_post, ← e1]; exact hxk
    have hi7 : i7.val = (i.val + i2.val) % 2 ^ 14 := by
      rw [i7_post, UScalar.val_and, show i6.val = 2 ^ 14 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, i4_post,
        core.num.U64.wrapping_add_val_eq, i3_post, UScalar.cast_val_eq]
      rw [show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_eq_of_lt (show i2.val < 2 ^ 64 by omega),
        show UScalar.size .U64 = 2 ^ 64 by simp [U64.size_eq],
        Nat.mod_eq_of_lt (show i.val + i2.val < 2 ^ 64 by omega)]
    refine ⟨_, rfl, by rw [s_post]; simp [hxl], fun j hj hjk => ?_, fun j hj => ?_⟩
    · rw [s_post]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk | rfl
      · rw [Slice.set_val_eq, gs_ne _ _ _ _ (by omega)]; exact hxd j hj hjk
      · rw [Slice.set_val_eq, gs_self _ _ _ (by omega), hi7, Pi.add_apply, ZMod.val_add, i2_post]
        simp only [round14, roundTo, ZMod.val_natCast]
        rw [i_post, ← e1, hx_k, i1_post, ← e2, hw_k]
    · rw [s_post, Slice.set_val_eq, gs_ne _ _ _ _ (by omega)]; exact hxr j (by omega)
  · rintro it it' x hnx ⟨hxl, hxd, -⟩
    simp only [party.add_rounded_loop.body, hnx, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    apply List.ext_getElem (by rw [Rust.nats_length, hxl, vals, List.length_ofFn])
    intro j h1 h2
    rw [vals, List.length_ofFn] at h2
    simp only [Rust.nats, List.getElem_map, vals, List.getElem_ofFn]
    have := hxd j h2 (by rw [hlen]; exact h2)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    exact this

/-- The model's values of attempt a of the block β. -/
abbrev Setting.commit (string : Seed) (S : Finset Party) (rid : Digest) (a : Attempt) (β : C.E.Block) :
    Kept C.E × Digest × Rounded :=
  value (answers C.O C.F C.p.keys) 0 (commitW C.p S string rid a β)

/-- The nonce shares of attempt a, as the engine gives them. -/
def Setting.nonceShare (S : Finset Party) (a : Attempt) (β : C.E.Block) (i : ℕ) : ZQ :=
  readNonce a.position (fun j => phaseShare C.p S (C.E.ctNonce β j)) (.ofNat _ i)

@[step] theorem cm_bytes_spec : sampler.BYTES ⦃ r => r.val = 320 ⦄ := by
  have : sampler.DRAWS.val = 20 := by simp [sampler.DRAWS]
  have := usize_big
  unfold sampler.BYTES; step*

theorem y_word (h : _) : bytes (Array.to_slice (Array.make 1#usize [121#u8] h)).val = ascii (useName .wideNoise) := by
  simp [ascii, useName, bytes, byte, Array.make]
theorem y_prime_word (h : _) : bytes (Array.to_slice (Array.make 7#usize [121#u8, 45#u8, 112#u8, 114#u8, 105#u8, 109#u8,
    101#u8] h)).val = ascii (useName .narrowNoise) := by
  simp [ascii, useName, bytes, byte, Array.make]
theorem opener_word (h : _) : bytes (Array.to_slice (Array.make 6#usize [111#u8, 112#u8, 101#u8, 110#u8, 101#u8,
    114#u8] h)).val = ascii (useName .wOpener) := by
  simp [ascii, useName, bytes, byte, Array.make]
theorem padValues_w_length (v : Vec 6 Fq) : (padValues .w v).length = 6 * 256 := by
  simp only [padValues, vals, List.length_ofFn]
theorem pad_w_word : bytes hash.label.PAD_W.val = ascii (padName .w) := by
  simp [hash.label.PAD_W, ascii, padName, bytes, byte]

/-- Noisy rounding of the fractions of f is the model's smudging of f. -/
theorem noise_vals {n : ℕ} (d : Noise) (m : ℕ) (hm : Rounds d m) (fr : List U128) (f : Fin n → ZQ)
    (hf : ∀ i : Fin n, (fr[i.val]!).val = fraction (f i)) (u : Fin n → NoiseBytes) :
    (vals fun i : Fin n => ((roundGrid d.bits (centre d.bits m (fr[i.val]!).val) (d.value (u i)) : ℤ) : ZMod m)).take n =
      vals fun i => ((smudge C.E d m (f i) (u i) : ℤ) : ZMod m) := by
  rw [List.take_of_length_le (by rw [vals, List.length_ofFn])]
  congr 1; funext i
  rw [hf i, smudge, C.law.scaled d m (f i) hm]

theorem commit_eq (string : Seed) (S : Finset Party) (rid : Digest) (a : Attempt) (β : C.E.Block) :
    C.commit string S rid a β =
      let xs := readNonce a.position fun j => phaseShare C.p S (C.E.ctNonce β j)
      let u := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨rid, a, 0⟩)
      let u' := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .narrowNoise ⟨rid, a, 0⟩)
      let y : Pair := (fun i => smudge C.E .wide q (xs (i.castAdd _)) (u i),
        fun i => smudge C.E .narrow q (xs (i.natAdd _)) (u' i))
      let ro := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨rid, a, 0⟩)
      let c := C.O (.wCommit rid a C.p.id ro)
      (⟨string, β, modq y.1, ro⟩, c.1, c.2 + round14 (image C.p.table.A y + C.pad S .w ⟨rid, a, 0⟩)) := by
  simp only [Setting.commit, commitW, value_bind, value_pure, Setting.pad]
  rw [value_pad_seed]
  rfl


section
variable (string : Seed) (S : Finset Party) (rid : Digest) (a : Attempt) (β : C.E.Block)
theorem commit_y : (C.commit string S rid a β).1.y = modq fun i : Fin (5 * 256) => smudge C.E .wide q
    (readNonce a.position (fun j => phaseShare C.p S (C.E.ctNonce β j)) (i.castAdd _))
    (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨rid, a, 0⟩) i) := by
  simp only [Setting.commit, commitW, value_bind, value_pure]; rfl
theorem commit_opener : (C.commit string S rid a β).1.opener =
    C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨rid, a, 0⟩) := by
  simp only [Setting.commit, commitW, value_bind, value_pure]; rfl
theorem commit_block : (C.commit string S rid a β).1.block = β := by
  simp only [Setting.commit, commitW, value_bind, value_pure]
theorem commit_string : (C.commit string S rid a β).1.string = string := by
  simp only [Setting.commit, commitW, value_bind, value_pure]
theorem commit_cm : (C.commit string S rid a β).2.1 =
    (C.O (.wCommit rid a C.p.id (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨rid, a, 0⟩)))).1 := by
  simp only [Setting.commit, commitW, value_bind, value_pure]; rfl
theorem commit_hidden : (C.commit string S rid a β).2.2 =
    (C.O (.wCommit rid a C.p.id (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨rid, a, 0⟩)))).2 +
      round14 (image C.p.table.A ((fun i : Fin (5 * 256) => smudge C.E .wide q
        (readNonce a.position (fun j => phaseShare C.p S (C.E.ctNonce β j)) (i.castAdd _))
        (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨rid, a, 0⟩) i)),
        (fun i : Fin (6 * 256) => smudge C.E .narrow q
        (readNonce a.position (fun j => phaseShare C.p S (C.E.ctNonce β j)) (i.natAdd _))
        (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .narrowNoise ⟨rid, a, 0⟩) i))) +
        C.pad S .w ⟨rid, a, 0⟩) := by
  simp only [Setting.commit, commitW, value_bind, value_pure, Setting.pad]; rw [value_pad_seed]; rfl
end

theorem convert_spec (sg : party.Signer) (t : Task) (string : Seed) (batch : Str 64#usize) (n : Usize) (x : Slice U128)
    (ct : C.Att) (ent : party.Entries) (a : Attempt) (β : C.E.Block)
    (hsg : C.HoldsSigner sg t string) (hn : n.val = a.val) (hx : Fractions 2816 x.val (C.nonceShare t.signers a β))
    (hl1 : ent.commitments.length ≤ 2 ^ 20) (hl2 : ent.hidden.length ≤ 2 ^ 24) :
    @party.Signer.convert C.X _ _ _ C.I sg batch n x ct ent ⦃ y =>
      let v := C.commit string t.signers (dig batch) a β
      nats y.1.y.val.val = vals v.1.y ∧ Are y.1.opener.val.val v.1.opener ∧ y.1.ciphertexts = ct ∧ v.1.block = β ∧
      v.1.string = string ∧ bytes y.2.commitments.val = bytes ent.commitments.val ++ List.ofFn v.2.1 ∧
      bytes y.2.hidden.val = bytes ent.hidden.val ++ pack (2 ^ 14) (vals v.2.2) ⦄ := by
  unfold party.Signer.convert
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  have hctx : AtContext batch n none ⟨dig batch, a, 0⟩ := ⟨rfl, hn, rfl⟩
  step as ⟨nb, hnb⟩
  step as ⟨nl, hnl⟩
  step as ⟨ny, hny⟩
  step with coins_spec C sg _ n batch none ny t string .wideNoise ⟨dig batch, a, 0⟩ hsg
    (y_word _) hctx (by rw [coinBytes_length]; scalar_tac) as ⟨yc, hyc⟩
  have hxl : x.val.length = 2816 := hx.1
  step as ⟨nl2, hnl2⟩
  step as ⟨s2, hs2, hs2len⟩
  step with dither_y_spec as ⟨dy, hdy⟩
  step as ⟨q1, hq1⟩
  step with round_noisily_spec (alloc.vec.Vec.deref yc.val) dy s2 q1 .wide (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨dig batch, a, 0⟩)) (5 * 256) le_rfl (by norm_num) hdy hq1
    (by rw [hs2len, hnl2]) (by rw [Rust.deref_val, hyc, hny, hnb, hnl]; rfl) as ⟨y, hy⟩
  step as ⟨nb2, hnb2⟩
  step as ⟨nk, hnk⟩
  step as ⟨n7, hn7⟩
  step with coins_spec C sg _ n batch none n7 t string .narrowNoise ⟨dig batch, a, 0⟩ hsg
    (y_prime_word _) hctx (by rw [coinBytes_length]; scalar_tac) as ⟨yc', hyc'⟩
  step as ⟨nl3, hnl3⟩
  step as ⟨s5, hs5, hs5len⟩
  step with dither_y_prime_spec as ⟨dy', hdy'⟩
  step as ⟨q2, hq2⟩
  step with round_noisily_spec (alloc.vec.Vec.deref yc'.val) dy' s5 q2 .narrow (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .narrowNoise ⟨dig batch, a, 0⟩)) (6 * 256) le_rfl (by norm_num) hdy' hq2
    (by scalar_tac) (by rw [Rust.deref_val, hyc', hn7, hnb2, hnk]; rfl) as ⟨y', hy'⟩

  have hxc : ∀ i : Fin (5 * 256), (x.val[i.val]!).val =
      fraction (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.castAdd (6 * 256))) :=
    fun i => by
      have := i.isLt
      rw [hx.2 i.val (by omega), Setting.nonceShare,
        show (Fin.ofNat (5 * 256 + 6 * 256) i.val : Fin (5 * 256 + 6 * 256)) = Fin.castAdd (6 * 256) i from
          Fin.ext (by simp only [Fin.val_ofNat, Fin.coe_castAdd]; omega)]
  have hxn : ∀ i : Fin (6 * 256), (x.val[1280 + i.val]!).val =
      fraction (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.natAdd (5 * 256))) :=
    fun i => by
      have := i.isLt
      rw [hx.2 (1280 + i.val) (by omega), Setting.nonceShare,
        show (Fin.ofNat (5 * 256 + 6 * 256) (1280 + i.val) : Fin (5 * 256 + 6 * 256)) = Fin.natAdd (5 * 256) i from
          Fin.ext (by simp only [Fin.val_ofNat, Fin.coe_natAdd]; omega)]
  have hyv : nats y.val.val = vals (modq fun i : Fin (5 * 256) => smudge C.E .wide q
      (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.castAdd _)) ((C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨dig batch, a, 0⟩)) i)) := by
    generalize hm : q1.val = m at hy
    obtain rfl : m = q := hm.symm.trans hq1
    rw [hy]
    refine noise_vals C .wide q rfl s2.val _ (fun i => ?_) _
    have := i.isLt
    rw [hs2, hnl2, List.slice, Nat.sub_zero, List.drop_zero, List.getElem!_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
    exact hxc i
  have hyv' : nats y'.val.val = vals (modq fun i : Fin (6 * 256) => smudge C.E .narrow q
      (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.natAdd _)) ((C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .narrowNoise ⟨dig batch, a, 0⟩)) i)) := by
    generalize hm : q2.val = m at hy'
    obtain rfl : m = q := hm.symm.trans hq2
    rw [hy']
    refine noise_vals C .narrow q rfl s5.val _ (fun i => ?_) _
    rw [hs5, hnl3, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    exact hxn i
  have e1 := commit_y C string t.signers (dig batch) a β
  have e2 := commit_opener C string t.signers (dig batch) a β
  have e3 := commit_block C string t.signers (dig batch) a β
  have e4 := commit_string C string t.signers (dig batch) a β
  have e5 := commit_cm C string t.signers (dig batch) a β
  have e6 := commit_hidden C string t.signers (dig batch) a β
  have hsg' := hsg
  obtain ⟨hT, hin, hpl, hnm, hkey, hkid, htab, hslots, hfirst, hpads, hcoin, hfresh⟩ := hsg'
  generalize hY1 : (fun i : Fin (5 * 256) => smudge C.E .wide q
      (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.castAdd _)) ((C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wideNoise ⟨dig batch, a, 0⟩)) i)) = Y1
    at hyv e1 e6
  generalize hY2 : (fun i : Fin (6 * 256) => smudge C.E .narrow q
      (readNonce a.position (fun j => phaseShare C.p t.signers (C.E.ctNonce β j)) (i.natAdd _)) ((C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .narrowNoise ⟨dig batch, a, 0⟩)) i)) = Y2
    at hyv' e6
  step with commitment_share_spec C sg.key (alloc.vec.Vec.deref y.val) y' (modq Y1) (modq Y2) hkey
    (by rw [Rust.deref_val]; exact hyv) hyv' as ⟨w, hw⟩
  step as ⟨q3, hq3⟩
  step with pads_add_spec C sg.pads hash.label.PAD_W batch n none w.val.slice q3 t.signers .w ⟨dig batch, a, 0⟩
    (image C.p.table.A (Y1, Y2)) hpads hin pad_w_word hctx hq3
    (by rw [List.take_of_length_le (by rw [padValues_w_length]; exact (cm_length_of_nats hw).ge)]; exact hw) as ⟨s8, hs8⟩
  have hwl : w.val.slice.length = 6 * 256 := cm_length_of_nats hw
  rw [hwl, List.take_of_length_le (by rw [padValues_w_length])] at hs8
  step with coins_spec C sg _ n batch none commit.OPENER t string .wOpener ⟨dig batch, a, 0⟩ hsg
    (opener_word _) hctx (by rw [coinBytes_length]; simp [commit.OPENER]) as ⟨op, hop⟩
  have hop' : Are op.val.val (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨dig batch, a, 0⟩)) := by
    show bytes _ = List.ofFn (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨dig batch, a, 0⟩))
    rw [hop, show (commit.OPENER).val = 48 by simp [commit.OPENER]]
    exact List.take_of_length_le (by simp only [coinBytes, List.length_ofFn]; rfl)
  step with hash_commit_w_spec C batch n sg.party (alloc.vec.Vec.deref op.val) a C.p.id (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨dig batch, a, 0⟩)) hn hnm
    (by rw [Rust.deref_val]; exact hop') as ⟨cmh, hid, hcm1, hcm2⟩
  step with add_rounded_spec hid.val.slice (alloc.vec.Vec.deref ⟨s8⟩) (C.O (.wCommit (dig batch) a C.p.id (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨dig batch, a, 0⟩)))).2
    (image C.p.table.A (Y1, Y2) + C.pad t.signers .w ⟨dig batch, a, 0⟩) hcm2 (by rw [Rust.deref_val]; exact hs8)
    as ⟨s13, hs13⟩
  have hbig := usize_big
  step as ⟨v8, hv8⟩
  step as ⟨i11, hi11⟩
  step with write_spec ent.hidden (alloc.vec.Vec.deref ⟨s13⟩) i11 (by rw [hi11]; norm_num)
    (by rw [hi11, Rust.deref_val]; exact cm_lt_of_vals hs13)
    (by simp only [Slice.length, Rust.deref_val]; change ent.hidden.length + 8 * s13.val.length ≤ _
        rw [cm_length_of_nats hs13]; omega)
    as ⟨v11, hv11⟩
  rw [e1, e2, e3, e4, e5, e6]
  refine ⟨by rw [← hyv], hop', rfl, rfl, ?_, ?_⟩
  · rw [hv8, bytes_append, to_slice_val, ← hcm1]; congr 1; exact (ofFn_fixed 64 cmh.val (by scalar_tac)).symm
  · rw [hv11, show i11.val = 2 ^ 14 by rw [hi11]; norm_num]
    have hs13' : nats (alloc.vec.Vec.deref ⟨s13⟩).val = nats s13.val := by rw [Rust.deref_val]; rfl
    rw [hs13', hs13]
end Refine.Graupel
