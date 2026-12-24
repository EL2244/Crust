import Refine.Rime.Witness.Twin.Combine
import Refine.Rime.Witness.Twin.CheckAccept
import Refine.Rime.Witness.Twin.Draw
import Refine.Rime.Proof.SessionBytes
import Refine.Mldsa.Proof.Listed
import Fips204.Witness.Check
/-! # The steps of a run of Rime, in forms that the kernel evaluates fast -/
namespace RimeReal
open Common Finset Fips204.Twin ShortLived.Packed Rime.Encoding
open Rime (B B.bytes Block Wrap High.wrap cellOf phases openSum bits accept scaled le shiftOf combine)
open Rime.Tie (sigBytes bits_one wrap_val field_shift field_digit)
open Fips204 (ml65 ml87 real toMat integerToBytes part)
open Fips204.Keccak (shake256)
open Fips204.Pack (number)
open Refine.Mldsa (used)
open RimeTwin (Try load same same_spec imageT imageT_eq is_ints is_rests hashN hashN_eq number_bytes wide_eq t1N high_eq pieceOf
  nonceOf ballOf rests phasesOf phased phased_spec is_column cellN blockOf afterKey lastBlock blockN block_bytes ballN has_ball passes
  passes_spec)

/-- Suite 1 with the option of fewer attempts. -/
abbrev form : Rime.Tie.Form := { mode := .plain, fewer := true }
attribute [local instance] form

/-! ## Short hashes and blocks of F -/
theorem cut_bytes (x : Bytes) (n : ℕ) : (Stream.cut (shake256 x) 0 n).bytes = real.h x n :=
  congrArg List.ofFn (funext fun i => congrArg (shake256 x) (Nat.zero_add _))
/-- H on a frame gives y. -/
noncomputable def gives (n : ℕ) (head : String) (parts : List Bytes) (y : Bytes) : Bool := hash (frame head parts) n fun x => decide (x = y)
theorem gives_spec {n head parts y} (h : gives n head parts y = true) : (Stream.cut (shake256 (frame head parts)) 0 n).bytes = y := by
  rw [gives, Fips204.Twin.hash_eq, decide_eq_true_eq] at h; exact (cut_bytes ..).trans h
/-- The first m bytes of a block of F are y. -/
noncomputable def starts (key : Bytes) (p n : ℕ) (label : Bytes) (m : ℕ) (y : Bytes) : Bool :=
  Nat.beq (len key) 32 && Nat.beq (len label) 64 &&
    now (blockN (afterKey key) (lastBlock p label) n) fun N => decide ((integerToBytes N 136).take m = y)
theorem starts_spec {key p n label m y} (hn : n < 2 ^ 32) (hm : m ≤ 136) (h : starts key p n label m y = true) :
    (Rime.Block.cut (blockOf key p n label) 0 m).bytes = y := by
  simp only [starts, Bool.and_eq_true, Nat.beq_eq, len_eq, now_eq, decide_eq_true_eq] at h
  rw [← h.2, ← block_bytes h.1.1 h.1.2 p hn]
  refine List.ext_getElem (by simp only [B.bytes, List.length_ofFn, List.length_take]; omega) fun i a _ => ?_
  have : i < m := by simpa only [B.bytes, List.length_ofFn] using a
  simp only [B.bytes, List.getElem_ofFn, List.getElem_take, Rime.Block.cut, Nat.zero_add]
  exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt (by omega)))

/-! ## Identity keys -/
theorem le_used : Fips204.Twin.bnd.Le used := by unfold Fips204.Bound.Le; decide
/-- The two seeds give keys that differ, and the description with these keys has the name pid. -/
noncomputable def named (x₁ x₂ head pid : Bytes) : Bool := now zetasN fun Z => keyT ml87 Z x₁ fun _ k₁ _ => keyT ml87 Z x₂ fun _ k₂ _ =>
  Nat.beq (len k₁) 2592 && Nat.beq (len k₂) 2592 && decide (k₁ ≠ k₂) && gives 64 "rime/keygen/description" [head ++ (k₁ ++ k₂)] pid
theorem named_spec {x₁ x₂ head pid} (h : named x₁ x₂ head pid = true) : ∃ k₁ s₁ k₂ s₂,
    Fips204.keyGen ml87 real used x₁ = some (k₁, s₁) ∧ Fips204.keyGen ml87 real used x₂ = some (k₂, s₂) ∧ k₁.length = 2592 ∧
      k₂.length = 2592 ∧ k₁ ≠ k₂ ∧ (Stream.cut (shake256 (frame "rime/keygen/description" [head ++ (k₁ ++ k₂)])) 0 64).bytes = pid := by
  rw [named, now_eq] at h
  obtain ⟨_, k₁, s₁, e₁, -, h⟩ := key_spec (.inr (.inr rfl)) h
  obtain ⟨_, k₂, s₂, e₂, -, h⟩ := key_spec (.inr (.inr rfl)) h
  simp only [Bool.and_eq_true, Nat.beq_eq, len_eq, decide_eq_true_eq] at h
  exact ⟨k₁, s₁, k₂, s₂, Fips204.keyGenInternal_keeps _ _ _ le_used _ e₁, Fips204.keyGenInternal_keeps _ _ _ le_used _ e₂,
    h.1.1.1, h.1.1.2, h.1.2, gives_spec h.2⟩
/-- The key of the seed x is not blank, and signs the message m in the context c on the bytes rnd. -/
noncomputable def certifies (x c m rnd : Bytes) : Bool := now zetasN fun Z => keyT ml87 Z x fun A k sk => Nat.beq (len k) 2592 &&
  Nat.ble ((List.range 8).map fun r => now (num (part k (32 + 320 * r) 320)) Refine.Mldsa.endsOf).sum 96 && Nat.ble (len c) 255 &&
  hash (part sk 64 64 ++ (integerToBytes 0 1 ++ integerToBytes c.length 1 ++ c ++ m)) 64 fun mu => signT ml87 Z A sk mu rnd fun _ => true
theorem certifies_spec {x c m rnd} (h : certifies x c m rnd = true) :
    ∃ k sk s, Fips204.keyGen ml87 real used x = some (k, sk) ∧ Refine.Mldsa.Filled ml87 k ∧
      Fips204.sign ml87 real used sk m c rnd = some (some s) := by
  rw [certifies, now_eq] at h
  obtain ⟨A, k, sk, e, hA, h⟩ := key_spec (.inr (.inr rfl)) h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, len_eq, now_eq, num_eq] at h
  rw [Fips204.Twin.hash_eq] at h
  obtain ⟨s, es, -⟩ := sign_spec (.inr (.inr rfl)) hA h.2
  refine ⟨k, sk, s, Fips204.keyGenInternal_keeps _ _ _ le_used _ e, (Refine.Mldsa.filled_iff ..).2 h.1.1, ?_⟩
  rw [Fips204.sign, if_neg (by omega)]
  exact congrArg (some <$> ·) (Fips204.signInternal_keeps _ _ _ _ _ le_used _
    (by beta_reduce; rw [Fips204.signInternal, Fips204.skDecode_form]; exact es))

/-! ## The key -/
/-- The images of the pieces sum to T, the public data that begin with head have the hash pub, the public key has the digest d,
and the message M has the hash mu. -/
noncomputable def keys (A : ℕ → ℕ) (rho head : Bytes) (p₁ p₂ T : ℕ) (pub d M mu : Bytes) : Bool :=
  imageT A 4 4 p₁ fun t₁ => imageT A 4 4 p₂ fun t₂ => tab 6 (fun r => add q (t₁ r) (t₂ r)) fun t =>
  same 6 t (load q 23 0 T) && Nat.beq (len head) 288 && Nat.beq (len rho) 32 &&
  hashN (num (frame "rime/keygen/public" [] ++ le64 9120 ++ head) +
    256 ^ 360 * (packed 23 6 id t₁ % 256 ^ 4416 + 256 ^ 4416 * (packed 23 6 id t₂ % 256 ^ 4416))) 9192 64 (fun x => decide (x = pub)) &&
  hashN (num rho + 256 ^ 32 * (packed 10 6 t1N t % 256 ^ 1920)) 1952 64 fun tr =>
    decide (tr.take 32 = d) && hash (tr ++ M) 64 fun x => decide (x = mu)
theorem keys_spec {fA A rho head p₁ p₂ T pub d M mu} (hA : IsM fA A) (h : keys fA rho head p₁ p₂ T pub d M mu = true) :
    let t₁ := image A (pieceOf p₁); let t₂ := image A (pieceOf p₂); let pk := rho ++ bitPack 10 fun i => (high (t₁ + t₂) i).val
    t₁ + t₂ = rests q 6 23 T ∧ real.h (frame "rime/keygen/public" [head ++ (wide (.of t₁) ++ wide (.of t₂))]) 64 = pub ∧
      real.h pk 32 = d ∧ real.h (real.h pk 64 ++ M) 64 = mu := by
  obtain ⟨f₁, h₁, e⟩ := imageT_eq hA 4 4 p₁ _; rw [keys, e] at h; clear e
  obtain ⟨f₂, h₂, e⟩ := imageT_eq hA 4 4 p₂ _; rw [e, tab_eq] at h; clear e
  have ht := (h₁.add hq h₂).cut
  simp only [Bool.and_eq_true, Nat.beq_eq, len_eq, num_eq] at h
  obtain ⟨⟨⟨⟨a, l₁⟩, l₂⟩, b⟩, c⟩ := h
  have l (x n) : (integerToBytes x n).length = n := by simp [integerToBytes]
  have l₀ : (frame "rime/keygen/public" []).length = 64 := by decide +kernel
  have l₈ : (le64 9120).length = 8 := by simp [le64]
  simp only [pieceOf, high_eq]
  rw [wide_eq h₁, wide_eq h₂, ht.packed 10 t1N]
  generalize packed 23 6 id f₁ = x₁ at *
  generalize packed 23 6 id f₂ = x₂ at *
  generalize packed 10 6 t1N _ = x at *
  rw [hashN_eq (rho ++ integerToBytes x 1920) (by rw [Fips204.Pack.number_append, number_bytes, l₂]) (by rw [List.length_append, l, l₂])] at c
  rw [hashN_eq (frame "rime/keygen/public" [] ++ le64 9120 ++ head ++ (integerToBytes x₁ 4416 ++ integerToBytes x₂ 4416))
    (by rw [Fips204.Pack.number_append, Fips204.Pack.number_append (integerToBytes _ _), number_bytes, number_bytes, l, List.length_append, List.length_append, l₀, l₁, l₈])
    (by simp only [List.length_append, l, l₀, l₁, l₈])] at b
  simp only [Fips204.Twin.hash_eq, Bool.and_eq_true, decide_eq_true_eq, Fips204.h_take _ (show 32 ≤ 64 by decide)] at b c
  refine ⟨same_spec ht (is_rests hq _ _) a, Eq.trans (congrArg (real.h · 64) ?_) b, c⟩
  simp only [frame, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, l, l₁, List.append_assoc]
/-- a0 and a1 hold the phases of the first two columns. -/
noncomputable def columns (A : ℕ → ℕ) (a0 a1 : ℕ) : Bool := phased (fun r => A (5 * r + 0)) a0 && phased (fun r => A (5 * r + 1)) a1

theorem columns_spec {fA A a0 a1} (hA : IsM fA A) (h : columns fA a0 a1 = true) :
    Rime.phase (fun p => A p.divNat 0 p.modNat) = rests (2 ^ 16) 6 16 a0 ∧ Rime.phase (fun p => A p.divNat 1 p.modNat) = rests (2 ^ 16) 6 16 a1 := by
  rw [columns, Bool.and_eq_true] at h
  exact ⟨phased_spec (is_column hA 0) h.1, phased_spec (is_column hA 1) h.2⟩

/-! ## Cells and the name of the session -/
theorem h10 : 0 < 1024 ∧ 1024 ≤ 2 ^ 23 := by decide
theorem dig_lt (c N i : ℕ) : dig c N i < 2 ^ c := by rw [dig_eq]; exact Nat.mod_lt _ (by positivity)
/-- The cells of the two nonces sum to C, which opens to the phases that the attempt names. -/
noncomputable def opens (A : ℕ → ℕ) (y : Try) (C : ℕ) : Bool :=
  imageT A 20 524288 y.nonce1 fun w₁ => imageT A 20 524288 y.nonce2 fun w₂ => tab 6 (load 1024 10 0 C) fun c =>
    same 6 (fun r => two 1024 (fun a b => Nat.add (cellN a) (cellN b)) (w₁ r) (w₂ r)) c &&
      phased (fun r => one q (fun x => Nat.div (Nat.mul (Nat.add (Nat.mul 2 x) 2) 8380417) 2048) (c r)) y.opened
theorem opens_spec {fA A y C a0 a1} (hA : IsM fA A) (h : opens fA y C = true) (k : Rime.phase (fun p => A p.divNat 0 p.modNat) = rests (2 ^ 16) 6 16 a0 ∧
    Rime.phase (fun p => A p.divNat 1 p.modNat) = rests (2 ^ 16) 6 16 a1) :
    let W : Wrap 1 := (cellOf (image A (nonceOf y.nonce1))).wrap + (cellOf (image A (nonceOf y.nonce2))).wrap
    (∀ i, (W i).val = dig 10 C i) ∧ phases A (openSum 2 W) = phasesOf y.opened a0 a1 := by
  obtain ⟨f₁, h₁, e⟩ := imageT_eq hA 20 524288 y.nonce1 _; rw [opens, e] at h; clear e
  obtain ⟨f₂, h₂, e⟩ := imageT_eq hA 20 524288 y.nonce2 _; rw [e, tab_eq, Bool.and_eq_true] at h; clear e
  intro W
  have b : 2 ^ bits 1 = 1024 := by decide +kernel
  have v (x y : ℕ) : ((x : ZMod (2 ^ bits 1)) + y).val = (x + y) % 1024 := by rw [← Nat.cast_add, ZMod.val_natCast, b]
  have hc := (is_rests (n := 6) h10 10 C).cut
  have r (i) : (rests 1024 6 10 C i).val = dig 10 C i := ZMod.val_cast_of_lt (dig_lt 10 C i)
  have s := same_spec (u := fun i => ((W i).val : ℕ)) (h₁.zip h10 h₂ fun i => by
    simp only [W, Pi.add_apply, High.wrap, v, ZMod.natCast_mod]; rfl) hc h.1
  have w (i) : (W i).val = dig 10 C i := by
    rw [← r, ← congrFun s i, ZMod.val_cast_of_lt (b ▸ ZMod.val_lt _)]
  refine ⟨w, ?_⟩
  rw [phases, phasesOf, k.1, k.2,
    phased_spec (hc.map hq fun i => ?_) h.2]
  rw [r, openSum, w]; rfl
/-- The bytes of the cells C under the pads of attempt k, which the numbers P and Q hold. -/
noncomputable def padded (C P Q k : ℕ) : Bytes := integerToBytes
  (packed 10 6 id fun r => add 1024 (add 1024 (load 1024 10 0 C r) (load 1024 10 0 P (6 * k + r))) (load 1024 10 0 Q (6 * k + r))) 1920
theorem padded_eq {C P Q k} {W : Wrap 1} (h : ∀ i, (W i).val = (dig 10 C i + dig 10 P (1536 * k + i) + dig 10 Q (1536 * k + i)) % 1024) :
    wrapBytes W = padded C P Q k := by
  have := ((((is_rests (n := 6) h10 10 C).add h10 (is_ints h10 10 0 P (6 * k))).add h10 (is_ints h10 10 0 Q (6 * k))).packed 10 id).symm
  refine Eq.trans ?_ this.symm
  refine congrArg₂ bitPack bits_one (funext fun i => ?_)
  rw [h, id, ← ZMod.val_natCast]
  simp only [Pi.add_apply, rests, RimeTwin.ints, show 256 * (6 * k) = 1536 * k by ring]
  push_cast; simp
/-- The name of the session, from the streams that the two seeds give. -/
noncomputable def session (gid mu sd₁ sd₂ : Bytes) (C : ℕ → ℕ) (ssid : Bytes) : Bool :=
  now (hashNum (frame "rime/masked-65/commit" [gid, le16 1, sd₁]) 5824) fun P =>
  now (hashNum (frame "rime/masked-65/commit" [gid, le16 2, sd₂]) 5824) fun Q => now (P / 256 ^ 64) fun P' => now (Q / 256 ^ 64) fun Q' =>
    gives 64 "rime/masked-65/session" [gid, mu, le16 3, integerToBytes P 64 ++ integerToBytes Q 64,
      padded (C 0) P' Q' 0 ++ (padded (C 1) P' Q' 1 ++ padded (C 2) P' Q' 2)] ssid
theorem stream_digit (x : Bytes) {p : ℕ} (hp : p < 5824) : (shake256 x p).val = hashNum x 5824 / 256 ^ p % 256 := by
  rw [hashNum_eq, ← cut_bytes]
  have := Fips204.Pack.number_byte (Stream.cut (shake256 x) 0 5824).bytes p (by rw [B.bytes, List.length_ofFn]; exact hp)
  rw [this]
  simp only [B.bytes, List.getElem_ofFn, Stream.cut, Nat.zero_add]
theorem commit_bytes (x : Bytes) : (Stream.cut (shake256 x) 0 64).bytes = integerToBytes (hashNum x 5824) 64 :=
  List.ext_getElem (by simp [B.bytes, integerToBytes]) fun i a _ => Fin.ext (by
    have : i < 64 := by simpa [B.bytes] using a
    simp only [B.bytes, List.getElem_ofFn, Stream.cut, Nat.zero_add, integerToBytes, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    exact stream_digit x (by omega))
theorem pad_val (x : Bytes) (k : Fin 3) (i : Fin (6 * 256)) :
    (Stream.wrap (shake256 x) 1 (64 + 192 * bits 1 * k) i).val = dig 10 (hashNum x 5824 / 256 ^ 64) (1536 * k + i) := by
  have := k.isLt; have := i.isLt
  rw [wrap_val, bits_one, show 64 + 192 * 10 * k.val = 64 + 10 * (192 * k.val) by ring, ← field_shift, dig_eq,
    show 8 * (192 * k.val) + i = 1536 * k + i by ring, ← field_digit (o := fun p => shake256 x (64 + p)) (n := 576) (by decide) (by omega) fun p hp => by
      rw [stream_digit x (by omega), Nat.div_div_eq_div_mul, ← pow_add]]
  simp only [Stream.field, Nat.zero_add, Nat.add_assoc]

/-! ## The accept test and Combine -/
/-- The verdict at the row of suite 1. -/
noncomputable def accepts (C S Y U : ℕ) : Bool := RimeTwin.acceptN 6652000000 C S Y U
theorem accepts_spec {C S Y U : ℕ} {u : Fin 64 → B 8} (h : ∀ m : Fin 64, le (u m) = dig 64 U m) :
    accept 14259200000 1 6652000000 (ballOf C) (scaled (pieceOf S)) (nonceOf Y) u = accepts C S Y U := RimeTwin.acceptN_spec h
noncomputable def shiftN (κ r : ℕ) : ℕ := cond (Nat.beq r 0) (mono q (κ % 512)) (cond (Nat.beq r 1) (mono q (κ / 512)) 0)
theorem is_shift (κ : Fin 4096) : Is q 5 (shiftN κ) (shiftOf κ) := fun r => by
  have one (g : ℕ) : Has q (mono q g) fun k => if g = k then 1 else if g = k + 256 then -1 else 0 := by
    rw [mono, now_eq]
    refine has_poly hq fun k => ?_
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq]
    split_ifs <;> decide +kernel
  have e : ShortLived.Packed.row (n := 5) (shiftOf κ) r = fun k : Fin 256 =>
      if r = 0 then (if κ.val % 512 = k then 1 else if κ.val % 512 = k + 256 then -1 else 0) else if r = 1 then
        (if κ.val / 512 = k then 1 else if κ.val / 512 = k + 256 then -1 else 0) else 0 :=
    funext fun k => by simp only [ShortLived.Packed.row, shiftOf, (parts r k).1, (parts r k).2]
  rw [e, shiftN]
  simp only [Bool.cond_eq_ite, Nat.beq_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  split_ifs
  exacts [one _, one _, ⟨fun _ => 0, by simp [Fips204.Pack.joined], fun _ _ => ⟨hq.1, Nat.two_pow_pos _⟩, fun _ => rfl⟩]
/-- The response on the nonce Y and the piece S, without its mask. -/
def bare (C S Y : ℕ) : Vec 5 Fq := modq (nonceOf Y).1 + scale (ballOf C) (modq (pieceOf S).1)
noncomputable def bareN (c S Y r : ℕ) : ℕ := add q (load q 20 524288 Y (0 + r)) (fold q (c * load q 4 4 S (0 + r)))
theorem is_bare (C S Y : ℕ) : Is q 5 (bareN (ballN q C) S Y) (bare C S Y) :=
  (is_ints (n := 5) hq 20 524288 Y 0).add hq ((is_ints hq 4 4 S 0).scale hq (has_ball hq C))
/-- Combine on the two responses gives a signature with the digest d. -/
noncomputable def combines (A : ℕ → ℕ) (S₁ S₂ T : ℕ) (y : Try) (d : Bytes) : Bool :=
  now (ballN q y.ball) fun c => tab 6 (load 16 4 0 y.high) fun w => tab 6 (fun r => fold q (c * one q upN (load q 23 0 T r))) fun u =>
  tab 5 (fun r => add q (add q (bareN c S₁ y.nonce1 r) (bareN c S₂ y.nonce2 r)) (shiftN y.shift r)) fun z =>
  tab 6 (fun r => sub q (app A z r) (u r)) fun x => passes y.ct d w z x
theorem combines_spec {fA A S₁ S₂ T y d} (hA : IsM fA A) (h : combines fA S₁ S₂ T y d = true) :
    ∃ s, combine A (rests q 6 23 T) (rests 16 6 4 y.high) y.ct (ballOf y.ball)
      (bare y.ball S₁ y.nonce1 + bare y.ball S₂ y.nonce2 + shiftOf y.shift) = some s ∧ real.h (sigBytes s) 32 = d := by
  simp only [combines, tab_eq, now_eq] at h
  have hw := (is_rests (n := 6) (m := 16) (by decide) 4 y.high).cut
  have hu := ((is_rests hq 23 T).up.scale hq (has_ball hq y.ball)).cut
  have hz := (((is_bare y.ball S₁ y.nonce1).add hq (is_bare y.ball S₂ y.nonce2)).add hq (is_shift y.shift)).cut
  exact passes_spec hw hz (is_cut fun r => (hA.app hz r).sub hq (hu r)) h
end RimeReal
