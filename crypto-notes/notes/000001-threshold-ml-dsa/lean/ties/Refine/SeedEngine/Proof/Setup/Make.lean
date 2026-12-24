import Refine.SeedEngine.Proof.Setup.MakeKeys
import Refine.SeedEngine.Proof.Setup.Encapsulate
/-! # The set-up: pair keys and the keys that a holder makes -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)

/-- The state once the holders with p have their pair keys and marks, from the ciphertexts c and the secrets D. -/
def pairedTo (h : Holder) (c : ℕ → Bytes) (D : ℕ → Option Bytes) (p : ℕ → Prop) : Holder := { h with
  pair := fun l => if p l then pairWith h l (bothOf h l (c l)) ((D l).getD []) else h.pair l
  mark := fun l => if p l then (bothOf h l (c l)).elim (h.mark l) (digest "seed-engine/ciphertexts") else h.mark l }
theorem marked {s h} (H : Is s h) {pair mark : ℕ → Bytes} (hp : ∀ l < h.n, h.pair l = pair l) (hm : ∀ l < h.n, h.mark l = mark l) :
    Is s { h with pair := pair, mark := mark } :=
  (H.congr hp (fun _ _ => rfl) fun _ _ => rfl).resealed (o := h.sealing) hm (by
    cases e : h.sealing
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, rfl, _, rfl, fun _ _ => rfl⟩])
theorem pairedTo_congr {s h c D p p'} (H : Is s (pairedTo h c D p)) (e : ∀ l < h.n, p l ↔ p' l) : Is s (pairedTo h c D p') :=
  marked H (fun l hl => if_congr (e l hl) rfl rfl) fun l hl => if_congr (e l hl) rfl rfl

theorem pairs_loop [Ext] {κ : Kem} (K : κ.Serves) (W : Words64) {s h} (H : Is s h) (b : Slice U8) (hb : b.val.length = (h.n - 1) * 1568)
    (D : ℕ → Option Bytes) (hD : ∀ l, D l = κ.decaps h.own (part h.me (fun _ => 1568) (bytes b.val) l)) :
    setup.Setup.make_loop ⟨0#usize, s.keys.terms.n⟩ s b s.keys.me 1#usize ⦃ s' formed =>
      (formed.val = h.n ↔ ∀ l ∈ others h.n h.me, D l ≠ none) ∧
      Is s' (pairedTo h (part h.me (fun _ => 1568) (bytes b.val)) D fun l => l ≠ h.me ∧ D l ≠ none) ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have em := H.keys.me
  have lt := H.keys.me_lt
  have big := usize_max W
  have cb : ext.CIPHERTEXT_BYTES.val = 1568 := by simp [ext.CIPHERTEXT_BYTES]
  unfold setup.Setup.make_loop
  refine index_loop _ (fun k (x : setup.Setup × Usize) =>
    Is x.1 (pairedTo h (part h.me (fun _ => 1568) (bytes b.val)) D fun l => l < k ∧ l ≠ h.me ∧ D l ≠ none) ∧
      x.2.val ≤ (others k h.me).length + 1 ∧ (x.2.val = (others k h.me).length + 1 ↔ ∀ l ∈ others k h.me, D l ≠ none)) _ _ _ _ (by simp)
    ⟨by simpa [pairedTo] using H, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, formed⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [setup.Setup.make_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, uncurry_apply_pair,
      full_index, Array.to_slice_mut]
    have flag : (UScalar.cast_fromBool .Usize (decide (i > s.keys.me))).val = if h.me < i.val then 1 else 0 := by
      rw [← em]; by_cases c : s.keys.me.val < i.val <;> simp [c]
    have ol := others_length i.val h.me
    step as ⟨i1, hi1⟩
    · rw [flag]; split <;> omega
    rw [flag] at hi1
    have : i1.val ≤ 31 := by omega
    step as ⟨p, hp⟩
    split
    · rename_i c
      have c : i.val ≠ h.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      have so : others (i.val + 1) h.me = others i.val h.me ++ [i.val] := by rw [others_succ, if_neg c]
      have e0 : i1.val + 1 ≤ h.n - 1 := by split at hi1 <;> omega
      rw [cb] at hp
      step as ⟨i2, hi2⟩
      rw [cb] at hi2
      step as ⟨ct, hct, _⟩
      have e1 : bytes ct.val = part h.me (fun _ => 1568) (bytes b.val) i.val := by
        rw [hct, bytes_slice, part, total_const, hi2, Nat.add_sub_cancel_left, hp, hi1]
        split <;> rfl
      step with Kem.Serves.decaps K as ⟨r, hr⟩
      rw [e1, show _ = h.own from h1.own, ← hD] at hr
      rcases r with _ | sec
      · simp only [spec_ok]
        refine ⟨_, rfl, pairedTo_congr h1 fun l _ => ?_, by simp [so]; omega,
          ⟨fun e => by simp [so] at e; omega, fun g => absurd hr.symm (g _ (by simp [so]))⟩⟩
        by_cases d : l = i.val
        · simp [d, ← hr]
        · simp [show l < i.val + 1 ↔ l < i.val by omega]
      · have hl : v.held.val.val.length = h.n := h1.held_length
        have lp : v.keys.pairs.val.length = h.n := h1.keys.fit.pairs.trans h1.keys.n
        step as ⟨mine, hm⟩
        have e2 : bytes mine.val = h.held i.val := by rw [hm]; exact h1.held_at _
        have key : ∀ (x y : Result mldsa.keccak.Stream) (f g : Tape), x ⦃ r => Gives r f 0 ⦄ → y ⦃ r => Gives r g 0 ⦄ →
            (if s.keys.me < i then x else y) ⦃ r => Gives r (if h.me < i.val then f else g) 0 ⦄ := fun x y f g hx hy => by
          rw [← em]; by_cases d : s.keys.me.val < i.val
          · rwa [if_pos d, if_pos (show s.keys.me < i from d)]
          · rwa [if_neg d, if_neg (show ¬ s.keys.me < i from d)]
        step with key _ _ _ _ (oracle_spec _ _ label_pair) (oracle_spec _ _ label_pair) as ⟨st, G⟩
        step as ⟨x, back, _, hback⟩
        step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
        have : formed.val ≤ 32 := by split at ol <;> omega
        have l1 : x.to_slice.val.length = 32 := by simp
        have e3 : bytes (x.from_slice y).val = pairWith h i.val none (bytes sec.val.val) := by
          rw [filled x _ (y1.trans l1), y2, l1, pairWith, pairOf, pairOf, ← e2, ← show _ = h.sid from h1.keys.sid]
          by_cases d : h.me < i.val
          · rw [if_pos d, if_pos d, ← em]; simp [joined, parts, ← byte_cast, Array.make]
          · rw [if_neg d, if_neg d, ← em]; simp [joined, parts, ← byte_cast, Array.make]
        step as ⟨i3, hi3⟩
        step as ⟨ct', hct', _⟩
        have e4 : bytes ct'.val = part h.me (fun _ => 1568) (bytes b.val) i.val := by rw [← e1, hct', hct, hi3, hi2, cb]
        subst hback
        step with binds_spec (h1.paired i c (x.from_slice y)) i (en ▸ hi) c ct' sec.val ((Function.update_self ..).trans e3) as ⟨v', I⟩
        step as ⟨f1, hf⟩
        refine ⟨_, rfl, marked I (fun l _ => ?_) fun l _ => ?_, by simp [so]; omega, by simp [so, ← hr, hf, h3, or_imp, forall_and]⟩ <;>
          by_cases d : l = i.val
        · simp [d, c, ← hr, e4]; rfl
        · simp [d, pairedTo, show l < i.val + 1 ↔ l < i.val by omega]
        · simp [d, c, ← hr, e4, pairedTo]; rfl
        · simp [d, pairedTo, show l < i.val + 1 ↔ l < i.val by omega]
    · rename_i c
      have c : i.val = h.me := by rw [← em]; simpa using c
      have so : others (i.val + 1) h.me = others i.val h.me := by rw [others_succ, if_pos c, List.append_nil]
      simp only [spec_ok]
      exact ⟨_, rfl, pairedTo_congr h1 fun l _ => ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨by omega, a.2⟩⟩, by rw [so]; exact h2,
        by rw [so]; exact h3⟩
  · rintro it it' ⟨v, formed⟩ e ⟨h1, -, h3⟩
    simp only [setup.Setup.make_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [en] at h1 h3
    rw [others_length, if_pos lt, show h.n - 1 + 1 = h.n by omega] at h3
    exact ⟨_, rfl, h3, pairedTo_congr h1 fun l hl => and_iff_right hl⟩

/-- The clearing of a list of keys through its bytes. -/
theorem wipe_keys (v : Slice (Array U8 32#usize)) (hv : 32 * v.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut v ⦃ flat back =>
      Slice.Insts.ZeroizeZeroize.zeroize seed_engine.U8.Insts.ZeroizeDefaultIsZeroes flat ⦃ y =>
        (back y).val.map (fun a => bytes a.val) = (List.range v.val.length).map fun _ => zeros 32 ⦄ ⦄ := by
  have l : (v.val.flatMap (·.val)).length = 32 * v.val.length := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) (by simp), List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  rw [dif_pos (l ▸ hv)]
  simp only [bind_tc_ok, spec_ok, Slice.Insts.ZeroizeZeroize.zeroize, each_zero, uncurry'_pair, Slice.from_val, l]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < v.val.length := by simpa using h2
  simp [bytes, zeros, show 32 ≤ 32 * v.val.length - 32 * i by omega]
  rfl

theorem seeds_spec' (W : Words64) {s h} (H : Is s h) : setup.Setup.seeds s ⦃ o s' => Is s' { h with key := newKey h } ∧
    bytes o.val = (others h.n h.me).flatMap fun v =>
      padded (h.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap (newKey h)) ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have em := H.keys.me
  have big := usize_max W
  unfold setup.Setup.seeds
  step with count_spec W H as ⟨i3, hi3⟩
  step with derive_spec W H i3 _ _ hi3 en em as ⟨s1, made, H1, M⟩
  have := M.length H.keys.good
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  · have : i5.val ≤ 2 ^ 37 := by rw [hi5, vec_len_val]; omega
    have := Nat.mul_le_mul this (en ▸ hn.2)
    omega
  exact spec_mono (send_spec W H1 _ _ en em M _ (with_capacity_val i6)) fun ⟨o, s2⟩ ⟨e2, ho⟩ => ⟨e2 ▸ H1, ho⟩

theorem make_spec [Ext] {κ : Kem} (K : κ.Serves) (W : Words64) {s h} (H : Is s h) (b : Slice U8) :
    setup.Setup.make s b ⦃ r s' => Gave r s' (h.make κ (bytes b.val)) ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have em := H.keys.me
  have lt := H.keys.me_lt
  have big := usize_max W
  have cb : ext.CIPHERTEXT_BYTES.val = 1568 := by simp [ext.CIPHERTEXT_BYTES]
  unfold setup.Setup.make Holder.make
  dsimp only
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [cb, hi1, en] at hi2
  split
  · rename_i c
    rw [if_pos (.inl (by rw [bytes_length, ← hi2]; simpa using c))]
    simp [Gave]
  rename_i c
  have c : b.val.length = (h.n - 1) * 1568 := by rw [← hi2]; simpa using c
  step with pairs_loop K W H b c _ fun _ => rfl as ⟨v, formed, g1, g2⟩
  step with wipe64 as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  have hl : v.held.val.slice.val.length = h.n := g2.held_length
  step with wipe_keys v.held.val.slice (by omega) as ⟨flat, back, hw⟩
  step with hw as ⟨y, hy⟩
  split
  · rename_i g
    rw [if_pos (.inr (by simpa [en, g1] using g))]
    simp [Gave]
  rename_i g
  have g : formed.val = h.n := by rw [← en]; simpa using g
  rw [if_neg (by simpa [c] using g1.1 g)]
  let got := part h.me (fun _ => 1568) (bytes b.val)
  have I := marked g2 (mark := fun l => if l = h.me then h.mark l else (bothOf h l (got l)).elim (h.mark l) (digest "seed-engine/ciphertexts"))
    (pair := fun l => if h.me < l then pairOf h.sid h.me l (bothOf h l (got l)) (h.held l) ((κ.decaps h.own (got l)).getD [])
      else if l < h.me then pairOf h.sid l h.me (bothOf h l (got l)) ((κ.decaps h.own (got l)).getD []) (h.held l) else h.pair l)
    (fun l hl => by
      by_cases d : l = h.me
      · simp [pairedTo, d]
      · simp only [pairedTo, if_pos (And.intro d (g1.1 g l (mem_others.2 ⟨hl, d⟩))), pairWith]
        split
        exacts [rfl, (if_pos (by omega)).symm])
    fun l hl => by
      by_cases d : l = h.me
      · simp [pairedTo, d]
      · simp only [pairedTo, if_pos (And.intro d (g1.1 g l (mem_others.2 ⟨hl, d⟩))), if_neg d, got]
  have wiped {g : Holder} (I : Is v g) : Is { v with own := z, held := ⟨⟨back y⟩⟩ } { g with own := zeros 64, held := fun _ => zeros 32 } :=
    ⟨I.keys, I.round, I.kems, I.count, I.sized, hz, I.fresh, I.salt, I.held_length ▸ hy, I.without, I.sealing⟩
  step with seeds_spec' W (wiped I) as ⟨o, s2, H2, ho⟩
  exact ⟨_, rfl, H2, ho⟩

end Refine.SeedEngine.Proof.Setup
