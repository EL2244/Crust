import Refine.Seed.Statement.Log
import Refine.Mldsa.Main
import Refine.Mldsa.Witness.Listed
import Rust.SeedSign.Funs
import Rust.Std.Spec

/-! # The calls of ML-DSA in src/ext.rs, on the translated crate mldsa -/

namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.Mldsa varve_sign
open Refine.Mldsa.Witness (Made)

theorem lengths : (par .MlDsa65).pkLen = 1952 ∧ (par .MlDsa87).pkLen = 2592 ∧ (par .MlDsa65).sigLen = 3309 ∧
    (par .MlDsa87).sigLen = 4627 ∧ ∀ set, (par set).sigLen < 2 ^ 16 := by
  obtain ⟨h1, h2, h3⟩ := Fips204.Main.lengths
  simp only [Prod.mk.injEq] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, fun set => ?_⟩ <;> try cases set
  all_goals simp only [par]; omega

section Length
open Fips204
variable {p : Params} {X : Xof} {b : Fips204.Bound}

theorem attempts_some {α : Type} {f : ℕ → Option (Option α)} {a : α} : ∀ n k, attempts p f n k = some a → ∃ k, f k = some (some a)
  | 0, _, h => by cases h
  | n + 1, k, h => by
    rw [attempts] at h
    rcases e : f k with _ | _ | x <;> rw [e] at h
    · cases h
    · exact attempts_some n _ h
    · exact ⟨k, by cases h; exact e⟩

/-- Whatever the secret key, a signature has the length of its set. -/
theorem sign_length (hp : Stock p) {sk M ctx rnd σ} (h : (Fips204.sign p X b sk M ctx rnd).join = some σ) :
    σ.length = p.sigLen := by
  unfold Fips204.sign at h
  split at h
  · cases h
  obtain ⟨_, h, e⟩ := Option.map_eq_some_iff.1 (Option.join_eq_some_iff.1 h)
  cases e
  simp only [signInternal, signMu, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨A, -, ⟨ct, z, g⟩, ha, e⟩ := h
  cases e
  obtain ⟨k, hk⟩ := attempts_some _ _ ha
  have hl : ct.length = p.lambda / 4 := by
    simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
    obtain ⟨c, -, hk⟩ := hk
    split_ifs at hk <;> cases hk
    exact h_length ..
  have m := length_flatMap_const (centre z).toList (bitPack · (p.gamma1 - 1) p.gamma1) _ fun w => by
    rw [bitPack_length, (zWidth hp).1]
  rw [Vector.length_toList] at m
  rw [sigEncode, List.length_append, List.length_append, m, hl, hintBitPack_length, Params.sigLen]; ring
end Length

theorem pair_spec (set : mldsa.params.Set) (seed : Array U8 32#usize) :
    ext.pair set seed ⦃ r => ∀ y ∈ r, y.1.2 = set ∧ Filled (par set) (bytes y.2.val) ∧
      ∃ sk, Made set seed y.2.slice sk ∧ mldsa.sign.SigningKey.expand set sk = ok (some y.1.1) ⦄ := by
  unfold ext.pair
  step as ⟨i, hi⟩
  step as ⟨pk, hpk, lpk⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, p, s⟩, e, h1, -, h3⟩ := spec_imp_exists (refines.2.1 set seed pk.slice v.slice)
  show (mldsa.sign.keygen set seed pk.slice v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  cases b
  · exact (spec_ok none).2 (by simp)
  show (mldsa.listed.filled set (alloc.vec.Vec.deref ⟨p⟩) >>= _) ⦃ _ ⦄
  rw [show alloc.vec.Vec.deref ⟨p⟩ = p by simp [alloc.vec.Vec.deref]]
  refine spec_bind (filled_spec set p) ?_
  rintro (_ | _) hf
  · exact (spec_ok none).2 (by simp)
  show (mldsa.sign.SigningKey.expand set (alloc.vec.Vec.deref ⟨s⟩) >>= _) ⦃ _ ⦄
  have made : Made set seed p s := ⟨_, _, e⟩
  obtain ⟨vk, key, -, e2, -⟩ := Mldsa.Witness.expands made
  rw [show alloc.vec.Vec.deref ⟨s⟩ = s by simp [alloc.vec.Vec.deref], e2]
  simp only [bind_tc_ok, branch_some]
  refine (spec_ok _).2 ?_
  rintro _ ⟨⟩
  exact ⟨rfl, of_decide_eq_true hf.symm, s, made, e2⟩

theorem pair_some (set : mldsa.params.Set) : ∃ seed, ext.pair set seed ⦃ r => r.isSome ⦄ := by
  obtain ⟨seed, pk', sk', es, ⟨pk0, sk0, e0⟩, -⟩ := Mldsa.Witness.published_keys set
  have g := ((spec_ok _).1 (e0 ▸ refines.2.1 set seed pk0 sk0)).1.1 rfl
  refine ⟨seed, ?_⟩
  unfold ext.pair
  step as ⟨i, hi⟩
  step as ⟨pk, hpk, lpk⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, p, s⟩, e, h1, -, h3⟩ := spec_imp_exists (refines.2.1 set seed pk.slice v.slice)
  show (mldsa.sign.keygen set seed pk.slice v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  obtain rfl : b = true := h1.2 ⟨⟨lpk.trans hi, lv.trans hj⟩, g.2⟩
  show (mldsa.listed.filled set (alloc.vec.Vec.deref ⟨p⟩) >>= _) ⦃ _ ⦄
  rw [show alloc.vec.Vec.deref ⟨p⟩ = p by simp [alloc.vec.Vec.deref]]
  refine spec_bind (filled_spec set p) fun f hf => ?_
  obtain rfl : f = true := hf.trans (decide_eq_true
    (Mldsa.Witness.fills_spec (par_stock set) (es ▸ Mldsa.Witness.published_fill set) (h3 rfl)))
  show (mldsa.sign.SigningKey.expand set (alloc.vec.Vec.deref ⟨s⟩) >>= _) ⦃ _ ⦄
  obtain ⟨vk, key, e1, e2, -⟩ := Mldsa.Witness.expands ⟨_, _, e⟩
  rw [show alloc.vec.Vec.deref ⟨s⟩ = s by simp [alloc.vec.Vec.deref], e2]
  simp only [bind_tc_ok, branch_some]
  exact (spec_ok _).2 rfl

theorem key_spec (set : mldsa.params.Set) (pk : Slice U8) : mldsa.verify.PublicKey.expand set pk ⦃ r =>
    ∀ k ∈ r, pk.val.length = (par set).pkLen ∧ Log.PublicOk k ⦄ :=
  spec_mono (refines.2.2.2.1 set pk).1 fun _ h k hk => ⟨(h.1.1 (by rw [hk]; rfl)).1, _, (h.2 k hk).2⟩

theorem lasting_eq (pk : Slice U8) : ext.lasting_key pk =
    if Filled (par .MlDsa65) (bytes pk.val) then mldsa.verify.PublicKey.expand .MlDsa65 pk else ok none := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (filled_spec .MlDsa65 pk)
  simp only [ext.lasting_key, e, bind_tc_ok, decide_eq_true_eq]
theorem lasting_some {pk : Slice U8} {k} (e : ext.lasting_key pk = ok (some k)) :
    mldsa.verify.PublicKey.expand .MlDsa65 pk = ok (some k) := by
  rw [lasting_eq] at e
  split at e
  · exact e
  · simp at e
theorem lasting_spec (pk : Slice U8) : ext.lasting_key pk ⦃ r => ∀ k ∈ r, pk.val.length = 1952 ∧ Log.PublicOk k ⦄ := by
  rw [lasting_eq]
  split
  · exact lengths.1 ▸ key_spec .MlDsa65 pk
  · exact (spec_ok none).2 (by simp)

theorem signing_ok {set : mldsa.params.Set} {sk : Slice U8} {k} (e : mldsa.sign.SigningKey.expand set sk = ok (some k)) :
    Log.SigningOk (k, set) := ⟨_, (((spec_ok _).1 (e ▸ (refines.2.2.2.1 set sk).2)).2 k rfl).2⟩

theorem sign_spec (k : varve.ext.SigningKey) (c m : Slice U8) (rnd : Array U8 32#usize) (hk : Log.SigningOk k) :
    ext.sign k c m rnd ⦃ r => ∀ σ ∈ r, σ.val.length = (par k.2).sigLen ∧
      ∃ s, mldsa.sign.SigningKey.sign k.1 c m rnd s = ok (true, σ.slice) ⦄ := by
  obtain ⟨k, set⟩ := k
  obtain ⟨sk, hk⟩ := hk
  unfold ext.sign
  show (mldsa.params.Set.sig_len set >>= _) ⦃ _ ⦄
  step as ⟨i, hi⟩
  step as ⟨v, hv, lv⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, s⟩, e, h1, -, h3⟩ := spec_imp_exists
    (refines.2.2.2.2.1 k sk hk c m (.repeat _ 0#u8) (.repeat _ 0#u8) rnd v.slice).1
  show (mldsa.sign.SigningKey.sign k c m rnd v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  cases b
  · exact (spec_ok none).2 (by simp)
  refine (spec_ok (some (⟨s⟩ : alloc.vec.Vec U8))).2 ?_
  rintro _ ⟨⟩
  refine ⟨?_, _, e⟩
  have l := sign_length (par_stock _) (h3 rfl)
  rw [← (h1.1 rfl).1] at l
  exact (List.length_map _).symm.trans (l.trans (lv.trans hi))

theorem verify_spec (k : mldsa.verify.PublicKey) (c m s : Slice U8) (hk : Log.PublicOk k) :
    ext.verify k c m s ⦃ _ => True ⦄ := by
  obtain ⟨pk, hk⟩ := hk
  exact spec_mono ((refines.2.2.2.2.2.1 k pk hk).1 c m s) fun _ _ => trivial

end Refine.Seed.Witness
