import Rust.Proof.Math.Params
import Rust.Proof.Math.Sponge
import Rust.Proof.Math.Support
import Rust.Proof.Math.Words
import Rust.Proof.Views

/-! The lemmas of the Verus module frodo::kem. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem n_hat_eq (set : ParamSet) : (params set).n_hat = 8 := by
  simp only [params]; cases set.level <;> rfl

theorem len_a_eq (set : ParamSet) : (params set).len_a = 128 := by
  simp only [params]; cases set.level <;> rfl

theorem cut_add (s t : Seq u8) (n : Nat) (h : Seq.len s = n) : cut (Seq.add s t) n = (s, t) := by
  simp only [cut, Prod.mk.injEq]
  constructor <;> apply Seq.ext <;> grind

theorem lemma_parts (p : Params) (s pk st pkh : Seq u8)
    (h1 : Seq.len s = p.len_sec / 8)
    (h2 : Seq.len pk = pk_len p)
    (h3 : Seq.len st = 2 * p.n_hat * p.n) :
    sk_parts p (Seq.add (Seq.add (Seq.add s pk) st) pkh) = (s, pk, st, pkh) := by
  have e : Seq.add (Seq.add (Seq.add s pk) st) pkh = Seq.add s (Seq.add pk (Seq.add st pkh)) := by simp [Seq.add]
  simp only [sk_parts, e, cut_add _ _ _ h1, cut_add _ _ _ h2, cut_add _ _ _ h3]

theorem lemma_stream (set : ParamSet) (x stream raw : Seq u8) (y : Nat)
    (h1 : stream = shake (params set) x (8 * Seq.len stream))
    (h2 : Seq.len raw ≤ Seq.len stream)
    (h3 : raw = Seq.subrange stream 0 (Seq.len raw : Int))
    (h4 : y = 8 * Seq.len raw) :
    raw = shake (params set) x y := by
  have h5 := lemma_shake set x (8 * Seq.len stream)
  have h6 := lemma_shake set x y
  have h7 := lemma_prefix x (rate set) (Seq.len raw) (Seq.len stream) (by grind [vd]) (by assumption)
  have h8 : raw = Seq.take stream (Seq.len raw : Int) := by assumption
  grind

theorem lemma_keygen (set : ParamSet) (seed st pk pkh : Seq u8)
    (h1 :
      let p : Params := params set
      let t1 : Seq u8 × Seq u8 := cut (cut seed (p.len_sec / 8)).2 (p.len_se / 8)
      let seed_se : Seq u8 := t1.1
      let z : Seq u8 := t1.2
      let t2 : Seq (Seq Int) × Seq (Seq Int) := key_matrices p seed_se
      let big_st : Seq (Seq Int) := t2.1
      let e : Seq (Seq Int) := t2.2
      Seq.len st = 16 * p.n ∧ smat st 8 p.n = big_st ∧ Seq.len pk ≥ 16 ∧ Seq.take pk 16 = shake p z 128 ∧ Seq.skip pk 16 = pack p (mat_add p (mat_mul p (generate p (Seq.take pk 16)) (transpose big_st)) e) p.n 8 ∧ pkh = shake p pk p.len_sec) :
    keygen (params set) seed = (pk, Seq.add (Seq.add (Seq.add (Seq.take seed (((params set).len_sec / 8 : Nat) : Int)) pk) st) pkh) ∧
    in_support (params set) (st_from_bytes (params set) st) := by
  let p : Params := params set
  have h2 := lemma_st_bytes set st (by omega)
  have h3 := lemma_key_in_support p (cut (cut seed (p.len_sec / 8)).2 (p.len_se / 8)).1
  let s : Seq u8 := Seq.take seed ((p.len_sec / 8 : Nat) : Int)
  have h4 : Seq.add (Seq.take pk 16) (Seq.skip pk 16) = pk := by (apply Seq.ext <;> grind [vd, keygen_internal])
  have h5 : Seq.add (Seq.add s (Seq.take pk 16)) (Seq.skip pk 16) = Seq.add s pk := by (apply Seq.ext <;> grind [vd, keygen_internal])
  refine ⟨?_, ?_⟩
  · obtain ⟨_, g2, _, g4, g5, g6⟩ := h1
    have hn := n_hat_eq set
    have ha := len_a_eq set
    have e1 : keygen p seed = (Seq.add (Seq.take pk 16) (Seq.skip pk 16),
        Seq.add (Seq.add (Seq.add (Seq.add s (Seq.take pk 16)) (Seq.skip pk 16)) st)
          (shake p (Seq.add (Seq.take pk 16) (Seq.skip pk 16)) p.len_sec)) := by
      rw [← h2.1, g2, g5, g4]
      simp only [keygen, keygen_internal, key_matrices, p, hn, ha]
      rfl
    rw [e1, h5, h4, g6]
  · grind [keygen_internal]

theorem kem_lemma_dimensions (set : ParamSet) :
    (params set).n * (params set).n_hat = 8 * (params set).n ∧
    32 * (params set).n * (params set).n_hat = 256 * (params set).n ∧
    2 * (params set).n_hat * (params set).n = 16 * (params set).n := by
  let p : Params := params set
  have h1 : (p.n * p.n_hat = 8 * p.n ∧ 32 * p.n * p.n_hat = 256 * p.n ∧ 2 * p.n_hat * p.n = 16 * p.n) := by
    have h2 : p.n_hat = 8 := n_hat_eq set
    grind
  refine ⟨?_, ?_, ?_⟩
  · grind
  · grind
  · grind

theorem lemma_noise_len (set : ParamSet) :
    mod (noise_len set) (rate set : Int) = 0 ∧
    (((32 * (params set).n + 128 : Nat) : Int) ≤ noise_len set ∧ noise_len set ≤ 65536) ∧
    noise_len set % 2 = 0 ∧
    mod 0 (rate set : Int) = 0 := by
  have h1 : (123 : Int) * 168 % 168 = 0 ∧ (231 : Int) * 136 % 136 = 0 ∧ (318 : Int) * 136 % 136 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · (simp only [vdef] at *; grind)
  · (simp only [vdef] at *; grind)
  · (simp only [vdef] at *; grind)
  · grind [vd]

theorem lemma_noise (set : ParamSet) (table seed_se whole s1 e1 e2 : Seq u8)
    (h1 : is_table set table)
    (h2 : whole = shake (params set) (Seq.add (Seq.push (Seq.empty : Seq u8) 0x96#8) seed_se) (8 * Seq.len whole))
    (h3 : 32 * (params set).n + 128 ≤ Seq.len whole)
    (h4 : samples table (Seq.subrange whole 0 (16 * ((params set).n : Int))) s1)
    (h5 : samples table (Seq.subrange whole (16 * ((params set).n : Int)) (32 * ((params set).n : Int))) e1)
    (h6 : samples table (Seq.subrange whole (32 * ((params set).n : Int)) ((32 * (params set).n + 128 : Nat) : Int)) e2) :
    noise_matrices (params set) seed_se = (smat s1 8 (params set).n, smat e1 8 (params set).n, smat e2 8 8) := by
  let p : Params := params set
  let n : Nat := p.n
  let m : Int := (n : Int)
  let raw : Seq u8 := Seq.subrange whole 0 (32 * m + 128)
  have h7 := lemma_stream set (Seq.add (Seq.push (Seq.empty : Seq u8) 0x96#8) seed_se) whole raw (256 * n + 1024) (by assumption) (by grind) (by grind) (by grind)
  have h8 : Seq.subrange raw 0 (16 * m) = Seq.subrange whole 0 (16 * m) := by (apply Seq.ext <;> grind [vd])
  have h9 : Seq.subrange raw (16 * m) (32 * m) = Seq.subrange whole (16 * m) (32 * m) := by (apply Seq.ext <;> grind [vd])
  have h10 : Seq.subrange raw (32 * m) (32 * m + 128) = Seq.subrange whole (32 * m) (32 * m + 128) := by (apply Seq.ext <;> grind [vd])
  have h11 := lemma_sampled_part set table raw s1 0 8 n (by assumption) (by grind) (by grind) (by grind)
  have h12 := lemma_sampled_part set table raw e1 (8 * n) 8 n (by assumption) (by grind) (by grind) (by grind)
  have h13 := lemma_sampled_part set table raw e2 (16 * n) 8 8 (by assumption) (by grind) (by grind) (by grind)
  have h14 : (p.n * p.n_hat = 8 * p.n ∧ p.n_hat * p.n_hat = 64 ∧ 16 * (2 * p.n * p.n_hat + p.n_hat * p.n_hat) = 256 * p.n + 1024) := by
    have h15 : p.n_hat = 8 := n_hat_eq set
    grind
  rw [h11.1, h12.1, h13.1, h7]
  simp only [noise_matrices, noise]
  rw [h14.2.2, h14.2.1, h14.1, n_hat_eq]
  congr 4 <;> omega

theorem PublicKey.lemma_len (self : fastfrodo.frodo.kem.PublicKey)
    (h1 : PublicKey.wf self) :
    Seq.len (PublicKey.spec_bytes self) = pk_len (params (PublicKey.spec_set self)) := by
  grind [vd]

theorem SecretKey.lemma_pair (self : fastfrodo.frodo.kem.SecretKey)
    (h1 : SecretKey.wf self) :
    (
    let p : Params := params (PublicKey.spec_set (SecretKey.spec_public self))
    PublicKey.wf (SecretKey.spec_public self) ∧ is_loadable p (SecretKey.spec_bytes self) ∧ PublicKey.spec_bytes (SecretKey.spec_public self) = (sk_parts p (SecretKey.spec_bytes self)).2.1 ∧ (match SecretKey.spec_seed self with
    | (.some seed) => Seq.len seed = seed_len p ∧ keygen p seed = (PublicKey.spec_bytes (SecretKey.spec_public self), SecretKey.spec_bytes self)
    | _ => true = true)) := by
  obtain ⟨w1, w2, w3, w4⟩ := h1
  refine ⟨w1, w2, w3, ?_⟩
  have hl : Seq.len (by8 self.seed.b.val) = 144 := by simp [by8, Seq.len]
  have hb : seed_len (params (vParamSet self.public.set)) ≤ 144 := by
    generalize vParamSet self.public.set = s
    obtain ⟨l, g, e⟩ := s
    cases l <;> cases e <;> simp [seed_len, params, column]
  split at w4
  · rename_i seed hs
    rw [hs]
    refine ⟨?_, by rw [SecretKey.spec_public, PublicKey.spec_bytes, w3]; exact w4.2.2⟩
    unfold SecretKey.spec_seed at hs
    split at hs
    · cases hs
    · cases hs
      simp only [PublicKey.spec_set, SecretKey.spec_public]
      grind
  · rename_i hs
    split
    · rename_i seed h; exact absurd h (hs seed)
    · rfl

end FrodoAsm.Verus.Kem
