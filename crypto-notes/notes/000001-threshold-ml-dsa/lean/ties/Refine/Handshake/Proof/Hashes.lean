import Refine.Handshake.Statement
import Refine.Mldsa.Proof.Keccak
/-! The bodies of the hashes. -/
namespace Refine.Handshake
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Refine.Mldsa Fips204.Keccak chain_handshake

theorem read_add (f : ℕ → Fin 256) (i a b : ℕ) : Mldsa.read f i (a + b) = Mldsa.read f i a ++ Mldsa.read f (i + a) b := by
  simp [Mldsa.read, List.ofFn_add, Nat.add_assoc]
theorem block (f : ℕ → Fin 256) (i n : ℕ) : (List.Vector.ofFn fun j : Fin n => f (i + j)).1 = Mldsa.read f i n :=
  List.Vector.toList_ofFn _
theorem head (f : ℕ → Fin 256) : (List.Vector.ofFn fun j : Fin 32 => f j).1 = Mldsa.read f 0 32 := by
  rw [← block]; simp only [Nat.zero_add]
theorem first (a b : ℕ) (f : ℕ → Fin 256) : (parted a b f).1.1 = Mldsa.read f 0 32 := head f
theorem coins_parted (f : ℕ → Fin 256) : coinsOf (parted 130 32 f) = Mldsa.read f 0 130 := by
  rw [coinsOf, first, read_add f 0 32 98]; exact congrArg _ (block f 32 98)
theorem seed_parted (f : ℕ → Fin 256) : seedOf (parted 32 64 f) = Mldsa.read f 0 162 := by
  rw [read_add f 0 64 98, read_add f 0 32 32]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (head f) (block f 32 32)) (block f 64 98)
/-- Both confirmations and the session key, one after another. -/
def flat (y : Keys) : Bytes := y.1.1 ++ y.2.1.1 ++ y.2.2.1
theorem flat_three (f : ℕ → Fin 256) : flat (three f) = Mldsa.read f 0 96 := by
  rw [read_add f 0 64 32, read_add f 0 32 32]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (head f) (block f 32 32)) (block f 64 32)

theorem back {N : Usize} (a : Array U8 N) (s : Slice U8) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp [Array.from_slice, h]
theorem kmac_spec (N : Usize) (k label x : Slice U8) (h1 : k.val.length < 2 ^ 61) (h2 : label.val.length < 2 ^ 61) :
    hash.kmac N k label x ⦃ r =>
      bytes r.val = Mldsa.read (kmacXof256 (bytes k.val) (bytes x.val) (bytes label.val)) 0 N.val ⦄ := by
  unfold hash.kmac
  step*
  have l : s1.val.length = N.val := by rw [s1_post]; exact (Array.repeat N 0#u8).property
  rw [to_slice_mut_back_post, back _ _ (__post.trans l), __post1, l, kmac_eq]

theorem labelled (N : Usize) (k : Array U8 32#usize) (x : Slice U8) {n : Usize} (label : Array U8 n) (name' : String)
    (h : bytes label.val = ascii name') (hn : n.val < 2 ^ 61) :
    (do let s ← lift k.to_slice; let s1 ← lift label.to_slice; hash.kmac N s s1 x) ⦃ r =>
      bytes r.val = Mldsa.read (kmacXof256 (key k).1 (bytes x.val) (ascii name')) 0 N.val ⦄ := by
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  have l1 : k.val.length = 32 := k.property
  have l2 : label.val.length = n.val := label.property
  refine spec_mono (kmac_spec N s s1 x (by simp [hs]) (by rw [hs1, to_slice_val, l2]; exact hn)) fun r hr => ?_
  rw [hr, hs, hs1, to_slice_val, to_slice_val, h]; rfl

theorem expand_spec (s : Array U8 32#usize) :
    hash.composite_expand s ⦃ r => bytes r.val = seedOf (stretch (key s)) ⦄ := by
  unfold hash.composite_expand
  step*
  have l : s2.val.length = 162 := by rw [s2_post]; exact (Array.repeat 162#usize 0#u8).property
  rw [to_slice_mut_back_post, back (N := 162#usize) _ _ (__post.trans l), __post1, l, stretch, seed_parted, ← sponge_eq_spongeP]
  simp [*, key, shake256]

theorem combine_hash (x : Slice U8) : hash.composite_combine x ⦃ r => bytes r.val = sha3 32 (bytes x.val) ⦄ := by
  unfold hash.composite_combine
  step*
  simp only [*, List.nil_append, sha3, Mldsa.read, sponge_eq_spongeP, Nat.zero_add]
theorem keys_hash (k : Array U8 32#usize) (x : Slice U8) :
    hash.keys k x ⦃ r => bytes r.val = flat (derive (key k) (bytes x.val)) ⦄ := by
  refine spec_mono (labelled _ k x _ "pq-links/keys" (by decide) (by decide)) fun r hr => ?_
  rw [hr, derive, flat_three]; rfl
theorem seed_hash (e : Array U8 32#usize) (x : Slice U8) :
    hash.dialer_seed e x ⦃ r => stretch (key r) = twoParts mac stretch (key e) (0 :: bytes x.val) ⦄ := by
  refine spec_mono (labelled _ e x _ "pq-links/dialer-seed" (by decide) (by decide)) fun r hr => ?_
  have : key r = (mac (key e) (0 :: bytes x.val)).1 := Subtype.ext (hr.trans (first _ _ _).symm)
  rw [this]; rfl
theorem coins_hash (e : Array U8 32#usize) (x : Slice U8) :
    hash.listener_coins e x ⦃ r => bytes r.val = coinsOf (twoParts mac stretch (key e) (1 :: bytes x.val)) ⦄ :=
  spec_mono (labelled _ e x _ "pq-links/listener-coins" (by decide) (by decide)) fun _ hr => hr.trans (coins_parted _).symm
theorem name_hash (b rnd) (pk : Slice U8) :
    hash.«name» pk ⦃ r => bytes r.val = ((Consensus.standard b rnd).hash nameLabel (bytes pk.val)).1 ⦄ := by
  unfold hash.«name»
  step as ⟨s, hs⟩
  have h : bytes s.val = nameLabel := by rw [hs]; decide
  have h' : s.val.length = 13 := by rw [hs]; rfl
  step with labelled_spec s (by intro e; simp [e] at h') (by omega) as ⟨x, hx⟩
  step*
  have l : s2.val.length = 48 := by rw [s2_post]; exact (Array.repeat 48#usize 0#u8).property
  rw [to_slice_mut_back_post, back (N := 48#usize) _ _ (__post.trans l), __post1, l, h, labelled_eq _ _ (by decide)]
  simp only [Mldsa.read, Nat.zero_add]
  exact (List.Vector.toList_ofFn _).symm
theorem hedge_hash (s : Slice U8) : hash.hedge s
    ⦃ r => bytes r.val = List.ofFn fun i : Fin 32 => cshake256 (ascii "pq-links/hedge") (bytes s.val) i ⦄ := by
  unfold hash.hedge
  step as ⟨t, ht⟩
  have h : bytes t.val = ascii "pq-links/hedge" := by rw [ht]; decide
  have h' : t.val.length = 14 := by rw [ht]; rfl
  step with labelled_spec t (by intro e; simp [e] at h') (by omega) as ⟨x, hx⟩
  step*
  rw [r_post, h, labelled_eq _ _ (by decide)]
  simp only [Mldsa.read, Nat.zero_add]

end Refine.Handshake
