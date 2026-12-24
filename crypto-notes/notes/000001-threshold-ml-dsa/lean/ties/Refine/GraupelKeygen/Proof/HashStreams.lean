import Refine.GraupelKeygen.Proof.Base
import Refine.GraupelKeygen.Statement.Hash
import Refine.GraupelReshare.Proof.HashCalls
import Refine.Graupel.Proof.Hash
/-! # The bodies of the hashes -/
noncomputable section
namespace Refine.GraupelKeygen.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust
open Refine.Graupel (ascii)
open Refine.Graupel.Hash (Stream two below xof hashBytes parts draws keepBelow ascii_short draws_take draws_lt draws_length
  keepBelow_lt start_read)
open Refine.GraupelReshare.Hash (Holds)
open Refine.GraupelFhe (Limbs prime)
open Refine.MoulinUnaided.Wire (Holding)
open Fips204.Keccak (sha3 kmacXof256)
open graupel_keygen_hash

/-! ## The calls of the core, as the translation of resharing has them -/
theorem new_spec : graupel_keygen_hash.graupel.wire.Parts.new ⦃ p => Holds p [] ⦄ := GraupelReshare.Hash.new_spec
theorem with_spec (p : graupel_keygen_hash.graupel.wire.Parts) (x : Slice U8) {l : List Bytes} (h : Holds p l) (hl : l.length ≤ 16) {y : Bytes}
    (hy : bytes x.val = y) (hx : y.length ≤ 2 ^ 24) : graupel_keygen_hash.graupel.wire.Parts.with p x ⦃ q => Holds q (l ++ [y]) ⦄ :=
  GraupelReshare.Hash.with_spec p x h hl hy hx
theorem parts_bytes (p : graupel_keygen_hash.graupel.wire.Parts) : graupel_keygen_hash.graupel.wire.Parts.bytes p ⦃ s => s.val = p.val.val ⦄ :=
  GraupelReshare.Hash.parts_bytes p
theorem number_spec (x : Usize) (h : x.val < 2 ^ 16) : hash.number x ⦃ a => bytes a.val = two x.val ⦄ := GraupelReshare.Hash.number_spec x h
theorem core_number_spec (x : Usize) (h : x.val < 2 ^ 16) : graupel_keygen_hash.graupel.hash.number x ⦃ a => bytes a.val = two x.val ⦄ :=
  GraupelReshare.Hash.number_spec x h
theorem cshake_spec (label : Slice U8) (p : graupel_keygen_hash.graupel.wire.Parts) {l} (s : String) (h : Holds p l) (e : bytes label.val = ascii s)
    (hs : 0 < (ascii s).length ∧ (ascii s).length < 99) : graupel_keygen_hash.graupel.hash.cshake label p ⦃ t => Mldsa.Gives t (xof s l) 0 ⦄ :=
  GraupelReshare.Hash.cshake_spec label p s h e hs
theorem below_eq : graupel_keygen_hash.graupel.hash.below = graupel_reshare_hash.graupel.hash.below := by
  have e : graupel_keygen_hash.graupel.hash.one_below = graupel_reshare_hash.graupel.hash.one_below := by
    have : graupel_keygen_hash.graupel.hash.one_below_loop.body = graupel_reshare_hash.graupel.hash.one_below_loop.body := by
      unfold graupel_keygen_hash.graupel.hash.one_below_loop.body graupel_reshare_hash.graupel.hash.one_below_loop.body
        graupel_keygen_hash.graupel.hash.TRIES graupel_reshare_hash.graupel.hash.TRIES
      rfl
    unfold graupel_keygen_hash.graupel.hash.one_below graupel_reshare_hash.graupel.hash.one_below
      graupel_keygen_hash.graupel.hash.one_below_loop graupel_reshare_hash.graupel.hash.one_below_loop
    rw [this]
  unfold graupel_keygen_hash.graupel.hash.below graupel_reshare_hash.graupel.hash.below graupel_keygen_hash.graupel.hash.below_loop
    graupel_reshare_hash.graupel.hash.below_loop graupel_keygen_hash.graupel.hash.below_loop.body graupel_reshare_hash.graupel.hash.below_loop.body
  rw [e]
  rfl
theorem draws_eq (m n : ℕ) (hm : 2 ≤ m) (f : Stream) : draws (Graupel.Hash.width m) (keepBelow m) f n 0 = upTo n fun i => (valueAt m f i).val := by
  refine List.ext_getElem (by simp [draws_length]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [draws_length] using h1
  have lt := draws_lt (w := Graupel.Hash.width m) (f := f) (by omega) (keepBelow_lt m) n 0 _ (List.getElem_mem h1)
  have e : (draws (Graupel.Hash.width m) (keepBelow m) f (i + 1) 0).getD i 0 = (draws (Graupel.Hash.width m) (keepBelow m) f n 0)[i] := by
    rw [← draws_take n (i + 1) 0 hi, List.getD_eq_getElem _ _ (by simp [draws_length]; omega), List.getElem_take]
  rw [upTo_getElem]
  have v : valueAt m f i = (((draws (Graupel.Hash.width m) (keepBelow m) f (i + 1) 0).getD i 0 : ℕ) : ZMod m) := by
    simp only [valueAt, below, Fin.val_last]; rfl
  rw [v, e, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
theorem below_spec (t : mldsa.keccak.Stream) (n : Usize) (m : U64) {f} (h : Mldsa.Gives t f 0) (hm : 2 ≤ m.val) :
    graupel_keygen_hash.graupel.hash.below t n m ⦃ v => nats v.val.val = upTo n.val fun i => (valueAt m.val f i).val ⦄ := by
  rw [below_eq, ← draws_eq _ _ hm]; exact GraupelReshare.Hash.below_spec t n m h hm
theorem kmac_any (k label : Slice U8) (p : graupel_keygen_hash.graupel.wire.Parts) {l} (s : String) (hk : k.val.length < 2 ^ 61) (h : Holds p l)
    (e : bytes label.val = ascii s) (hs : label.val.length < 2 ^ 61) :
    graupel_reshare_hash.hash.kmac k label p ⦃ t => Mldsa.Gives t (kmac (bytes k.val) s l) 0 ⦄ := by
  unfold graupel_reshare_hash.hash.kmac
  step as ⟨x, hx⟩
  step with GraupelReshare.Hash.parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rwa [hy, h.1, e, Refine.Mldsa.kmac_eq] at hd
theorem array_bytes {N : Usize} (a : Array U8 N) {s : Slice U8} (e : s = a.to_slice) : bytes s.val = bytes a.val := by rw [e]; simp

/-! ## Streams -/
theorem coin_stream_spec (label : Slice U8) (s : String) (e : bytes label.val = ascii s) (hs : 0 < (ascii s).length ∧ (ascii s).length < 99)
    (sid) (coin : Slice U64) (x : List Moulin.Fp) (hc : Holding coin.val x) (hx : x.length = 12) (n : Usize) (hn : n.val < 2 ^ 16) :
    hash.coin_stream label sid coin n ⦃ t => Mldsa.Gives t (onCoin s (bytes sid.val) x n.val) 0 ⦄ := by
  have := usize_big
  have hl : coin.val.length = 12 := by have := congrArg List.length hc; simpa [hx] using this
  have main (v : alloc.vec.Vec U8) (hv : v.val = []) : hash.coin_stream_loop ⟨0#usize, Slice.len coin⟩ coin v ⦃ r =>
      bytes r.val = x.flatMap fun a => le 8 a.val ⦄ := by
    unfold hash.coin_stream_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 8 * k ∧ bytes r.val = ((nats coin.val).take k).flatMap (le 8)) _ _ _ _
      (by simp) (by simp [hv]) ?_ ?_
    · rintro k it it' r hk en ⟨l1, l2⟩
      have hk2 : k.val < coin.val.length := by scalar_tac
      simp only [hash.coin_stream_loop.body, en, bind_tc_ok, moulin_core.field.Fp.value]
      step as ⟨w, ew⟩
      step as ⟨a, ea⟩
      step as ⟨y, ey⟩
      step as ⟨r', er⟩
      have : bytes y.val = le 8 w.val := by rw [array_bytes _ ey, ea]; exact toLE_bytes 8 w.bv
      refine ⟨_, rfl, by simp [er, l1, ey]; omega, ?_⟩
      rw [er, bytes_append, l2, this, List.take_add_one, List.flatMap_append, ew]
      simp [nats, hk2]
    · rintro it it' r en ⟨-, l2⟩
      simp only [hash.coin_stream_loop.body, en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [l2, List.take_of_length_le (by simp), show nats coin.val = _ from hc, List.flatMap_map]
  have hne : label.val ≠ [] := fun c => by rw [← e, c] at hs; simp at hs
  have := ascii_short e hs.2
  unfold hash.coin_stream
  step as ⟨i1, e1⟩
  step with main (alloc.vec.Vec.with_capacity U8 i1) (by simp [alloc.vec.Vec.with_capacity]) as ⟨b, hb⟩
  step as ⟨x0, h0⟩
  step with new_spec as ⟨p0, q0⟩
  step as ⟨s1, e1⟩
  step with with_spec _ _ q0 (by simp) (array_bytes _ e1) (by simp) as ⟨p1, q1⟩
  step with with_spec _ b.deref q1 (by simp) (show _ = x.flatMap fun a => le 8 a.val by simpa [alloc.vec.Vec.deref] using hb)
    (by simp [List.length_flatMap, hx]) as ⟨p2, q2⟩
  step with number_spec _ hn as ⟨a, ha⟩
  step as ⟨s2, e2⟩
  step with with_spec _ _ q2 (by simp) ((array_bytes _ e2).trans ha) (by simp [two]) as ⟨p3, q3⟩
  step with parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rwa [hy, q3.1, e, Refine.Mldsa.labelled_eq _ _ (List.ne_nil_of_length_pos hs.1)] at hd
theorem pair_key_part_spec (s : Slice U8) (a b : Usize) (c) (low high : Slice U8) (hs : s.val.length = 32) (ha : a.val ≤ 128) (hb : b.val ≤ 128)
    (hl : low.val.length = 1568) (hh : high.val.length = 1568) : hash.pair_key_part s a b c low high ⦃ t =>
      Mldsa.Gives t (kmac (bytes s.val) "graupel/keygen/pair" [two a.val, two b.val, bytes c.val, bytes low.val, bytes high.val]) 0 ⦄ := by
  unfold hash.pair_key_part
  step with new_spec as ⟨p0, q0⟩
  step with number_spec _ (show a.val < 2 ^ 16 by omega) as ⟨a1, n1⟩
  step as ⟨s1, e1⟩
  step with with_spec _ _ q0 (by simp) ((array_bytes _ e1).trans n1) (by simp [two]) as ⟨p1, q1⟩
  step with number_spec _ (show b.val < 2 ^ 16 by omega) as ⟨a2, n2⟩
  step as ⟨s2, e2⟩
  step with with_spec _ _ q1 (by simp) ((array_bytes _ e2).trans n2) (by simp [two]) as ⟨p2, q2⟩
  step as ⟨s3, e3⟩
  step with with_spec _ _ q2 (by simp) (array_bytes _ e3) (by simp) as ⟨p3, q3⟩
  step with with_spec _ low q3 (by simp) rfl (by simp [hl]) as ⟨p4, q4⟩
  step with with_spec _ high q4 (by simp) rfl (by simp [hh]) as ⟨p5, q5⟩
  have e : bytes hash.label.PAIR.val = ascii "graupel/keygen/pair" := by unfold hash.label.PAIR; decide
  exact kmac_any s _ p5 _ (by omega) q5 e (ascii_short e (by decide))
theorem dealt_spec (word key : Slice U8) (sid) (i j : Usize) (dg) (label : String) (e : bytes word.val = ascii label) (hw : word.val.length ≤ 32)
    (hk : key.val.length = 32) (hi : i.val ≤ 128) (hj : j.val ≤ 128) : hash.dealt word key sid i j dg ⦃ t =>
      Mldsa.Gives t (kmac (bytes key.val) label [bytes sid.val, two i.val, two j.val, bytes dg.val]) 0 ⦄ := by
  unfold hash.dealt
  step with new_spec as ⟨p0, q0⟩
  step as ⟨s0, e0⟩
  step with with_spec _ _ q0 (by simp) (array_bytes _ e0) (by simp) as ⟨p1, q1⟩
  step with number_spec _ (show i.val < 2 ^ 16 by omega) as ⟨a1, n1⟩
  step as ⟨s1, e1⟩
  step with with_spec _ _ q1 (by simp) ((array_bytes _ e1).trans n1) (by simp [two]) as ⟨p2, q2⟩
  step with number_spec _ (show j.val < 2 ^ 16 by omega) as ⟨a2, n2⟩
  step as ⟨s2, e2⟩
  step with with_spec _ _ q2 (by simp) ((array_bytes _ e2).trans n2) (by simp [two]) as ⟨p3, q3⟩
  step as ⟨s3, e3⟩
  step with with_spec _ _ q3 (by simp) (array_bytes _ e3) (by simp) as ⟨p4, q4⟩
  exact kmac_any key word p4 _ (by omega) q4 e (by omega)

/-! ## Dealt points -/
def word (f : Stream) (t : ℕ) : ℕ := number (Mldsa.read f (4 * t) 4) % 2 ^ 28
theorem tries_spec (p : U64) (f : Stream) : ∀ (d t : ℕ) (s : mldsa.keccak.Stream) (x : U64), Mldsa.Gives s f (4 * t) → p.val ≤ x.val →
    (∀ u, t ≤ u → u < t + d → p.val ≤ word f u) → word f (t + d) < p.val →
    graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0 p s x ⦃ r => r.2.val = word f (t + d) ∧ Mldsa.Gives r.1 f (4 * (t + d + 1)) ⦄ := by
  have one (t : ℕ) (s : mldsa.keccak.Stream) (x : U64) (hs : Mldsa.Gives s f (4 * t)) (hx : p.val ≤ x.val) :
      graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0.body p s x ⦃ r =>
        ∃ s' x', r = cont (s', x') ∧ x'.val = word f t ∧ Mldsa.Gives s' f (4 * (t + 1)) ⦄ := by
    unfold graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0.body
    step as ⟨b, hb⟩
    rw [if_pos (by rw [hb]; simpa using hx)]
    step as ⟨y, back, hy, hback⟩
    step as ⟨s', y', ly', hy', hs'⟩
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨x1, e1⟩
    have ln : y.val.length = 4 := by simp [hy]
    rw [ln] at hy' hs' ly'
    refine ⟨_, _, rfl, ?_, by rw [Nat.mul_add]; exact hs'⟩
    have ei : i.val = number (Mldsa.read f (4 * t) 4) := by
      rw [← hy', show bytes y'.val = bytes (back y').val by rw [hback, Array.from_slice_val _ _ (by simpa using ly')], ← fromLE_toNat]
      show i.bv.toNat = _
      rw [hi]; simp
    rw [e1, word, ← ei, ← Nat.and_two_pow_sub_one_eq_mod]
    simp [h1]
  have last (s : mldsa.keccak.Stream) (x : U64) (hx : x.val < p.val) : graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0 p s x = ok (s, x) := by
    unfold graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0
    rw [loop]
    simp [graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0.body, ct.open, Nat.not_le.2 hx]
  have next (t : ℕ) (s : mldsa.keccak.Stream) (x : U64) (hs : Mldsa.Gives s f (4 * t)) (hx : p.val ≤ x.val) : ∃ s' x', x'.val = word f t ∧ Mldsa.Gives s' f (4 * (t + 1)) ∧
      graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0 p s x = graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0 p s' x' := by
    obtain ⟨_, e, s', x', rfl, h1, h2⟩ := spec_imp_exists (one t s x hs hx)
    refine ⟨s', x', h1, h2, ?_⟩
    unfold graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0
    conv_lhs => rw [loop]
    simp [e]
  intro d
  induction d with
  | zero =>
    intro t s x hs hx _ hw
    obtain ⟨s', x', h1, h2, e⟩ := next t s x hs hx
    rw [e, last s' x' (by rw [h1]; exact hw)]
    exact (spec_ok _).2 ⟨h1, h2⟩
  | succ d ih =>
    intro t s x hs hx hr hw
    obtain ⟨s', x', h1, h2, e⟩ := next t s x hs hx
    have := ih (t + 1) s' x' h2 (by rw [h1]; exact hr t le_rfl (by omega)) (fun u a b => hr u (by omega) (by omega))
      (by rwa [show t + 1 + d = t + (d + 1) by omega])
    rwa [e, show t + (d + 1) = t + 1 + d by omega]
/-- The try at which value n begins. -/
def begins (at' : ℕ → ℕ) (n : ℕ) : ℕ := if n = 0 then 0 else at' (n - 1) + 1
section
variable {f : Stream} {x : ℕ → Graupel.ZQ} {at' : ℕ → ℕ} (mono : StrictMono at') (h : ∀ n < 6 * 15420,
  word f (at' n) = (x (n % 15420)).val % prime (n / 15420) ∧ ∀ t < at' n, (∀ m < n, at' m < t) → prime (n / 15420) ≤ word f t)
include mono h
theorem value_spec (n : ℕ) (hn : n < 6 * 15420) (p : U64) (hp : p.val = prime (n / 15420)) (s) (hs : Mldsa.Gives s f (4 * begins at' n)) :
    graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0 p s p ⦃ r =>
      r.2.val = (x (n % 15420)).val % prime (n / 15420) ∧ Mldsa.Gives r.1 f (4 * begins at' (n + 1)) ⦄ := by
  obtain ⟨h1, h2⟩ := h n hn
  have le : begins at' n ≤ at' n := by
    unfold begins; split
    · omega
    · exact mono (by omega)
  have pos : 0 < prime (n / 15420) := lt_trans one_pos (Refine.Graupel.Residues.prime_bound _ (by omega)).1
  have := tries_spec p f (at' n - begins at' n) _ s p hs le_rfl (fun u a b => hp ▸ h2 u (by omega) fun m hm => by
    unfold begins at a; rw [if_neg (by omega)] at a
    exact lt_of_le_of_lt (mono.monotone (show m ≤ n - 1 by omega)) a) (by rw [Nat.add_sub_cancel' le, h1, hp]; exact Nat.mod_lt _ pos)
  rw [Nat.add_sub_cancel' le, h1] at this
  simpa [begins] using this
theorem limb_spec (l : ℕ) (hl : l < 6) (p : U64) (hp : p.val = prime l) (count : Usize) (hc : count.val = 15420) (out : alloc.vec.Vec U32) (s)
    (ho : nats out.val = upTo (15420 * l) fun n => (x (n % 15420)).val % prime (n / 15420)) (hs : Mldsa.Gives s f (4 * begins at' (15420 * l))) :
    graupel_keygen_hash.graupel.sharing.draw_limb out count p s ⦃ r =>
      nats r.1.val = upTo (15420 * (l + 1)) (fun n => (x (n % 15420)).val % prime (n / 15420)) ∧
      Mldsa.Gives r.2 f (4 * begins at' (15420 * (l + 1))) ⦄ := by
  have := usize_big
  unfold graupel_keygen_hash.graupel.sharing.draw_limb graupel_keygen_hash.graupel.sharing.draw_limb_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × mldsa.keccak.Stream) =>
    nats y.1.val = upTo (15420 * l + k) (fun n => (x (n % 15420)).val % prime (n / 15420)) ∧
      Mldsa.Gives y.2 f (4 * begins at' (15420 * l + k))) _ _ _ _ (by simp) ⟨ho, hs⟩ ?_ ?_
  · rintro k it it' ⟨v, t⟩ hk en ⟨l1, l2⟩
    have hk' : k.val < 15420 := by scalar_tac
    have d : (15420 * l + k.val) / 15420 = l := by omega
    have lv : v.val.length = 15420 * l + k.val := by simpa using congrArg List.length l1
    simp only [graupel_keygen_hash.graupel.sharing.draw_limb_loop0.body, en, bind_tc_ok]
    step with value_spec mono h (15420 * l + k.val) (by omega) p (by rw [d, hp]) t l2 as ⟨t', w, hw, ht⟩
    step as ⟨i, hi⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_, ht⟩
    have big := (Refine.Graupel.Residues.prime_bound l hl).2
    have lt : w.val < 2 ^ 28 := by
      rw [hw, d]; exact (Nat.mod_lt _ (lt_trans one_pos (Refine.Graupel.Residues.prime_bound l hl).1)).trans big
    have : i.val = w.val := by rw [hi]; simp; omega
    show nats v'.val = upTo (15420 * l + k.val + 1) _
    rw [upTo_succ, ← l1, hv, nats_append, ← hw, ← this]; rfl
  · rintro it it' ⟨v, t⟩ en hh
    simp only [graupel_keygen_hash.graupel.sharing.draw_limb_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hc, ← Nat.mul_succ] at hh⟩
theorem draw_spec (count : Usize) (hc : count.val = 15420) (s) (hs : Mldsa.Gives s f 0) :
    graupel_keygen_hash.graupel.sharing.draw count s ⦃ r => Limbs 15420 r.1.val.val x ⦄ := by
  have := usize_big
  unfold graupel_keygen_hash.graupel.sharing.draw
  rw [Refine.Graupel.Residues.limbs_val]
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  unfold graupel_keygen_hash.graupel.sharing.draw_loop
  refine index_loop _ (fun l (y : mldsa.keccak.Stream × zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    nats y.2.val.val = upTo (15420 * l) (fun n => (x (n % 15420)).val % prime (n / 15420)) ∧
      Mldsa.Gives y.1 f (4 * begins at' (15420 * l))) _ _ _ _ (by simp)
    ⟨by simp [hz, alloc.vec.Vec.with_capacity, upTo, nats], by simpa [begins] using hs⟩ ?_ ?_
  · rintro l it it' ⟨t, v⟩ hl en ⟨l1, l2⟩
    have hl' : l.val < 6 := by scalar_tac
    simp only [graupel_keygen_hash.graupel.sharing.draw_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    have e := Refine.Graupel.Residues.primes_get l hl'
    rw [getElem!_pos _ _ (by scalar_tac), ← hp] at e
    step with limb_spec mono h l hl' p e count hc v.val t l1 l2 as ⟨v', t', h1, h2⟩
    exact ⟨_, rfl, h1, h2⟩
  · rintro it it' ⟨t, v⟩ en ⟨l1, -⟩
    simp only [graupel_keygen_hash.graupel.sharing.draw_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lv : v.val.val.length = 6 * 15420 := by simpa using congrArg List.length l1
    refine ⟨lv, fun i hi k hk => ?_⟩
    have hn : 15420 * i + k < v.val.val.length := by omega
    have e : (nats v.val.val)[15420 * i + k]'(by simpa using hn) = _ := (List.getElem_of_eq l1 _).trans (upTo_getElem _ _ _ _)
    rw [show (15420 * i + k) % 15420 = k by omega, show (15420 * i + k) / 15420 = i by omega] at e
    rw [getElem!_pos v.val.val _ hn, ← e]
    simp [nats]
end
theorem point_spec (word key : Slice U8) (sid) (i j : Usize) (dg) (count : Usize) (label x) (e : bytes word.val = ascii label)
    (hw : word.val.length ≤ 32) (hk : key.val.length = 32) (hi : i.val ≤ 128) (hj : j.val ≤ 128) (hc : count.val = 15420)
    (h : Drawn (kmac (bytes key.val) label [bytes sid.val, two i.val, two j.val, bytes dg.val]) x) :
    hash.point word key sid i j dg count ⦃ v => Limbs 15420 v.val.val x ⦄ := by
  obtain ⟨at', mono, h⟩ := h
  unfold hash.point
  step with dealt_spec word key sid i j dg label e hw hk hi hj as ⟨t, ht⟩
  step with draw_spec mono h count hc t ht as ⟨z, t', hz⟩
  exact hz
end Refine.GraupelKeygen.Hash
