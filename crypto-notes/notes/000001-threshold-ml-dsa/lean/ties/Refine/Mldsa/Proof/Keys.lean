import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Secret
import Refine.Mldsa.Proof.Hash
import Fips204.Main
/-! # Key generation and the expansion of a secret key -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

namespace Keys
/-- An array takes back a slice of its own length. -/
theorem from_slice_of {N : Usize} {a : Std.Array Poly N} {s t : Slice Poly} {n : ℕ} (h : SameFrom n t.val s.val)
    (hs : s.val = a.val) : (a.from_slice t).val = t.val :=
  Array.from_slice_val _ _ (by rw [h.1, hs]; exact a.property)
theorem sizes (set : params.Set) : (par set).k ≤ 8 ∧ (par set).l ≤ 7 := by cases set <;> simp [par]
theorem get_set {T : Type} [Inhabited T] (l : List T) (i j : ℕ) (v : T) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with c
  · subst c; simp_lists
  · simp_lists

/-- After n turns the first n rows of t are cut into low parts x and high parts y. -/
def Split (t : List Poly) (n : ℕ) (x y : List Poly) : Prop :=
  x.length = t.length ∧ (∀ j, n ≤ j → x[j]! = t[j]!) ∧ ∀ j < n,
    (Red x[j]! ∧ rq x[j]! = toRq ((rq t[j]!).map fun r => (power2Round r).2)) ∧
    Under 1024 y[j]! ∧ ri y[j]! = (rq t[j]!).map fun r => (power2Round r).1

@[step] theorem split_loop_spec (n : Usize) (t : Slice Poly) (u : Std.Array Poly 8#usize) (hn : n.val ≤ 8) (ht : AllRed t.val n.val) :
    sign.split_public_loop ⟨0#usize, n⟩ t u ⦃ x y => Split t.val n.val x.val y.val ⦄ := by
  unfold sign.split_public_loop
  refine index_loop _ (fun k s => Split t.val k s.1.val s.2.val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hl := ht.1
    simp only [sign.split_public_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    obtain rfl : a = t.val[i.val]! := by rw [← h2 _ le_rfl, ha, getElem!_pos]
    have hr := ht.2 _ hi
    step as ⟨high, low, b1, b2, b3, b4⟩
    step as ⟨y', hy⟩
    have : norm1 (si low) < q := b3.trans_lt (by simp [q])
    step as ⟨w, c1, c2⟩
    step as ⟨x', hx⟩
    have gx (j) := get_set x.val i.val j w (by omega)
    have gy (j) := set_get y i high j (by simpa using hi.trans_le hn)
    refine ⟨_, rfl, by simpa [hx] using h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hx, Slice.set_val_eq, gx, if_neg (by omega), h2 j (by omega)]
    · rw [hx, hy, Slice.set_val_eq, gx, gy]
      split_ifs with c
      · rw [c, ← b4]; exact ⟨⟨c1, c2⟩, b1, b2⟩
      · exact h3 j (by omega)
  · rintro it it' ⟨x, y⟩ e h
    simp only [sign.split_public_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The loop that adds s2 to the product. -/
@[step] theorem add_loop_spec (n : Usize) (a t : Std.Array Poly 8#usize) (ha : AllRed a.val n.val) (ht : AllRed t.val n.val) :
    sign.make_keys_loop ⟨0#usize, n⟩ a t ⦃ r => AllRed r.val n.val ∧ vq r.val n.val = add (vq t.val n.val) (vq a.val n.val) ⦄ := by
  have hn : n.val ≤ 8 := by simpa using ha.1
  unfold sign.make_keys_loop
  refine spec_mono (fill_loop _ (fun j v => Red v ∧ rq v = Vector.zipWith (· + ·) (rq t.val[j]!) (rq a.val[j]!)) _ _ t
    (by simp) hn ?_ ?_) fun r h => ⟨⟨by simpa using hn, fun j hj => (h.1 j (by simp) hj).1⟩, vq_ext fun j hj => ?_⟩
  · intro i it it' x _ hi e _ rest
    simp only [sign.make_keys_loop.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hb⟩
    step with read_spec as ⟨v, hv⟩
    obtain rfl : u = t.val[i.val]! := by rw [← rest _ (.inr le_rfl), hu, getElem!_pos]
    have := ht.2 _ hi
    have : Red v := hv ▸ ha.2 _ hi
    step as ⟨w, h1, h2⟩
    exact ⟨w, h1, hv ▸ h2, by rw [hb]⟩
  · intro it it' x e
    simp [sign.make_keys_loop.body, e]
  · rw [(h.1 j (by simp) hj).2, add, Vector.getElem_zipWith, vq_getElem, vq_getElem]

theorem part_read (M : Bytes) {i m n : ℕ} (h : i + m ≤ n) : part (real.h M n) i m = read (spongeP 136 24 0x1F M) i m := by
  rw [← read_h]
  refine List.ext_getElem (by simp [part, read]; omega) fun j h1 h2 => by simp [part, read]
theorem small_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = integerToBytes x.val 1 := by
  simp [integerToBytes, Fin.ext_iff]
/-- A fresh array takes the bytes that the stream gave. -/
theorem squeezed {N : Usize} {a : Std.Array U8 N} {s t : Slice U8} {f i} (hs : s.val = a.val) (hl : t.val.length = s.val.length)
    (h : bytes t.val = read f i s.val.length) : s.val.length = N.val ∧ bytes (a.from_slice t).val = read f i N.val := by
  have e : s.val.length = N.val := hs ▸ a.property
  rw [Array.from_slice_val _ _ (hl.trans e), h, e]; exact ⟨rfl, rfl⟩

/-- Lines 5 to 10 of Algorithm 6: the vector t, the public key and the secret key. -/
def tOf {P : Fips204.Params} (A : Vector (Vector Rq P.l) P.k) (s : Vector R P.l × Vector R P.k) : Vector Rq P.k :=
  add ((matrixVectorNTT A ((modq s.1).map ntt)).map intt) (modq s.2)
def pkOf {P : Fips204.Params} (rho : Bytes) (t : Vector Rq P.k) : Bytes := pkEncode P rho (t.map (·.map fun r => (power2Round r).1))
def secretOf {P : Fips204.Params} (rho K : Bytes) (t : Vector Rq P.k) (s : Vector R P.l × Vector R P.k) : Secret P :=
  ⟨rho, K, real.h (pkOf rho t) 64, s.1, s.2, t.map (·.map fun r => (power2Round r).2)⟩
theorem keyGen_eq (P : Fips204.Params) (xi : Bytes) :
    let f := spongeP 136 24 0x1F (xi ++ integerToBytes P.k 1 ++ integerToBytes P.l 1)
    keyGen P real used xi = (expandA P real used (read f 0 32)).bind fun A => (expandS P real used (read f 32 64)).bind fun s =>
      some (pkOf (read f 0 32) (tOf A s), skEncode P (secretOf (read f 0 32) (read f 96 32) (tOf A s) s)) := by
  intro f
  rw [← part_read _ (show 0 + 32 ≤ 128 by omega), ← part_read _ (show 32 + 64 ≤ 128 by omega),
    ← part_read _ (show 96 + 32 ≤ 128 by omega)]
  rfl
theorem pkOf_length (set : params.Set) (rho : Bytes) (h : rho.length = 32) (t : Vector Rq (par set).k) :
    (pkOf rho t).length = (par set).pkLen :=
  ((Main.roundTrips _ (par_stock set)).1 _ _ h fun i j => by
    have := power2Round_spec t[i][j]
    simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢; omega).1
end Keys

@[step] theorem split_public_spec (set : params.Set) (rho : Array U8 32#usize) (t : Slice Poly) (pk : Slice U8)
    (ht : AllRed t.val (par set).k) (hp : (par set).pkLen ≤ pk.val.length) :
    sign.split_public set rho t pk ⦃ t0 r => AllRed t0.val (par set).k ∧ SameFrom (par set).k t0.val t.val ∧
      vq t0.val _ = modq ((vq t.val (par set).k).map (·.map fun x => (power2Round x).2)) ∧
      Written r.val pk.val 0 (pkEncode (par set) (bytes rho.val) ((vq t.val _).map (·.map fun x => (power2Round x).1))) ⦄ := by
  unfold sign.split_public
  step as ⟨p, hp'⟩
  have h8 : p.k.val ≤ 8 := hp'.k ▸ (Keys.sizes set).1
  have ht' : AllRed t.val p.k.val := hp'.k ▸ ht
  step as ⟨x, y, h⟩
  rw [hp'.k] at h h8
  obtain ⟨h1, h2, h3⟩ := h
  step as ⟨s, hs⟩
  have hy : AllUnder 1024 s.val (par set).k := by
    rw [hs, Array.val_to_slice]; exact ⟨by simpa using h8, fun j hj => (h3 j hj).2.1⟩
  step as ⟨r, hr⟩
  have e : vi s.val (par set).k = (vq t.val _).map (·.map fun x => (power2Round x).1) := Vector.ext fun j hj => by
    rw [hs, Array.val_to_slice, vi, Vector.getElem_ofFn, Vector.getElem_map, vq_getElem]; exact (h3 j hj).2.2
  refine ⟨⟨h1 ▸ ht.1, fun j hj => (h3 j hj).1.1⟩, sameFrom_of h1 fun j hj _ => h2 j hj, vq_ext fun j hj => ?_, e ▸ hr⟩
  rw [modq, Vector.getElem_map, Vector.getElem_map, vq_getElem]; exact (h3 j hj).1.2
@[step] theorem keygen_spec (set : params.Set) (seed : Array U8 32#usize) (pk sk : Slice U8) :
    sign.keygen set seed pk sk ⦃ ok pk' sk' =>
      (ok = true ↔ pk.val.length = (par set).pkLen ∧ sk.val.length = (par set).skLen ∧
        (keyGen (par set) real used (bytes seed.val)).isSome) ∧ (ok = false → pk' = pk ∧ sk' = sk) ∧
      (ok = true → keyGen (par set) real used (bytes seed.val) = some (bytes pk'.val, bytes sk'.val)) ⦄ := by
  unfold sign.keygen sign.make_keys
  step as ⟨p, hp⟩
  step as ⟨n, hn⟩
  split
  · have : pk.val.length ≠ (par set).pkLen := by scalar_tac
    simp [this]
  step as ⟨m, hm⟩
  split
  · have : sk.val.length ≠ (par set).skLen := by scalar_tac
    simp [this]
  have lp : pk.val.length = (par set).pkLen := by scalar_tac
  have ls : sk.val.length = (par set).skLen := by scalar_tac
  obtain ⟨h8, h7⟩ := Keys.sizes set
  have key := Keys.keyGen_eq (par set) (bytes seed.val)
  step as ⟨x0, hx0⟩
  step as ⟨s, hs⟩
  step as ⟨x1, hx1⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨s1, hs1⟩
  step as ⟨x2, hx2⟩
  step as ⟨st0, h0⟩
  have eM : [] ++ bytes s.val ++ bytes s1.val = bytes seed.val ++ integerToBytes (par set).k 1 ++ integerToBytes (par set).l 1 := by
    rw [← hp.k, ← hp.l, ← Keys.small_byte, ← Keys.small_byte, hs, hs1, hi4, hi5]; simp
  rw [eM] at h0
  dsimp only at key
  generalize spongeP _ _ _ _ = f at h0 key
  step as ⟨s2, b0, hs2, hb0⟩
  step as ⟨st1, s3, l3, e3, h1⟩
  step as ⟨s4, b1, hs4, hb1⟩
  step as ⟨st2, s5, l5, e5, h2⟩
  step as ⟨s6, b2, hs6, hb2⟩
  step as ⟨st3, s7, l7, e7, _⟩
  obtain ⟨c1, er⟩ := Keys.squeezed hs2 l3 e3
  obtain ⟨c2, er'⟩ := Keys.squeezed hs4 l5 e5
  obtain ⟨-, eK⟩ := Keys.squeezed hs6 l7 e7
  rw [c1] at er' eK
  rw [c2] at eK
  rw [← hb0] at er; rw [← hb1] at er'; rw [← hb2] at eK
  replace key : keyGen (par set) real used (bytes seed.val) = _ := key
  rw [show read f 0 32 = _ from er.symm, show read f 32 64 = _ from er'.symm, show read f 96 32 = _ from eK.symm] at key
  generalize b0 s3 = rho at key
  generalize b1 s5 = rho' at key
  generalize b2 s7 = K at key
  clear * - key hp lp ls h7 h8
  step as ⟨s8, hs8⟩
  step
  step as ⟨a, whole, A0, hA0, w1, w2⟩
  step as ⟨s9, b3, hs9, hb3⟩
  step as ⟨s10, b4, hs10, hb4⟩
  have : (par set).l ≤ s9.val.length := by rw [hs9]; simpa using h7
  have : (par set).k ≤ s10.val.length := by rw [hs10]; simpa using h8
  step as ⟨b, s11, s12, r1, r2, f1, f2, v1, v2⟩
  step as ⟨short, hshort⟩
  subst hshort
  rw [key]
  split
  swap
  · have : expandA (par set) real used (bytes rho.val) = none := by simpa [w1] using ‹¬whole = true›
    simp [this]
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (w1.1 ‹_›)
  split
  swap
  · have : expandS (par set) real used (bytes rho'.val) = none := by simpa [v1] using ‹¬short = true›
    simp [this]
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (v1.1 ‹_›)
  replace hA0 := w2 A hA
  obtain ⟨q1, q2⟩ := v2 S hS
  obtain ⟨n1, n2⟩ := (Main.ranges _ (par_stock set) real used _).2.1 S hS
  rw [← Keys.from_slice_of f1 hs9, ← hb3] at r1 q1
  rw [← Keys.from_slice_of f2 hs10, ← hb4] at r2 q2
  generalize b3 s11 = u1 at r1 q1
  generalize b4 s12 = u2 at r2 q2
  simp only [hA, hS, Option.bind_some]
  clear * - hp lp ls h8 hA0 r1 r2 q1 q2 n1 n2
  step as ⟨s13, hs13⟩
  step as ⟨s14, b5, hs14, hb5⟩
  have : AllRed s13.val (par set).l := by rwa [hs13, Array.val_to_slice]
  have : (par set).k ≤ s14.val.length := by rw [hs14]; simpa using h8
  step as ⟨s15, r3, q3, f3⟩
  rw [hs13, Array.val_to_slice, q1] at q3
  rw [← Keys.from_slice_of f3 hs14, ← hb5] at r3 q3
  have : AllRed u2.val p.k.val := hp.k ▸ r2
  have : AllRed (b5 s15).val p.k.val := hp.k ▸ r3
  step as ⟨t, r4, q4⟩
  rw [hp.k] at r4 q4
  rw [q3, q2] at q4
  step as ⟨s16, b6, hs16, hb6⟩
  have : AllRed s16.val (par set).k := hs16 ▸ r4
  step as ⟨s17, pk1, r5, f5, q5, wp⟩
  rw [hs16, q4] at q5 wp
  rw [← Keys.from_slice_of f5 hs16, ← hb6] at r5 q5
  have epk : bytes pk1.val = Keys.pkOf (bytes rho.val) (Keys.tOf A S) := wp.whole ((Keys.pkOf_length set _ (by simp) _).trans lp.symm)
  step
  step as ⟨tr, htr⟩
  rw [epk] at htr
  have w0 : Within (-4096) 4096 (Keys.secretOf (bytes rho.val) (bytes K.val) (Keys.tOf A S) S).t0 := fun i j => by
    simp only [Keys.secretOf, Fin.getElem_fin, Vector.getElem_map]; exact (power2Round_spec _).2.2.2
  refine spec_bind (sk_encode_spec set _ (Keys.secretOf (bytes rho.val) (bytes K.val) (Keys.tOf A S) S) sk
    ⟨rfl, rfl, htr, r1, q1, r2, q2, r5, q5⟩ n1 n2 w0 ls.ge) fun sk1 ws => ?_
  have esk := ws.whole ((skEncode_length _ (by simp [Keys.secretOf]) (by simp [Keys.secretOf]) (h_length _ _)).trans ls.symm)
  simp [lp, ls, epk, esk]
@[step] theorem signing_expand_spec (set : params.Set) (sk : Slice U8) :
    sign.SigningKey.expand set sk ⦃ r => (r.isSome ↔ sk.val.length = (par set).skLen ∧
        (expandA (par set) real used (skDecode (par set) (bytes sk.val)).rho).isSome) ∧
      ∀ key ∈ r, key.set = set ∧ IsSigning key (bytes sk.val) ⦄ := by
  unfold sign.SigningKey.expand sign.SigningKey.load
  step*
  · rw [s2_post, p_post.l]; exact parts_post.2.2.2.1
  · rw [s4_post, p_post.k]; exact parts_post.2.2.2.2.2.1
  · rw [s6_post, p_post.k]; exact parts_post.2.2.2.2.2.2.2.1
  · obtain ⟨e1, e2, e3, -, e4, -, e5, -, e6⟩ := parts_post
    have hl : sk.val.length = (par set).skLen := by scalar_tac
    have hA := a_post1.1 ‹good = true›
    rw [e1] at hA a_post2
    obtain ⟨A, hA'⟩ := Option.isSome_iff_exists.1 hA
    rw [p_post.l, s2_post, e4] at s3_post1
    rw [p_post.k, s4_post, e5] at s5_post1
    rw [p_post.k, s6_post, e6] at s7_post1
    rw [p_post.l] at s3_post
    rw [p_post.k] at s5_post s7_post
    refine ⟨by simp [hl, hA], ?_⟩
    rintro _ ⟨⟩
    subst_vars
    simp only [IsSigning, Keys.from_slice_of s3_post2 s2_post, Keys.from_slice_of s5_post2 s4_post, Keys.from_slice_of s7_post2 s6_post]
    exact ⟨trivial, by simpa using hl, ⟨A, hA', a_post2 A hA'⟩, e2, e3, s3_post, s3_post1, s5_post, s5_post1, s7_post, s7_post1⟩
  · rw [parts_post.1] at a_post1
    simp [← a_post1, ‹¬good = true›]
@[step] theorem signing_tr_spec (key : sign.SigningKey) : sign.SigningKey.tr key ⦃ r => r = key.parts.tr ⦄ := by
  simp [sign.SigningKey.tr]

end Refine.Mldsa
