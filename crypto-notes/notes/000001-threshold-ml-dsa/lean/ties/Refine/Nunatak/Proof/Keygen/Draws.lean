import Refine.Nunatak.Proof.Keygen.Values
import Refine.Nunatak.Proof.Keygen.Bytes
import Refine.Mldsa.Proof.Keccak
/-! # The draws of src/keygen.rs from its seeds -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open Mldsa (read)

theorem read_length (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem oneUse_length (H : Hashes) (k s : Bytes) (purpose : String) (n : ℕ) : (oneUse H k s purpose n).length = 32 := read_length ..
theorem Rule.place_succ (R : Rule) (f : Flow) (i n : ℕ) : R.place f (R.place f i n) 1 = R.place f i (n + 1) := by
  simp only [Rule.place, Function.iterate_succ_apply', Function.iterate_zero, id]
theorem Rule.kept_lt (R : Rule) (f : Flow) (i n : ℕ) (h : R.Finds f (R.place f i n)) : R.kept f i n < R.bound := by
  unfold Rule.kept Rule.refused; rw [dif_pos h]; exact Nat.find_spec h
theorem third_val {p p' : Party} (h : p ≠ p') : (third p p').val = 3 - p.val - p'.val := by revert p p'; decide
theorem succ_val (p : Party) : (p + 1).val = (p.val + 1) % 3 := by revert p; decide
/-- 32 bytes of a stream. -/
theorem squeeze32 {f : Flow} (s : mldsa.keccak.Stream) (h : Mldsa.Gives s f 0) : (do
    let (s1, back) ← Std.lift (Array.to_slice_mut (Array.repeat 32#usize 0#u8))
    let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
    ok (back s2)) ⦃ r => bytes r.val = read f 0 32 ⦄ := by
  step as ⟨s1, back, es, eb⟩
  have l : s1.val.length = 32 := by rw [es]; simp
  refine spec_bind (Mldsa.squeeze_spec s s1 h) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, -⟩
  refine (spec_ok _).2 (show bytes (back y).val = _ from ?_)
  rw [eb, Array.from_slice_val _ _ (by rw [h1, l]; rfl), h2, l]

variable [nunatak.Ext] {H : Hashes} (R : Runs H) {x : nunatak.keygen.Keygen} {st : State H}
include R
/-- The digest is 64 bytes. -/
theorem digest_spec (k : Std.Array U8 32#usize) (d : Slice U8) {key : Str32} {data : Bytes} (hk : bytes k.val = str32 key)
    (hd : bytes d.val = data) : nunatak.hash.digest k d ⦃ r => bytes r.val = str64 (read64 (H.digest (str32 key) data)) ⦄ :=
  spec_mono (R.digest k d) fun r h => by
    rw [← hk, ← hd, ← h, str64_read64' (by simp)]
theorem own_spec (seed : Std.Array U8 32#usize) (l : Slice U8) (n : U32) {purpose : String} (hl : bytes l.val = label purpose) :
    nunatak.keygen.own seed l n ⦃ s => Mldsa.Gives s (ownFlow H (bytes seed.val) purpose n.val) 0 ⦄ := by
  unfold nunatak.keygen.own
  refine spec_mono (R.stream _ _ _ _) fun s h => ?_
  rwa [hl, show bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 from rfl] at h
theorem pair_key_spec (secret : Std.Array U8 32#usize) (sid : Std.Array U8 64#usize) {k : Str32} {s : Str64}
    (hk : bytes secret.val = str32 k) (hs : bytes sid.val = str64 s) :
    nunatak.keygen.pair_key secret sid ⦃ r => bytes r.val = str32 (record H k s).pair ⦄ := by
  unfold nunatak.keygen.pair_key
  step as ⟨l, el⟩
  have hl : bytes l.val = label "pair" := by rw [el]; decide
  refine spec_bind (R.stream _ _ _ _) fun t ht => spec_mono (squeeze32 t ht) fun r h => ?_
  rw [h, hk, hs, hl]
  exact (str32_read32' (oneUse_length ..)).symm
theorem sealed_bytes (salt : Std.Array U8 32#usize) (s1 s2 : Slice U32) {s : ModPair} (h : IsPair s1.val s2.val s) :
    nunatak.keygen.sealed salt s1 s2 ⦃ r => bytes r.val = H.digest (bytes salt.val) (hashBytes (.pieceHash s)) ⦄ := by
  unfold nunatak.keygen.sealed
  have big := usize_big
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨l, el⟩
  have hl : bytes l.val = label "seal" := by rw [el]; decide
  have ll : l.val.length = 19 := by rw [el]; simp
  refine spec_bind (extend_spec _ l (by simp)) fun d1 h1 => ?_
  have l1 : d1.val.length = 19 := by simp [h1, ll]
  refine spec_bind (pack_spec s1 d1 h.1 (by decide) (by omega)) fun d2 h2 => ?_
  have l2 : d2.val.length = 19 + 3680 := by simpa [l1] using congrArg List.length h2
  refine spec_bind (pack_spec s2 d2 h.2 (by decide) (by omega)) fun d3 h3 => ?_
  refine spec_bind (R.digest _ _) fun r hr => ?_
  step
  rw [hr, deref_val, h3, h2, h1, List.append_assoc, pack_pair, hashBytes, ← hl]; simp
theorem sealed_spec (salt : Std.Array U8 32#usize) (s1 s2 : Slice U32) {k : Str32} {s : ModPair} (hk : bytes salt.val = str32 k)
    (h : IsPair s1.val s2.val s) :
    nunatak.keygen.sealed salt s1 s2 ⦃ r => bytes r.val = str64 (oracle H (.digest k (.pieceHash s))) ⦄ :=
  spec_mono (sealed_bytes R salt s1 s2 h) fun r e => by
    rw [hk] at e
    rw [oracle, ← e, str64_read64' (by simp)]
/-- Values below q from a stream. -/
theorem uniform_loop (f : Flow) (n : Usize) (s : mldsa.keccak.Stream) (out : alloc.vec.Vec U32) (h : Mldsa.Gives s f 0)
    (hf : Rule.modq.Serves f 0 n.val) (e : out.val = [])
    (body : Span × mldsa.keccak.Stream × alloc.vec.Vec U32 →
      Result (ControlFlow (Span × mldsa.keccak.Stream × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hb : ∀ it s v, body (it, s, v) = nunatak.keygen.Keygen.uniform_loop.body it s v) :
    loop body (⟨0#usize, n⟩, s, out) ⦃ r => Has r.val n.val fun i => (Rule.modq.kept f 0 i : Fq) ⦄ := by
  have := n.hBounds
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec U32) => Mldsa.Gives z.1 f (Rule.modq.place f 0 k) ∧
    Has z.2.val k fun i => (Rule.modq.kept f 0 i : Fq)) _ _ _ _ (by simp) ⟨h, e ▸ .nil _⟩ ?_ ?_
  · rintro i it it' ⟨s, v⟩ hi e ⟨h1, h2⟩
    have F := hf i hi
    have B := R.belowQ s f _ h1
    simp only [hb, nunatak.keygen.Keygen.uniform_loop.body, e, bind_tc_ok]
    refine spec_bind (B F) ?_
    rintro ⟨z, s'⟩ ⟨h3, h4⟩
    have := h2.1
    have : v.val.length < Usize.max := by scalar_tac
    step as ⟨v', ev⟩
    exact ⟨_, rfl, Rule.place_succ .. ▸ h4, h2.push ev (h3 ▸ Rule.kept_lt _ f 0 i F) (congrArg _ h3)⟩
  · rintro it it' ⟨s, v⟩ e h
    simp only [hb, nunatak.keygen.Keygen.uniform_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.2⟩
variable (K : Keyed H x st) (j : Usize) {p : Party} (hj : j.val = p)
include K hj
theorem seed_spec (l : Slice U8) (n : U32) {purpose : String} (hl : bytes l.val = label purpose) :
    nunatak.keygen.Keygen.seed x j l n ⦃ s =>
      Mldsa.Gives s (H.str (str32 (st.keys p)) (str64 st.sid) (label purpose) n.val) 0 ⦄ := by
  unfold nunatak.keygen.Keygen.seed
  refine spec_bind (at_array _ j (hj ▸ p.2)) fun a ha => spec_mono (R.stream _ _ _ _) fun s h => ?_
  rwa [ha, hj, K.keys, K.sid, hl] at h
theorem one_use_spec (l : Slice U8) (n : U32) {purpose : String} (hl : bytes l.val = label purpose) :
    nunatak.keygen.Keygen.one_use x j l n ⦃ r => bytes r.val = oneUse H (str32 (st.keys p)) (str64 st.sid) purpose n.val ∧
      bytes r.val = str32 (read32 (oneUse H (str32 (st.keys p)) (str64 st.sid) purpose n.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.one_use
  exact spec_bind (seed_spec R K j hj l n hl) fun s hs => spec_mono (squeeze32 s hs) fun r h =>
    ⟨h, h.trans (str32_read32' (oneUse_length ..)).symm⟩
theorem uniform_spec (l : Slice U8) (count : Usize) {purpose : String} (hl : bytes l.val = label purpose)
    (hp : purpose ∈ ["dealt", "piece", "proof", "split"]) : nunatak.keygen.Keygen.uniform x j l count ⦃ r => Has r.val count.val
      fun i => (Rule.modq.kept (H.str (str32 (st.keys p)) (str64 st.sid) (label purpose) 0) 0 i : Fq) ⦄ := by
  unfold nunatak.keygen.Keygen.uniform nunatak.keygen.Keygen.uniform_loop
  exact spec_bind (seed_spec R K j hj l _ hl) fun s hs =>
    uniform_loop R _ count s _ hs ((R.plenty _ _ _ _).2 _ hp) rfl _ fun _ _ _ => rfl
theorem uniform_dealt (l : Slice U8) (count : Usize) (hl : bytes l.val = label "dealt") (hc : count.val = 11264) :
    nunatak.keygen.Keygen.uniform x j l count ⦃ r => Below q r.val (record H (st.keys p) st.sid).dealt ⦄ :=
  spec_mono (uniform_spec R K j hj l count hl (by simp)) fun _ h => by rw [hc] at h; exact h.below fun _ => rfl
theorem uniform_piece (l : Slice U8) (count : Usize) (hl : bytes l.val = label "piece") (hc : count.val = 2816) :
    nunatak.keygen.Keygen.uniform x j l count ⦃ r => IsPiece r.val (record H (st.keys p) st.sid).piece ⦄ :=
  spec_mono (uniform_spec R K j hj l count hl (by simp)) fun _ h => by rw [hc] at h; exact h.piece
theorem digits_spec : nunatak.keygen.Keygen.digits x j ⦃ r => Below 3 r.val (record H (st.keys p) st.sid).digit ⦄ := by
  unfold nunatak.keygen.Keygen.digits nunatak.keygen.Keygen.digits_loop
  have big := usize_big
  step as ⟨l, el⟩
  refine spec_bind (seed_spec R K j hj l _ (purpose := "digit") (by rw [el]; decide)) fun s hs => ?_
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  generalize hf : H.str (str32 (st.keys p)) (str64 st.sid) (label "digit") (0#u32 : U32).val = f at hs
  have S : digitRule.Serves f 0 5632 := hf ▸ (R.plenty _ _ _ _).1
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec U32) => Mldsa.Gives z.1 f (digitRule.place f 0 k) ∧
    z.2.val.length = k ∧ ∀ i < k, (z.2.val[i]!).val = digitRule.kept f 0 i) _ _ _ _ (by simp) ⟨hs, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, v⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rw [hn] at hi
    simp only [nunatak.keygen.Keygen.digits_loop.body, e, bind_tc_ok]
    refine spec_bind (R.below s f _ h1 (S i hi)) ?_
    rintro ⟨z, s'⟩ ⟨h4, h5⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, Rule.place_succ .. ▸ h5, by simp [ev, h2], fun k hk => ?_⟩
    dsimp only
    rw [at_push ev k (by omega)]
    split
    · exact h3 k (by omega)
    · rw [h4, show k = i.val by omega]; rfl
  · rintro it it' ⟨s, v⟩ e ⟨-, h2, h3⟩
    simp only [nunatak.keygen.Keygen.digits_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn] at h2 h3
    refine ⟨_, rfl, below_iff.2 ⟨h2, fun i => (h3 i i.2).trans ?_⟩⟩
    subst hf
    exact (ZMod.val_cast_of_lt (Rule.kept_lt _ _ 0 i (S i i.2))).symm
theorem held_digest_spec (dealt : Slice U32) {o : Dealt} (h : Below q dealt.val o) : nunatak.keygen.Keygen.held_digest x j dealt ⦃ r =>
    bytes r.val = str64 (oracle H (.digest (record H (st.keys p) st.sid).held (.held o))) ⦄ := by
  unfold nunatak.keygen.Keygen.held_digest
  have big := usize_big
  step as ⟨l, el⟩
  refine spec_bind (one_use_spec R K j hj l _ (purpose := "held") (by rw [el]; decide)) ?_
  rintro key ⟨-, hk⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨l', el'⟩
  have hl : bytes l'.val = label "held" := by rw [el']; decide
  have ll : l'.val.length = 19 := by rw [el']; simp
  refine spec_bind (extend_spec _ l' (by simp)) fun d1 h1 => ?_
  have l1 : d1.val.length = 19 := by simp [h1, ll]
  refine spec_bind (pack_spec dealt d1 h (by decide) (by omega)) fun d2 h2 => ?_
  refine spec_bind (digest_spec R _ _ hk (data := hashBytes (.held o)) (by rw [deref_val, h2, h1, hashBytes, ← hl]; simp))
    fun r hr => ?_
  step
  exact hr
theorem rho_piece_spec : nunatak.keygen.Keygen.rho_piece x j ⦃ r => bytes r.val = rhoBytes (record H (st.keys p) st.sid).rho ⦄ := by
  unfold nunatak.keygen.Keygen.rho_piece
  step as ⟨l, el⟩
  exact spec_mono (one_use_spec R K j hj l _ (purpose := "rho") (by rw [el]; decide)) fun r h =>
    h.1.trans (ofFn_fix 32 _ (oneUse_length ..)).symm
theorem opening_tag_spec (what : U32) {w : Fin 2} (hw : what.val = w) (piece : Slice U8) :
    nunatak.keygen.Keygen.opening_tag x j what piece ⦃ r => bytes r.val = .ofFn (H.mac
      (str32 ((record H (st.keys (p + 1)) st.sid).opening (PState.openIdx p w))) (label "open") (bytes piece.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.opening_tag
  have := p.2; have := w.2
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨l, el⟩
  simp only [Std.lift, bind_tc_ok]
  have c : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  refine spec_bind (one_use_spec R K i1 (p := p + 1) (by rw [succ_val]; omega) l _ (purpose := "open") (by rw [el]; decide)) ?_
  rintro key ⟨-, hk⟩
  refine spec_mono (R.mac _ _ _) fun r h => ?_
  rw [h, hk, show i4.val = (PState.openIdx p w).val by simp only [PState.openIdx]; omega]
  rfl
theorem opening_spec (what : U32) {w : Fin 2} (hw : what.val = w) (piece : Slice U8) :
    nunatak.keygen.Keygen.opening x j what piece ⦃ r => bytes r.val = if st.me = p + 1 then bytes piece.val else .ofFn (H.mac
      (str32 ((record H (st.keys (p + 1)) st.sid).opening (PState.openIdx p w))) (label "open") (bytes piece.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.opening
  have := p.2
  have e := K.party
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have c : x.party = i1 ↔ st.me = p + 1 := by rw [UScalar.eq_equiv, Fin.ext_iff, succ_val]; omega
  split
  · rename_i y; rw [if_pos (c.1 y)]; step as ⟨r, hr⟩; rw [hr]
  · rename_i y
    rw [if_neg fun z => y (c.2 z)]
    refine spec_bind (opening_tag_spec R K j hj what hw piece) fun a ha => ?_
    step as ⟨s, es⟩
    step as ⟨r, hr⟩
    rw [hr, es, ← ha]; simp
theorem salt_of_spec : nunatak.keygen.Keygen.salt_of x j ⦃ r => bytes r.val = str32 (record H (st.keys p) st.sid).hashSalt ⦄ := by
  unfold nunatak.keygen.Keygen.salt_of
  step as ⟨l, el⟩
  exact spec_mono (one_use_spec R K j hj l _ (purpose := "seal") (by rw [el]; decide)) fun r h => h.2
theorem seal_of_spec {s : ModPair} (h : IsPiece (x.pieces.val[p.val]!).val s) : nunatak.keygen.Keygen.seal_of x j ⦃ r =>
    bytes r.val = str64 (oracle H (.digest (record H (st.keys p) st.sid).hashSalt (.pieceHash s))) ⦄ := by
  unfold nunatak.keygen.Keygen.seal_of
  refine spec_bind (at_array _ j (hj ▸ p.2)) fun v hv => spec_bind (salt_of_spec R K j hj) fun a ha => ?_
  rw [← hj, ← hv] at h
  have l := h.length
  step as ⟨n, hn⟩
  step as ⟨s1, h1, _⟩
  step as ⟨m, hm⟩
  step as ⟨s2, h2, _⟩
  refine sealed_spec R a s1 s2 ha ?_
  have := h.pair
  rw [h1, h2, hn, hm]; simpa [List.slice] using this
/-- The echo from the party j to the party k. -/
theorem echo_tag_spec (k : Usize) {p' : Party} (hk : k.val = p') (ne : p ≠ p') {ρ : Rho} {t : Vec 6 Fq} {s : ModPair}
    (hρ : bytes x.rho.val = rhoBytes ρ) (ht : Below q x.t.val t) (hs : IsPiece (x.pieces.val[(third p p').val]!).val s) :
    nunatak.keygen.Keygen.echo_tag x j k ⦃ r => bytes r.val =
      str64 (oracle H (.digest ((record H (st.keys (third p p')) st.sid).echo p) (.echo st.sid ρ t s))) ⦄ := by
  unfold nunatak.keygen.Keygen.echo_tag
  have big := usize_big
  have := p.2; have := p'.2; have : p.val ≠ p'.val := fun e => ne (Fin.ext e)
  have T := third_val ne
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨l, el⟩
  have c : (UScalar.cast .U32 j).val = p.val := by rw [UScalar.cast_val_eq, ← hj]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  step as ⟨i3, h3⟩
  refine spec_bind (one_use_spec R K i2 (p := third p p') (by omega) l _ (purpose := "echo") (by rw [el]; decide)) ?_
  rintro key ⟨-, hkey⟩
  rw [h3, c] at hkey
  step as ⟨a4, _⟩
  step as ⟨a5, _⟩
  step as ⟨a6, _⟩
  step as ⟨a7, _⟩
  step as ⟨a8, _⟩
  step as ⟨a9, _⟩
  step as ⟨a10, _⟩
  step as ⟨a11, _⟩
  step as ⟨l', el'⟩
  have hl : bytes l'.val = label "echo" := by rw [el']; decide
  have ll : l'.val.length = 19 := by rw [el']; simp
  refine spec_bind (extend_spec _ l' (by simp)) fun d1 e1 => ?_
  have l1 : d1.val.length = 19 := by simp [e1, ll]
  step as ⟨s2, es2⟩
  have f2 : s2.val = x.sid.val := by rw [es2]; simp
  refine spec_bind (extend_spec _ s2 (by simp [f2]; omega)) fun d2 e2 => ?_
  have l2 : d2.val.length = 83 := by simp [e2, l1, f2]
  step as ⟨s3, es3⟩
  have f3 : s3.val = x.rho.val := by rw [es3]; simp
  refine spec_bind (extend_spec _ s3 (by simp [f3]; omega)) fun d3 e3 => ?_
  have l3 : d3.val.length = 115 := by simp [e3, l2, f3]
  refine spec_bind (pack_spec _ d3 (v := t) (by rwa [deref_val]) (by decide) (by omega)) fun d4 e4 => ?_
  have l4 : d4.val.length = 115 + 4416 := by simpa [l3] using congrArg List.length e4
  step as ⟨b1, g1⟩
  step as ⟨b2, g2⟩
  refine spec_bind (at_array _ b2 (show b2.val < 3 by omega)) fun v hv => ?_
  rw [show (third p p').val = b2.val by omega, ← hv] at hs
  refine spec_bind (pack_spec _ d4 (v := pairVals s) (by rwa [deref_val]) (by decide) (by omega)) fun d5 e5 => ?_
  refine spec_bind (digest_spec R _ _ hkey (data := hashBytes (.echo st.sid ρ t s)) (by
    rw [deref_val, e5, e4, e3, e2, e1, hashBytes, ← hl, ← K.sid, ← hρ, f2, f3]; simp)) fun r hr => ?_
  step
  exact hr

end Refine.Nunatak.Keygen
