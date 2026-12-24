import Refine.RimeOpen.Proof.Model
import Refine.RimeOpen.Proof.Audit
import Refine.Rime.Proof.Forms
/-! # open.rs: Offer and Commit -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
omit X in
theorem owns_spec (h : Ready O x g a) (o : session.Owner) : session.Signer.owns x o ⦃ r => r = true ↔ owns o g a ⦄ := by
  unfold session.Signer.owns
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => (spec_ok _).2 ?_
  have := h.party
  simp only [hb, to_slice_val, dig_inj, h.keyed.gid, owns, IsParty, number, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv] at this ⊢
  rw [this]
omit X in
theorem under_spec (h : Ready O x g a) (k : Array U8 64#usize) (o : session.Owner) :
    session.Signer.serves x k o ⦃ r => r = true ↔ dig k = g.gid ∧ owns o g a ⦄ := by
  unfold session.Signer.serves
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => spec_bind (owns_spec h _) fun c hc => (spec_ok _).2 ?_
  simp only [hb, hc, to_slice_val, dig_inj, h.keyed.gid, Bool.and_eq_true, decide_eq_true_eq]
omit X in
theorem head_spec {N : Usize} (b : Array U8 N) (n : Usize) (h : n.val ≤ N.val) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := n } ⦃ s => s.val = b.val.take n.val ⦄ := by
  step as ⟨s, hs, _⟩
  rw [hs]; simp [List.slice]
omit X in
theorem coin_part (b : Array U8 136#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := 48#usize, «end» := 96#usize } ⦃ s => s.val = (b.val.drop 48).take 48 ⦄ := by
  step as ⟨s, hs, _⟩
  rw [hs]; simp [List.slice]
omit X in
theorem block_part {b : Array U8 136#usize} {z : Block} (h : fixed 136 b.val = z) (c n : ℕ) (hn : c + n ≤ 136) :
    bytes ((b.val.drop c).take n) = (z.cut c n).bytes := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < n := by simpa using h2
  simp only [B.bytes, List.getElem_ofFn, Block.cut, ← h, Rust.fixed, fix, Fin.val_ofNat, Nat.mod_eq_of_lt (show c + i < 136 by omega),
    bytes_take, bytes_drop, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
omit X in
theorem listBytes_eq (l : Digests ℓ) : listBytes l = ((List.finRange (ℓ.K + 4)).take (ℓ.K + 4)).flatMap fun k => (l k).1.bytes ++ (l k).2.bytes := by
  rw [listBytes, List.ofFn_eq_map, List.flatMap_map, List.take_of_length_le (by simp)]
omit X in
theorem take_next {n m : ℕ} (h : m < n) : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]; simp
theorem offer_spec (hX : Computes φ O) (h : Ready O x g a) (fresh : Array U8 48#usize) : open.Signer.open_offer x fresh ⦃ r =>
    Gives r fun z => bytes z.2.val = (handleAt O g a (seed fresh)).bytes ∧ IsOffer O g a z.1 (seed fresh, handleAt O g a (seed fresh)) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem
  unfold open.Signer.open_offer
  rw [h.keyed.row.form, bind_tc_ok, ne_of_eq (c := true) _ (by simp [form_eq]), bind_tc_ok, if_neg (by simp)]
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_open "offer" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 ⊢; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (secret_frame hX a3 _) fun lab e => ?_
  rw [to_slice_val, to_slice_val, ← dig_bytes x.g.gid, ← seed_bytes, h.keyed.gid, h.party] at e
  have e' : dig lab = hs O (.offer g.gid a.i (seed fresh)) := dig_of e
  refine spec_bind (nonces_spec h.keyed) fun n hn => spec_bind (blocks_of hX _ _ _ n lab (by simp; omega) (by omega)) fun sd ⟨s1, s2⟩ => ?_
  have sds : AreSeeds sd.val (offerSeeds O g a (seed fresh)) := ⟨by omega, fun k => by
    have := s2 k (by have := k.isLt; omega)
    rw [h.root, e', show frame.SEED.val = 8 by unfold frame.SEED; rfl] at this
    have m : (Fin.ofNat 160 k.val).val = (0#u32).val + k.val := by have := k.isLt; simp; omega
    exact ⟨(block_part this 0 48 (by omega)).trans (by rw [← m]; rfl), (block_part this 48 48 (by omega)).trans (by rw [← m]; rfl)⟩⟩
  refine spec_bind (nonces_spec h.keyed) fun n1 hn1 => ?_
  step as ⟨c, hc⟩
  refine spec_bind (wiped_spec _ _) fun l0 e0 => spec_bind (nonces_spec h.keyed) fun n2 hn2 => ?_
  let d := digests (cellAt O g a (offerSeeds O g a (seed fresh)))
  let I (m : ℕ) (s : alloc.vec.Vec (Array U8 136#usize) × alloc.vec.Vec U8) : Prop := s.1 = sd ∧ s.2.val.length = 128 * m ∧
    bytes s.2.val = ((List.finRange (ℓ.K + 4)).take m).flatMap fun k => (d k).1.bytes ++ (d k).2.bytes
  unfold open.Signer.open_offer_loop
  refine spec_bind (index_loop _ I (I (ℓ.K + 4)) _ _ _ (by simp) ⟨rfl, by simp [e0], by simp [e0]⟩ ?_ ?_) ?_
  · rintro m it it' ⟨sd', l⟩ hm e ⟨h1, h2, h3⟩
    have hk : m.val < ℓ.K + 4 := by omega
    dsimp only at h1 h2 h3
    subst h1
    unfold open.Signer.open_offer_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ m (by omega)) fun b hb => spec_bind (head_spec b _ (by simp)) fun s hs' => ?_
    refine spec_bind (nonce_seed_spec hX h.keyed h.party m (k := ⟨m, hk⟩) rfl s (by rw [hs', hb]; exact (sds.2 ⟨m, hk⟩).1)) fun w hw => ?_
    refine spec_bind (head_spec w _ (by simp)) fun s3 h3' => spec_bind (extend_spec _ _ (by simp [h3']; omega)) fun v7 h7 => ?_
    refine spec_bind (vec_index _ m (by omega)) fun b' hb' => spec_bind (coin_part b') fun s4 h4 => ?_
    refine spec_bind (coin_seed_spec hX h.keyed h.party m (k := ⟨m, hk⟩) rfl s4 (by rw [h4, hb']; exact (sds.2 ⟨m, hk⟩).2)) fun w1 hw1 => ?_
    refine spec_bind (head_spec w1 _ (by simp)) fun s5 h5 => spec_bind (extend_spec _ _ (by simp [h7, h3', h5]; omega)) fun v8 h8 => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [h8, h7, h3', h5, h2]; omega, ?_⟩
    dsimp only
    rw [h8, h7, bytes_append, bytes_append, h3, take_next hk, List.flatMap_append, List.flatMap_singleton, h3', h5, bytes_take, bytes_take, hw, hw1,
      nsBytes, csBytes, List.append_assoc (B.bytes _), show (64#usize).val = 64 from rfl, List.take_left' (length_B _),
      List.take_left' (length_B _), List.append_assoc]
    rfl
  · rintro it it' ⟨_, l⟩ e hI
    unfold open.Signer.open_offer_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn2 ▸ hI⟩
  rintro ⟨sd', l⟩ ⟨h1, -, h3⟩
  dsimp only at h1 h3 ⊢
  subst h1
  rw [← listBytes_eq] at h3
  refine spec_bind (handle_spec hX h.keyed _ (by rw [deref_val]; exact h3)) fun hd e1 => spec_bind (ct.open_spec _ _) fun hd' e2 => ?_
  subst e2
  unfold session.Signer.owner
  simp only [bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_, ⟨h.keyed.gid, h.party⟩, e1, sds, h3⟩
  rw [hv, to_slice_val, ← dig_bytes, e1]; rfl
theorem nonces_open (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (s : U16) (hs' : IsSet s S.1) (hi : a.i ∈ S.1)
    (tk : Array U8 64#usize) (sd : Slice (Array U8 136#usize)) {y : Index ℓ → Seed × Seed} (hy : AreSeeds sd.val y) :
    open.Signer.open_nonces x s tk sd ⦃ z => Drawn g (nonceAt O g a y S (dig tk)) (ℓ.K + 4) z.1.val z.2.1.val ∧
      (z.2.2 = true ↔ ∀ k, (nonceAt O g a y S (dig tk) k).isSome) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have := hy.1; have := h.keyed.row.level.k
  unfold open.Signer.open_nonces open.Signer.open_nonces_loop
  step as ⟨c, hc⟩
  refine spec_bind (wiped_spec _ _) fun l0 e0 => ?_
  let I (m : ℕ) (z : alloc.vec.Vec arith.Pair × Bool × alloc.vec.Vec Poly) : Prop := Drawn g (nonceAt O g a y S (dig tk)) m z.1.val z.2.2.val ∧
    (z.2.1 = true ↔ ∀ k : Index ℓ, k.val < m → (nonceAt O g a y S (dig tk) k).isSome)
  refine index_loop _ I _ _ _ _ (by simp) ⟨⟨by simp, by simp [e0], by simp⟩, by simp⟩ ?_ ?_
  · rintro m it it' ⟨all, good, hi'⟩ hm e ⟨⟨h1, h2, h3⟩, h5⟩
    have hk : m.val < ℓ.K + 4 := by simp at hm; omega
    dsimp only at h1 h2 h3 h5
    unfold open.Signer.open_nonces_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ m (by omega)) fun b hb => spec_bind (head_spec b _ (by simp)) fun s4 h4 => ?_
    refine spec_bind (nonce_seed_spec hX h.keyed h.party m (k := ⟨m, hk⟩) rfl s4 (by rw [h4, hb]; exact (hy.2 ⟨m, hk⟩).1)) fun w hw => ?_
    refine spec_bind (at_open h.keyed.row S.2 hs' h.party hi) fun p hp => spec_bind (nonce_spec hX h.keyed hp m (k := ⟨m, hk⟩) rfl w hw tk) ?_
    rintro ⟨n, drawn⟩ ⟨g1, g2⟩
    replace g1 : drawn = (nonceAt O g a y S (dig tk) ⟨m, hk⟩).isSome := g1
    replace g2 : IsPair (2 ^ 21) n ((nonceAt O g a y S (dig tk) ⟨m, hk⟩).getD 0) := g2
    refine spec_bind (put_highs_open h.keyed n g2 hi' (by omega)) fun hi2 ⟨v, g3, g4, g5⟩ => ?_
    step as ⟨good', eg⟩
    step as ⟨all', ha⟩
    refine ⟨_, rfl, ⟨by simp [ha, h1], by simp [g3, h2, g4]; omega, fun k hk' => ⟨?_, fun i => ?_⟩⟩, ?_⟩
    · dsimp only
      rw [ha]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | c
      · rw [List.getElem?_append_left (by omega)]; exact (h3 k c).1
      · obtain rfl : k = ⟨m.val, hk⟩ := Fin.ext c
        exact ⟨n, by simp [h1], g2⟩
    · have := i.isLt
      dsimp only
      rw [g3, coef_append, h2]
      split_ifs with c
      · exact (h3 k (by omega)).2 i
      · obtain rfl : k = ⟨m.val, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [← g5]; congr 1; dsimp only; omega
    · dsimp only
      rw [eg, Bool.and_eq_true, h5, g1]
      refine ⟨fun ⟨u, w⟩ k hk' => ?_, fun u => ⟨fun k hk' => u k (by omega), u _ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | c
      · exact u k c
      · obtain rfl : k = ⟨m.val, hk⟩ := Fin.ext c
        exact w
  · rintro it it' ⟨all, good, hi'⟩ e ⟨h1, h2⟩
    unfold open.Signer.open_nonces_loop.body
    simp only [e, bind_tc_ok]
    have n : sd.len.val = ℓ.K + 4 := by simpa using hy.1
    rw [n] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans ⟨fun u k => u k k.isLt, fun u k _ => u k⟩⟩
omit X in
theorem cm_length (gid : Dig) (j : Fin ℓ.n) (S : SignerSet (G φ κ)) (sd : Seed) :
    (cmBytes O gid j S sd).length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) := first_length ..
omit X in
theorem pack_same {l l' : List Poly} (b : ℕ) (e : l = l') : bitPack b (fun i : Fin (l.length * 256) => (coef l i % 2 ^ b).toNat) =
    bitPack b fun i : Fin (l'.length * 256) => (coef l' i % 2 ^ b).toNat := by subst e; rfl
/-- One block of F under the share's key, with a token as the label. -/
theorem tag_spec (hX : Computes φ O) (h : Ready O x g a) (c : U32) (hc : c.val < 4) (tk : Array U8 64#usize) {β : Type}
    (f : Array U8 136#usize → Result β) {P : β → Prop} (hf : ∀ b, fixed 136 b.val = φ.F a.rootKey 4 c.val (dig tk) → f b ⦃ P ⦄) :
    (do let w ← hash.f x.share.key frame.TAG c 1#usize tk
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 136#usize)) w 0#usize
        f b) ⦃ P ⦄ := by
  refine spec_bind (blocks_of hX _ _ _ _ tk (by simp; omega) (by simp)) fun w ⟨w1, w2⟩ => spec_bind (vec_index _ _ (by simp [w1])) fun b hb => hf b ?_
  have := w2 0 (by simp)
  rw [h.root, show frame.TAG.val = 4 by unfold frame.TAG; rfl] at this
  rw [hb]; exact this
theorem commit_spec (hX : Computes φ O) (h : Ready O x g a) (c : open.OpenOffer) {o} (ho : IsOffer O g a c o) (b : Slice U8) (fresh) :
    open.Signer.open_commit x c b fresh ⦃ r =>
    ((∀ u salt (S : SignerSet (G φ κ)), bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
    ∀ u salt (S : SignerSet (G φ κ)), bytes b.val = commitRequestBytes u salt S → if a.i ∉ S.1 then Refuses r .malformed else
      if u ≠ o.2 then Refuses r .refused else let w := valuesAt O g a ⟨o.1, u, salt, S⟩; let f := seed fresh
        if (∀ k, (w.nonce k).isSome) ∧ w.dv.isSome then Gives r fun z =>
          bytes z.2.2.val = commitBytes (w.cm, fun k => (w.high g.A k).wrap + w.pad k, digests w.cell, handleAt O g a f) ∧
          IsCommitted O g a z.1 ⟨o.1, u, salt, S⟩ ∧ IsOffer O g a z.2.1 (f, handleAt O g a f) else Refuses r .nobody ⦄ := by
  have := big; have sz := line_sizes ℓ h.keyed.row.mem; have ht := h.keyed.row.t
  have bad {r : Res (open.OpenCommitted × open.OpenOffer × alloc.vec.Vec U8)} {Q : Dig → Key → SignerSet (G φ κ) → Prop} (hr : r = .Err .Malformed)
      (l : b.length ≠ 98) : ((∀ u salt (S : SignerSet (G φ κ)), bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
      ∀ u salt S, bytes b.val = commitRequestBytes u salt S → Q u salt S :=
    ⟨fun _ => ⟨_, hr, rfl⟩, fun u salt S e => absurd (by simpa [commitRequestBytes] using of_bytes e) l⟩
  unfold open.Signer.open_commit
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad rfl (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨salt, rfl, h2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad rfl (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨s, rfl, h3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad rfl (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, eb⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad rfl (by simp at c ⊢; omega)))
  have split : ∀ u salt' (S : SignerSet (G φ κ)), bytes b.val = commitRequestBytes u salt' S → dig hd = u ∧ key salt = salt' ∧ IsSet s S.1 :=
    fun u salt' S e => by
      obtain ⟨e1, e2⟩ := List.append_inj (eb.symm.trans e) (by simp)
      obtain ⟨e3, e4⟩ := List.append_inj e1 (by simp)
      have : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by show ℓ.n ≤ 16; omega))
      exact ⟨dig_of (by simpa using e3), inj_B.1 ((key_bytes _).trans e4), Sess.le16_inj (by scalar_tac) this e2⟩
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun u hu => spec_ite (fun q => ?_) fun q => ?_)
  swap
  · refine (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ _ S e => ?_⟩
    rw [if_pos fun m => q (hu.2 ⟨S.1, (split _ _ _ e).2.2, ht ▸ S.2, m⟩)]; exact ⟨_, rfl, rfl⟩
  obtain ⟨S₀, s1, s2, s3⟩ := hu.1 q
  let S : SignerSet (G φ κ) := ⟨S₀, s2.trans ht⟩
  have one : ∀ {r : Res (open.OpenCommitted × open.OpenOffer × alloc.vec.Vec U8)} {Q : Dig → Key → SignerSet (G φ κ) → Prop},
      Q (dig hd) (key salt) S → ((∀ u salt (S : SignerSet (G φ κ)), bytes b.val ≠ commitRequestBytes u salt S) → Refuses r .malformed) ∧
      ∀ u salt S, bytes b.val = commitRequestBytes u salt S → Q u salt S := fun hQ =>
    ⟨fun n => absurd (by rw [eb, commitRequestBytes, dig_bytes, key_bytes, ← show s.val = setNo S.1 from s1]; rfl) (n (dig hd) (key salt) S),
      fun _ _ S' e => by
        obtain ⟨rfl, rfl, e3⟩ := split _ _ _ e
        obtain rfl : S = S' := Subtype.ext (setNo_injective (s1.symm.trans e3))
        exact hQ⟩
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun d => (spec_ok _).2 (one ?_)) fun d => ?_
  · rw [if_neg (not_not.2 s3), if_pos fun e : dig hd = o.2 => of_decide_eq_true d (Array.eq_iff _ _ |>.2 (dig_inj.2 (e.trans ho.hd.symm)))]; exact ⟨_, rfl, rfl⟩
  have eu : dig hd = o.2 := (congrArg dig (by simpa using d)).trans ho.hd
  refine spec_bind (owns_spec h _) fun _ hw => ?_
  rw [if_pos (hw.2 ho.owner)]
  refine spec_bind (offer_spec hX h fresh) ?_
  rintro _ ⟨⟨next, nhd⟩, rfl, o1, o2⟩
  refine try_ok _ _ (spec_bind (token_spec hX h.keyed (S := S) h.party s1 hd salt) fun tk etk => ?_)
  refine spec_bind (nonces_open hX h (S := S) s s1 s3 tk _ (by rw [deref_val]; exact ho.seeds)) ?_
  rintro ⟨ns, hi, good⟩ ⟨n1, n2⟩
  obtain ⟨sh, b1, b2⟩ := h.keyed.blur
  dsimp only at n1 n2 o1 o2 ⊢
  step as ⟨sh', e2⟩
  obtain rfl : sh' = sh := by simpa [b1] using e2
  refine spec_bind (gaussian_spec hX h.keyed.row.level b2 _ _ tk) ?_
  rintro ⟨blur, drawn⟩ ⟨g1, g2⟩
  have etk' : dig tk = (valuesAt O g a ⟨o.1, dig hd, key salt, S⟩).tau := etk.trans (val_tau O g a ⟨o.1, dig hd, key salt, S⟩).symm
  have sds := ho.seeds
  have lst := ho.list
  rw [h.root, show frame.BLUR.val = 9 by unfold frame.BLUR; rfl, etk', ← val_dv] at g1 g2
  rw [etk', ← val_seed O g a ⟨o.1, dig hd, key salt, S⟩, ← val_nonce O g a ⟨o.1, dig hd, key salt, S⟩] at n1 n2
  rw [← val_seed O g a ⟨o.1, dig hd, key salt, S⟩] at sds lst
  rw [← val_cell] at lst
  have vsd := val_sd O g a ⟨o.1, dig hd, key salt, S⟩
  have vcm := val_cm O g a ⟨o.1, dig hd, key salt, S⟩
  have vpad := val_pad O g a ⟨o.1, dig hd, key salt, S⟩
  generalize hw : valuesAt O g a ⟨o.1, dig hd, key salt, S⟩ = w at *
  dsimp only at g1 g2 vcm vpad
  step as ⟨b3, e3⟩
  refine spec_bind (ct.open_spec _ _) fun b4 e4 => spec_ite (fun k => ?_) fun k => (spec_ok _).2 (one ?_)
  swap
  · rw [if_neg (not_not.2 s3), if_neg (not_not.2 eu)]
    rw [hw, if_neg fun u => k (by rw [e4, e3, n2.2 u.1, g1, u.2]; rfl)]; exact ⟨_, rfl, rfl⟩
  rw [e4, e3, Bool.and_eq_true, n2, g1] at k
  refine tag_spec hX h 2#u32 (by simp) tk _ fun blk eb' => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun sd hsd => ?_
  have es : seed sd = w.sd := by rw [seed, block_cut eb' (by simp) (by simpa using hsd), etk', vsd]; rfl
  refine spec_bind (full_spec sd) fun s3' e5 => ?_
  refine spec_bind (commitment_spec hX h.keyed (S := S) h.party s1 s3' (x := w.sd) (by rw [e5, ← es, seed_bytes])) fun st est => ?_
  have ls := of_bytes est
  rw [cm_length] at ls
  have lh := n1.2.1
  have bb : 192 * bits ℓ.t * (ℓ.K + 4) ≤ 192 * 13 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨s4, hc, hc'⟩
  refine spec_bind (bits_open h.keyed.row) fun bt hbt => ?_
  refine spec_bind (pack_take_spec s4 bt _ (by omega) (by
    rw [Slice.length, hc, List.length_drop, ls, hbt, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lh]; simp; nlinarith)) fun v1 ⟨p1, p2, _⟩ => ?_
  refine spec_bind (wiped_spec _ _) fun sw e' => ?_
  subst e'
  refine spec_bind (bits_open h.keyed.row) fun bt2 hbt2 => ?_
  refine spec_bind (padded_open (O := O) h.keyed (j := a.i) (S := S) (sd := w.sd) sw.slice _ bt2 hbt2 (w.high g.A)
    ⟨by rw [deref_val]; exact lh, fun k i => by rw [deref_val]; exact (n1.2.2 k k.isLt).2 i⟩
    ⟨p1.trans (by simp [lh]), fun i hi' => by
      rw [← est, ← bytes_drop, ← hc, ← hbt]; exact p2 i (by simp [lh]; omega)⟩) fun s7 ⟨q1, q2⟩ => ?_
  simp only [Array.to_slice_mut]
  step as ⟨s9, d1, d2⟩
  step as ⟨s10, e6⟩
  generalize hb : Array.from_slice _ s10 = cm0
  have cm : cm0.val = st.val.take 64 := by rw [← hb, e6, Array.from_slice_val _ _ d2, d1]; rfl
  have ecm : dig cm0 = w.cm := dig_of (by rw [cm, bytes_take, est, cm_take, vcm])
  refine spec_bind (ct.open_spec _ _) fun cm2 e7 => ?_
  subst e7
  refine spec_bind (to_vec_spec _) fun out ho' => spec_bind (bits_open h.keyed.row) fun bt3 hbt3 => ?_
  refine spec_bind (pack_put_spec out _ bt3 (by omega) (by
    have : 32 * bits ℓ.t * (6 * (ℓ.K + 4)) = 192 * bits ℓ.t * (ℓ.K + 4) := by ring
    simp [ho', q1, hbt3]; omega)) fun out1 e8 => ?_
  rw [hbt3] at e8
  replace e8 : bytes out1.val = w.cm.bytes ++ wraps fun k : Index ℓ => (w.high g.A k).wrap + w.pad k := by
    rw [e8, ho', to_slice_val, ← dig_bytes, ecm, vpad, ← q2]
    exact congrArg (_ ++ ·) (pack_same _ (deref_val _))
  have l1 := of_bytes e8; have l2 := of_bytes lst; have l3 := of_bytes o1
  rw [List.length_append, wraps_len, length_B] at l1
  rw [listBytes_eq, List.length_flatMap] at l2
  refine spec_bind (extend_spec _ _ (by simp at l2 ⊢; omega)) fun out2 e9 => spec_bind (extend_spec _ _ (by simp [e9] at l2 l3 ⊢; omega))
    fun out3 e10 => (spec_ok _).2 (one ?_)
  rw [if_neg (not_not.2 s3), if_neg (not_not.2 eu)]
  rw [hw, if_pos k]
  refine ⟨_, rfl, ?_, ?_, o2⟩
  · rw [e10, e9, bytes_append, bytes_append, e8, deref_val, deref_val, lst, o1]; rfl
  · subst hw
    exact ⟨ho.owner, rfl, s1, s3, etk', sds, n1, g2, es, ecm⟩
end Rime.Tie.OpenTie
