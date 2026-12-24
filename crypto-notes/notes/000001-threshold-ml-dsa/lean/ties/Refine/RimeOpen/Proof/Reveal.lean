import Refine.RimeOpen.Proof.Commit
/-! # open.rs: Reveal -/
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
/-- The parts of a Reveal request, with their lengths. -/
def Parts (ℓ : Line) (b hd aud cms sum ctx msg : Bytes) : Prop := hd.length = 64 ∧ aud.length = 32 ∧ cms.length = 64 * ℓ.t ∧
  sum.length = 192 * bits ℓ.t * ℓ.K ∧ ctx.length < 256 ∧ b = hd ++ aud ++ cms ++ sum ++ .ofNat 256 ctx.length :: ctx ++ msg
section
omit X
theorem Parts.inj {b hd aud cms sum ctx msg hd' aud' cms' sum' ctx' msg' : Bytes} (h : Parts ℓ b hd aud cms sum ctx msg)
    (h' : Parts ℓ b hd' aud' cms' sum' ctx' msg') : hd = hd' ∧ aud = aud' ∧ cms = cms' ∧ sum = sum' ∧ ctx = ctx' ∧ msg = msg' := by
  obtain ⟨a0, a1, a2, a3, a4, e⟩ := h
  obtain ⟨b0, b1, b2, b3, b4, e'⟩ := h'
  rw [e'] at e
  simp only [List.append_assoc, List.cons_append] at e
  obtain ⟨c1, e⟩ := List.append_inj e (by omega)
  obtain ⟨c2, e⟩ := List.append_inj e (by omega)
  obtain ⟨c3, e⟩ := List.append_inj e (by omega)
  obtain ⟨c4, e⟩ := List.append_inj e (by omega)
  obtain ⟨c5, e⟩ := List.cons.inj e
  have := congrArg Fin.val c5
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt a4, Nat.mod_eq_of_lt b4] at this
  obtain ⟨c6, c7⟩ := List.append_inj e this
  exact ⟨c1.symm, c2.symm, c3.symm, c4.symm, c6.symm, c7.symm⟩
theorem members_len (S : SignerSet (G φ κ)) (d : Fin ℓ.n → Dig) : (members S.1 (d ·)).length = 64 * ℓ.t := by
  rw [members_eq, row_length, listOf_length, S.2]
theorem parts_of {S : SignerSet (G φ κ)} {b : Bytes} {u pick cms sum ctx msg} (h : IsAsk S b (.reveal u pick cms sum ctx msg)) :
    Parts ℓ b u.bytes pick.bytes (members S.1 (cms ·)) (wraps sum) ctx msg :=
  ⟨length_B _, length_B _, members_len S cms, wraps_len _, h.1, h.2⟩
end
/-- Reading a request: either it fails, or it gives the parts and goes on with the tests. -/
theorem read_parts (h : Ready O x g a) (c : open.OpenCommitted) (b : Slice U8) {P : Res open.OpenRequest → Prop}
    (bad : (∀ hd aud cms sum ctx msg, ¬ Parts ℓ (bytes b.val) hd aud cms sum ctx msg) → P (.Err .Malformed))
    (good : ∀ (hd : Array U8 64#usize) (aud : Array U8 32#usize) (cms sum ctx msg : alloc.vec.Vec U8),
      Parts ℓ (bytes b.val) (bytes hd.val) (bytes aud.val) (bytes cms.val) (bytes sum.val) (bytes ctx.val) (bytes msg.val) →
      (¬ (dig hd = dig c.hd ∧ owns c.owner g a) → P (.Err .Refused)) ∧ (dig hd = dig c.hd → owns c.owner g a →
        ∃ S : Finset (Fin ℓ.n), IsSet c.s S ∧ a.i ∈ S ∧ S.card = ℓ.t ∧ P (if ((bytes cms.val).drop (64 * rank S a.i)).take 64 = (dig c.cm).bytes
          then .Ok ⟨c, aud, cms, sum, c.s, ctx, msg⟩ else .Err .Coordinator))) : open.Signer.read_open_reveal x c b ⦃ P ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have ht := h.keyed.row.t; have hK := h.keyed.row.attempts
  have bb : 192 * bits ℓ.t * ℓ.K ≤ 192 * 13 * 125 := Nat.mul_le_mul (by omega) (by omega)
  have short : b.length < 97 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K → P (.Err .Malformed) :=
    fun c => bad fun _ _ _ _ _ _ ⟨h0, h1, h2, h3, _, e⟩ => by have := of_bytes e; simp at this c; omega
  unfold open.Signer.read_open_reveal
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (short (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨aud, rfl, h2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (short (by simp at c ⊢; omega)))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = 64 * ℓ.t := by scalar_tac
  refine spec_bind (take_at h2 n) ?_
  rintro ⟨_, r3⟩ (⟨cms, rfl, h3, l3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (short (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (part_len_open h.keyed.row) fun p hp => ?_)
  have : p.val * x.g.row.attempts.val ≤ Usize.max := by rw [hp, hK]; omega
  step as ⟨m, hm⟩
  rw [hp, hK] at hm
  refine spec_bind (take_at h3 m) ?_
  rintro ⟨_, r4⟩ (⟨sum, rfl, h4, l4⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (short (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (byte_at h4) ?_)
  rintro ⟨_, r5⟩ (⟨len, rfl, h5⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (short (by simp at c ⊢; omega)))
  refine try_ok _ _ ?_
  have hl : (core.convert.num.FromUsizeU8.from len).val = len.val := by scalar_tac
  have hl' : len.val < 256 := by scalar_tac
  refine spec_bind (take_at h5 _) ?_
  rintro ⟨_, r6⟩ (⟨ctx, rfl, h6, l6⟩ | ⟨rfl, c⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    refine (spec_ok _).2 (bad fun hd' s' cms' sum' ctx msg ⟨g0, g1, g2, g3, g4, e⟩ => ?_)
    obtain ⟨z, hz⟩ := h5.2.2
    have lb := of_bytes e
    rw [e, List.append_assoc _ [byte len], List.append_assoc _ (_ :: ctx)] at hz
    have := congrArg Fin.val (List.cons.inj (List.append_inj hz (by simp; omega)).2).1
    simp [Nat.mod_eq_of_lt g4] at this lb c; omega
  refine try_ok _ _ (spec_bind (rest_at h6) ?_)
  rintro ⟨_, r7⟩ ⟨msg, rfl, e⟩
  obtain ⟨g1, g2⟩ := good hd aud cms sum ctx msg ⟨by simp, by simp, by simp; omega, by simp; omega, by simp; omega, by
    rw [e, show byte len = Fin.ofNat 256 (bytes ctx.val).length from Fin.ext (by simp [l6, hl, Nat.mod_eq_of_lt hl'])]; simp⟩
  refine try_ok _ _ (spec_bind (place_spec _ _) fun i hi => ?_)
  have : i.val < 2 ^ 16 := by have := ones_le c.s.val (x.share.i.val - 1); scalar_tac
  step as ⟨p', hp'⟩
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun d => (spec_ok _).2 (g1 fun w => of_decide_eq_true d (Array.eq_iff _ _ |>.2 (dig_inj.2 w.1)))) fun d => ?_
  refine spec_bind (owns_spec h _) fun u hu => spec_ite (fun w => ?_) fun w => (spec_ok _).2 (g1 fun z => w (hu.2 z.2))
  obtain ⟨S, s1, s3, s2, hP⟩ := g2 (congrArg dig (by simpa using d)) (hu.1 w)
  rw [s1, h.party, Nat.add_sub_cancel, ones_rank] at hi
  have := rank_lt s3
  step as ⟨j, hj⟩
  step as ⟨s, hs', _⟩
  refine spec_bind (same_spec _ _) fun v hv => ?_
  have ev : v = true ↔ ((bytes cms.val).drop (64 * rank S a.i)).take 64 = (dig c.cm).bytes := by
    rw [hv, decide_eq_true_eq, ← Rust.bytes_inj, dig_bytes, to_slice_val, hs', List.slice, bytes_take, bytes_drop, hp', hi,
      show j.val - 64 * rank S a.i = 64 by omega]
  refine spec_ite (fun f => (spec_ok _).2 ?_) fun f => (spec_ok _).2 ?_
  · rwa [if_pos (ev.1 f)] at hP
  · rwa [if_neg fun u => f (ev.2 u)] at hP
theorem read_open_spec (h : Ready O x g a) (c : open.OpenCommitted) {k} (hc : IsCommitted O g a c k) (b : Slice U8) :
    open.Signer.read_open_reveal x c b ⦃ r => OnAsk O g a k (bytes b.val) r (IsRequest O g a · k) ⦄ := by
  have := line_sizes ℓ h.keyed.row.mem
  refine read_parts h c b (fun n => ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ _ _ _ _ _ e => absurd (parts_of e) (n _ _ _ _ _ _)⟩)
    fun hd aud cms sum ctx msg P => ?_
  obtain ⟨sm, esm⟩ := wraps_any (t := ℓ.t) (K := ℓ.K) (by omega) _ P.2.2.2.1
  have some : ¬ ∀ y, ¬ IsAsk (φ := φ) (κ := κ) k.S (bytes b.val) y := fun n => n
    (.reveal (dig hd) (key aud) (fun j => fix 64 ((bytes cms.val).drop (64 * (listOf k.S.1).idxOf j))) sm (bytes ctx.val) (bytes msg.val))
    ⟨P.2.2.2.2.1, by
      rw [revealRequestBytes, members_eq k.S.1 fun j => fix 64 ((bytes cms.val).drop (64 * (listOf k.S.1).idxOf j)),
        row_of _ (listOf_nodup _) _ (by rw [P.2.2.1, listOf_length, k.S.2]), esm, dig_bytes, key_bytes]
      exact P.2.2.2.2.2⟩
  have room : 66 + (bytes ctx.val).length + (bytes msg.val).length ≤ Usize.max := by
    have l := of_bytes P.2.2.2.2.2
    have := b.property
    simp at l ⊢; omega
  refine ⟨fun w => ⟨fun n => absurd n some, fun u _ _ _ _ _ e => ?_⟩, fun e1 _ => ⟨k.S.1, hc.set, hc.mem, k.S.2, fun n => absurd n some,
    fun u pick cs pd ctx' M e => ?_⟩⟩
  · rw [if_pos fun eu => w ⟨(dig_of (P.inj (parts_of e)).1).trans (eu.trans hc.hd.symm), hc.owner⟩]; exact ⟨_, rfl, rfl⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := P.inj (parts_of e)
  have eu : u = k.u := (dig_of p1).symm.trans (e1.trans hc.hd)
  rw [if_neg (not_not.2 eu), runAs_eq, at_values, p3, members_eq, row_slot _ _ (listOf_rank hc.mem), hc.cm]
  by_cases own : cs a.i = (valuesAt O g a k).cm
  · rw [if_neg (not_not.2 own), if_pos (inj_B.2 own)]
    exact ⟨_, rfl, hc, eu, rfl, inj_B.1 ((key_bytes _).trans p2), p3, p4, p5, p6, e.1, own, p5 ▸ p6 ▸ room⟩
  · rw [if_pos own, if_neg fun e => own (inj_B.1 e)]; exact ⟨_, rfl, rfl⟩
theorem read_foreign (h : Ready O x g a) (c : open.OpenCommitted) (hc : ¬ owns c.owner g a) (b : Slice U8) :
    open.Signer.read_open_reveal x c b ⦃ Stops ⦄ :=
  read_parts h c b (fun _ => .inl ⟨_, rfl, rfl⟩) fun _ _ _ _ _ _ _ => ⟨fun _ => .inr ⟨_, rfl, rfl⟩, fun _ w => absurd w hc⟩
theorem reveal_spec (hX : Computes φ O) (h : Ready O x g a) (q : open.OpenRequest) {k u pick cms padded ctx M}
    (hq : IsRequest O g a q k (.reveal u pick cms padded ctx M)) (id : Array U8 64#usize) (s : U16) (c m : Slice U8) :
    open.Signer.open_reveal x q id s c m ⦃ r =>
      if ¬ (dig id = g.gid ∧ s.val = setNo k.S.1 ∧ bytes c.val = ctx ∧ bytes m.val = M) then r = .Err .Refused else
      let y := step O g a () (.reveal u pick cms padded ctx M) (ofToken k none)
      y.1.elim (r = .Err .Nobody) fun rep => y.2.1 = ofToken k (some (contentAt O g k.S pick cms padded ctx M)) ∧ rep.2.1.length = 4 ∧
        Gives r fun z => bytes z.2.val = revealBytes rep ∧ IsRevealed O g a z.1 k (contentAt O g k.S pick cms padded ctx M) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem
  obtain ⟨cm, rfl, st, rfl, e1, e2, rfl, rfl, hc, own, room⟩ := hq
  obtain ⟨y1, y2⟩ := step_reveal O g a () k (key q.aud) cms padded _ (bytes q.msg.val) hc own
  unfold open.Signer.open_reveal
  refine spec_bind (under_spec h _ _) fun o ho => spec_ite (fun ok => ?_) fun no => (spec_ok _).2 (by
    rw [if_pos fun w => no (ho.2 ⟨w.1, cm.owner⟩)])
  have hk := (ho.1 ok).1
  refine spec_bind (approves_spec ..) fun u hu => ?_
  rw [deref_val, deref_val, st, cm.set] at hu
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos fun w => d (hu.2 w.2)])
  simp only [if_neg (not_not.2 (And.intro hk (hu.1 d)))]
  refine spec_bind (mu_open hX h.keyed _ _ (by simpa using hc) (by simpa using room)) fun mu hm => ?_
  rw [deref_val, deref_val] at hm
  refine spec_bind (session_id_spec hX h.keyed mu cm.set q.aud _ _ (by rw [deref_val]; exact e1) (by rw [deref_val]; exact e2)) fun sid hid => ?_
  rw [hm] at hid
  refine spec_bind (live_spec h.keyed q.aud) fun lv hl => spec_bind (nonces_spec h.keyed) fun n hn => ?_
  refine spec_bind (audited_spec n hn (by omega) _ (pick := key q.aud) (by rw [deref_val]; exact hl)) fun au ⟨u1, u2⟩ => ?_
  refine tag_spec hX h 3#u32 (by simp) q.c.tk _ fun blk eb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun rnd hr => ?_
  have er : key rnd = φ.F.use a.rootKey (.rnd (valuesAt O g a k).tau) := by rw [key, block_cut eb (by simp) (by simpa using hr), cm.tk]; rfl
  refine spec_bind (sign_session_spec hX h.keyed h.party sid _ rnd) fun o ho' => ?_
  rw [h.session, er, hid] at ho'
  generalize hs' : φ.sign a.ks _ _ _ = sg at ho'
  erw [hs'] at y1 y2
  rw [y1]
  rcases sg with _ | sg <;> rcases o with _ | sig
  · exact (spec_ok _).2 rfl
  · exact absurd ho' (Option.some_ne_none _)
  · exact absurd ho'.symm (Option.some_ne_none _)
  have es : bytes sig.val = sg.bytes := Option.some.inj ho'
  have la : (audited ℓ.K (key q.aud)).length = 4 := by simpa [u2] using (congrArg List.length u1).symm
  have four : audit.AUDITS.val = 4 := by unfold audit.AUDITS; rfl
  have sg' : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
  step as ⟨c1, f1⟩
  step as ⟨c2, f2⟩
  step as ⟨c3, f3⟩
  refine spec_bind (full_spec _) fun s8 e8 => spec_bind (extend_spec _ _ (by simp [e8]; omega)) fun out ho => ?_
  rw [e8, with_capacity_val, List.nil_append] at ho
  let I (j : ℕ) (z : alloc.vec.Vec (Array U8 136#usize) × alloc.vec.Vec U8) : Prop := z.1 = q.c.seeds ∧ z.2.val.length = 48 + 48 * j ∧
    bytes z.2.val = (valuesAt O g a k).sd.bytes ++ ((audited ℓ.K (key q.aud)).take j).flatMap fun i => ((valuesAt O g a k).seed i).1.bytes
  unfold open.Signer.open_reveal_loop
  refine spec_bind (index_loop _ I (I 4) _ _ _ (by simp) ⟨rfl, by simp [ho], by simp [ho, ← cm.sd, seed_bytes]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨sd', l⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 hj
    subst h1
    have hj' : j.val < (audited ℓ.K (key q.aud)).length := by omega
    unfold open.Signer.open_reveal_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ j (by omega)) fun i hi => ?_
    have ei : i.val = ((audited ℓ.K (key q.aud))[j.val]).val := by
      rw [hi, ← nats_get, u1, getElem!_pos _ _ (by simpa using hj'), List.getElem_map]
    refine spec_bind (vec_index _ i (by rw [ei, cm.seeds.1]; exact Fin.is_lt _)) fun b hb => spec_bind (head_spec b _ (by simp)) fun s4 h4 => ?_
    refine spec_bind (extend_spec _ _ (by simp [h4]; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, rfl, by simp [hv, h4, h2]; omega, ?_⟩
    dsimp only
    rw [hv, bytes_append, h3, List.take_add_one, List.getElem?_eq_getElem hj', List.flatMap_append, h4, hb, ei, List.append_assoc]
    exact congrArg _ (congrArg _ ((cm.seeds.2 _).1.trans (by simp)))
  · rintro it it' ⟨sd', l⟩ e hI
    unfold open.Signer.open_reveal_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, four ▸ hI⟩
  rintro ⟨sd', l⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  subst h1
  have ls := of_bytes es
  refine spec_bind (extend_spec _ _ (by simp at ls ⊢; omega)) fun v hv => (spec_ok _).2 ⟨y2 rfl, by simpa using la, _, rfl, ?_, cm, hm, hid, hl, e1, e2⟩
  rw [hv, bytes_append, h3, deref_val, es, List.take_of_length_le la.le, revealBytes, List.flatMap_map]
end Rime.Tie.OpenTie
