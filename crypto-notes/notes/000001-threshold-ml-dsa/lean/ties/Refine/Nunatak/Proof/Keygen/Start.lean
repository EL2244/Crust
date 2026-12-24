import Refine.Nunatak.Proof.Keygen.Split
/-! # The start of an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem pk65 (pk : Slice U8) (t1 : Slice Mldsa.Poly) (h : pk.val.length = 1952) (l : t1.val.length = 8) (A) :
    mldsa.encode.pk_decode .MlDsa65 pk t1 ⦃ rho t => bytes rho.val = rhoBytes (fix 32 (bytes pk.val)) ∧ t.val.length = 8 ∧
      ∀ i : Fin (6 * 256), ((t.val[i.val / 256]!).val[i.val % 256]!).val = ((Fips204.toPK (bytes pk.val) A).t1 i).val ⦄ := by
  refine spec_mono (Mldsa.pk_decode_spec .MlDsa65 pk t1 (by rw [h]; decide) (by rw [l]; decide)) ?_
  rintro ⟨rho, t⟩ ⟨a, b, c⟩
  refine ⟨(congrArg Prod.fst (b.trans (Fips204.pkDecode_form ..))).trans (rhoBytes_fix (x := bytes pk.val) (by rw [bytes_length]; omega)).symm, c.1.trans l,
    fun i => ?_⟩
  have e : Mldsa.vi t.val 6 = (Fips204.pkDecode Fips204.ml65 (bytes pk.val)).2 := congrArg Prod.snd b
  have u := a.2 (i.val / 256) (show _ < 6 by omega) (i.val % 256) (Nat.mod_lt _ (by decide))
  simp only [Fips204.toPK, ← e, Fips204.toVec, Mldsa.vi, Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat,
    Fin.coe_modNat, Int.toNat_natCast, Fin.val_ofNat]
  exact (Nat.mod_eq_of_lt u).symm
/-- t from the public key and t₀. -/
def wholeOf (pk : Bytes) (T₀ : Vec 6 Fq) : Vec 6 Fq := scaleUp (Fips204.toPK pk default).t1 + T₀
theorem whole_t_spec (x : nunatak.keygen.Keygen) {T₀ : Vec 6 Fq} (h : x.pk.val.length = 1952) (h0 : Below q x.t0.val T₀) :
    nunatak.keygen.Keygen.whole_t x ⦃ y => { y with rho := x.rho, t := x.t } = x ∧
      bytes y.rho.val = rhoBytes (fix 32 (bytes x.pk.val)) ∧ Below q y.t.val (wholeOf (bytes x.pk.val) T₀) ⦄ := by
  unfold nunatak.keygen.Keygen.whole_t nunatak.keygen.Keygen.whole_t_loop
  have big := usize_big
  have hq := Mldsa.q_val
  obtain ⟨l0, v0⟩ := below_iff.1 h0
  step as ⟨s1, back, es, eb⟩
  refine spec_bind (pk65 _ s1 (by rwa [deref_val]) (by rw [es]; simp) default) ?_
  rintro ⟨rho, t1⟩ ⟨h1, h2, h3⟩
  rw [deref_val] at h1 h3
  have e : (back t1).val = t1.val := by rw [eb]; exact Array.from_slice_val _ _ h2
  step
  step
  step as ⟨m, _⟩
  step as ⟨n, hn⟩
  let f (i : ℕ) : Fq := if c : i < 6 * 256 then wholeOf (bytes x.pk.val) T₀ ⟨i, c⟩ else 0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val k f) (fun v => Has v.val 1536 f) _ _ _ (by simp)
    (.nil _) ?_ ?_) fun t ht => (spec_ok _).2 ⟨rfl, h1, ht.below fun i => dif_pos i.2⟩
  · intro i it it' v hi e' hv
    have hi : i.val < 1536 := hn ▸ hi
    simp only [nunatak.keygen.Keygen.whole_t_loop.body, e', bind_tc_ok]
    step as ⟨i1, k1⟩
    step as ⟨i2, k2⟩
    step with at_array as ⟨a, ha⟩
    step with at_array as ⟨y, hy⟩
    have ey : y.val = ((Fips204.toPK (bytes x.pk.val) default).t1 ⟨i.val, hi⟩).val := by
      rw [hy, ha, e, k1, k2]; exact h3 ⟨i.val, hi⟩
    have ly : y.val < 1024 := ey ▸ Fin.is_lt _
    step as ⟨z, hz⟩
    have ez : z.val = y.val * 2 ^ 13 := by
      rw [hz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]; omega)]
    refine spec_bind (at_vec _ i (by omega)) fun w hw => ?_
    have ew : w.val = (T₀ ⟨i.val, hi⟩).val := hw ▸ v0 ⟨i.val, hi⟩
    refine spec_bind (Mldsa.add_spec _ _ (by omega) (ew ▸ ZMod.val_lt _)) ?_
    rintro r ⟨lr, er⟩
    have := hv.1
    step as ⟨v', ev⟩
    refine ⟨_, rfl, hv.push ev lr ?_⟩
    simp only [f, dif_pos (show i.val < 6 * 256 from hi), wholeOf, Pi.add_apply, scaleUp]
    rw [er, ez, ew, ey, ZMod.natCast_zmod_val]; push_cast; rfl
  · intro it it' v e' hv
    simp only [nunatak.keygen.Keygen.whole_t_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn ▸ hv⟩
theorem add_size (a b : Usize) (h : a.val + b.val < 2 ^ 31) : a + b ⦃ c => c.val = a.val + b.val ⦄ := by
  have := usize_big
  step*
theorem put_piece (a : Std.Array (alloc.vec.Vec U32) 3#usize) (j : Usize) (hj : j.val < 3) (piece : alloc.vec.Vec U32) (c : Bool) :
    (do massert (j < 3#usize); let (v, back) ← a.index_mut_usize j; let a3 ← (back v).update j piece; ok (a3, c)) ⦃ r =>
      r.2 = c ∧ (∀ k < j.val, r.1.val[k]! = a.val[k]!) ∧ r.1.val[j.val]! = piece ⦄ := by
  step
  step as ⟨y, back, hy, hb⟩
  step as ⟨a3, h4⟩
  refine ⟨fun k hk => ?_, ?_⟩ <;> rw [h4, hb, hy] <;> simp_lists
theorem take_key (dealt : Slice U8) (l : dealt.val.length = 22560) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeToUsizeSlice U8) dealt ⟨nunatak.params.PK_LEN⟩ ⦃ s => s.val = dealt.val.take 1952 ⦄ := by
  have pkl : nunatak.params.PK_LEN.val = 1952 := by simp [global_simps]
  step as ⟨s, h, _⟩
  rw [h, pkl]; simp [List.slice]
/-- The piece of party j in the bytes for party p, or none if a value is out of range. -/
def pieceIn (x : Bytes) (p j : ℕ) : Option (Fin 2816 → Fq) := unpackQ 2816 x (6368 + 8096 * if p < j then j - 1 else j)
theorem import_pieces (party : Usize) (hp : party.val < 3) (dealt : Slice U8) (l : dealt.val.length = 22560)
    (a : Std.Array (alloc.vec.Vec U32) 3#usize) (i : Usize) (hi : i.val = 6368) (b : Bool) :
    nunatak.keygen.Keygen.read_dealt_loop ⟨0#usize, 3#usize⟩ party dealt a i b ⦃ a' b' =>
      (b' = true ↔ b = true ∧ ∀ j < 3, j ≠ party.val → (pieceIn (bytes dealt.val) party.val j).isSome) ∧
      ∀ j < 3, j ≠ party.val → ∀ v ∈ pieceIn (bytes dealt.val) party.val j, Below q (a'.val[j]!).val v ⦄ := by
  unfold nunatak.keygen.Keygen.read_dealt_loop
  have big := usize_big
  refine index_loop _ (fun k (z : Std.Array (alloc.vec.Vec U32) 3#usize × Usize × Bool) =>
    z.2.1.val = (6368 + 8096 * if party.val < k then k - 1 else k) ∧
    (z.2.2 = true ↔ b = true ∧ ∀ j < k, j ≠ party.val → (pieceIn (bytes dealt.val) party.val j).isSome) ∧
    ∀ j < k, j ≠ party.val → ∀ v ∈ pieceIn (bytes dealt.val) party.val j, Below q (z.1.val[j]!).val v) _ _ _ _ (by simp)
    ⟨by simpa using hi, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨a, p, c⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj : j.val < 3 := hj
    simp only [nunatak.keygen.Keygen.read_dealt_loop.body, e, bind_tc_ok]
    show (if j != party then _ else _) ⦃ _ ⦄
    split
    swap
    · rename_i w
      have w : j.val = party.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; split at h1 <;> split <;> omega, ?_, fun k hk hk' => h3 k (by omega) hk'⟩
      exact h2.trans (and_congr_right' ⟨fun u k hk hk' => u k (by omega) hk', fun u k hk => u k (by omega)⟩)
    rename_i w
    have w : j.val ≠ party.val := by scalar_tac
    have bound : p.val + 8096 ≤ 22560 := by split at h1 <;> omega
    refine spec_bind COEFFS_spec fun n1 k1 => spec_bind (packed_spec _ (by omega)) fun n2 k2 => ?_
    refine spec_bind (add_size _ _ (by omega)) fun n3 k3 => ?_
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨p, n3⟩ dealt (show p.val ≤ n3.val by omega)
      (show n3.val ≤ dealt.val.length by omega)) ?_
    rintro s ⟨hs, ls⟩
    refine spec_bind COEFFS_spec fun n4 k4 => ?_
    refine spec_bind (unpack_spec 2816 s n4 k4 (by decide) (by decide)) fun r hr => ?_
    have es : unpackQ 2816 (bytes s.val) 0 = pieceIn (bytes dealt.val) party.val j.val := by
      rw [hs, List.slice, bytes_take, unpackQ_take _ (show _ ≤ 8 * (n3.val - p.val) by omega), bytes_drop, unpackQ_drop, pieceIn, h1]
    rw [if_pos (by simp only [Slice.length] at ls; omega), es] at hr
    have rest (a' : Std.Array (alloc.vec.Vec U32) 3#usize) (c' : Bool)
        (u : c' = true ↔ c = true ∧ (pieceIn (bytes dealt.val) party.val j.val).isSome)
        (u' : ∀ k < j.val, a'.val[k]! = a.val[k]!) (u'' : ∀ v ∈ pieceIn (bytes dealt.val) party.val j.val, Below q (a'.val[j.val]!).val v) :
        (do let i4 ← nunatak.keygen.COEFFS; let i5 ← nunatak.keygen.packed i4; let at1 ← p + i5
            ok (cont (it', a', at1, c')) : Result (ControlFlow (Span × _) (Std.Array (alloc.vec.Vec U32) 3#usize × Bool))) ⦃ r =>
        ∃ z : _ × Usize × Bool, r = cont (it', z) ∧ z.2.1.val = (6368 + 8096 * if party.val < j.val + 1 then j.val + 1 - 1 else j.val + 1) ∧
          (z.2.2 = true ↔ b = true ∧ ∀ k < j.val + 1, k ≠ party.val → (pieceIn (bytes dealt.val) party.val k).isSome) ∧
          ∀ k < j.val + 1, k ≠ party.val → ∀ v ∈ pieceIn (bytes dealt.val) party.val k, Below q (z.1.val[k]!).val v ⦄ := by
      refine spec_bind COEFFS_spec fun m1 g1 => spec_bind (packed_spec _ (by omega)) fun m2 g2 => ?_
      refine spec_bind (add_size _ _ (by omega)) fun m3 g3 => (spec_ok _).2 ?_
      refine ⟨_, rfl, by dsimp only; split at h1 <;> split <;> omega, ?_, fun k hk hk' => ?_⟩
      · dsimp only; rw [u, h2, Nat.forall_lt_succ_right, and_assoc]; simp [w]
      · by_cases o : k < j.val
        · dsimp only; rw [u' k o]; exact h3 k o hk'
        · obtain rfl : k = j.val := by omega
          exact u''
    rcases r with piece | err <;> rcases o : pieceIn (bytes dealt.val) party.val j.val with _ | v <;> rw [o] at hr
    · exact hr.elim
    · refine spec_bind (put_piece a j hj piece c) ?_
      rintro ⟨a3, c3⟩ ⟨t1, t2, t3⟩
      obtain rfl : c = c3 := t1.symm
      refine rest a3 c (by simp [o]) t2 fun v' hv' => ?_
      obtain rfl : v = v' := Option.some.inj (o ▸ hv')
      exact (show a3.val[j.val]! = piece from t3) ▸ hr
    · refine spec_bind (Pₘ := fun z => z = (a, false)) ((spec_ok _).2 rfl) ?_
      rintro _ rfl
      exact rest a false (by simp [o]) (fun _ _ => rfl) fun v' hv' => by simp [o] at hv'
    · exact hr.elim
  · rintro it it' ⟨a, p, c⟩ e ⟨-, h⟩
    simp only [nunatak.keygen.Keygen.read_dealt_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem four_parts (B : Bytes) (a b c d : ℕ) (h : B.length = a + b + c + d) :
    B = B.take a ++ (B.drop a).take b ++ ((B.drop (a + b)).take c ++ (B.drop (a + b + c)).take d) := by
  rw [List.take_of_length_le (l := B.drop (a + b + c)) (by simp; omega), ← List.drop_drop (i := c), List.take_append_drop,
    ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
/-- What the bytes of a dealing hold. -/
theorem dealing_parts (K : Dealing) (p : Party) : (K.bytesFor p).length = 22560 ∧
    (K.bytesFor p).take 1952 = (PK.of K.key.1 K.t).encode ∧ unpackQ (6 * 256) (K.bytesFor p) 1952 = some (modq (low K.t)) ∧
    ∀ j < 3, j ≠ p.val → (pieceIn (K.bytesFor p) p.val j).isSome := by
  rw [Dealing.bytesFor, others_eq, List.flatMap_cons, List.flatMap_singleton, List.append_assoc]
  have l := PK.length_encode (PK.of K.key.1 K.t)
  refine ⟨by simp [l], List.take_left' l, unpackQ_packQ _ _ _ l (by decide), fun j hj ne => ?_⟩
  have := p.2
  unfold pieceIn
  by_cases c : (if p.val < j then j - 1 else j) = 0
  · rw [c, ← List.append_assoc, unpackQ_packQ _ _ _ (by simp [l]) (by decide)]; rfl
  · rw [show (if p.val < j then j - 1 else j) = 1 by split at c <;> split <;> omega, ← List.append_assoc, ← List.append_assoc,
      ← List.append_nil (packQ (pairVals (K.piece (if p = 2 then 1 else 2)))), unpackQ_packQ _ _ _ (by simp [l]) (by decide)]
    rfl
theorem whole_dealing (K : Dealing) : fix 32 (PK.of K.key.1 K.t).encode = K.rho ∧
    wholeOf (PK.of K.key.1 K.t).encode (modq (low K.t)) = K.t :=
  ⟨by rw [PK.encode_form]; exact fix_rhoBytes _ _, by
    rw [wholeOf, (PK.encode_inj (Fips204.encode_toPK (PK.length_encode _) _)).2]; exact scaleUp_high_add_low _⟩
theorem centre_low (t : Vec 6 Fq) (i) : -4095 ≤ modpm (modq (low t) i).val q ∧ modpm (modq (low t) i).val q ≤ 4096 := by
  have := low_range t i
  have e : ((modq (low t) i).val : ℤ) = low t i % 8380417 := ZMod.val_intCast _
  simp only [modpm, e, show (q : ℤ) = 8380417 from rfl]
  split <;> omega

variable [nunatak.Ext] {H : Hashes} (R : Runs H)
include R
theorem blank_start (party : Usize) (job : nunatak.keygen.Job) (mine : Std.Array U8 32#usize) (clock : U64) :
    nunatak.keygen.Keygen.blank party job mine clock ⦃ x => x.job = job ∧ x.party = party ∧ x.step.val = 0 ∧
      bytes x.own.val = bytes mine.val ∧ bytes x.nonce.val = str32 (freshOf H (bytes mine.val) clock.val) ∧
      ∀ p : Party, bytes (x.keys.val[p.val]!).val = List.replicate 32 0 ⦄ := by
  unfold nunatak.keygen.Keygen.blank
  step as ⟨l, el⟩
  refine spec_bind (own_spec R mine l _ (purpose := "hedge") (by rw [el]; decide)) fun s hs => ?_
  step as ⟨s2, back, es, eb⟩
  have l2 : s2.val.length = 32 := by rw [es]; simp
  refine spec_bind (Mldsa.squeeze_spec s s2 hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, -⟩
  have e : (back y).val = y.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [h1, l2]; rfl)
  refine spec_bind (R.hedge _ _ _) fun nonce hn => ?_
  rw [e, h2, l2] at hn
  step
  step
  step
  refine spec_bind Keygen.Eleven.fq_zero_spec fun z _ => ?_
  step
  step
  step
  refine ⟨rfl, ?_, fun p => by fin_cases p <;> rfl⟩
  exact (str32_read32' (by simp)).symm.trans (congrArg (str32 <| read32 ·) hn)
theorem read_dealt_spec (party : Usize) (dealt : Slice U8) (mine : Std.Array U8 32#usize) (clock : U64)
    (hp : party.val < 3) (l : dealt.val.length = 22560) :
    nunatak.keygen.Keygen.read_dealt party dealt mine clock ⦃ r =>
    match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.bytesFor p
    | .Ok x => ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.bytesFor p ∧
        HoldsImport H (bytes mine.val) K x (.init p (.refl _) (freshOf H (bytes mine.val) clock.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.read_dealt
  have big := usize_big
  have pkl : nunatak.params.PK_LEN.val = 1952 := by simp [global_simps]
  have D (p : Party) (K : Dealing) (e : party.val = p) (h : bytes dealt.val = K.bytesFor p) := e ▸ h ▸ dealing_parts K p
  refine spec_bind (blank_start R party _ mine clock) ?_
  rintro x ⟨b1, b2, b3, b4, b5, b6⟩
  step as ⟨n1, k1⟩
  step as ⟨n2, k2⟩
  step as ⟨n3, k3⟩
  step as ⟨s, hs, ls⟩
  step as ⟨n4, k4⟩
  refine spec_bind (unpack_spec (6 * 256) s n4 k4 (by decide) (by decide)) fun r hr => ?_
  have es : unpackQ (6 * 256) (bytes s.val) 0 = unpackQ (6 * 256) (bytes dealt.val) 1952 := by
    rw [hs, List.slice, bytes_take, unpackQ_take _ (by omega), bytes_drop, unpackQ_drop, pkl]
  rw [if_pos (by simp only [Slice.length] at ls; omega), es] at hr
  rcases r with t0 | err <;> rcases o : unpackQ (6 * 256) (bytes dealt.val) 1952 with _ | T₀ <;> rw [o] at hr
  · exact hr.elim
  rotate_left
  · obtain rfl : err = .Malformed := hr
    refine spec_bind (Pₘ := fun c => c = .Break (.Err .Malformed)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      bind_tc_ok, spec_ok]
    exact ⟨trivial, fun ⟨p, K, e, h⟩ => by simp [(D p K e h).2.2.1] at o⟩
  · exact hr.elim
  have hr : Below q t0.val T₀ := hr
  let f (i : ℕ) : Fq := if c : i < 6 * 256 then T₀ ⟨i, c⟩ else 0
  have T (p : Party) (K : Dealing) (e : party.val = p) (h : bytes dealt.val = K.bytesFor p) : T₀ = modq (low K.t) :=
    Option.some.inj (o.symm.trans (D p K e h).2.2.1)
  refine spec_bind (Pₘ := fun c => c = .Continue t0) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  refine spec_bind (low_part_spec t0.deref (f := f) (has_of_below (by rwa [deref_val]) fun i => dif_pos i.2)) fun c hc => ?_
  refine spec_bind (import_pieces party hp dealt l x.pieces n3 (by omega) c) ?_
  rintro ⟨a, c'⟩ ⟨h1, h2⟩
  show (if c' then _ else _) ⦃ _ ⦄
  split
  swap
  · rename_i w
    refine (spec_ok _).2 ⟨rfl, fun ⟨p, K, e, h⟩ => w (h1.2 ⟨hc fun i hi => ?_, (D p K e h).2.2.2⟩)⟩
    simp only [f, dif_pos hi, T p K e h]; exact centre_low _ _
  rename_i w
  refine spec_bind (take_key dealt l) fun s2 h3 => spec_bind (to_vec_spec s2) fun v hv => ?_
  have ev : bytes v.val = (bytes dealt.val).take 1952 := by rw [hv, h3, bytes_take]
  refine spec_bind (whole_t_spec { x with pieces := a, pk := v, t0 := t0 } (T₀ := T₀)
    (by rw [← bytes_length, ev, List.length_take, bytes_length, l]; rfl) hr) ?_
  rintro y ⟨y1, y2, y3⟩
  dsimp only at y2 y3
  have z1 : y.pk = v := congrArg (·.pk) y1
  have z2 : y.t0 = t0 := congrArg (·.t0) y1
  refine spec_bind (split_public_spec y.rho _ (expandA (fix 32 (bytes v.val))) y2 (T := wholeOf (bytes v.val) T₀) (by rwa [deref_val])) ?_
  rintro ⟨pk', t0'⟩ ⟨g1, g2⟩
  refine spec_bind (same_spec _ _) fun d1 e1 => ?_
  refine spec_bind (same_values_spec _ _ (by rw [deref_val, deref_val, z2, g2.length, hr.length])) fun d2 e2 => ?_
  rw [deref_val, deref_val, z1, g1] at e1
  rw [deref_val, deref_val, z2, below_inj g2 hr] at e2
  refine spec_bind (ct.open_spec _ _) ?_
  rintro _ rfl
  split
  swap
  · rename_i u
    refine (spec_ok _).2 ⟨rfl, fun ⟨p, K, e, h⟩ => u ?_⟩
    have k := whole_dealing K
    rw [Bool.and_eq_true, e1, e2, ev, (D p K e h).2.1, T p K e h, k.1, k.2]
    exact ⟨rfl, rfl⟩
  rename_i u
  rw [Bool.and_eq_true, e1, e2] at u
  let piece (j : Party) := valsPair ((pieceIn (bytes dealt.val) party.val j.val).getD 0)
  have P (j : Party) (ne : j.val ≠ party.val) : pieceIn (bytes dealt.val) party.val j.val = some (pairVals (piece j)) := by
    obtain ⟨w', e'⟩ := Option.isSome_iff_exists.1 ((h1.1 w).2 j j.2 ne)
    simp only [piece, e', Option.getD_some, pairVals_valsPair]
  refine (spec_ok _).2 ⟨⟨party.val, hp⟩, ⟨fix 32 (bytes v.val), wholeOf (bytes v.val) T₀, piece⟩, rfl, ?_, ?_⟩
  · have L : (bytes dealt.val).length = 22560 := by rw [bytes_length, l]
    have q1 := P (if (⟨party.val, hp⟩ : Party) = 0 then 1 else 0) (by split <;> simp_all [Fin.ext_iff] <;> omega)
    have q2 := P (if (⟨party.val, hp⟩ : Party) = 2 then 1 else 2) (by split <;> simp_all [Fin.ext_iff] <;> omega)
    unfold pieceIn at q1 q2
    have a1 : (if party.val < (if (⟨party.val, hp⟩ : Party) = 0 then (1 : Party) else 0).val then
        (if (⟨party.val, hp⟩ : Party) = 0 then (1 : Party) else 0).val - 1 else
        (if (⟨party.val, hp⟩ : Party) = 0 then (1 : Party) else 0).val) = 0 := by
      generalize party.val = k at hp; interval_cases k <;> rfl
    have a2 : (if party.val < (if (⟨party.val, hp⟩ : Party) = 2 then (1 : Party) else 2).val then
        (if (⟨party.val, hp⟩ : Party) = 2 then (1 : Party) else 2).val - 1 else
        (if (⟨party.val, hp⟩ : Party) = 2 then (1 : Party) else 2).val) = 1 := by
      generalize party.val = k at hp; interval_cases k <;> rfl
    rw [a1] at q1; rw [a2] at q2
    rw [Dealing.bytesFor, others_eq, List.flatMap_cons, List.flatMap_singleton, Dealing.key, u.1, u.2, ev,
      packQ_unpackQ o (by decide) (by omega), packQ_unpackQ q1 (by decide) (by omega), packQ_unpackQ q2 (by decide) (by omega)]
    exact four_parts _ 1952 4416 8096 8096 L
  · refine ⟨⟨(congrArg (·.job) y1).trans b1, congrArg (·.val) ((congrArg (·.party) y1).trans b2),
      (congrArg (·.step.val) y1).trans b3, Nat.zero_le _⟩, ⟨(congrArg (bytes ·.own.val) y1).trans b4,
      (congrArg (bytes ·.nonce.val) y1).trans b5⟩, fun _ h => by simp [PState.init] at h, fun h => by simp [PState.init] at h,
      fun h => by simp [PState.init] at h, (congrArg (fun z => bytes (z.keys.val[party.val]!).val) y1).trans (b6 ⟨_, hp⟩),
      fun h => by simp [PState.init] at h, fun j ne => ?_, ⟨y2, by rw [z1]; exact u.1.symm, by rw [z2]; dsimp only; rw [u.2]; exact hr⟩, y3⟩
    have : y.pieces = a := congrArg (·.pieces) y1
    exact this ▸ h2 j j.2 (fun e => ne (Fin.ext e)) _ (P j fun e => ne (Fin.ext e))
theorem handed_length (K : Dealing) (p : Party) : (K.handed H p).length = 22624 := by
  have big := usize_big
  let y := label "handing" ++ [.ofNat 256 p] ++ K.bytesFor p
  have l : y.length = 22583 := by
    rw [List.length_append, List.length_append, bytesFor_length, show (label "handing").length = 22 by decide +kernel, List.length_singleton]
  obtain ⟨r, -, e⟩ := spec_imp_exists (R.sha (alloc.vec.Vec.deref (.from (unbytes y) (by simp [l]; omega))))
  have := congrArg List.length e
  rw [bytes_length, deref_val, alloc.vec.Vec.from_val, bytes_unbytes] at this
  rw [Dealing.handed, closedBy, List.length_append, bytesFor_length, ← this, r.property]; rfl
theorem closed_spec (party : Usize) (dealt : Slice U8) {p : Party} (hp : party.val = p) (l : dealt.val.length = 22624) :
    nunatak.keygen.closed party dealt ⦃ b => (b = true ↔ bytes dealt.val = closedBy H p ((bytes dealt.val).take 22560)) ⦄ := by
  unfold nunatak.keygen.closed
  step as ⟨n, hn⟩
  step as ⟨s, hs, ls⟩
  replace hs : bytes s.val = (bytes dealt.val).take 22560 := by rw [hs, hn, ← bytes_take]; simp [List.slice]
  refine spec_bind (handing_digest_spec R party s hp (by simpa [hn] using ls)) fun d hd => ?_
  simp only [Std.lift, bind_tc_ok]
  step as ⟨m, hm⟩
  step as ⟨t, ht, _⟩
  step as ⟨b, hb⟩
  refine spec_mono (ct.open_spec _ _) ?_
  rintro _ rfl
  rw [hb, to_slice_val, hd, hs, ht, bytes_drop, hm, closedBy, eq_comm]
  conv_rhs => lhs; rw [← List.take_append_drop 22560 (bytes dealt.val)]
  rw [List.append_cancel_left_eq]
theorem start_spec (party : Usize) (dealt : Slice U8) (mine : Std.Array U8 32#usize) (clock : U64) :
    nunatak.keygen.Keygen.import party dealt mine clock ⦃ r =>
    match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p
    | .Ok x => ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p ∧
        HoldsImport H (bytes mine.val) K x (.init p (.refl _) (freshOf H (bytes mine.val) clock.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.import
  split
  · exact (spec_ok _).2 ⟨rfl, fun ⟨p, _, e, _⟩ => by have := p.2; scalar_tac⟩
  have hp : party.val < 3 := by scalar_tac
  step as ⟨n, hn⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨p, K, e, h⟩ => ?_⟩
    have := congrArg List.length h
    rw [bytes_length, handed_length R] at this; scalar_tac
  have l : dealt.val.length = 22624 := by scalar_tac
  have body (p : Party) (K : Dealing) (h : bytes dealt.val = K.handed H p) : (bytes dealt.val).take 22560 = K.bytesFor p := by
    rw [h, Dealing.handed, closedBy, List.take_left' (bytesFor_length K p)]
  refine spec_bind (closed_spec R party dealt (p := ⟨party.val, hp⟩) rfl l) fun b hb => ?_
  split
  swap
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, fun ⟨p, K, e, h⟩ => c (hb.2 ?_)⟩
    obtain rfl : p = ⟨party.val, hp⟩ := Fin.ext e.symm
    rw [body _ K h]; exact h
  rename_i c
  step as ⟨m, hm⟩
  step as ⟨s, hs, ls⟩
  replace hs : bytes s.val = (bytes dealt.val).take 22560 := by rw [hs, hm, ← bytes_take]; simp [List.slice]
  refine spec_mono (read_dealt_spec R party s mine clock hp (by simpa [hm] using ls)) fun r g => ?_
  cases r with
  | Err e => exact ⟨g.1, fun ⟨p, K, e, h⟩ => g.2 ⟨p, K, e, hs.trans (body p K h)⟩⟩
  | Ok x =>
    obtain ⟨p, K, e, h, g⟩ := g
    obtain rfl : p = ⟨party.val, hp⟩ := Fin.ext e.symm
    exact ⟨_, K, rfl, by rw [hb.1 c, ← hs, h]; rfl, g⟩

end Refine.Nunatak.Keygen
