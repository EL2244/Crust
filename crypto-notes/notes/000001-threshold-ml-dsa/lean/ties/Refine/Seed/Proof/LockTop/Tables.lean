import Refine.Seed.Proof.LockTop.Code

/-! # Tables in place of hashes, a stand-in for ML-KEM, and honest messages -/

namespace Refine.Seed.LockTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Seed Refine.Seed.Proof Rust Classical
open _root_.Seed.Keys (Rho rho pack cbd InRange unpack)
open _root_.Seed.Timelock (Word Kem Ek sealMsg verdict fails)
attribute [local irreducible] List.ofFn

/-! ## Bytes as labels, ciphertexts and sealed messages -/

/-- The first n numbers of a list, as bytes. -/
def first (n : ℕ) (l : List ℕ) : Fin n → Fin 256 := fun i => .ofNat 256 (l.getD i.val 0)
theorem first_nats (n : ℕ) (l : List U8) : first n (nats l) = fixed n l := by
  funext i
  simp only [first, fixed, fix, nats, bytes, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i.val]? with
  | none => rfl
  | some x => exact Fin.ext (Nat.mod_eq_of_lt (byte x).isLt)
theorem first_ofFn {n : ℕ} (f : Fin n → Fin 256) : first n (List.ofFn fun i => (f i).val) = f := by
  funext i
  rw [first, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  exact Fin.ext (Nat.mod_eq_of_lt (f i).isLt)
theorem ofFn_val_inj {n : ℕ} {f g : Fin n → Fin 256}
    (h : (List.ofFn fun i => (f i).val) = List.ofFn fun i => (g i).val) : f = g := by
  rw [← first_ofFn f, h, first_ofFn]
theorem labelBytes_inj {a b : Label} (h : labelBytes a = labelBytes b) : a = b := by
  obtain ⟨⟨n, hn⟩, f⟩ := a
  obtain ⟨⟨m, hm⟩, g⟩ := b
  obtain rfl : n = m := by simpa [labelBytes] using congrArg List.length h
  rw [ofFn_val_inj (f := f) (g := g) h]
/-- The label with these bytes. -/
noncomputable def lab (l : List ℕ) : Label :=
  haveI : Nonempty Label := ⟨⟨0, Fin.elim0⟩⟩
  epsilon fun x => labelBytes x = l
theorem lab_bytes (x : Label) : lab (labelBytes x) = x :=
  labelBytes_inj (@epsilon_spec _ (fun y => labelBytes y = labelBytes x) ⟨x, rfl⟩)
theorem lab_nats (l : List U8) (h : l.length < 2 ^ 20 + 1) : lab (nats l) = ⟨⟨l.length, h⟩, fixed _ l⟩ := by
  rw [← lab_bytes ⟨⟨l.length, h⟩, fixed _ l⟩]
  congr 1
  have := congrArg (List.map Fin.val) (ofFn_fixed l.length l rfl)
  rw [List.map_ofFn, bytes, List.map_map] at this
  exact this.symm

theorem ofFn_bytes (l : List U8) (a n : ℕ) (h : a + n ≤ l.length) :
    (List.ofFn fun i : Fin n => (byte (l.getD (a + i.val) 0#u8)).val) = ((nats l).drop a).take n := by
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, List.length_drop, Rust.nats_length]; omega)
    fun i h1 _ => ?_
  have hi : i < n := by rwa [List.length_ofFn] at h1
  simp only [nats, List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_map, byte_val]
  rw [List.getD_eq_getElem _ _ (by omega)]
theorem sent_length (b : _root_.Seed.Timelock.Sent Capsule) : (sentBytes b).length = 1632 := by
  simp only [sentBytes, sealedBytes, capsuleBytes, List.length_append, List.length_ofFn]
theorem sent_lt (b : _root_.Seed.Timelock.Sent Capsule) : ∀ x ∈ sentBytes b, x < 256 := fun x hx => by
  simp only [sentBytes, sealedBytes, List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> exact ofFn_lt _ x hx
theorem sent_inj {a b : _root_.Seed.Timelock.Sent Capsule} (h : sentBytes a = sentBytes b) : a = b := by
  obtain ⟨h1, h3⟩ := List.append_inj' h (by simp only [List.length_ofFn])
  obtain ⟨h1, h2⟩ := List.append_inj' h1 (by simp only [List.length_ofFn])
  exact Prod.ext (ofFn_val_inj h1) (Prod.ext (unbits_inj (ofFn_val_inj h2)) (unbits_inj (ofFn_val_inj h3)))
theorem sent_of (l : List U8) (h : l.length = 1632) : sentBytes (sentOf l) = nats l := by
  have a := Links.nats_capsule l (by omega)
  have b := ofFn_bytes l 1568 32 (by omega)
  have c := ofFn_bytes l 1600 32 (by omega)
  simp only [sentBytes, sealedBytes, sentOf, unbits_bits]
  rw [← a, b, c, nats, List.map_take, ← nats, List.take_of_length_le (l := (nats l).drop 1600)
    (by rw [List.length_drop, Rust.nats_length]; omega), show 1600 = 1568 + 32 from rfl, ← List.drop_drop,
    List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem sent_iff (l : List U8) (h : l.length = 1632) (b : _root_.Seed.Timelock.Sent Capsule) : sentBytes b = nats l ↔ b = sentOf l :=
  ⟨fun e => sent_inj (e.trans (sent_of l h).symm), fun e => e ▸ sent_of l h⟩

/-! ## Tables in place of hashes -/

/-- The values of the calls under extOf. -/
noncomputable def locksOf (L : Locks) (mask : Word × Word → Word) (tb : Dig → ℕ → Option Hashes) : Locks :=
  { L with
    tag := fun r v κ l c m => match tb r v with
      | some T => if l.length ≤ 2 ^ 20 ∧ c.length = 1568 then unbits (T.1 (bitsOf κ, lab l, first 1568 c, bitsOf m))
        else L.tag r v κ l c m
      | none => L.tag r v κ l c m
    mask := fun κ t => if t.length = 32 then unbits (mask (bitsOf κ, bitsOf (first 32 t))) else L.mask κ t
    reject := fun r v b => match tb r v, unpack12 b 205 with
      | some T, some u => unbits (T.2.2 fun g => (u.getD g.val 0 : F))
      | _, _ => L.reject r v b }

section
variable (base : varve_keys.Ext) (mask : Word × Word → Word) (tb : Dig → ℕ → Option Hashes)
theorem ext_tag (r v κ l c m) : @varve_keys.hash.tag (extOf base mask tb) r v κ l c m = match tb (dig r) v.val with
    | some T => if h : l.val.length ≤ 2 ^ 20 ∧ c.val.length = 1568 then .ok (keyArr (unbits (T.1 (bitsOf (key κ),
        ⟨⟨l.val.length, Nat.lt_succ_of_le h.1⟩, fixed _ l.val⟩, fixed 1568 c.val, bitsOf (key m)))))
      else @varve_keys.hash.tag base r v κ l c m
    | none => @varve_keys.hash.tag base r v κ l c m := rfl
theorem ext_mask (κ t) : @varve_keys.hash.mask (extOf base mask tb) κ t = if t.val.length = 32 then
    .ok (keyArr (unbits (mask (bitsOf (key κ), bitsOf (fixed 32 t.val))))) else @varve_keys.hash.mask base κ t := rfl
theorem ext_reject (r v b) : @varve_keys.hash.reject (extOf base mask tb) r v b =
    match tb (dig r) v.val, unpack12 (nats b.val) 205 with
    | some T, some u => .ok (keyArr (unbits (T.2.2 fun g => (u.getD g.val 0 : F))))
    | _, _ => @varve_keys.hash.reject base r v b := rfl
end

theorem tables_are : TablesAre := fun base L kem mask tb hL hK => by
  refine ⟨locksOf L mask tb, ⟨fun r v k l c m hl => ?_, fun k t => ?_, fun r v b => ?_, hL.2.2.2⟩, hK, fun r u => ?_⟩
  · have B := hL.1 r v k l c m hl
    rw [ext_tag]
    simp only [locksOf, Rust.nats_length]
    cases tb (dig r) v.val with
    | none => exact B
    | some T =>
      dsimp only
      split
      · rename_i h
        rw [spec_ok, Games.key_keyArr, lab_nats _ (Nat.lt_succ_of_le h.1), first_nats]
      · exact B
  · have B := hL.2.1 k t
    rw [ext_mask]
    simp only [locksOf, Rust.nats_length]
    split
    · rw [spec_ok, Games.key_keyArr, first_nats]
    · exact B
  · have B := hL.2.2.1 r v b
    rw [ext_reject]
    simp only [locksOf]
    cases tb (dig r) v.val <;> cases unpack12 (nats b.val) 205 <;> first | exact B | skip
    rw [spec_ok, Games.key_keyArr]
  · have m : (tablesOf (locksOf L mask tb) r u).2.1 = mask := by
      funext x
      show bitsOf ((locksOf L mask tb).mask (unbits x.1) (List.ofFn fun i => (unbits x.2 i).val)) = _
      simp only [locksOf, List.length_ofFn, if_true, first_ofFn, bits_unbits]
    refine ⟨m, fun T hT => Prod.ext (funext fun x => ?_) (Prod.ext m (funext fun w => ?_))⟩
    · show bitsOf ((locksOf L mask tb).tag r u (unbits x.1) (labelBytes x.2.1) (capsuleBytes x.2.2.1) (unbits x.2.2.2)) = _
      have hT' : tb r u = some T := hT
      simp only [locksOf, hT']
      rw [if_pos ⟨label_length _, List.length_ofFn⟩, bits_unbits, bits_unbits, bits_unbits, lab_bytes, capsuleBytes,
        first_ofFn]
    · show bitsOf ((locksOf L mask tb).reject r u (pack12 (List.ofFn fun g => (w g).val))) = _
      have hT' : tb r u = some T := hT
      have e := unpack12_pack12 (List.ofFn fun g => (w g).val) fun x hx => by
        obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
      rw [List.length_ofFn] at e
      simp only [locksOf, hT', e, bits_unbits]
      refine congrArg T.2.2 (funext fun g => ?_)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact g.isLt), List.getElem_ofFn, ZMod.natCast_zmod_val]

/-! ## The hashes as an adversary calls them -/

section
variable [varve_keys.Ext] {L : Locks} (hL : LocksAre L)
include hL
theorem code_tag (run : Dig) (view : Usize) (κ l c M) :
    codeTag run view κ l c M = some (unbits ((tablesOf L run view.val).1 (bitsOf κ, l, c, bitsOf M))) := by
  refine ran_map (spec_mono (hL.1 _ _ _ _ _ _ (label_fits l)) fun t ht => ?_)
  rw [ht, Games.dig_digArr, Games.key_keyArr, Games.key_keyArr, nats_label,
    nats_octets (capsuleBytes c) (by rw [capsuleBytes, List.length_ofFn]; norm_num) (ofFn_lt _)]
  simp only [tablesOf, Locks.eps_bits, unbits_bits]
theorem code_mask (run : Dig) (u : ℕ) (κ t) :
    codeMask κ t = some (unbits ((tablesOf L run u).2.1 (bitsOf κ, bitsOf t))) := by
  refine ran_map (spec_mono (hL.2.1 _ _) fun y hy => ?_)
  rw [hy, Games.key_keyArr, nats_octets _ (by rw [List.length_ofFn]; norm_num) (ofFn_lt _)]
  simp only [tablesOf, Locks.eps_bits, unbits_bits]
theorem code_reject (run : Dig) (view : Usize) (u) :
    codeReject run view u = some (unbits ((tablesOf L run view.val).2.2 u)) := by
  refine ran_map (spec_mono (hL.2.2.1 _ _ _) fun y hy => ?_)
  rw [hy, Games.dig_digArr, nats_octets _ (by rw [pack12_length, List.length_ofFn]; decide) (pack12_lt _)]
  simp only [tablesOf, unbits_bits]
end

/-! ## Honest messages open -/

theorem share_le {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ z, E z → E' z) :
    _root_.Seed.share E ≤ _root_.Seed.share E' := by
  unfold _root_.Seed.share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, h z (Finset.mem_filter.1 hz).2⟩

theorem code_opens [varve_keys.Ext] : CodeOpens := fun L kem hL hK run view up l M P hup => by
  refine le_trans (share_le fun d hd => ?_)
    ((_root_.Seed.timelock_claim Label Capsule kem).2.2 (tablesOf L run view.val) l (bitsOf M))
  intro e
  refine hd (ran_of ?_)
  refine spec_bind (key_at run view _ d.1 ?_ _ _) fun k ⟨k1, k2, k3, k4⟩ => ?_
  · rw [Locks.nats_key, Games.key_keyArr]; rfl
  refine spec_bind (seal_is L kem hL hK k (kem.keyOf d.1 (cbd d.2.1)).1 l M up d.2.2 k3) fun b hb => ?_
  rw [if_neg (by rw [k2]; omega), k1, k2] at hb
  subst hb
  refine spec_mono (open_is hL hK k d.1 _ (_root_.Seed.Keys.cbd_range _) k3 P k4 l _) fun m hm => ?_
  simp only [Option.getD_some] at hm
  generalize hs : sealMsg _ _ _ _ = s at e hm
  have len : (octetsAt (sentBytes s)).val.length = 1632 := by
    rw [octets_length _ (by rw [sent_length]; norm_num), sent_length]
  rw [hm, if_pos len, ← (sent_iff _ len s).1 (nats_octets _ (by rw [sent_length]; norm_num) (sent_lt s)).symm, k1, k2, e,
    Option.map_some, unbits_bits]

/-! ## Outside calls for any KEM -/

theorem digits_inj : ∀ (n a b : ℕ), a < 256 ^ n → b < 256 ^ n → (∀ i < n, a / 256 ^ i % 256 = b / 256 ^ i % 256) → a = b
  | 0, _, _, _, _, _ => by omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (by omega)
    have := digits_inj n (a / 256) (b / 256) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    simp only [pow_zero, Nat.div_one] at h0
    omega
theorem rho_inj : Function.Injective rhoBytes := fun a b h =>
  have e : 2 ^ 256 = 256 ^ 32 := by norm_num
  Fin.ext (digits_inj 32 _ _ (a.isLt.trans_eq e) (b.isLt.trans_eq e) fun i hi => congrFun (List.ofFn_injective h) ⟨i, hi⟩)
theorem packed_inj {s t : _root_.Seed.Keys.Vec} (h : pack12 ((ntts s).map ZMod.val) = pack12 ((ntts t).map ZMod.val)) :
    s = t := by
  have u := fun t : _root_.Seed.Keys.Vec => unpack12_pack12 ((ntts t).map ZMod.val) fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt z
  have a := u s
  have b := u t
  rw [List.length_map, ntts_length] at a b
  rw [h, b] at a
  have c := List.ofFn_injective (List.map_injective_iff.2 (ZMod.val_injective 3329) (Option.some.inj a))
  funext i
  refine Locks.nttOne_inj (funext fun k => ?_)
  have := congrFun c ⟨256 * i.val + k.val, by omega⟩
  simp only [show (256 * i.val + k.val) / 256 = i.val by omega, show (256 * i.val + k.val) % 256 = k.val by omega] at this
  exact this.symm
theorem ek_inj : Function.Injective ekBytes := fun a b h => by
  rw [ekBytes_form, ekBytes_form] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [packed_length, packed_length])
  exact Prod.ext (rho_inj h2) (packed_inj h1)
/-- The expanded key, where the hash of the key is zero. -/
def dkZero (y : Ek × _root_.Seed.Keys.Vec × Key) : List ℕ :=
  pack12 ((ntts y.2.1).map ZMod.val) ++ ekBytes y.1 ++ List.ofFn (fun i : Fin 32 => ((0 : Key) i).val) ++
    List.ofFn fun i => (y.2.2 i).val
theorem dk_inj : Function.Injective dkZero := fun a b h => by
  obtain ⟨h1, h4⟩ := List.append_inj' h (by simp only [List.length_ofFn])
  obtain ⟨h1, -⟩ := List.append_inj' h1 rfl
  obtain ⟨h1, h2⟩ := List.append_inj h1 (by rw [packed_length, packed_length])
  exact Prod.ext (ek_inj h2) (Prod.ext (packed_inj h1) (ofFn_val_inj h4))

variable (kem : Kem Capsule)
noncomputable def encapsOf (e : List ℕ) (m : Key) : List ℕ × Key :=
  let x := kem.encaps (Function.invFun ekBytes e) (bitsOf m)
  (capsuleBytes x.2, unbits x.1)
noncomputable def decapsOf (d c : List ℕ) : Key :=
  let y := Function.invFun dkZero d
  unbits (kem.decaps (y.1, y.2.1) (bitsOf y.2.2) (first 1568 c))

noncomputable abbrev standIn : varve_keys.Ext where
  ext_decapsulate := fun d c => .ok (some ⟨keyArr (decapsOf kem (nats d.val) (nats c.val))⟩)
  hash_weigh := fun _ _ _ _ _ => .fail .panic
  hash_stream := fun _ _ _ _ _ _ => .fail .panic
  hash_draw_key := fun _ _ _ _ _ => .fail .panic
  hash_part := fun _ => .fail .panic
  ext_encapsulate := fun e m => .ok (some (⟨octetsAt (encapsOf kem (nats e.val) (key m)).1⟩,
    ⟨keyArr (encapsOf kem (nats e.val) (key m)).2⟩))
  hash_counted := fun _ _ => .fail .panic
  hash_run := fun _ _ => .fail .panic
  ext_kem_key_valid := fun _ => .ok true
  hash_draw_wide := fun _ _ _ _ _ => .fail .panic
  ext_phase_pair := fun _ => .fail .panic
  hash_draw_values := fun _ _ _ _ _ _ => .fail .panic
  ext_kem_key := fun _ => .fail .panic
  ext_kem_expanded := fun _ => .fail .panic
  ext_lasting_pair := fun _ => .fail .panic
  ext_lasting_key := fun _ => .fail .panic
  ext_phase_key := fun _ => .fail .panic
  ext_sign := fun _ _ _ _ => .fail .panic
  ext_verify := fun _ _ _ _ => .fail .panic
  hash_sid := fun _ _ => .fail .panic
  hash_kem_seed := fun _ => .fail .panic
  hash_own := fun _ => .fail .panic
  hash_process := fun _ _ _ _ => .fail .panic
  hash_post := fun _ _ _ => .fail .panic
  hash_listed := fun _ _ => .fail .panic
  hash_key := fun _ _ _ _ _ => .fail .panic
  hash_pad := fun _ _ _ _ _ _ => .fail .panic
  hash_seed := fun _ _ _ => .fail .panic
  hash_capsules := fun _ => .fail .panic
  hash_leaf := fun _ _ _ => .fail .panic
  hash_node := fun _ _ => .fail .panic
  hash_root := fun _ _ => .fail .panic
  hash_shown := fun _ _ => .fail .panic
  hash_matrix_entry := fun s i j => .ok ⟨wordsAt (List.ofFn (nttOne (kem.Ex (Function.invFun rhoBytes (nats s.val))
    (.ofNat 4 i.val) (.ofNat 4 j.val))))⟩
  hash_batch := fun _ _ _ => .fail .panic
  hash_keys_root := fun _ _ _ => .ok (digArr 0)
  hash_key_leaf := fun _ _ _ => .ok (digArr 0)
  hash_go := fun _ _ => .fail .panic
  hash_read := fun _ => .fail .panic
  hash_tag := fun _ _ _ _ _ _ => .ok (keyArr 0)
  hash_mask := fun _ _ => .ok (keyArr 0)
  hash_reject := fun _ _ _ => .ok (keyArr 0)
  hash_key_hash := fun _ => .ok (keyArr 0)

theorem kem_exists : KemExists := fun kem => by
  refine ⟨standIn kem, ⟨0, 0, 0, 0, 0, 0, fun e m => some (encapsOf kem e m), fun d c => some (decapsOf kem d c),
    fun _ => true⟩,
    ⟨fun _ _ _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr 0), fun _ _ => (spec_ok _).2 (Games.key_keyArr 0),
      fun _ _ _ => (spec_ok _).2 (Games.key_keyArr 0), fun _ => (spec_ok _).2 (Games.key_keyArr 0),
      fun _ _ _ => (spec_ok _).2 (Games.dig_digArr 0), fun _ _ _ => (spec_ok _).2 (Games.dig_digArr 0),
      fun e c => (spec_ok _).2 ?_, fun d c => (spec_ok _).2 ?_, fun _ => (spec_ok _).2 rfl, fun e c x h => ?_⟩,
    fun x m => ?_, fun x s z c => ?_, fun r s hs i j hi hj => (spec_ok _).2 ?_⟩
  · exact congrArg some (Prod.ext (nats_octets _ (List.length_ofFn.trans_le (by norm_num)) (ofFn_lt _)) (Games.key_keyArr _))
  · exact congrArg some (Games.key_keyArr _)
  · obtain rfl := Option.some.inj h
    exact List.length_ofFn
  · simp only [encapsOf, Function.leftInverse_invFun ek_inj x]
  · have e : dkBytes ⟨0, 0, 0, 0, 0, 0, fun e m => some (encapsOf kem e m), fun d c => some (decapsOf kem d c),
        fun _ => true⟩ (ekBytes x) s z = dkZero (x, s, z) := by
      simp only [dkBytes, encoded, dkZero, ntts, List.map_ofFn]; rfl
    rw [e]
    simp only [Option.map_some, decapsOf, Function.leftInverse_invFun dk_inj (x, s, z), bits_unbits, capsuleBytes,
      first_ofFn]
  · rw [hs, Function.leftInverse_invFun rho_inj r]
    have e := wordsAt_val (List.ofFn (nttOne (kem.Ex r (.ofNat 4 i.val) (.ofNat 4 j.val))))
      (List.length_ofFn.trans_le (by norm_num))
    refine ⟨by show (wordsAt _).val.length = _; rw [e, List.length_map, List.length_ofFn], ?_, fun i' j' ei ej => ?_⟩
    · show Reduced (wordsAt _).val
      rw [e]; exact Games.reduced_words _
    · show block (fvs (wordsAt _).val) 0 = _
      rw [e, Games.fvs_words, show Fin.ofNat 4 i.val = i' from Fin.ext (by rw [ei]; exact Nat.mod_eq_of_lt hi),
        show Fin.ofNat 4 j.val = j' from Fin.ext (by rw [ej]; exact Nat.mod_eq_of_lt hj)]
      funext k
      rw [block, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
      exact congrArg _ (Fin.ext (by simp))

theorem small : Small := fun Q R n h r s N h1 h2 h3 h4 h5 h6 => by
  have a1 : (Q : ℝ) * R ≤ 2 ^ 40 := by exact_mod_cast h1
  have a2 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h2
  have a3 : (h : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h3
  have a4 : (r : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h4
  have a5 : (s : ℝ) * N ^ 2 ≤ 2 ^ 46 := by
    have : s * N ^ 2 ≤ 2 ^ 32 * 128 ^ 2 := Nat.mul_le_mul h5 (Nat.pow_le_pow_left h6 2)
    exact_mod_cast this.trans (by norm_num)
  have b : (n + s * N ^ 2 : ℝ) / 2 ^ 256 + 1 / 2 ^ 261 + 2 * (r + 2 * h) / 2 ^ 256 ≤ 2 ^ 67 / 2 ^ 256 := by
    have c : (1 : ℝ) / 2 ^ 261 ≤ 1 / 2 ^ 256 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have d : (n + s * N ^ 2 : ℝ) / 2 ^ 256 + 1 / 2 ^ 256 + 2 * (r + 2 * h) / 2 ^ 256 ≤ 2 ^ 67 / 2 ^ 256 := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  calc _ ≤ (2 : ℝ) ^ 40 * (2 ^ 67 / 2 ^ 256) := mul_le_mul a1 b (by positivity) (by positivity)
    _ = 1 / 2 ^ 149 := by norm_num

end Refine.Seed.LockTop.Proof
