import Refine.NilasRoot.Proof.Time
import Refine.Nilas.Proof.Commit
import Refine.NilasRoot.Proof.Plain
/-! # The X.509 writer: strings and certificates, as the model writes them -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas nilas_root Refine.Nilas Classical
local notation "mTlv" => _root_.NilasRoot.X509.tlv
local notation "mHex" => _root_.NilasRoot.X509.hex

set_option maxRecDepth 100000 in
theorem serial_bit (x : Fin 256) : (x &&& 0x3f ||| 0x40) = _root_.NilasRoot.X509.byte (x.val % 64 + 64) := by
  revert x; decide +kernel

theorem HoldsAnchor.last {a : x509.Anchor} {m : _root_.NilasRoot.X509.Anchor} (h : HoldsAnchor a m) :
    m.last = lastArc a.set := by
  obtain ⟨h1, -⟩ := h
  apply Fin.ext
  rw [h1]; cases a.set <;> rfl

@[step] theorem to_be_signed_spec (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m)
    (serial dates subject key more : Slice U8) (hs : 20 ≤ serial.val.length)
    (h : a.name.val.length + dates.val.length + subject.val.length + key.val.length + more.val.length + 64 ≤ Usize.max) :
    x509.to_be_signed a serial dates subject key more ⦃ r => bytes r.val = _root_.NilasRoot.X509.toBeSigned m
      (bytes serial.val) (bytes dates.val) (bytes subject.val) (bytes key.val) (bytes more.val) ∧ r.val.length ≤
      a.name.val.length + dates.val.length + subject.val.length + key.val.length + more.val.length + 64 ⦄ := by
  have := big
  unfold x509.to_be_signed x509.INTEGER x509.SEQUENCE
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  refine ⟨?_, by scalar_tac⟩
  have e : i2.val = ((bytes serial.val).getD 0 0).val % 64 + 64 := by
    have e1 : i1.val = i.val % 64 := by rw [i1_post, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    rw [i2_post, UScalar.val_or, e1, bytes_getD (by omega), ← i_post, Nat.or_comm, Nat.add_comm]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 6) (Nat.mod_lt _ (by norm_num)) 1).symm
  have hd : (bytes serial.val).headD 0 &&& 0x3f ||| 0x40 = byte i2 := by
    rw [serial_bit, byte_eq, e, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
  simp only [_root_.NilasRoot.X509.toBeSigned, hd, ← hA.2.2.2.1, hA.last]
  simp [*, bytes_slice, _root_.NilasRoot.X509.tlv, byte_eq]
  decide

@[step] theorem certificate_spec (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m)
    (s σ : Slice U8) (h : s.val.length + σ.val.length + 64 ≤ Usize.max) :
    x509.certificate a s σ ⦃ c => bytes c.val = mTlv 0x30
      (bytes s.val ++ _root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits (bytes σ.val)) ⦄ := by
  unfold x509.certificate x509.SEQUENCE
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  simp [*, hA.last, byte_eq]
  all_goals rfl

@[step] theorem purpose_spec (arc : U8) : x509.purpose arc ⦃ r => bytes r.val = _root_.NilasRoot.X509.purpose (byte arc) ∧
    r.val.length = 10 ⦄ := by
  have := big
  unfold x509.purpose
  step*
  refine ⟨?_, by scalar_tac⟩
  simp [*, _root_.NilasRoot.X509.purpose, byte_eq]
  all_goals rfl

/-- The Rust state of host_name's loop as the model's. -/
def hostState (good : Bool) (run : I32) (number : Bool) (last : U8) : Bool × ℕ × Bool × Fin 256 :=
  (good, run.val.toNat, number, byte last)

set_option maxHeartbeats 2000000 in
theorem host_name_loop_spec (d : Slice U8) (h : d.val.length ≤ 253) :
    x509.host_name_loop ⟨0#usize, d.len⟩ d true 0#i32 true 46#u8 ⦃ r =>
      (r.1, r.2.1, byte r.2.2) = (fun s : Bool × ℕ × Bool × Fin 256 => (s.1, s.2.2.1, s.2.2.2))
        ((bytes d.val).foldl _root_.NilasRoot.X509.hostStep (true, 0, true, 46)) ⦄ := by
  unfold x509.host_name_loop
  refine index_loop _ (fun k (x : Bool × I32 × Bool × U8) => 0 ≤ x.2.1.val ∧ x.2.1.val ≤ k ∧
      hostState x.1 x.2.1 x.2.2.1 x.2.2.2 = ((bytes d.val).take k).foldl _root_.NilasRoot.X509.hostStep (true, 0, true, 46))
    _ _ _ _ (by simp) ⟨by simp, by simp, by simp [hostState]; decide⟩ ?_ ?_
  · rintro i it it' ⟨good, run, number, last⟩ hi e ⟨r0, r1, hx⟩
    unfold x509.host_name_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < d.val.length := by simpa using hi
    step as ⟨x, hxv⟩
    rw [List.take_add_one, List.foldl_append, ← hx]
    have ebyte : (bytes d.val)[i.val]? = some (byte x) := by rw [List.getElem?_eq_getElem (by simpa using hi')]; simp [bytes, hxv]
    simp only [ebyte, Option.toList_some, List.foldl_cons, List.foldl_nil]
    simp only at r0 r1
    have rle : run.val ≤ 252 := by scalar_tac
    have bval : (byte x).val = x.val := byte_val x
    have blast : (byte last).val = last.val := byte_val last
    have hd : (if x ≥ 48#u8 then ok (decide (x ≤ 57#u8)) else ok false : Result Bool) =
        ok (decide (48 ≤ x.val ∧ x.val ≤ 57)) := by
      split <;> rename_i c <;> simp only [ok.injEq, decide_eq_decide] <;> scalar_tac
    rw [hd, bind_tc_ok]
    have key : ∀ (g : Bool) (r : I32) (n : Bool) (l : U8), 0 ≤ r.val → r.val ≤ i.val + 1 →
        hostState g r n l = _root_.NilasRoot.X509.hostStep (hostState good run number last) (byte x) →
        (ok (cont (it', g, r, n, l)) : Result (ControlFlow (core.ops.range.Range Usize × Bool × I32 × Bool × U8)
          (Bool × Bool × U8))) ⦃ r => ∃ s', r = cont (it', s') ∧ 0 ≤ s'.2.1.val ∧
          s'.2.1.val ≤ (i.val + 1 : ℕ) ∧ hostState s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 =
            _root_.NilasRoot.X509.hostStep (hostState good run number last) (byte x) ⦄ :=
      fun g r n l h0 h1 h2 => (WP.spec_ok _).2 ⟨_, rfl, h0, by simpa using h1, h2⟩
    have e46 : (byte x = 46) ↔ x = 46#u8 := ⟨fun h => UScalar.eq_of_val_eq (by rw [← bval, h]; rfl), fun h => by subst h; rfl⟩
    have x45 : (byte x = 45) ↔ x = 45#u8 := ⟨fun h => UScalar.eq_of_val_eq (by rw [← bval, h]; rfl), fun h => by subst h; rfl⟩
    have lb : (last == 45#u8) = decide (last.val = 45) := by
      rw [beq_eq_decide]; exact decide_eq_decide.2 ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    have blast45 : (byte last = 45) ↔ last.val = 45 := by rw [Fin.ext_iff, blast]; rfl
    by_cases c46 : x = 46#u8
    · rw [if_pos c46]
      have hx46 : byte x = 46 := e46.2 c46
      have step46 : ∀ g : Bool, hostState g 0#i32 true x =
          _root_.NilasRoot.X509.hostStep (hostState good run number last) (byte x) ↔
          g = (good && decide (0 < run.val) && !(last == 45#u8)) := by
        intro g
        simp only [hostState, _root_.NilasRoot.X509.hostStep, hx46, if_true, Prod.mk.injEq]
        rw [lb]
        cases good <;> cases g <;> simp [blast45, Int.lt_toNat]
      cases good
      · exact key _ _ _ _ (by simp) (by scalar_tac) ((step46 _).2 (by simp))
      · simp only [if_true]
        by_cases rp : run > 0#i32
        · rw [if_pos rp]; exact key _ _ _ _ (by simp) (by scalar_tac) ((step46 _).2 (by
            have : 0 < run.val := by scalar_tac
            simp [this, bne]))
        · rw [if_neg rp]; exact key _ _ _ _ (by simp) (by scalar_tac) ((step46 _).2 (by
            have : ¬ 0 < run.val := by scalar_tac
            simp [this]))
    · rw [if_neg c46]
      have hx46 : byte x ≠ 46 := fun h => c46 (e46.1 h)
      repeat' (first | split | simp only [bind_tc_ok])
      all_goals step*
      all_goals repeat' (first | split | simp only [bind_tc_ok])
      all_goals try step*
      all_goals
        constructor
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simp only; omega
        · simp only; omega
        clear key hx ebyte hxv hd
        simp only [hostState, _root_.NilasRoot.X509.hostStep, if_neg hx46]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
      all_goals simp only
      all_goals first
        | (rw [run1_post]; omega)
        | rfl
        | (have hr : run.val ≠ 0 := fun h => ‹¬run = 0#i32› (IScalar.eq_of_val_eq (by simpa using h))
           simp only [show ¬ (run.val).toNat = 0 by omega, if_false])
        | (simp only [show (run.val).toNat = 0 by simp [‹run = 0#i32›], if_true]; simp_all; done)
        | (rw [Bool.eq_iff_iff]
           simp only [decide_eq_true_eq, Fin.le_iff_val_le_val, Fin.ext_iff, bval, Int.lt_toNat,
             Bool.false_eq_true, true_iff, false_iff, Fin.isValue]
           simp_all only [decide_eq_true_eq, Bool.not_eq_true, Bool.false_eq_true, true_and, and_true]
           scalar_tac)
  · rintro it it' ⟨good, run, number, last⟩ e ⟨r0, r1, hx⟩
    unfold x509.host_name_loop.body
    simp only [e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hx
    rw [← hx]; rfl

@[step] theorem host_name_spec (d : Slice U8) (h : d.val.length ≤ 253) :
    x509.host_name d ⦃ b => b = _root_.NilasRoot.X509.hostName (bytes d.val) ⦄ := by
  unfold x509.host_name
  step with host_name_loop_spec d h as ⟨good, number, last, e1, e2, e3⟩
  unfold _root_.NilasRoot.X509.hostName
  simp only [← e1, ← e2, ← e3]
  have b45 : (byte last = 45) ↔ last = 45#u8 := by
    constructor
    · intro h; apply UScalar.eq_of_val_eq; have := congrArg Fin.val h; simpa [byte_val] using this
    · rintro rfl; decide
  have key : (last = 45#u8) ↔ last.val = 45 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
  cases good <;> cases number <;> simp [WP.spec_ok, b45]
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]; exact not_congr key

theorem serial_label : bytes x509.SERIAL.val = label "nilas-root/serial" := by
  unfold label x509.SERIAL
  decide
theorem anchor_label' : bytes x509.ANCHOR.val = label "nilas-root/anchor" := by
  unfold label x509.ANCHOR
  decide
theorem LAST_val : x509.LAST.val = 253402300799 := by unfold x509.LAST; rfl

@[step] theorem plain_string_bytes (k : certificate.Certified) (h : k.terms.note.val.length + 81 + k.pk.val.length ≤ Usize.max) :
    plain.string k ⦃ s => bytes s.val = bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes ∧
      s.val.length = 81 + k.pk.val.length + k.terms.note.val.length ⦄ := by
  have l0 : k.list.val.length = 64 := k.list.property
  unfold plain.string
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  refine ⟨?_, by scalar_tac⟩
  simp [*]

theorem name_length (d : Bytes) (h : d.length ≤ 16) : (_root_.NilasRoot.X509.name d).length = 2 * d.length + 13 := by
  have hh : ∀ d : Bytes, (_root_.NilasRoot.X509.hex d).length = 2 * d.length := by
    intro d
    induction d with
    | nil => rfl
    | cons x d ih =>
      simp only [_root_.NilasRoot.X509.hex, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have short : ∀ (tag : Fin 256) (v : Bytes), v.length < 128 → (mTlv tag v).length = v.length + 2 := by
    intro tag v hv
    simp only [_root_.NilasRoot.X509.tlv, List.length_cons, List.length_append]
    rw [if_neg (by omega), if_neg (by omega)]
    simp; omega
  have l1 := hh d
  have a1 : (mTlv 19 (mHex d)).length = 2 * d.length + 2 := by rw [short _ _ (by omega), l1]
  have a2 : ([6, 3, 85, 4, 46] ++ mTlv 19 (mHex d)).length = 2 * d.length + 7 := by
    rw [List.length_append, a1]; simp; omega
  have a3 : (mTlv 48 ([6, 3, 85, 4, 46] ++ mTlv 19 (mHex d))).length = 2 * d.length + 9 := by
    rw [short _ _ (by omega), a2]
  have a4 : (mTlv 49 (mTlv 48 ([6, 3, 85, 4, 46] ++ mTlv 19 (mHex d)))).length = 2 * d.length + 11 := by
    rw [short _ _ (by omega), a3]
  simp only [_root_.NilasRoot.X509.name]
  rw [short _ _ (by omega), a4]
theorem anchor_name_length {a : x509.Anchor} {m : _root_.NilasRoot.X509.Anchor} (hA : HoldsAnchor a m) :
    a.name.val.length = 45 := by
  have e := congrArg List.length hA.2.2.2.1
  rw [bytes_length] at e
  rw [e, _root_.NilasRoot.X509.Anchor.name, name_length _ (by simp)]
  simp [hA.2.2.1]

section
variable (m : _root_.NilasRoot.X509.Anchor) (U sr list pk : Bytes) (τ : Nilas.Terms)
/-- What the crate's writer forms under the unit `U`: the model's string for no unit, and `stringIn` for one. -/
def written : Option Bytes :=
  if τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ 253402300799 ∧ τ.free.length ≤ 253 ∧
      (τ.free = [] ∨ _root_.NilasRoot.X509.hostName τ.free) ∧ pk.length = 1952 then
    some (_root_.NilasRoot.X509.toBeSigned m sr
      (_root_.NilasRoot.X509.time τ.notBefore ++ _root_.NilasRoot.X509.time τ.notAfter) (mSubject U (list.take 64))
      (_root_.NilasRoot.X509.algorithm 18 ++ _root_.NilasRoot.X509.bits pk)
      (_root_.NilasRoot.X509.extension 19 true [0x30, 0] ++ _root_.NilasRoot.X509.extension 15 true [0x03, 2, 7, 0x80] ++
        _root_.NilasRoot.X509.extension 37 false (mTlv 0x30 (if τ.free = [] then _root_.NilasRoot.X509.purpose 36 else
          _root_.NilasRoot.X509.purpose 1 ++ _root_.NilasRoot.X509.purpose 2)) ++
        _root_.NilasRoot.X509.extension 35 false (mTlv 0x30 (mTlv 0x80 (m.digest.take 20))) ++
        if τ.free = [] then [] else _root_.NilasRoot.X509.extension 17 false (mTlv 0x30 (mTlv 0x82 τ.free))))
  else none
theorem written_none (h : ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ 253402300799 ∧ τ.free.length ≤ 253 ∧
    (τ.free = [] ∨ _root_.NilasRoot.X509.hostName τ.free) ∧ pk.length = 1952)) : written m U sr list pk τ = none := by
  unfold written; exact if_neg h
theorem written_nil : written m [] sr list pk τ = _root_.NilasRoot.X509.string m sr list pk τ := by
  unfold written _root_.NilasRoot.X509.string
  simp only [mSubject_nil, _root_.NilasRoot.X509.lastSecond]
  rfl
theorem written_unit (hU : U ≠ []) (hl : list.length = 64) : written m U sr list pk τ = _root_.NilasRoot.X509.stringIn U m sr list pk τ := by
  unfold written _root_.NilasRoot.X509.stringIn _root_.NilasRoot.X509.string
  rw [List.take_of_length_le hl.le]
  simp only [_root_.NilasRoot.X509.lastSecond]
  split <;> simp [*, mSubject, mPart]
end

set_option maxHeartbeats 4000000 in
theorem write_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (u : Slice U8) (hu : u.val.length ≤ 16)
    (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m) (k : certificate.Certified) :
    @x509.write X u a k ⦃ r => match written m (bytes u.val)
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms ⦄ := by
  have := big
  have hL := LAST_val
  have l0 : k.list.val.length = 64 := k.list.property
  have hd56 : a.digest.val.length = 56 := by
    have e := congrArg List.length hA.2.1
    simp only [bytes, List.length_map] at e
    rw [e, hA.2.2.1]
  have nb : (terms k.terms).notBefore = k.terms.not_before.val := rfl
  have na : (terms k.terms).notAfter = k.terms.not_after.val := rfl
  have fr : (terms k.terms).free = bytes k.terms.note.val := rfl
  have fl : (bytes k.terms.note.val).length = k.terms.note.val.length := by simp [bytes]
  have pl : (bytes k.pk.val).length = k.pk.val.length := by simp [bytes]
  unfold x509.write x509.SEQUENCE x509.BASIC_CONSTRAINTS x509.BIT_STRING x509.KEY_USAGE x509.AUTHORITY_KEY_ID
    x509.ALT_NAME x509.EXTENDED_USAGE
  split
  · rw [written_none _ _ _ _ _ _ (by rw [nb, na]; intro c; scalar_tac)]; exact (WP.spec_ok _).2 rfl
  have c1 : k.terms.not_before.val ≤ k.terms.not_after.val := by scalar_tac
  split
  · rw [written_none _ _ _ _ _ _ (by rw [na]; intro c; scalar_tac)]; exact (WP.spec_ok _).2 rfl
  have c2 : k.terms.not_after.val ≤ 253402300799 := by scalar_tac
  dsimp only
  split
  · rw [written_none _ _ _ _ _ _ (by rw [fr, fl]; intro c; scalar_tac)]; exact (WP.spec_ok _).2 rfl
  have c3 : k.terms.note.val.length ≤ 253 := by scalar_tac
  step as ⟨b, hb⟩
  split
  · have e0 : k.terms.note.val = [] := by simpa [hb] using ‹b = true›
    have f0 : (terms k.terms).free = [] := by rw [fr, e0]; rfl
    step with Refine.Nilas.pk_len_spec as ⟨i2, hi2⟩
    replace hi2 : i2.val = 1952 := by rw [hi2]; rfl
    split
    · rw [written_none _ _ _ _ _ _ (by rw [pl]; intro c; have := c.2.2.2.2; scalar_tac)]; exact (WP.spec_ok _).2 rfl
    have c5 : k.pk.val.length = 1952 := by scalar_tac
    unfold written
    rw [if_pos ⟨by rw [nb, na]; exact c1, by rw [na]; exact c2, by rw [f0]; simp, Or.inl f0, by rw [pl, c5]⟩]
    dsimp only
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    have eb1 : b1 = true := by rw [b1_post]; simp [e0]
    simp only [eb1, ↓reduceIte]
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    have eb2 : b2 = true := by rw [b2_post]; simp [e0]
    simp only [eb2, ↓reduceIte, bind_tc_ok]
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    subst s15_post
    step with g_spec hr _ _ _ (isLabel_array x509.SERIAL (by decide)) as ⟨sr, sl, sb⟩
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; have := anchor_name_length hA; scalar_tac)
    refine ⟨_, rfl, ?_⟩
    have e1 : bytes (x509.SERIAL.to_slice).val = label "nilas-root/serial" := by simpa using serial_label
    have e2 : bytes s19.val = bytes k.list.val := by rw [s19_post]; simp
    have e3 : (bytes k.list.val).take 64 = bytes k.list.val := List.take_of_length_le (by simp [l0])
    rw [v12_post, sb, v10_post, e1, dates_post, v8_post, v9_post, v11_post, e2, info_post, v6_post, v7_post, e3]
    simp only [serial, f0, ↓reduceIte, List.append_nil]
    congr 1
    simp [*, byte_eq]
    rw [bytes_take, hA.2.1]
    rfl
  · have e0 : k.terms.note.val ≠ [] := by simpa [hb] using ‹¬ b = true›
    have f0 : (terms k.terms).free ≠ [] := by rw [fr]; simpa [bytes] using e0
    step with host_name_spec (alloc.vec.Vec.deref k.terms.note) (by simpa [deref_val] using c3) as ⟨hn, ehn⟩
    simp only [deref_val] at ehn
    split
    swap
    · rw [written_none _ _ _ _ _ _ (by
        intro c
        rcases c.2.2.2.1 with c' | c'
        · exact f0 c'
        · rw [fr, ← ehn] at c'; exact ‹¬ hn = true› c')]
      exact (WP.spec_ok _).2 rfl
    have hN : _root_.NilasRoot.X509.hostName (terms k.terms).free = true := by rw [fr, ← ehn]; assumption
    step with Refine.Nilas.pk_len_spec as ⟨i2, hi2⟩
    replace hi2 : i2.val = 1952 := by rw [hi2]; rfl
    split
    · rw [written_none _ _ _ _ _ _ (by rw [pl]; intro c; have := c.2.2.2.2; scalar_tac)]; exact (WP.spec_ok _).2 rfl
    have c5 : k.pk.val.length = 1952 := by scalar_tac
    unfold written
    rw [if_pos ⟨by rw [nb, na]; exact c1, by rw [na]; exact c2, by rw [fr, fl]; exact c3, Or.inr hN, by rw [pl, c5]⟩]
    dsimp only
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    have eb2 : b2 = false := by rw [b2_post]; simpa using e0
    simp only [eb2, Bool.false_eq_true, ↓reduceIte]
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    have eb3 : b3 = false := by rw [b3_post]; simpa using e0
    simp only [eb3, Bool.false_eq_true, ↓reduceIte]
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; scalar_tac)
    subst s16_post
    step with g_spec hr _ _ _ (isLabel_array x509.SERIAL (by decide)) as ⟨sr, sl, sb⟩
    step*
    all_goals try simp only [deref_val] at *
    all_goals try (show _ ≤ _; have := anchor_name_length hA; scalar_tac)
    refine ⟨_, rfl, ?_⟩
    have e1 : bytes (x509.SERIAL.to_slice).val = label "nilas-root/serial" := by simpa using serial_label
    have e2 : bytes s20.val = bytes k.list.val := by rw [s20_post]; simp
    have e3 : (bytes k.list.val).take 64 = bytes k.list.val := List.take_of_length_le (by simp [l0])
    rw [v12_post, sb, v10_post, e1, dates_post, v8_post, v9_post, v11_post, e2, info_post, v6_post, v7_post, e3,
      if_neg f0, if_neg f0, serial]
    congr 1
    simp [*, byte_eq]
    rw [bytes_take, hA.2.1]
    rfl

theorem string_in_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (u : Slice U8) (hu : u.val.length ≤ 16)
    (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m) (k : certificate.Certified) :
    @x509.string_in X u a k ⦃ r => if bytes k.pk.val = bytes a.key.val then r = .Err .Malformed else match written m (bytes u.val)
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms ⦄ := by
  unfold x509.string_in
  dsimp only
  rw [slice_eq, bind_tc_ok, deref_val, deref_val]
  by_cases e : k.pk.val = a.key.val
  · rw [if_pos (decide_eq_true e), WP.spec_ok, if_pos (by rw [e])]
  · rw [if_neg (by simpa using e)]
    refine WP.spec_mono (write_spec hr u hu a m hA k) fun r h => ?_
    rwa [if_neg fun c => e (bytes_inj.1 c)]

theorem x509_string_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (a : x509.Anchor)
    (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m) (k : certificate.Certified) :
    @x509.string X a k ⦃ r => if bytes k.pk.val = bytes a.key.val then r = .Err .Malformed else match _root_.NilasRoot.X509.string m
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms ⦄ := by
  unfold x509.string
  simp only [lift, bind_tc_ok]
  refine WP.spec_mono (string_in_spec hr _ (by simp [Std.Array.empty]) a m hA k) fun r h => ?_
  have e : bytes (Array.to_slice (Std.Array.empty U8)).val = [] := by simp [Std.Array.empty]
  rwa [e, written_nil] at h

theorem unit_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (u : Slice U8) (U : String)
    (hu : bytes u.val = label U) (hl : u.val.length ≤ 16) (hn : u.val ≠ []) (a : x509.Anchor)
    (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m) (k : certificate.Certified) :
    @x509.string_in X u a k ⦃ r => if bytes k.pk.val = bytes a.key.val then r = .Err .Malformed else
      match _root_.NilasRoot.X509.stringIn (label U) m
        (serial O (bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes)) (bytes k.list.val) (bytes k.pk.val)
        (terms k.terms) with
      | some M => ∃ s, r = .Ok s ∧ bytes s.val = M
      | none => r = .Err .Terms ⦄ := by
  refine WP.spec_mono (string_in_spec hr u hl a m hA k) fun r h => ?_
  rwa [hu, written_unit _ _ _ _ _ _ (by rw [← hu]; simpa [bytes] using hn) (by simp [k.list.property])] at h

theorem anchor_new_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (s : mldsa.params.Set) (key : Slice U8) :
    @x509.Anchor.new X s key ⦃ r => match r with
      | .Ok a => a.set = s ∧ a.key.val = key.val ∧ ∃ m, HoldsAnchor a m ∧
          m.digest = first (O.g (label "nilas-root/anchor") (bytes key.val)) 56
      | .Err k => k = .Malformed ∧ key.val.length ≠ pkLen s ⦄ := by
  unfold x509.Anchor.new
  step with Refine.Nilas.pk_len_spec as ⟨n, hn⟩
  split
  · exact (WP.spec_ok _).2 ⟨rfl, by scalar_tac⟩
  have hk : key.val.length = pkLen s := by scalar_tac
  step as ⟨l, hl⟩
  subst hl
  step with g_spec hr _ _ _ (isLabel_array x509.ANCHOR (by decide)) as ⟨d, ld, hd⟩
  step as ⟨v, hv⟩
  step as ⟨e, he⟩
  step as ⟨p, hp, lp⟩
  step with name_spec e p (by simp [he, Std.Array.empty]) (by simp [lp]) as ⟨n, hm, lm⟩
  refine ⟨hv, ⟨lastArc s, bytes d.val⟩, ⟨by cases s <;> rfl, rfl, by simpa using ld, ?_, by rw [← hk, ← hv]⟩, ?_⟩
  · have e0 : bytes e.val = [] := by simp [he, Std.Array.empty]
    rw [hm, e0, mSubject_nil, hp, bytes_slice]; rfl
  · rw [← anchor_label']; simpa using hd

theorem anchor_certificate_spec (a : x509.Anchor) (m : _root_.NilasRoot.X509.Anchor) (hA : HoldsAnchor a m) :
    x509.Anchor.certificate a ⦃ c => bytes c.val = mTlv 0x30 (_root_.NilasRoot.X509.toBeSigned m ((m.digest.drop 20).take 20)
      (_root_.NilasRoot.X509.time 0 ++ _root_.NilasRoot.X509.time _root_.NilasRoot.X509.lastSecond) m.name
      (_root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits (bytes a.key.val))
      (_root_.NilasRoot.X509.extension 19 true (mTlv 0x30 [0x01, 1, 0xff, 0x02, 1, 0]) ++
        _root_.NilasRoot.X509.extension 15 true [0x03, 2, 2, 4] ++
        _root_.NilasRoot.X509.extension 14 false (mTlv 0x04 (m.digest.take 20))) ++
      _root_.NilasRoot.X509.algorithm m.last ++ _root_.NilasRoot.X509.bits []) ⦄ := by
  have := big
  have hL := LAST_val
  have hn := anchor_name_length hA
  have hk : a.key.val.length ≤ 2592 := by rw [hA.2.2.2.2]; cases a.set <;> simp [pkLen]
  have hd : a.digest.val.length = 56 := by rw [← bytes_length, hA.2.1, hA.2.2.1]
  unfold x509.Anchor.certificate x509.BOOLEAN x509.INTEGER x509.SEQUENCE x509.BASIC_CONSTRAINTS x509.BIT_STRING
    x509.KEY_USAGE x509.OCTET_STRING x509.SUBJECT_KEY_ID
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  rw [← hA.2.1, ← hA.2.2.2.1]
  simp [*, byte_eq, bytes_slice, bytes_take, hA.last, Std.Array.empty]
  rfl

theorem kinds (O : Oracles) : Kinds O := by
  intro X hr
  refine ⟨fun ctx s root x hl => WP.spec_mono (check_under_spec hr ctx s root x hl) fun r h => ?_, fun a m k hA => ⟨?_, ?_⟩⟩
  · dsimp only at h ⊢
    split
    · rwa [if_pos ‹_›] at h
    rw [if_neg ‹_›] at h
    rcases e : termsOf (List.drop 2016 (bytes x.val)) with _ | ⟨τ, n⟩ <;> simp only [e] at h ⊢
    · exact h
    · split at h
      · rwa [if_pos ‹_›]
      rw [if_neg ‹_›]
      split at h
      · rw [if_pos ‹_›]; obtain ⟨k, a1, a2, a3, a4, a5, -⟩ := h; exact ⟨k, a1, a2, a3, a4, a5⟩
      · rw [if_neg ‹_›]; exact h
  · unfold x509.flurry_string
    simp only [lift, bind_tc_ok]
    exact unit_spec hr _ "flurry" (by decide) (by simp) (by simp) a m hA k
  · unfold x509.range_keys_string
    simp only [lift, bind_tc_ok]
    exact unit_spec hr _ "range-keys" (by decide) (by simp) (by simp) a m hA k

theorem writes (O : Oracles) : Writes O :=
  ⟨fun _ s key hr => anchor_new_spec hr s key, fun _ a m k hr hA => x509_string_spec hr a m hA k,
    fun a m s σ hA h => certificate_spec a m hA s σ h, anchor_certificate_spec⟩

end Refine.NilasRoot
