import SpongeProg.Rep
import MoulinProg.SStartB
/-! Keys and ciphertexts. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
open Sb
variable [Kit] (O : Oracle)

/-- The ciphertexts and secrets of round 1. -/
noncomputable def capsOf (o : Ops) (sv : Bytes) (t : E2E.Head) (nm : Option Y) (i : Place) (eks : Place → Bytes) (G : List Place) :
    List (Place × Bytes × Bytes) :=
  G.map fun j => let x := encI (eks j) (coinsOf (o.ro (.key sv (.coins (t, nm) i j (eks j))))); (j, x.1, bytesOf x.2)
theorem caps_len {o : Ops} {sv t nm i eks G} {x : Place × Bytes × Bytes} (h : x ∈ capsOf o sv t nm i eks G) : x.2.1.length = 1568 ∧ x.2.2.length = 32 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
  exact ⟨Kem.Ora.length_cipher _ _, by simp [bytesOf]⟩
theorem caps_spec {o : Ops} (T : Tied O o) (hN : Near O) {R : Par} {i : Place} (t : E2E.Head) (nm : Option Y) (sv : Bytes) (eks : Place → Bytes)
    (sec msg hd tk ft : Vec) (lo hi x : Nat) (h : Params R i hd) (hs : R.places.Pairwise (· < ·)) (b : Bnd msg 256) (ht : ft.size = 2)
    (ha : rd ft 0 + rd ft 1 ≤ R.places.length ∧ R.places.length ≤ 256) (he : EksAt msg lo hi ((span R (rd ft 0) (rd ft 1)).filter (· ≠ i)) eks)
    (ok : TaskOk t) (hk : tk.toList = encTask t nm) (hv : Has sec 1576 sv ∧ sv.length = 64) (bs : Bnd sec 256)
    (hx : 46760 ≤ x ∧ x + 1568 * 256 ≤ sec.size ∧ sec.size < 2 ^ 40) :
    j_caps.Does O [lo, hi, x] [sec, msg, hd, tk, ft] fun r out =>
      let C := capsOf o sv t nm i eks ((span R (rd ft 0) (rd ft 1)).filter (· ≠ i))
      (out 0).size = sec.size ∧ Bnd (out 0) 256 ∧ r = x + 1568 * C.length ∧ C.length ≤ 256 ∧ Has (out 0) x (C.flatMap (·.2.1)) ∧
      (∀ c ∈ C, Has (out 0) (38568 + 32 * c.1.val) c.2.2) ∧ ∀ k, k < 38568 ∨ (46760 ≤ k ∧ k < x) → rd (out 0) k = rd sec k := by
  have sh := h.size
  have bh := h.bnd
  have me := h.par.2.1
  have hP := h
  have a1 := ha.1
  have a2 := ha.2
  have l1 := he.1
  have l2 := he.2.1
  have il := i.isLt
  have ls : (span R (rd ft 0) (rd ft 1)).length = rd ft 1 := by rw [span, List.length_take, List.length_drop]; omega
  vc_start
  vc
  vc_for (let C := capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i))
    y = x + 1568 * C.length ∧ C.length ≤ k ∧ Bnd sec 256 ∧ Has sec x (C.flatMap (·.2.1)) ∧ (∀ c ∈ C, Has sec (38568 + 32 * c.1.val) c.2.2) ∧
    (∀ z, z < 38568 ∨ (46760 ≤ z ∧ z < x) → rd sec z = rd sec₀ z) ∧ rd h 0 = 89 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = i.val)
  · exact ⟨rfl, Nat.le_refl _, bs, ⟨by show x + 0 ≤ _; omega, rfl⟩, nofun, fun _ _ => rfl, by simp [rd_wr], by simp [rd_wr], by simp [rd_wr],
      by simp [rd_wr, me]⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, g0, g1, g2, g3⟩ := inv
    have tk' : ∀ c : k < rd ft 1, (span R (rd ft 0) (rd ft 1)).take (k + 1) = (span R (rd ft 0) (rd ft 1)).take k ++ [R.places[rd ft 0 + k]] :=
      fun c => by rw [List.take_succ_eq_append_getElem (by omega)]; simp [span]
    have sv' : (slice sec 1576 64).toList = sv := by
      rw [← hv.2]; exact (hv.1.keep sz_sec fun m _ hm => i6 m (by rw [hv.2] at hm; omega)).slice
    vc_split
    · vc_step 1
      have ej : j = (R.places[rd ft 0 + k]).val := by rw [hj, Nat.add_assoc]; exact hP.at (by omega)
      have jl : j < 256 := ej ▸ Fin.isLt _
      vc_split
      · have ne : R.places[rd ft 0 + k] ≠ i := fun c => hc (by rw [ej, c, me])
        have mm : R.places[rd ft 0 + k] ∈ span R (rd ft 0) (rd ft 1) := List.mem_of_mem_take (i := k + 1) (by rw [tk' hc_0]; simp)
        obtain ⟨k1, k2⟩ := he.2.2 _ (List.mem_filter.2 ⟨mm, by simpa using ne⟩)
        have tk2 := tk' hc_0
        generalize R.places[rd ft 0 + k] = J at ej ne k1 k2 tk2
        rw [← ej] at k2
        vc_call (j_ekat.spec O j lo hi ⟨jl, l1, l2⟩)
        rw [← h_j_ekat] at k2
        have k3 := k2.1
        have k4 := k2.slice
        rw [k1] at k3 k4
        have fl : ((capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i))).flatMap (·.2.1)).length = _ :=
          length_flat (n := 1568) fun _ hc => (caps_len hc).1
        vc
        have em : m.toList = bytesOf (coinsOf (o.ro (.key sv (.coins (t, nm) i J (eks J))))) := by
          rw [xof_m, sl3 (by simp [sz_h]), sl2 (by simp [sz_h]), sv', k4, hk, ← take_coins]
          refine Eq.trans (congrArg (fun z => stream O .cshake z 32) ?_) (Tied.take T (c := .key sv (.coins (t, nm) i J (eks J)))
            ⟨sv' ▸ octs (size_slice (by omega)) i3.slice, k4 ▸ octs (size_slice (by omega)) b.slice, ok⟩ rfl (n := 32) (by decide))
          simp [input, encKeyed, rd_wr, le20, g0, g1, g2, g3, sz_h, ej]
        rw [k4, em, encaps_near hN (k4 ▸ octs (size_slice (by omega)) b.slice) ⟨by simp [bytesOf], Pf.bytesOf_lt _⟩] at h_kem_enc
        have bc : Bnd c 256 := Pf.bnd_of_bytes h_kem_enc.1 (Kem.Ora.cipher_bytes _ _)
        have ba : Bnd a 256 := Pf.bnd_of_bytes h_kem_enc.2 (Kem.Ora.key_bytes _ _)
        have ec : capsOf o sv t nm i eks [J] = [(J, c.toList, a.toList)] := by
          rw [h_kem_enc.1, h_kem_enc.2, ← bytesOf_key (Kem.Ora.length_key _ _) (Kem.Ora.key_bytes _ _)]; rfl
        have ap : ∀ G G', capsOf o sv t nm i eks (G ++ G') = capsOf o sv t nm i eks G ++ capsOf o sv t nm i eks G' := fun _ _ => List.map_append
        have same : ∀ u ∈ capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)), u.1 = J → u.2.2 = a.toList := fun u hu e => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hu
          have e' : z = J := e
          rw [e']
          exact congrArg (fun l => (l.headD (J, [], [])).2.2) ec
        have lens : ∀ u ∈ capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)), u.2.2.length = 32 := fun _ hu => (caps_len hu).2
        rw [tk2, List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil, ap, ec]
        generalize capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)) = C at i1 i2 i4 i5 fl same lens ⊢
        have new : Has (splice (splice sec (x + 1568 * C.length) c) (38568 + 32 * j) a) (38568 + 32 * j) a.toList := Has.splice (by rw [size_splice]; omega)
        subst i1
        dsimp only
        rw [List.flatMap_append, List.length_append, List.flatMap_singleton, List.length_singleton]
        refine ⟨by rw [hy, Nat.mul_add, Nat.mul_one, Nat.add_assoc], Nat.succ_le_succ i2, (i3.splice bc).splice ba, has_append.2 ⟨i4.keep (by simp) fun z z1 z2 => ?_, ?_⟩, fun u hu => ?_, fun z hz => ?_,
          by rw [rd_wr_ne (by decide), g0], by rw [rd_wr_ne (by decide), g1], by rw [rd_wr_ne (by decide), g2], by rw [rd_wr_ne (by decide), g3]⟩
        · rw [rd_splice_out (by omega), rd_splice_out (by omega)]
        · rw [fl]
          exact (Has.splice (a := sec) (b := c) (by omega)).keep size_splice fun z z1 _ => rd_splice_out (by omega)
        · rcases List.mem_append.1 hu with hu | hu
          · by_cases e : u.1 = J
            · rw [same u hu e, e, ← ej]; exact new
            · have d : u.1.val ≠ j := fun c => e (Fin.ext (c.trans ej))
              have ul := u.1.isLt
              have l32 := lens u hu
              exact (i5 u hu).keep (by simp) fun z z1 z2 => by rw [rd_splice_out (by omega), rd_splice_out (by omega)]
          · rw [List.mem_singleton.1 hu, ← ej]; exact new
        · rw [rd_splice_out (by omega), rd_splice_out (by omega), i6 z hz]
      · vc
        have e : R.places[rd ft 0 + k] = i := Fin.ext (by omega)
        rw [tk' hc_0, List.filter_append, e, List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]
        exact ⟨i1, by omega, i3, i4, i5, i6, g0, g1, g2, g3⟩
    · vc
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at i1 i2 i4 i5
      exact ⟨i1, by omega, i3, i4, i5, i6, g0, g1, g2, g3⟩
  · vc
    rw [List.take_of_length_le (by omega)] at inv
    exact ⟨sz_sec, inv.2.2.1, inv.1, inv.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1⟩
theorem make_gives' (coins : Vec) (h : Octs 128 coins.toList) :
    j_makee.Gives O [#[], #[], #[], #[], #[], coins] fun tr => let k := Kem.Ora.keyGen O (coins.toList.take 64)
      tr = [.reveal (k.1.drop 1536), .reveal k.1, .reply k.1 (secretOf k.2 (coins.toList.drop 64))] := by
  have hs : coins.size = 128 := by have := h.1; rwa [length_toList'] at this
  have hl := h.1
  vc_start
  vc
  · exact absurd rfl hc
  intro k
  have s32 : (slice coins 0 32).toList = (coins.toList.take 64).take 32 := by rw [toList_slice_zero, List.take_take]; rfl
  rw [s32, Kem.Ora.rho_take, Kem.Ora.ek_take, Kem.Ora.secret_take] at h_kem_gen
  obtain ⟨e0, e1, e2⟩ := h_kem_gen
  have eo : (splice (splice (Lang.zeros 1632) 0 os'_0) 1536 (slice coins 32 96)).toList = os'_0.toList ++ (slice coins 32 96).toList := by
    rw [toList_split (n := 1536) (m := 96) (by simp), slice_splice_out (o := 1536) (p := 0) (n := 1536) (.inl (by decide)),
      slice_splice_same sz_os'_0 (by simp), slice_splice_same sz_os' (by simp)]
  have ec : (slice coins 32 96).toList = (coins.toList.take 64).drop 32 ++ coins.toList.drop 64 := by
    have := List.drop_append_of_le_length (l₂ := coins.toList.drop 64) (show 32 ≤ (coins.toList.take 64).length by rw [List.length_take]; omega)
    rw [List.take_append_drop] at this
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop]; omega), this]
  have a1 : k.2.take 1536 = Kem.Ora.secret O (coins.toList.take 64) := by
    show (Kem.Ora.keyGen O _).2.take 1536 = _
    rw [Kem.Ora.dk_eq, List.append_assoc, List.append_assoc, List.take_left' (Kem.Ora.length_secret _)]
  have a2 : k.2.drop 3136 = (coins.toList.take 64).drop 32 := by
    show (Kem.Ora.keyGen O _).2.drop 3136 = _
    rw [Kem.Ora.dk_eq, List.drop_left' (by rw [List.length_append, List.length_append, Kem.Ora.length_secret, Kem.Ora.length_ek, Kem.Ora.length_H])]
  rw [e0, eo, ec, e1, e2, secretOf, a1, a2, ← Kem.Ora.ek_rho, List.append_assoc (Kem.Ora.secret O _)]
  rfl
end Threshold.JPf.Ora
