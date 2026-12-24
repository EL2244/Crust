import MoulinProg.SStartH
/-! The draw, the ciphertexts of round 1, and the secrets that a start loads. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

open Sb
theorem drawn_spec {o : Ops} (T : Tied O o) (kind : Nat) (nw : Bool) (sec hd ek hedge coins : Vec) (x : Nat) (hs : hd.size = 608)
    (h1 : rd hd 1 = kind ∧ kind < 5) (h2 : rd hd 2 < 256 ∧ rd hd 2 / 128 = nw.toNat) (he : ek.size = 1184 ∧ Bnd ek 256) (hh : hedge.size = 64 ∧ Bnd hedge 256)
    (hc : coins.size = 72 ∧ Bnd coins 256) (bs : Bnd sec 256) (hx : 1256 ≤ x ∧ x + 64 ≤ sec.size ∧ sec.size < 2 ^ 40) :
    j_drawn.Does O [x] [sec, hd, ek, hedge, coins] fun _ out =>
      let per := num (coins.toList.drop 64); let dr := derive o hedge.toList (.draw kind nw per (yAt coins.toList 0))
      (out 0).size = sec.size ∧ Bnd (out 0) 256 ∧ Has (out 0) 1192 (derive o dr (.sv ek.toList per)) ∧
      Has (out 0) x (bytesOf (o.ro (.key dr (.nonce ek.toList per))).y) ∧
      ∀ k, k < 1192 ∨ (1256 ≤ k ∧ k < x) ∨ x + 64 ≤ k → rd (out 0) k = rd sec k := by
  vc_start; vc
  intro per d0
  have bb : ∀ x ∈ coins.toList.drop 64, x < 256 := fun x hx => hc.2.mem (List.mem_of_mem_drop hx)
  have l : (coins.toList.drop 64).length = 8 := by rw [List.length_drop, length_toList']; omega
  have c8 : (slice coins 64 8).toList = Moulin.le 8 per := by
    have := Sb.le_num bb
    rw [l] at this
    rw [toList_slice, List.take_of_length_le (by omega)]; exact this.symm
  have pl : per < 2 ^ 64 := by have := Sb.num_lt bb; rw [l] at this; exact this
  have e1 : dr.toList = d0 := by
    rw [xof_dr, sl3 (by simp), sl2 (by simp), c8, bytesOf_yAt hc.2 (by omega)]
    refine Eq.trans (congrArg (fun z => stream O .cshake z 64) ?_) (Tied.take T (c := .key hedge.toList (.draw kind nw per (yAt coins.toList 0)))
      ⟨octs hh.1 hh.2, h1.2, pl⟩ rfl (n := 64) (by decide))
    simp [input, encKeyed, rd_wr, ← h2.2, le20, drawByte, h1.1]
  have od : Octs 64 d0 := e1 ▸ octs sz_dr bnd_dr
  have e2 : sec'_0.toList = derive o d0 (.sv ek.toList per) := by
    rw [xof_sec'_0, sl3 (by simp), c8, e1]
    refine Eq.trans (congrArg (fun z => stream O .cshake z 64) ?_) (Tied.take T (c := .key d0 (.sv ek.toList per))
      ⟨od, octs he.1 he.2, pl⟩ rfl (n := 64) (by decide))
    simp [input, encKeyed, rd_wr, le20]
  have e3 : sec'.toList = bytesOf (o.ro (.key d0 (.nonce ek.toList per))).y := by
    rw [xof_sec', sl3 (by simp), c8, e1]
    refine Eq.trans (congrArg (fun z => stream O .cshake z 64) ?_) (Tied.y T (c := .key d0 (.nonce ek.toList per)) ⟨od, octs he.1 he.2, pl⟩ rfl)
    simp [input, encKeyed, rd_wr, le20]
  rw [← e2, ← e3]
  refine ⟨by simp, (bs.splice bnd_sec'_0).splice bnd_sec', (Has.splice (a := sec) (by omega)).keep size_splice fun k _ hk => ?_,
    Has.splice (by rw [size_splice]; omega), fun k hk => ?_⟩
  · rw [length_toList'] at hk; exact rd_splice_out (by omega)
  · rw [rd_splice_out (by omega), rd_splice_out (by omega)]
/-- The ciphertexts and secrets of round 1. -/
noncomputable def capsOf (o : Ops) (sv : Bytes) (t : E2E.Head) (nm : Option Y) (i : Place) (eks : Place → Bytes) (G : List Place) :
    List (Place × Bytes × Bytes) :=
  G.map fun j => let x := encI (eks j) (coinsOf (o.ro (.key sv (.coins (t, nm) i j (eks j))))); (j, x.1, bytesOf x.2)
theorem caps_len {o : Ops} {sv t nm i eks G} {x : Place × Bytes × Bytes} (h : x ∈ capsOf o sv t nm i eks G) : x.2.1.length = 1088 ∧ x.2.2.length = 32 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
  exact ⟨Kem.length_cipher _ _, by simp [bytesOf]⟩
theorem caps_spec {o : Ops} (T : Tied O o) {R : Par} {i : Place} (t : E2E.Head) (nm : Option Y) (sv : Bytes) (eks : Place → Bytes)
    (sec msg hd tk ft : Vec) (lo hi x : Nat) (h : Params R i hd) (hs : R.places.Pairwise (· < ·)) (b : Bnd msg 256) (ht : ft.size = 2)
    (ha : rd ft 0 + rd ft 1 ≤ R.places.length ∧ R.places.length ≤ 256) (he : EksAt msg lo hi ((span R (rd ft 0) (rd ft 1)).filter (· ≠ i)) eks)
    (ok : TaskOk t) (hk : tk.toList = encTask t nm) (hv : Has sec 1192 sv ∧ sv.length = 64) (bs : Bnd sec 256)
    (hx : 46376 ≤ x ∧ x + 1088 * 256 ≤ sec.size ∧ sec.size < 2 ^ 40) :
    j_caps.Does O [lo, hi, x] [sec, msg, hd, tk, ft] fun r out =>
      let C := capsOf o sv t nm i eks ((span R (rd ft 0) (rd ft 1)).filter (· ≠ i))
      (out 0).size = sec.size ∧ Bnd (out 0) 256 ∧ r = x + 1088 * C.length ∧ C.length ≤ 256 ∧ Has (out 0) x (C.flatMap (·.2.1)) ∧
      (∀ c ∈ C, Has (out 0) (38184 + 32 * c.1.val) c.2.2) ∧ ∀ k, k < 38184 ∨ (46376 ≤ k ∧ k < x) → rd (out 0) k = rd sec k := by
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
    y = x + 1088 * C.length ∧ C.length ≤ k ∧ Bnd sec 256 ∧ Has sec x (C.flatMap (·.2.1)) ∧ (∀ c ∈ C, Has sec (38184 + 32 * c.1.val) c.2.2) ∧
    (∀ z, z < 38184 ∨ (46376 ≤ z ∧ z < x) → rd sec z = rd sec₀ z) ∧ rd h 0 = 89 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = i.val)
  · exact ⟨rfl, Nat.le_refl _, bs, ⟨by show x + 0 ≤ _; omega, rfl⟩, nofun, fun _ _ => rfl, by simp [rd_wr], by simp [rd_wr], by simp [rd_wr],
      by simp [rd_wr, me]⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, g0, g1, g2, g3⟩ := inv
    have tk' : ∀ c : k < rd ft 1, (span R (rd ft 0) (rd ft 1)).take (k + 1) = (span R (rd ft 0) (rd ft 1)).take k ++ [R.places[rd ft 0 + k]] :=
      fun c => by rw [List.take_succ_eq_append_getElem (by omega)]; simp [span]
    have sv' : (slice sec 1192 64).toList = sv := by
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
          length_flat (n := 1088) fun _ hc => (caps_len hc).1
        vc
        have em : m.toList = bytesOf (coinsOf (o.ro (.key sv (.coins (t, nm) i J (eks J))))) := by
          rw [xof_m, sl3 (by simp [sz_h]), sl2 (by simp [sz_h]), sv', k4, hk, ← take_coins]
          refine Eq.trans (congrArg (fun z => stream O .cshake z 32) ?_) (Tied.take T (c := .key sv (.coins (t, nm) i J (eks J)))
            ⟨sv' ▸ octs (size_slice (by omega)) i3.slice, k4 ▸ octs (size_slice (by omega)) b.slice, ok⟩ rfl (n := 32) (by decide))
          simp [input, encKeyed, rd_wr, le20, g0, g1, g2, g3, sz_h, ej]
        rw [k4, em] at h_kem_enc
        have bc : Bnd c 256 := Pf.bnd_of_bytes h_kem_enc.1 (Kem.cipher_bytes _ _)
        have ba : Bnd a 256 := Pf.bnd_of_bytes h_kem_enc.2 (Kem.key_bytes _ _)
        have ec : capsOf o sv t nm i eks [J] = [(J, c.toList, a.toList)] := by
          rw [h_kem_enc.1, h_kem_enc.2, ← bytesOf_key (Kem.length_key _ _) (Kem.key_bytes _ _)]; rfl
        have ap : ∀ G G', capsOf o sv t nm i eks (G ++ G') = capsOf o sv t nm i eks G ++ capsOf o sv t nm i eks G' := fun _ _ => List.map_append
        have same : ∀ u ∈ capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)), u.1 = J → u.2.2 = a.toList := fun u hu e => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hu
          have e' : z = J := e
          rw [e']
          exact congrArg (fun l => (l.headD (J, [], [])).2.2) ec
        have lens : ∀ u ∈ capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)), u.2.2.length = 32 := fun _ hu => (caps_len hu).2
        rw [tk2, List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil, ap, ec]
        generalize capsOf o sv t nm i eks (((span R (rd ft 0) (rd ft 1)).take k).filter (· ≠ i)) = C at i1 i2 i4 i5 fl same lens ⊢
        have new : Has (splice (splice sec (x + 1088 * C.length) c) (38184 + 32 * j) a) (38184 + 32 * j) a.toList := Has.splice (by rw [size_splice]; omega)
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
theorem load_spec (W : Num → Moulin.Com) (p : Party) (file : Option File) (s : Bytes) (sec priv hd : Vec) (hs : hd.size = 608) (hl : s.length = 1248)
    (hp : priv.toList = s ++ (file.map (fileSec W p)).getD []) (bp : Bnd priv 256) (hf : ∀ y, file = some y → FileOk W p y)
    (bs : Bnd sec 256) (sz : 75048 ≤ sec.size) :
    j_load.Does O [] [sec, priv, hd] fun _ out => (out 0).size = sec.size ∧ Bnd (out 0) 256 ∧ Has (out 0) 0 (s.take 1184) ∧ rd (out 0) 1184 = 1 ∧
      (∀ y, file = some y → (∀ j : Fin 128, j.val < (comAt W p.1).N → j ≠ p.2 → Has (out 0) (1320 + 64 * j.val) (y.pk (oldId j))) ∧
        (rd hd 10 < rd hd 7 → W8 (out 0) 46376 2944 y.share.sec.p ∧ W4 (out 0) 69928 1280 y.share.sec.q)) ∧
      ∀ k, 75048 ≤ k → rd (out 0) k = rd sec k := by
  have lp : priv.size = 1248 + ((file.map (fileSec W p)).getD []).length := by rw [← length_toList', hp, List.length_append, hl]
  have p0 : 1248 ≤ priv.size := by omega
  have all : Has priv 0 (s ++ (file.map (fileSec W p)).getD []) := by
    rw [← hp]; exact ⟨by rw [length_toList']; omega, by rw [cut, List.drop_zero, List.take_length]⟩
  have s0 : Has priv 0 (s.take 1184) := by
    have := (has_append.1 all).1
    rw [← List.take_append_drop 1184 s] at this
    exact (has_append.1 this).1
  have l0 : (s.take 1184).length = 1184 := by rw [List.length_take]; omega
  have z0 : (slice priv 0 1184).size = 1184 := size_slice (by omega)
  have low : ∀ c : Vec, c.size = sec.size → (∀ k, k < 1185 → rd c k = rd (wr (splice sec 0 (slice priv 0 1184)) 1184 1) k) →
      Has c 0 (s.take 1184) ∧ rd c 1184 = 1 := fun c e1 e2 =>
    ⟨has_move s0 (by omega) fun k hk => by
      rw [e2 _ (by omega), rd_wr_ne (by omega), rd_splice_add (by omega) (by omega), rd_slice_lt (by omega)],
     by rw [e2 _ (by omega), rd_wr_same (by rw [size_splice]; omega)]⟩
  have b0 : Bnd (wr (splice sec 0 (slice priv 0 1184)) 1184 1) 256 := (bs.splice bp.slice).wr (by decide)
  cases file with
  | none =>
    have q0 : priv.size = 1248 := lp
    vc_start
    vc_step 2
    vc_split
    · omega
    vc
    obtain ⟨a1, a2⟩ := low _ (by simp) fun _ _ => rfl
    exact ⟨by simp, b0, a1, a2, nofun, fun k hk => by rw [rd_wr_ne (by omega), rd_splice_out (by omega)]⟩
  | some y =>
    have ok := hf y rfl
    have q0 : priv.size = 26528 := by rw [lp]; exact congrArg (1248 + ·) (fileSec_bytes ok).2
    have f0 : Has priv 1248 (encP y.share.p ++ encQ y.share.q ++ (List.finRange 128).flatMap fun j =>
        if j.val < (comAt W p.1).N ∧ j ≠ p.2 then y.pk (oldId j) else List.replicate 64 0) := by
      have := (has_append.1 all).2
      rwa [hl] at this
    have lP : (encP y.share.p).length = 13248 := by rw [length_encP, ok.share.1]; rfl
    have lQ : (encQ y.share.q).length = 3840 := by rw [length_encQ, ok.share.2]; rfl
    rw [has_append, has_append, List.length_append, lP, lQ] at f0
    obtain ⟨⟨fP, fQ⟩, fK⟩ := f0
    have z1 : (slice priv 18336 8192).size = 8192 := size_slice (by omega)
    have keys : ∀ c : Vec, c.size = sec.size → (∀ k, 1320 ≤ k → k < 9512 → rd c k = rd priv (17016 + k)) →
        ∀ j : Fin 128, j.val < (comAt W p.1).N → j ≠ p.2 → Has c (1320 + 64 * j.val) (y.pk (oldId j)) := fun c e1 e2 j j1 j2 => by
      have r := has_rows (n := 64) (fun j _ => by
        show (if j.val < (comAt W p.1).N ∧ j ≠ p.2 then y.pk (oldId j) else List.replicate 64 0).length = 64
        split
        · next c => exact (ok.pk j c.1 c.2).1
        · rfl) fK j.val (by simp)
      rw [show (List.finRange 128)[j.val]'(by simp) = j by simp, if_pos ⟨j1, j2⟩] at r
      have l := (ok.pk j j1 j2).1
      have := j.isLt
      exact has_move r (by omega) fun k hk => by rw [e2 _ (by omega) (by omega)]; exact congrArg (rd priv) (by omega)
    have A : ∀ k, rd (splice (wr (splice sec 0 (slice priv 0 1184)) 1184 1) 1320 (slice priv 18336 8192)) k =
        if 1320 ≤ k ∧ k < 9512 then rd priv (17016 + k) else rd (wr (splice sec 0 (slice priv 0 1184)) 1184 1) k := fun k => by
      split
      · rw [rd_splice_in (by omega) (by omega) (by simp; omega), rd_slice_lt (by omega)]; exact congrArg (rd priv) (by omega)
      · exact rd_splice_out (by omega)
    have b1 := b0.splice (o := 1320) (bp.slice (o := 18336) (n := 8192))
    have zA : (splice (wr (splice sec 0 (slice priv 0 1184)) 1184 1) 1320 (slice priv 18336 8192)).size = sec.size := by simp
    vc_start
    vc_step 2
    vc_split
    rotate_left
    · omega
    vc_step 1
    generalize splice (wr (splice sec 0 (slice priv 0 1184)) 1184 1) 1320 (slice priv 18336 8192) = B at A b1 zA ⊢
    have fin : ∀ c : Vec, c.size = sec.size → Bnd c 256 → (∀ k, k < 46376 ∨ 75048 ≤ k → rd c k = rd B k) →
        (rd hd 10 < rd hd 7 → W8 c 46376 2944 y.share.sec.p ∧ W4 c 69928 1280 y.share.sec.q) →
        c.size = sec.size ∧ Bnd c 256 ∧ Has c 0 (s.take 1184) ∧ rd c 1184 = 1 ∧
        (∀ y', some y = some y' → (∀ j : Fin 128, j.val < (comAt W p.1).N → j ≠ p.2 → Has c (1320 + 64 * j.val) (y'.pk (oldId j))) ∧
          (rd hd 10 < rd hd 7 → W8 c 46376 2944 y'.share.sec.p ∧ W4 c 69928 1280 y'.share.sec.q)) ∧ ∀ k, 75048 ≤ k → rd c k = rd sec k :=
      fun c e1 e2 e3 e4 => by
        obtain ⟨a1, a2⟩ := low c e1 fun k hk => by rw [e3 k (by omega), A, if_neg (by omega)]
        refine ⟨e1, e2, a1, a2, fun y' e => ?_, fun k hk => by rw [e3 k (by omega), A, if_neg (by omega), rd_wr_ne (by omega), rd_splice_out (by omega)]⟩
        cases e
        exact ⟨keys c e1 fun k k1 k2 => by rw [e3 k (by omega), A, if_pos ⟨k1, k2⟩], e4⟩
    vc_split
    · have sP : (slice priv 1248 13248).toList = encZ y.share.p := by rw [encZ_P, ← lP]; exact fP.slice
      vc_call (unpackw_spec O Md.P (a := slice B 46376 23552) (s := slice priv 1248 13248) (n := 2944) (l := y.share.p) (size_slice (by omega)) b1.slice
        (size_slice (by omega)) (Nat.le_of_eq ok.share.1.symm) (sP ▸ List.prefix_refl _) (by decide))
      obtain ⟨u1, u2, u3⟩ := h_j_unpackw
      have w8 : W8 (splice B 46376 sec') 46376 2944 y.share.sec.p := Wd.splice u3 (u := 46376) (by omega)
      have b2 := b1.splice (o := 46376) u2
      have k2 : ∀ k, k < 46376 ∨ 75048 ≤ k → rd (splice B 46376 sec') k = rd B k := fun k hk => rd_splice_out (by omega)
      have z2 : (splice B 46376 sec').size = sec.size := by rw [size_splice]; exact zA
      generalize splice B 46376 sec' = C at w8 b2 k2 z2 ⊢
      vc_for Bnd sec 256 ∧ (∀ n, n < i → Num.le sec.toList (69928 + 4 * n) 4 = (y.share.sec.q n).val) ∧ ∀ k, k < 69928 ∨ 75048 ≤ k → rd sec k = rd C k
      · exact ⟨b2, nofun, fun _ _ => rfl⟩
      · obtain ⟨i1, i2, i3⟩ := inv
        have v := has_q fQ (i := i) (by rw [ok.share.2]; omega)
        vc_call (ld3_spec O (slice priv (14496 + 3 * i) 3) (size_slice (by omega)) bp.slice)
        rw [rd_slice_lt (by decide), rd_slice_lt (by decide), rd_slice_lt (by decide)] at h_j_ld3
        vc
        have ev := h_j_ld3.trans v
        have lt := valQ_lt (y.share.q.getD i 0)
        have r4 : ∀ t, t < 4 → rd sec' t = (y.share.q.getD i 0).val / 256 ^ t % 256 := fun t ht => by
          rw [rd_of_toList h_store32, ← ev, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
        refine ⟨i1.splice (Bnd.of_lt (by decide) fun t ht => by rw [r4 t (by omega)]; exact Nat.mod_lt _ (by decide)), fun n hn => ?_,
          fun k hk => by rw [rd_splice_out (by omega), i3 k hk]⟩
        by_cases c : n = i
        · subst c
          have g : ∀ t, t < 4 → rd (splice sec (69928 + 4 * n) sec') (69928 + 4 * n + t) = (y.share.q.getD n 0).val / 256 ^ t % 256 := fun t ht => by
            rw [rd_splice_add (by omega) (by omega), r4 t ht]
          have g0 : rd (splice sec (69928 + 4 * n) sec') (69928 + 4 * n) = _ := g 0 (by decide)
          rw [le_four, g0, g 1 (by decide), g 2 (by decide), g 3 (by decide)]
          show _ = (y.share.q.getD n 0).val
          omega
        · rw [← i2 n (by omega)]
          exact le_same fun t ht => by rw [getD_toList, getD_toList, rd_splice_out (by omega)]
      · vc
        exact fin _ (by omega) inv.1 (fun k hk => by rw [inv.2.2 k (by omega), k2 k hk]) fun _ =>
          ⟨Wd.keep w8 (by omega) fun k _ hk => inv.2.2 k (by omega), by omega, inv.2.1⟩
    · vc
      exact fin B zA b1 (fun _ _ => rfl) fun c => absurd c hc
theorem make_gives' (coins : Vec) (h : Octs 128 coins.toList) :
    j_makee.Gives O [#[], #[], #[], #[], #[], coins] fun tr => let k := Kem.keyGen (coins.toList.take 64)
      tr = [.reveal (k.1.drop 1152), .reveal k.1, .reply k.1 (secretOf k.2 (coins.toList.drop 64))] := by
  have hs : coins.size = 128 := by have := h.1; rwa [length_toList'] at this
  have hl := h.1
  vc_start
  vc
  · exact absurd rfl hc
  intro k
  have s32 : (slice coins 0 32).toList = (coins.toList.take 64).take 32 := by rw [toList_slice_zero, List.take_take]; rfl
  rw [s32, Kem.rho_take, Kem.ek_take, Kem.secret_take] at h_kem_gen
  obtain ⟨e0, e1, e2⟩ := h_kem_gen
  have eo : (splice (splice (Lang.zeros 1248) 0 os'_0) 1152 (slice coins 32 96)).toList = os'_0.toList ++ (slice coins 32 96).toList := by
    rw [toList_split (n := 1152) (m := 96) (by simp), slice_splice_out (o := 1152) (p := 0) (n := 1152) (.inl (by decide)),
      slice_splice_same sz_os'_0 (by simp), slice_splice_same sz_os' (by simp)]
  have ec : (slice coins 32 96).toList = (coins.toList.take 64).drop 32 ++ coins.toList.drop 64 := by
    have := List.drop_append_of_le_length (l₂ := coins.toList.drop 64) (show 32 ≤ (coins.toList.take 64).length by rw [List.length_take]; omega)
    rw [List.take_append_drop] at this
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop]; omega), this]
  have a1 : k.2.take 1152 = Kem.secret (coins.toList.take 64) := by
    show (Kem.keyGen _).2.take 1152 = _
    rw [Kem.dk_eq, List.append_assoc, List.append_assoc, List.take_left' (Kem.length_secret _)]
  have a2 : k.2.drop 2368 = (coins.toList.take 64).drop 32 := by
    show (Kem.keyGen _).2.drop 2368 = _
    rw [Kem.dk_eq, List.drop_left' (by rw [List.length_append, List.length_append, Kem.length_secret, Kem.length_ek, Kem.length_H])]
  rw [e0, eo, ec, e1, e2, secretOf, a1, a2, ← Kem.ek_rho, List.append_assoc (Kem.secret _)]
  rfl
end Threshold.JPf
