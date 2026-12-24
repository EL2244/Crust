import MoulinProg.OTags2
/-! The shift of the share and the stored share. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem ot_cut {s o n m l : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (hm : m ≤ n) (hl : l = s * m) : Wd s (slice a o l) 0 m f := by
  have e : s * m ≤ s * n := Nat.mul_le_mul_left _ hm
  have h1 := h.1
  have k := (h.sub (k := 0) (m := m) (by omega)).slice (u := o) (l := l) (by omega) (by omega) (by omega)
  rw [show o + s * 0 - o = 0 by omega] at k
  exact k.congr fun i _ => by rw [Nat.zero_add]
theorem shift_spec {d px : Vec} {u : E2E.Vec} (hd : d.size = 2816) (h : W8 px 32 2865 u.sec.p ∧ W4 px 22952 2865 u.sec.q) (bp : Bnd px 256) :
    j_shift.Does O [] [d, px] fun _ out => IsV (out 0) 2816 fun n => ((cenP (u.p.getD n 0) : Int) : Fq) + u.q.getD n 0 := by
  have s1 := h.1.1
  have s2 := h.2.1
  vc_start
  vc_for Fill d d₀ (fun n => (((cenP (u.p.getD n 0) : Int) : Fq) + u.q.getD n 0).val) n
  · exact Fill.start
  · have e1 : Num.le (slice px (32 + 8 * n) 8).toList 0 8 = (u.p.getD n 0).val := (le_slice_zero (by decide)).trans (h.1.2 n (by omega))
    have e2 : Num.le (slice px (22952 + 4 * n) 4).toList 0 4 = (u.q.getD n 0).val := (le_slice_zero (by decide)).trans (h.2.2 n (by omega))
    have v1 := valP_lt (u.p.getD n 0)
    have v2 := valQ_lt (u.q.getD n 0)
    vc_step 3
    vc_call j_add.spec O (p := Fields.q) _ _ Md.q h_j_cen.1 (by show _ < 8380417; omega)
    vc
    refine inv.wr (by omega) ?_
    rw [← val_nat (p := Fields.q) h_j_add.1, h_j_add.2, h_j_cen.2, h_load64.1, h_load32.1, e1, e2, nat_val]
    rfl
  · vc
    exact inv.is sz_d
theorem ot_rows {a : Vec} {o : Nat} {F : Nat → Bytes} (n : Nat) (h : ∀ t, t < n → (F t).length = 64 ∧ Has a (o + 64 * t) (F t)) (hs : o ≤ a.size) :
    ((List.range n).flatMap F).length = 64 * n ∧ Has a o ((List.range n).flatMap F) := by
  induction n with
  | zero => exact ⟨rfl, has_iff.2 ⟨by simpa using hs, fun k hk => by cases hk⟩⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih fun t ht => h t (by omega)
    obtain ⟨j1, j2⟩ := h n (by omega)
    rw [flatMap_range_succ, List.length_append, i1, j1]
    exact ⟨by omega, has_append.2 ⟨i2, by rw [i1]; exact j2⟩⟩
/-- The key in slot t after the places G. -/
noncomputable def otKey (ks : Vec) (i : Place) (G : List Place) (t : Nat) : Bytes :=
  match G.find? fun j => j.val % 128 = t ∧ j ≠ i with | some j => pkAt ks j | none => List.replicate 64 0
theorem otKey_snoc {ks : Vec} {i j : Place} {G : List Place} (hG : (∀ z ∈ G ++ [j], z.val < 128) ∨ ∀ z ∈ G ++ [j], 128 ≤ z.val) (t : Nat) :
    otKey ks i (G ++ [j]) t = if j.val % 128 = t ∧ j ≠ i then pkAt ks j else otKey ks i G t := by
  unfold otKey
  rw [List.find?_append]
  cases e : G.find? fun j => j.val % 128 = t ∧ j ≠ i with
  | none => by_cases c : j.val % 128 = t ∧ j ≠ i <;> simp [c]
  | some z =>
    have m := List.mem_of_find?_eq_some e
    have q : z.val % 128 = t ∧ z ≠ i := by simpa using List.find?_some e
    show pkAt ks z = _
    split
    · next c =>
      have := z.isLt; have := j.isLt
      have : z = j := Fin.ext (by
        rcases hG with g | g
        · have := g z (by simp [m]); have := g j (by simp); omega
        · have := g z (by simp [m]); have := g j (by simp); omega)
      rw [this]
    · rfl
theorem otKey_len {ks : Vec} (hs : ks.size = 75040) (i : Place) (G : List Place) (t : Nat) : (otKey ks i G t).length = 64 := by
  unfold otKey
  split
  · next j _ => have := j.isLt; rw [pkAt, cut, List.length_take, List.length_drop, length_toList']; omega
  · exact List.length_replicate
theorem ot_body {c : Kind} (hk : c ≠ .batch) (z : Sec) (u : E2E.Vec) : body (stored c z u) =
    encZ (tab 2944 fun n => if c = .reshare then z.p n + u.p.getD n 0 else z.p n) ++ encZ (tab 1280 fun n => z.q n +
      if c = .reshare then u.q.getD n 0 else ((cenP (u.p.getD n 0) : Int) : Fq) + u.q.getD n 0) := by
  rw [encZ_P, encZ_Q, E2E.stored]
  cases c with
  | batch => exact absurd rfl hk
  | keygen =>
    rw [if_pos rfl, body]
    dsimp only
    rw [ot_tab_congr (n := 2944) (f := fun n => if Kind.keygen = .reshare then z.p n + u.p.getD n 0 else z.p n) (g := z.p) fun t _ => if_neg (by decide)]
    refine congrArg (fun l => encP (tab 2944 z.p) ++ encQ l) (ot_tab_congr fun t _ => ?_)
    rw [if_neg (by decide), conved, dOf]
  | reshare => simp only [body, if_true, reduceCtorEq, if_false]
theorem ot_kind {R : Par} (hk : R.kind ≠ .batch) : (kindOf R = 3 ↔ R.kind = .reshare) ∧ 2944 ≤ outP R ∧ 1280 ≤ outQ R ∧
    8192 + 8 * outP R = if R.kind = .reshare then 31744 else 44536 := by
  cases e : R.kind with
  | batch => exact absurd e hk
  | keygen =>
    have a : kindOf R = 1 := by rw [kindOf, e]
    have b : outP R = 4543 := by rw [outP, e]
    have c : outQ R = 2865 := by rw [outQ, e]
    rw [if_neg (by decide)]
    exact ⟨⟨fun h => by omega, fun h => by cases h⟩, by omega, by omega, by omega⟩
  | reshare =>
    have a : kindOf R = 3 := by rw [kindOf, e]
    have b : outP R = 2944 := by rw [outP, e]
    have c : outQ R = 1280 := by rw [outQ, e]
    rw [if_pos rfl]
    exact ⟨⟨fun _ => rfl, fun _ => a⟩, by omega, by omega, by omega⟩
theorem ot_room {c : Kind} {px : Vec} {u : E2E.Vec}
    (hu : if c = .reshare then W8 px 32 2960 u.sec.p ∧ W4 px 23712 1312 u.sec.q else W8 px 32 2865 u.sec.p ∧ W4 px 22952 2865 u.sec.q) :
    28960 ≤ px.size ∧ (c = .reshare → 28960 ≤ px.size) := by
  by_cases e : c = .reshare
  · rw [if_pos e] at hu
    have : 23712 + 4 * 1312 ≤ px.size := hu.2.1
    exact ⟨by omega, fun _ => by omega⟩
  · rw [if_neg e] at hu
    have : 22952 + 4 * 2865 ≤ px.size := hu.2.1
    exact ⟨by omega, fun h => absurd h e⟩
/-- G is the set of the n places from position a on, all on one side. -/
theorem file_spec {R : Par} {i : Place} {sx px hd ks : Vec} {z : Sec} {u : E2E.Vec} {a n x : Nat} (h : Params R i hd) (hk : R.kind ≠ .batch)
    (ha : a + n ≤ R.places.length) (hG : (∀ j ∈ span R a n, j.val < 128) ∨ ∀ j ∈ span R a n, 128 ≤ j.val) (hs : OutAt R z sx) (bs : Bnd sx 256)
    (bp : Bnd px 256) (hks : ks.size = 75040 ∧ Bnd ks 256)
    (hu : if R.kind = .reshare then W8 px 32 2960 u.sec.p ∧ W4 px 23712 1312 u.sec.q else W8 px 32 2865 u.sec.p ∧ W4 px 22952 2865 u.sec.q)
    (hx : 55996 ≤ x ∧ x + 25280 ≤ sx.size ∧ sx.size < 2 ^ 40) :
    j_file.Does O [a, n, x] [sx, px, hd, ks] fun _ out => Keeps sx (out 0) x (x + 25280) ∧ Bnd (out 0) 256 ∧
      Has (out 0) x (body (stored R.kind z u) ++ (List.range 128).flatMap fun t =>
        match (span R a n).find? fun j => j.val % 128 = t ∧ j ≠ i with | some j => pkAt ks j | none => List.replicate 64 0) := by
  obtain ⟨s0, rfl⟩ : ∃ s0, s0 = sx := ⟨_, rfl⟩
  obtain ⟨fp, hfp⟩ : ∃ fp : Nat → FP, fp = fun n => if R.kind = .reshare then z.p n + u.p.getD n 0 else z.p n := ⟨_, rfl⟩
  obtain ⟨fq, hfq⟩ : ∃ fq : Nat → Fq, fq = fun n => if R.kind = .reshare then u.q.getD n 0 else
    ((cenP (u.p.getD n 0) : Int) : Fq) + u.q.getD n 0 := ⟨_, rfl⟩
  have eb : body (stored R.kind z u) = encZ (tab 2944 fp) ++ encZ (tab 1280 fun n => z.q n + fq n) := by rw [hfp, hfq]; exact ot_body hk z u
  have k3 : rd hd 1 = 3 ↔ R.kind = .reshare := h.par.1 ▸ (ot_kind hk).1
  have oP := (ot_kind hk).2
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨s1, s2⟩ := hks
  have sh := h.size
  have bh := h.bnd
  have lh := h.places.1
  rw [List.length_map] at lh
  have sp := ot_room hu
  rw [OutAt, if_neg hk] at hs
  vc_start
  vc_call ld_spec O Md.P (n := 2944) (f := z.p) size_zeros (ot_cut hs.1 oP.1 rfl) bs.slice (by decide)
  vc_cut IsV v 2944 fp
  · vc_split
    · have c := k3.1 hc
      have := sp.2 c
      rw [if_pos c] at hu
      vc_call ld_spec O Md.P (n := 2944) (f := u.sec.p) size_zeros (ot_cut hu.1 (by decide) rfl) bp.slice (by decide)
      vc_call vadd_spec O Md.P h_j_ld_0 h_j_ld
      vc
      exact h_j_vadd.congr fun n _ => by rw [hfp]; exact (if_pos c).symm
    · vc
      exact h_j_ld.congr fun n _ => by rw [hfp]; exact (if_neg fun e => hc (k3.2 e)).symm
  vc_call pack_spec O Md.P hcut (by rw [size_slice (by omega)]; decide +kernel) (by decide)
  have f1 := h_j_pack
  have b1 := Pf.bnd_of_bytes f1 (encZ_bytes _)
  have a1 : Has (splice s0 x sx') x (encZ (tab 2944 fp)) := f1 ▸ Has.splice (by omega)
  have n1 : (encZ (tab 2944 fp)).length = 13248 := by rw [← f1, length_toList']; omega
  have wq : Wd 4 (slice s0 (8192 + 8 * outP R) 5120) 0 1280 z.q := ot_cut hs.2 oP.2.1 rfl
  vc_cut IsV (slice v 0 1280) 1280 z.q ∧ IsV (slice d 0 1280) 1280 fq
  · vc_split
    · have c := k3.1 hc
      have := sp.2 c
      rw [if_pos c] at hu
      rw [oP.2.2, if_pos c] at wq
      vc_call ld4_spec O Md.q (n := 1280) (f := z.q) (by rw [size_slice (by omega)])
        (by first | exact wq | (rw [slice_splice_out (by omega)]; exact wq)) (by first | exact bs.slice | exact (bs.splice b1).slice) (by decide)
      have g1 := h_j_ld4
      vc_call ld4_spec O Md.q (n := 1280) (f := u.sec.q) (by rw [size_slice (by omega)]) (ot_cut hu.2 (by decide) rfl) bp.slice (by decide)
      have g2 : IsV d' 1280 fq := h_j_ld4.congr fun n _ => by rw [hfq]; exact (if_pos c).symm
      vc
      refine ⟨?_, ?_⟩ <;> first | assumption | (rw [slice_splice_same (by omega) (by omega)]; assumption)
    · have c : ¬ R.kind = .reshare := fun e => hc (k3.2 e)
      rw [if_neg c] at hu
      rw [oP.2.2, if_neg c] at wq
      vc_call ld4_spec O Md.q (n := 1280) (f := z.q) (by rw [size_slice (by omega)])
        (by first | exact wq | (rw [slice_splice_out (by omega)]; exact wq)) (by first | exact bs.slice | exact (bs.splice b1).slice) (by decide)
      have g1 := h_j_ld4
      vc_call shift_spec O (u := u) (by rw [size_slice (by omega)]) hu bp
      have g2 : IsV d' 2816 fq := h_j_shift.congr fun n _ => by rw [hfq]; exact (if_neg c).symm
      have g3 := g2.size
      vc
      refine ⟨by first | assumption | (rw [slice_splice_same (by omega) (by omega)]; assumption), size_slice (by simp; omega), fun n hn => ?_⟩
      rw [rd_slice_lt hn, Nat.zero_add, rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero]
      exact g2.get (by omega)
  vc_call vadd_spec O Md.q hcut.1 hcut.2
  vc_call pack_spec O Md.q (n := 1280) (f := fun n => z.q n + fq n)
    (by first | exact h_j_vadd | (rw [slice_splice_same h_j_vadd.size (by omega)]; exact h_j_vadd))
    (by rw [size_slice (by omega)]; decide +kernel) (by decide)
  have f2 := h_j_pack
  have b2 := Pf.bnd_of_bytes f2 (encZ_bytes _)
  have n2 : (encZ (tab 1280 fun n => z.q n + fq n)).length = 3840 := by rw [← f2, length_toList']; omega
  have a2 : Has (splice (splice s0 x sx'_0) (x + 13248) sx') x (body (stored R.kind z u)) := by
    rw [eb]
    exact has_append.2 ⟨a1.keep size_splice fun k _ _ => rd_splice_out (by omega), by rw [n1, ← f2]; exact Has.splice (by rw [size_splice]; omega)⟩
  obtain ⟨B, hB⟩ : ∃ B, B = body (stored R.kind z u) := ⟨_, rfl⟩
  have nB : B.length = 17088 := by rw [hB, eb, List.length_append, n1, n2]
  rw [← hB] at a2 ⊢
  vc
  vc_for Keeps s0 sx x (x + 25280) ∧ Bnd sx 256 ∧ Has sx x B ∧ ∀ t, t < 128 → Has sx (x + 17088 + 64 * t) (otKey ks i (span R a k) t)
  · refine ⟨⟨by simp, fun t ht => ?_⟩, ((bs.splice b1).splice b2).splice (Bnd.zeros (by decide)),
      a2.keep size_splice fun k _ _ => rd_splice_out (by omega), fun t ht => has_iff.2 ⟨?_, fun k hk => ?_⟩⟩
    · rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
    · rw [otKey_len s1, size_splice, size_splice, size_splice]; omega
    · rw [otKey_len s1] at hk
      rw [rd_splice_in (by omega) (by omega) (by rw [size_splice, size_splice]; omega), rd_zeros]
      show 0 = (List.replicate 64 0).getD k 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have kl : a + k < R.places.length := by omega
    have ej := h.at kl
    have es : span R a (k + 1) = span R a k ++ [R.places[a + k]] := by
      rw [span, List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem kl]; rfl
    have sub : ∀ t ∈ span R a (k + 1), t ∈ span R a n := fun t ht =>
      List.mem_of_mem_take (i := k + 1) (by rw [span, List.take_take, Nat.min_eq_left (by omega)]; exact ht)
    rw [es] at sub
    have sn := otKey_snoc (ks := ks) (i := i) (j := R.places[a + k]) (G := span R a k)
      (hG.imp (fun g t ht => g t (sub t ht)) fun g t ht => g t (sub t ht))
    clear sub
    rw [← Nat.add_assoc] at ej
    rw [es]
    generalize R.places[a + k] = jj at ej sn ⊢
    have lj := jj.isLt
    have ei := h.par.2.1
    vc_step 1
    vc_split
    · have ne : jj ≠ i := fun e => hc (by rw [hj, ej, ei, e])
      have sk : (slice ks (1312 + 64 * j) 64).size = 64 := size_slice (by omega)
      vc
      refine ⟨⟨by rw [size_splice]; exact i1.1, fun t ht => ?_⟩, i2.splice s2.slice, i3.keep size_splice fun k _ _ => rd_splice_out (by omega),
        fun t ht => ?_⟩
      · rw [rd_splice_out (by omega)]; exact i1.2 t ht
      · rw [sn]
        split
        · next c =>
          have e : (slice ks (1312 + 64 * j) 64).toList = pkAt ks jj := by rw [toList_slice, hj, ej]; rfl
          rw [← e, show t = j % 2 ^ 7 by omega]
          exact Has.splice (by omega)
        · next c => exact (i4 t ht).keep size_splice fun k h1 h2 => rd_splice_out (by
            rw [otKey_len s1] at h2
            have : jj.val % 128 ≠ t := fun e => c ⟨e, ne⟩
            omega)
    · have e : jj = i := Fin.ext (by omega)
      vc
      exact ⟨i1, i2, i3, fun t ht => by rw [sn, if_neg fun c => c.2 e]; exact i4 t ht⟩
  · vc
    exact ⟨inv.1, inv.2.1, has_append.2 ⟨inv.2.2.1, by
      rw [nB]; exact (ot_rows 128 (fun t ht => ⟨otKey_len s1 .., inv.2.2.2 t ht⟩) (by omega)).2⟩⟩
end Threshold.JPf
