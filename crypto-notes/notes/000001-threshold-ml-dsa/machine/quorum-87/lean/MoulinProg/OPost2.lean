import MoulinProg.OPost1
/-! The step that writes the stored share, and the step that passes the commit point. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem Hdr.resx {R : Par} {i : Place} {ep es mx : Nat} {hd px sx sx' : Vec} (c : Hdr R i ep es mx hd px sx) (h : sx'.size = sx.size) (b : Bnd sx' 256) :
    Hdr R i ep es mx hd px sx' := { c with eng := h ▸ c.eng, bsx := b }
theorem Hdr.repx {R : Par} {i : Place} {ep es mx : Nat} {hd px px' sx : Vec} (c : Hdr R i ep es mx hd px sx) (h : px'.size = px.size) (b : Bnd px' 256) :
    Hdr R i ep es mx hd px' sx := { c with out := h ▸ c.out, bpx := b }
theorem OutAt.stay {R : Par} {i : Place} {ep es mx : Nat} {hd px sx sx' : Vec} {z : Sec} (h : OutAt R z sx) (c : Hdr R i ep es mx hd px sx)
    (s : sx'.size = sx.size) (e : ∀ n, 8192 ≤ n → n < word hd 288 → rd sx' n = rd sx n) : OutAt R z sx' :=
  h.hold c s fun n a b _ => e n a (by have := c.eng; omega)
/-- Outside batches the own entry stands at 0. -/
theorem hold_zero {R : Par} {i : Place} {ep es mx : Nat} {hd px sx : Vec} (c : Hdr R i ep es mx hd px sx) (k : R.kind ≠ .batch) :
    holdAt hd = 0 ∧ holdLen hd = 8192 ∧ (if rd hd 1 % 2 = 0 then 225000 else 40000) = 40000 ∧ word hd 280 = 8192 + 8 * outP R + 4 * outQ R :=
  have f := hold_facts c
  ⟨(f.2.1 k).1, (f.2.1 k).2.1, if_neg (mt f.1.1 k), (f.2.1 k).2.2⟩
theorem wd_part {s : Nat} {a : Vec} {o n : Nat} {f : Nat → Zp p} (h : Wd s a o n f) (k m u l : Nat) (hm : k + m ≤ n) (hu : u = o + s * k)
    (hl : l = s * m) : Wd s (slice a u l) 0 m fun i => f (k + i) := by
  have a1 := (h.sub hm).1
  have := (h.sub hm).slice (u := u) (l := l) (by omega) (by omega) (by omega)
  rwa [← hu, Nat.sub_self] at this
theorem put_has {a b : Vec} {x : Nat} {l : Bytes} (h : b.toList = l) (hx : x + b.size ≤ a.size) : Has (splice a x b) x l := h ▸ Has.splice hx
theorem packed_bnd {b : Vec} {l : List (Zp p)} (h : b.toList = encZ l) : Bnd b 256 := Pf.bnd_of_bytes h (encZ_bytes _)
theorem body_p {l : List FP} : body ⟨l, []⟩ = encZ l := by rw [encZ_P]; exact List.append_nil _
theorem post_nil {a : Vec} : Has a 0 (body .nil) := ⟨Nat.zero_le _, rfl⟩
theorem flat_fin {F : Nat → Bytes} {G : Fin 128 → Bytes} (h : ∀ j : Fin 128, F j.val = G j) :
    (List.range 128).flatMap F = (List.finRange 128).flatMap G := by
  rw [show List.range 128 = (List.finRange 128).map Fin.val from List.ext_getElem (by simp) (by simp), List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext h)
theorem octs_pk {ks : Vec} (h : ks.size = 85672 ∧ Bnd ks 256) (j : Place) : Octs 64 (pkAt ks j) := by
  have := j.isLt
  rw [pkAt, cut, ← toList_slice]
  exact ⟨by rw [length_toList', size_slice (by omega)], fun _ hx => h.2.slice.mem hx⟩
theorem tags_nil {o : Ops} (T : Tied O o) (R : Par) (P : SP) (th : Y) (sx ks hd nm : Vec) (a n x : Nat)
    (h : Params R P.i hd) (ha : a + n ≤ R.places.length) (h256 : n ≤ 256) (hk : ks.size = 85672 ∧ Bnd ks 256) (ht : Has hd 544 (bytesOf th))
    (hn : nm.toList = [8]) (bs : Bnd sx 256) (hx : 8192 ≤ x ∧ x + 8192 ≤ sx.size ∧ sx.size < 2 ^ 40)
    (pk : ∀ j ∈ span R a n, j ≠ P.i → pkAt ks j = P.pk j) :
    j_tags.Does O [a, n, 0, 0, x] [sx, ks, hd, nm] fun r out =>
      let l := tagBytes (mkTags o P th (((span R a n).filter (· ≠ P.i)).map fun j => (Tn.stored, j, E2E.Vec.nil)))
      r = x + l.length ∧ l.length ≤ 8192 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x l ∧ ∀ k, k < x ∨ x + 8192 ≤ k → rd (out 0) k = rd sx k :=
  j_tags.spec O T R P th .stored .nil sx ks hd nm a n x h ha h256 hk ht ⟨hn, trivial⟩ ⟨post_nil, by decide⟩ bs hx pk
theorem plain_nil (t : List (Place × Bytes)) : plain ({}, t) [] = List.replicate 64 0 ++ tagBytes t := plain_ent .nil t

variable {o : Ops} (T : Tied O o) {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {ep es mx : Nat} {px sx res kt hd ks : Vec}
include T
attribute [local irreducible] plain splice slice wr zeros word lenP
/-- say_spec outside batches. -/
theorem say_kg {name : Tn} {v : E2E.Vec} {b s x z np nq : Nat} (kg : P.hd.kind ≠ .batch) (c : Hdr (U.par P.hd) P.i ep es mx hd px sx) (g : Old U P)
    (hk : ks.size = 85672 ∧ Bnd ks 256) (pk : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt ks j = P.pk j) (ht : Has hd 544 (bytesOf th))
    (hn : encTn name = [b] ∧ TnOk name ∧ b < 256) (hl : v.Len (np, nq)) (hs : s ≤ 1) (h1 : s = 1 → np = 0 ∧ nq ≤ 2048)
    (h0 : s = 0 → lenP np + 3 * nq ≤ 8192) (hy : z = word hd 288 + x) (hv : Has sx (z + 64) (body v))
    (hr : res.size = 4 ∧ rd res 0 = x ∧ x ≤ 40000) :
    j_say.Does O [b, np, nq, s, z, 0] [sx, res, hd, ks] fun _ out => (∀ n, word hd 288 + 290000 ≤ n → rd (out 0) n = rd sx n) ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      (∀ n, 8192 ≤ n → n < word hd 288 → rd (out 0) n = rd sx n) ∧
      Said { ent := v } (tagsFor o U P th name fun j => if s = 1 then syms (P.at U).f v j else v)
        (if s = 1 then syms (P.at U).f v P.i else v) x hd (out 0) (out 1) :=
  have z := hold_zero c kg
  (say_spec O T c g hk pk ht hn hl hs (fun e => ⟨by have := h1 e; omega, by have := h1 e; omega, fun _ => h1 e⟩) (fun e => z.2.1 ▸ h0 e) z.1.symm hy hv hr).mono
    fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun n a b => h.2.2.2.1 n b (.inr (by omega)), h.2.2.2.2⟩
theorem write_spec {d : E2E.Vec} {k : Key} (c : Hdr (U.par P.hd) P.i ep es mx hd px sx) (hs : (U.par P.hd).places.Pairwise (· < ·))
    (hw : Writes U W P) (hk : P.hd.kind ≠ .batch) (hks : ks.size = 85672 ∧ Bnd ks 256) (pk : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt ks j = P.pk j)
    (ht : Has hd 544 (bytesOf th)) (ho : OutAt (U.par P.hd) P.out sx)
    (hu : if P.hd.kind = .reshare then W8 px 32 3984 d.sec.p ∧ W4 px 31904 1824 d.sec.q else W8 px 32 3926 d.sec.p ∧ W4 px 31440 3926 d.sec.q)
    (kl : k.t.length = 2048) (hr : res.size = 4 ∧ rd res 0 ≤ 40000) :
    j_write.Does O [] [sx, res, px, hd, ks] fun _ out => Spares hd sx (out 0) ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      Said {} (tagsFor o U P th .stored fun _ => .nil) .nil (rd res 0) hd (out 0) (out 1) ∧
      let y : File := ⟨th, k, stored P.hd.kind P.out d, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩
      FileOk W P.p y ∧ Has (out 0) (word hd 288 + 200000) (fileSec W P.p y) := by
  have e := c.eng
  have sh := c.size
  have bh := c.bnd
  have bs := c.bsx
  have pr := c.par
  have ok := c.ok
  have hz := hold_zero c hk
  have pl : (U.par P.hd).places.length ≤ 256 := pairwise_len hs (lo := 0) fun j _ => ⟨Nat.zero_le _, j.isLt⟩
  have ll : (U.par P.hd).places.length = (U.par P.hd).S.length + (U.par P.hd).N.length := List.length_append
  have k3 : rd hd 1 = 3 ↔ P.hd.kind = .reshare := by
    rw [pr.1, kindOf, show (U.par P.hd).kind = P.hd.kind from rfl]; cases h : P.hd.kind <;> simp_all
  have side : ∀ j ∈ (P.at U).G, if P.hd.kind = .reshare then 128 ≤ j.val else j.val < 128 := fun j hj => by
    split
    · next r => exact (ok.N_ok r).2.2.1 j (by simpa only [SP.at, if_pos r] using hj)
    · next r => exact ok.S_old j (by simpa only [SP.at, if_neg r] using hj)
  have eP : ∀ j : Fin 128, (if P.hd.kind = .reshare then P.pk (oldId j + 128) else P.pk (oldId j)) =
      P.pk (if P.hd.kind = .reshare then newId j else oldId j) := fun j => by
    split
    · exact congrArg _ (Fin.ext (by have := j.isLt; simp only [oldId, newId, Fin.val_add]; show (j.val + 128) % 256 = _; omega))
    · rfl
  have e280 : Num.le (slice hd 280 8).toList 0 8 = word hd 280 := post_word
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  obtain ⟨L, hL⟩ : ∃ L, L = tagsFor o U P th .stored fun _ => .nil := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨r1, r3⟩ := hr
  have sk := hks.1
  vc_start
  vc_step 5
  obtain rfl : w = word hd 288 := by omega
  have eG : span (U.par P.hd) a n = (P.at U).G ∧ a + n ≤ (U.par P.hd).places.length := by
    by_cases r : P.hd.kind = .reshare
    · rw [ha, hn, if_pos (k3.2 r), if_pos (k3.2 r), pr.2.2.2.2.2.2.1, pr.2.2.2.2.2.2.2.1]
      exact ⟨by simp [span, Par.places, SP.at, r], by omega⟩
    · rw [ha, hn, if_neg (mt k3.1 r), if_neg (mt k3.1 r), pr.2.2.2.2.2.2.1]
      exact ⟨by simp [span, Par.places, SP.at, r], by omega⟩
  have z48 : (slice sx (word hd 288 + rd res 0) 64).size = 64 := size_slice (by omega)
  rw [z48]
  vc_call tags_nil O T _ P th _ _ _ _ _ _ _ c.toParams eG.2 (by omega) hks ht (one_list 8) (bs.splice (Bnd.zeros (by decide)))
    (by rw [size_splice]; omega) (by rw [eG.1]; exact pk)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h_j_tags
  rw [eG.1, show mkTags o P th _ = L from hL.symm] at a1 a2 a5
  have tx := Has.append.2 ⟨(post_zeros (a := _) (x := word hd 288 + rd res 0) (n := 64) (by omega)).keep a3 fun k _ h2 => a6 k (by
    rw [List.length_replicate] at h2; omega), by rw [List.length_replicate]; exact a5⟩
  rw [← plain_nil] at tx
  have lt := congrArg List.length (plain_nil L)
  simp only [List.length_append, List.length_replicate] at lt
  rw [size_splice] at a3
  vc_call file_spec O c.toParams hk eG.2 (by
      rw [eG.1]
      by_cases r : P.hd.kind = .reshare
      · exact .inr fun j hj => by simpa only [if_pos r] using side j hj
      · exact .inl fun j hj => by simpa only [if_neg r] using side j hj)
    (ho.stay c a3 fun n _ h2 => (a6 n (by omega)).trans (rd_splice_out (by omega))) a4 c.bpx hks hu (by omega)
  obtain ⟨k1, k2, k3'⟩ := h_j_file
  have s1 := k1.1
  have lf := k3'.1
  rw [eG.1, flat_fin (G := fun j => if j.val < (comAt W P.p.1).N ∧ j ≠ P.p.2 then
      (if P.hd.kind = .reshare then P.pk (oldId j + 128) else P.pk (oldId j)) else List.replicate 64 0) fun j => by
    have w := hw hk j
    have lj := j.isLt
    split
    · next z hz =>
      have m := List.mem_of_find?_eq_some hz
      have q := List.find?_some hz
      rw [decide_eq_true_eq] at q
      have sd := side z m
      have ez : z = if P.hd.kind = .reshare then newId j else oldId j := by
        split <;> rename_i r <;> simp only [r, if_true, if_false] at sd <;> refine Fin.ext ?_ <;> have := z.isLt <;>
          simp only [newId, oldId] <;> omega
      rw [if_pos ⟨w.1.2 (ez ▸ m), fun r => q.2 (ez ▸ w.2.1 r)⟩, eP, ← ez, pk z m q.2]
    · next hz =>
      refine (if_neg fun r => List.find?_eq_none.1 hz _ (w.1.1 r.1) (decide_eq_true ⟨?_, fun z => r.2 (w.2.2 z)⟩)).symm
      split <;> simp only [newId, oldId] <;> omega] at k3'
  vc
  have fr : ∀ {u : Vec} {m : Nat}, m = word hd 280 - 8192 → ∀ k, word hd 288 ≤ k → rd (splice u 8192 (zeros m)) k = rd u k :=
    fun hm k hk => rd_splice_out (by rw [size_zeros]; omega)
  refine ⟨fun n h1 h2 => (rd_splice_out (by rw [size_zeros, size_slice (by omega)]; omega)).trans ((k1.2 n (by omega)).trans
      ((a6 n (by omega)).trans (rd_splice_out (by rw [size_zeros]; omega)))), by rw [size_splice]; omega, k2.splice (Bnd.zeros (by decide)), ⟨?_, ⟨hz.1 ▸ post_nil, Nat.zero_le _⟩,
    ⟨by simp [r1], by simp [rd_wr, r1], ?_, by simp [rd_wr, r1, Vec.nil], by simp [rd_wr, r1, Vec.nil]⟩, ?_⟩,
    ⟨kl, ?_, fun j h1 h2 => ?_⟩, k3'.keep size_splice fun k h1 _ => fr (by rw [size_slice (by omega)]; omega) k (by omega)⟩
  · exact (tx.keep s1 fun k _ h2 => k1.2 k (by omega)).keep size_splice fun k h1 _ => fr (by rw [size_slice (by omega)]; omega) k (by omega)
  · simp [rd_wr, r1]; omega
  · omega
  · unfold E2E.stored; split <;> simp [Vec.Len, tab]
  · have w := hw hk j
    show Octs 64 (if _ then _ else _)
    rw [eP, ← pk _ (w.1.1 h1) fun z => h2 (w.2.2 z)]
    exact octs_pk hks _
end Threshold.JPf
