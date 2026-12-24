import MoulinProg.SOutcome
import MoulinProg.SActs
/-! Parts of a store that outlast a step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
variable {a b pub pub' sec sec' hd hd' px px' sx sx' ks ks' kt : Vec} {R : Par} {i : Place} {n : Nat}

theorem rd_px (h : 108800 ≤ pub.size) (n : Nat) : rd (pxOf pub) n = rd pub (108800 + n) := by
  rw [pxOf, rd_slice]; split
  · rfl
  · exact (rd_of_le (by omega)).symm
theorem rd_sx (h : 85672 ≤ sec.size) (n : Nat) : rd (sxOf sec) n = rd sec (85672 + n) := by
  rw [sxOf, rd_slice]; split
  · rfl
  · exact (rd_of_le (by omega)).symm
theorem rd_hd (h : n < 608) : rd (hdOf pub) n = rd pub (8736 + n) := rd_slice_lt h
theorem rd_ks (h : n < 85672) : rd (ksOf sec) n = rd sec n := (rd_slice_lt h).trans (by rw [Nat.zero_add])
theorem size_px (h : 108800 ≤ pub.size) : (pxOf pub).size = pub.size - 108800 := size_slice (by omega)
theorem size_sx (h : 85672 ≤ sec.size) : (sxOf sec).size = sec.size - 85672 := size_slice (by omega)
theorem size_hd (h : 108800 ≤ pub.size) : (hdOf pub).size = 608 := size_slice (by omega)
theorem size_ks (h : 85672 ≤ sec.size) : (ksOf sec).size = 85672 := size_slice (by omega)
theorem word_same {x y : Nat} (h : ∀ k, k < 8 → rd a (x + k) = rd b (y + k)) : word a x = word b y :=
  le_same fun k hk => by rw [getD_toList, getD_toList]; exact h k hk
theorem cut_same {x m : Nat} (hs : a.size = b.size) (h : ∀ k, k < m → rd a (x + k) = rd b (x + k)) : cut a.toList x m = cut b.toList x m := by
  rw [cut, cut, ← toList_slice, ← toList_slice, slice_congr hs h]
theorem has_move {x y : Nat} {z : Bytes} (h : Has a x z) (hs : y + z.length ≤ b.size) (e : ∀ k, k < z.length → rd b (y + k) = rd a (x + k)) :
    Has b y z := has_iff.2 ⟨hs, fun k hk => (e k hk).trans ((has_iff.1 h).2 k hk)⟩
theorem length_bytesOf (y : Y) : (bytesOf y).length = 64 := by simp [bytesOf]
theorem sorted_from (m : Nat) : ∀ (l : List Place) (x : Nat), l.Pairwise (· < ·) → (∀ j ∈ l, x ≤ j.val ∧ j.val < m) → l.length ≤ m - x
  | [], _, _, _ => Nat.zero_le _
  | c :: l, x, h, hm => by
    have a := hm c List.mem_cons_self
    have := sorted_from m l (c.val + 1) h.of_cons fun j hj => ⟨List.rel_of_pairwise_cons h hj, (hm j (List.mem_cons_of_mem _ hj)).2⟩
    rw [List.length_cons]; omega
theorem sorted_le (l : List Place) (m : Nat) (h : l.Pairwise (· < ·)) (hm : ∀ j ∈ l, j.val < m) : l.length ≤ m :=
  sorted_from m l 0 h fun j hj => ⟨Nat.zero_le _, hm j hj⟩

theorem hdr_move {ep es mx : Nat} (h : Hdr R i ep es mx hd px sx) (hs : R.places.Pairwise (· < ·)) (h1 : hd'.size = 608) (h2 : Bnd hd' 256)
    (e : ∀ n, 1 ≤ n → n < 296 → n ≠ 9 → rd hd' n = rd hd n) (h3 : px'.size = px.size) (h4 : sx'.size = sx.size) (h5 : Bnd px' 256)
    (h6 : Bnd sx' 256) : Hdr R i ep es mx hd' px' sx' := by
  have l := sorted_le _ 256 hs fun j _ => j.isLt
  have w : ∀ x, 272 ≤ x → x ≤ 288 → word hd' x = word hd x := fun x _ _ => word_same fun k _ => e _ (by omega) (by omega) (by omega)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := h.par
  refine ⟨⟨h.me, h1, h2, ?_, h.places.keep (h1.trans h.size.symm) fun k a b => e k (by omega) (by simp at b; omega) (by omega)⟩, h.ok, ?_, ?_, h5, h6⟩
  · rw [e 1 (by omega) (by omega) (by omega), e 2 (by omega) (by omega) (by omega), e 3 (by omega) (by omega) (by omega),
      e 4 (by omega) (by omega) (by omega), e 5 (by omega) (by omega) (by omega), e 6 (by omega) (by omega) (by omega),
      e 7 (by omega) (by omega) (by omega), e 8 (by omega) (by omega) (by omega), e 10 (by omega) (by omega) (by omega)]
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
  · rw [w 272 (by omega) (by omega), h3]; exact h.out
  · rw [w 280 (by omega) (by omega), w 288 (by omega) (by omega), h4]; exact h.eng
theorem pk_same (hs : ks'.size = ks.size) (e : ∀ n, 1704 ≤ n → n < 18088 → rd ks' n = rd ks n) (j : Place) : pkAt ks' j = pkAt ks j :=
  cut_same hs fun k _ => e _ (by omega) (by have := j.isLt; omega)
theorem rk_same (hs : ks'.size = ks.size) (e : ∀ n, 18088 ≤ n → n < 34472 → rd ks' n = rd ks n) (j : Place) : rkAt ks' j = rkAt ks j :=
  cut_same hs fun k _ => e _ (by omega) (by have := j.isLt; omega)
theorem keys_move {o : Ops} {rid : Y} {s : Strm} {key : E2E.Vec} (h : Keys o R i rid s key hd ks) (h1 : Has hd' 480 (bytesOf rid))
    (h2 : ks'.size = 85672) (h3 : Bnd ks' 256) (e : ∀ n, 1704 ≤ n → n < 85672 → rd ks' n = rd ks n) : Keys o R i rid s key hd' ks' := by
  have hs := h2.trans h.size.symm
  have a := pk_same hs fun n x y => e n x (by omega)
  have b := rk_same hs fun n x y => e n (by omega) (by omega)
  refine ⟨h2, h3, h1, fun j hj l hl n => ?_, fun j hj l hl n => ?_, fun y j hj z n => ?_, fun x y => ?_⟩
  · rw [b]; exact h.lane j hj l hl n
  · rw [b]; exact h.pad j hj l hl n
  · rw [a]; exact h.late y j hj z n
  · obtain ⟨c, d, f⟩ := h.share x y
    exact ⟨c, Wd.keep (s := 8) d hs fun k _ _ => e k (by omega) (by omega), Wd.keep (s := 4) f hs fun k _ _ => e k (by omega) (by omega)⟩
theorem K_le (ok : R.Ok) (h : R.kind = .batch) : R.K ≤ 32 := by
  have := ok.K_ok h
  omega
theorem post_move {o : Ops} {U : Setup} {P : SP} {rid : Y} {cs : List Common} (h : Post o U P rid cs px sx kt) (ok : (U.par P.hd).Ok)
    (h1 : px'.size = px.size) (h2 : sx'.size = sx.size) (e1 : ∀ n, n < 292896 → rd px' n = rd px n)
    {ep es mx : Nat} {px₀ : Vec} (c : Hdr (U.par P.hd) P.i ep es mx hd px₀ sx)
    (e2 : ∀ n, 8192 ≤ n → n < word hd 280 → rd sx' n = rd sx n) : Post o U P rid cs px' sx' kt := by
  refine ⟨h.cs_eq, h.len, h.own, h.sent, fun x => ?_, fun x => ?_, fun x y z => ?_, fun x y z => ?_, h.key⟩
  · exact (h.out x).hold c h2 fun k a b _ => e2 k a b
  · obtain ⟨pr, k, a, b, c⟩ := h.kept x
    have := K_le ok x
    have tt : (U.par P.hd).T ≤ 80 := nKit_le
    refine ⟨pr, k, a, fun y => ⟨fun t ht => (e1 t (by omega)).trans ((b y).1 t ht), Wd.keep (s := 4) (b y).2 h1 fun k _ _ => e1 k (by omega)⟩, fun y => ?_⟩
    exact absurd (x.symm.trans y) nofun
  · exact ⟨Wd.keep (s := 8) (h.sum x y z).1 h1 fun k _ _ => e1 k (by omega), Wd.keep (s := 4) (h.sum x y z).2 h1 fun k _ _ => e1 k (by omega)⟩
  · exact ⟨Wd.keep (s := 8) (h.seed x y z).1 h1 fun k _ _ => e1 k (by omega), (h.seed x y z).2⟩

/-- Q has the task, the place and the share of P. -/
def Twin (P Q : SP) : Prop := Q.hd = P.hd ∧ Q.i = P.i ∧ Q.p = P.p ∧ Q.name = P.name ∧ Q.nonce = P.nonce ∧ Q.share = P.share
theorem pub_move {W : Num → Com} {U : Setup} {P Q : SP} (h : Pub eng W U P pub sec) (t : Twin P Q) (h1 : pub'.size = pub.size)
    (h2 : sec'.size = sec.size) (h3 : Bnd pub' 256) (h4 : Bnd sec' 256)
    (h5 : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) (hdOf pub') (pxOf pub') (sxOf sec'))
    (h6 : Has pub' 10912 (encTask P.hd P.name)) (e : ∀ n, (9032 ≤ n ∧ n < 9040) ∨ (9072 ≤ n ∧ n < 9216) → rd pub' n = rd pub n)
    (h7 : P.hd.kind ≠ .keygen → ktOf pub' = ktOf pub) : Pub eng W U Q pub' sec' := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := t
  have a := h.adm
  have hh : (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val]).length = 13 := by simp [Moulin.head]
  refine ⟨⟨a.com, t1 ▸ a.ok, by rw [t1, t2]; exact a.me, t1 ▸ a.task, by rw [t1, t2, t3]; exact a.who, t1 ▸ a.sorted, by rw [t1, t4]; exact a.named,
    by rw [t1, t4]; exact a.unnamed, ?_, by rw [t1, t2, t6]; exact a.share, by rw [t1, t3]; exact a.desc⟩, by rw [h1, h2]; exact h.size, ⟨h3, h4⟩, by rw [t1, t2]; exact h5,
    ?_, ?_, ?_, fun k hk => ?_⟩
  · have := a.writes
    unfold Writes SP.at at this ⊢
    rw [t1, t2, t3]; exact this
  · rw [t1, t4]
    exact ⟨h6, (word_same fun k _ => e _ (by omega)).trans h.task.2⟩
  · rw [t3]; exact h.head.keep h1 fun k _ _ => e k (by omega)
  · rw [t5]; exact h.nonce.keep h1 fun k _ b => e k (by rw [length_bytesOf] at b; omega)
  · rw [t1] at hk
    rw [h7 fun c => by rw [(a.unnamed c).2] at hk; cases hk]; exact h.key k hk
end Step
end Threshold.JPf
