import MoulinProg.SStartB
import MoulinProg.SActs
/-! The store after round 1. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
theorem le_of_le (n x : Nat) : ∀ m, m ≤ n → Num.le (Moulin.le n x) 0 m = x % 256 ^ m
  | 0, _ => by simp [Num.le, Nat.mod_one]
  | m + 1, h => by
    rw [le_step, le_of_le n x m (by omega), Nat.mod_pow_succ, Nat.zero_add, Nat.mul_comm]
    simp [Moulin.le, tab, List.getD_eq_getElem?_getD, show m < n by omega]
theorem word_of_has {a : Vec} {o x : Nat} (h : Has a o (Moulin.le 8 x)) (hx : x < 2 ^ 64) : word a o = x := by
  have e := le_same (b := a.toList) (c := Moulin.le 8 x) (o := o) (p := 0) (n := 8) fun k hk => by
    rw [getD_toList, (has_iff.1 h).2 k (by rw [length_le]; exact hk), Nat.zero_add]
  rw [word, e, le_of_le 8 x 8 (Nat.le_refl _), Nat.mod_eq_of_lt (by omega)]
theorem word_same {a b : Vec} {o p : Nat} (e : ∀ k, k < 8 → rd b (p + k) = rd a (o + k)) : word b p = word a o :=
  le_same fun k hk => by rw [getD_toList, getD_toList, e k hk]
theorem has_move {a b : Vec} {o p : Nat} {x : Bytes} (h : Has a o x) (hs : p + x.length ≤ b.size) (e : ∀ k, k < x.length → rd b (p + k) = rd a (o + k)) :
    Has b p x := has_iff.2 ⟨hs, fun k hk => (e k hk).trans ((has_iff.1 h).2 k hk)⟩
theorem params_same {R : Par} {i : Place} {a b : Vec} (h : Params R i a) (hl : R.places.length ≤ 256) (hs : b.size = 608) (bb : Bnd b 256)
    (e : ∀ k, 1 ≤ k → k < 272 → rd b k = rd a k) : Params R i b := by
  refine ⟨h.me, hs, bb, ?_, has_move h.places (by simp; omega) fun k hk => e _ (by omega) (by simp at hk; omega)⟩
  rw [e 1 (by omega) (by omega), e 2 (by omega) (by omega), e 3 (by omega) (by omega), e 4 (by omega) (by omega), e 5 (by omega) (by omega),
    e 6 (by omega) (by omega), e 7 (by omega) (by omega), e 8 (by omega) (by omega), e 10 (by omega) (by omega)]
  exact h.par
theorem has_flat_at {β : Type} {a : Vec} {f : β → Bytes} {m : Nat} : ∀ {l : List β} {o : Nat}, (∀ x ∈ l, (f x).length = m) → Has a o (l.flatMap f) →
    ∀ (n : Nat) x, l[n]? = some x → Has a (o + m * n) (f x)
  | [], _, _, _, _, _, e => by simp at e
  | y :: l, o, hl, h, n, x, e => by
    rw [List.flatMap_cons, has_append, hl y (by simp)] at h
    cases n with
    | zero => cases e; exact h.1
    | succ n =>
      have := has_flat_at (fun z hz => hl z (by simp [hz])) h.2 n x (by simpa using e)
      rwa [show o + m + m * n = o + m * (n + 1) by rw [Nat.mul_succ]; omega] at this
theorem has_cut {a : Vec} {o n : Nat} {x : Bytes} (h : Has a o x) (hn : x.length = n) : cut a.toList o n = x := hn ▸ h.2

/-- The arrays that round 1 leaves, by their contents. -/
structure Left (W : Num → Moulin.Com) (U : Setup) (P : SP) (seed : Bytes) (file : Option File) (pub sec hd kt : Vec) : Prop where
  adm : Adm W U P
  fits : room eng U P.hd pub.size sec.size
  params : Params (U.par P.hd) P.i hd
  words : word hd 272 = 292896 + eng.ep (U.par P.hd) ∧ word hd 280 = outEnd (U.par P.hd) ∧
    word hd 288 = word hd 280 + eng.es (U.par P.hd) ∧ word hd 296 = (encTask P.hd P.name).length
  low : rd hd 9 = 1 ∧ rd hd 11 = 0 ∧ rd hd 12 = 0
  head : Has hd 336 (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val])
  nonce : Has hd 416 (bytesOf P.nonce)
  bnd : Bnd pub 256 ∧ Bnd sec 256
  top : rd pub 0 = 1 ∧ (∀ k, k < 8736 → rd pub (1 + k) = rd kt k) ∧ ∀ k, 1 ≤ k → k < 608 → rd pub (8736 + k) = rd hd k
  kt_ok : kt.size = 8736 ∧ ∀ k, P.hd.kh = some k → kt.toList = keyBytes k
  ek : Octs 64 seed ∧ P.dk = (Kem.keyGen seed).2 ∧ Has pub 9344 (Kem.keyGen seed).1 ∧ Has sec 0 (P.dk.take 1536 ++ P.dk.drop 3136)
  task : Has pub 10912 (encTask P.hd P.name)
  zero : (∀ n, 17376 ≤ n → n < 108800 + word hd 272 → rd pub n = 0) ∧ ∀ n, 85672 ≤ n → n < 85672 + word hd 288 → rd sec n = 0
  fresh : P.rid = none ∧ P.cs = none ∧ P.t = .init ∧ P.ω = zeroOm ∧ P.round = 1 ∧ P.phases = [] ∧ P.key = none
  alive : P.dead = false ∧ rd sec 1568 = 1
  sv : Has sec 1576 P.sv ∧ P.sv.length = 64
  cts : P.cts.map (·.1) = keyPlaces (U.par P.hd) P.i ∧ (∀ x ∈ P.cts, x.2.1.length = 1568 ∧ x.2.2.length = 32 ∧ Has sec (38568 + 32 * x.1.val) x.2.2) ∧
    Has pub (108800 + word hd 272 + 64) (P.cts.flatMap (·.2.1))
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i → Has sec (1704 + 64 * j.val) (P.pk j) ∧ (P.pk j).length = 64
  share : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → W8 sec 46760 3968 P.share.sec.p ∧ W4 sec 78504 1792 P.share.sec.q

theorem Left.state {W U P seed file pub sec hd kt} (o : Ops) (h : Left W U P seed file pub sec hd kt) : State eng W U o P pub sec := by
  obtain ⟨f1, f2, f3, f4⟩ := h.fits
  obtain ⟨w1, w2, w3, w4⟩ := h.words
  obtain ⟨t0, t1, t2⟩ := h.top
  have hl := places_le h.adm.sorted
  have sh : (hdOf pub).size = 608 := size_slice (by omega)
  have rh : ∀ k, 1 ≤ k → k < 608 → rd (hdOf pub) k = rd hd k := fun k a b => by rw [hdOf, rd_slice_lt b, t2 k a b]
  have wh : ∀ x, 1 ≤ x → x + 8 ≤ 608 → word (hdOf pub) x = word hd x := fun x a b => word_same fun k hk => rh _ (by omega) (by omega)
  have wp : ∀ x, 1 ≤ x → x + 8 ≤ 608 → word pub (8736 + x) = word hd x := fun x a b =>
    word_same fun k hk => by rw [Nat.add_assoc, t2 _ (by omega) (by omega)]
  have mv : ∀ x b, 1 ≤ x → Has hd x b → Has pub (8736 + x) b := fun x b a c => has_move c (by have := c.1; have := h.params.size; omega)
    fun k hk => by rw [Nat.add_assoc, t2 _ (by omega) (by have := c.1; have := h.params.size; omega)]
  have sp : (pxOf pub).size = pub.size - 108800 := size_slice (by omega)
  have ss : (sxOf sec).size = sec.size - 85672 := size_slice (by omega)
  refine ⟨.inr ⟨⟨h.adm, ⟨by omega, by omega⟩, h.bnd,
    ⟨params_same h.params hl sh h.bnd.1.slice fun k a b => rh k a (by omega), h.adm.ok, ?_, ?_, h.bnd.1.slice, h.bnd.2.slice⟩,
    ⟨h.task, (wp 296 (by omega) (by omega)).trans w4⟩, mv 336 _ (by omega) h.head, mv 416 _ (by omega) h.nonce, fun k hk => ?_⟩,
    .inl ⟨t0, ⟨h.alive, (t2 9 (by omega) (by omega)).trans (h.low.1.trans h.fresh.2.2.2.2.1.symm), h.share⟩,
      ⟨(t2 11 (by omega) (by omega)).trans h.low.2.1, (t2 12 (by omega) (by omega)).trans h.low.2.2, fun n a b => h.zero.1 n a (by omega)⟩,
      h.fresh, ⟨seed, h.ek⟩, h.sv, ⟨h.cts.1, fun n x e => ?_⟩, fun j a b c => ?_, ?_, ?_⟩⟩, .one t0⟩
  · rw [wh 272 (by omega) (by omega), sp]; omega
  · rw [wh 280 (by omega) (by omega), wh 288 (by omega) (by omega), ss]; omega
  · rw [← h.kt_ok.2 k hk]
    exact congrArg Array.toList (slice_eq (by omega) h.kt_ok.1 t1)
  · have m := h.cts.2.1 x (List.mem_of_getElem? e)
    refine ⟨m.1, m.2.1, ?_, m.2.2⟩
    rw [show word pub 9008 = word hd 272 from wp 272 (by omega) (by omega)]
    exact has_flat_at (fun z hz => (h.cts.2.1 z hz).1) h.cts.2.2 n x e
  · obtain ⟨a1, a2⟩ := h.pk j a b c
    have := j.isLt
    exact has_cut ((Has.shift (o := 0) (by omega) (by omega)).2 (by rwa [Nat.zero_add])) a2
  · intro n hn
    rw [show word pub 9008 = word hd 272 from wp 272 (by omega) (by omega)] at hn
    rw [pxOf, rd_slice_lt (by omega)]; exact h.zero.1 _ (by omega) (by omega)
  · intro n hn
    rw [show word pub 9024 = word hd 288 from wp 288 (by omega) (by omega)] at hn
    rw [sxOf, rd_slice_lt (by omega)]; exact h.zero.2 _ (by omega) (by omega)
end Threshold.JPf
