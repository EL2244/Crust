import MoulinProg.STag
import MoulinProg.SPartsA
import MoulinProg.SStepCode
import MoulinProg.LBytes
/-! The receipt of a reply, and the next th. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}

namespace Fm
theorem bit_and {p q : Prop} {_ : Decidable p} {_ : Decidable q} : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem len_ok {v : E2E.Vec} {a b : Nat} (h : v.Len (a, b)) (ha : a < 2 ^ 26) (hb : b < 2 ^ 26) : VecOk v :=
  ⟨by rw [h.1]; show a < _; omega, by rw [h.2]; show b < _; omega⟩
theorem com_ok {p : Plan} {pl : Vec} {y : Got} (hp : IsPlan p pl) (hy : p.Fits y) (rc : List Y) : ComOk { y.1.x.com with aux := [rc] } := by
  obtain ⟨⟨_, e1, e2, _, _, _⟩, ⟨_, _, _, e3⟩, b, _⟩ := hp
  obtain ⟨f1, _, f3, _, f5, _⟩ := hy
  refine ⟨len_ok (e1 ▸ f1) (b _) (b _), fun j => len_ok ((e3 j).1 ▸ (f5 j).1) (b _) (b _), ?_, Nat.le_refl _⟩
  have b4 := b 4
  rw [← e2] at f3
  show WordOk y.1.x.com.word
  generalize y.1.x.com.word = w at f3
  cases w with
  | none => trivial
  | salt s => exact f3.2
  | wrnd w => have := congrArg Prod.snd f3; show w.length < _; simp only at this; omega
  | vals w => have := congrArg Prod.snd f3; show w.length < _; simp only at this; omega
  | draw => exact f3.elim
  | tie => exact f3.elim
theorem priv_ok {p : Plan} {pl : Vec} {y : Got} (hp : IsPlan p pl) (hy : p.Fits y) : PrivOk { y.1.x.prv with ok := fun _ => false } y.1.tags := by
  obtain ⟨⟨_, _, _, e1, e2, e4⟩, ⟨_, _, _, e3⟩, b, _⟩ := hp
  obtain ⟨_, _, _, _, f5, f6, f7, _⟩ := hy
  refine ⟨fun j => ⟨len_ok ((e4 j).1 ▸ (f5 j).2.1) (b _) (b _), len_ok ((e4 j).2 ▸ (f5 j).2.2.1) (b _) (b _),
    len_ok ((e3 j).2.1 ▸ (f5 j).2.2.2.1) (b _) (b _), rfl, ?_⟩, ?_, len_ok (e2 ▸ f7) (b _) (b _)⟩
  · have := (f5 j).2.2.2.2.2
    split at this
    · exact .inr this
    · exact .inl this
  · have := b 5
    show y.1.x.prv.gS.length < _
    omega
theorem length_bytesOf (a : Y) : (bytesOf a).length = 64 := by simp [bytesOf]
theorem cut_flatY : ∀ (l : List Y) (k : Nat) (h : k < l.length), ((flatY l).drop (64 * k)).take 64 = bytesOf l[k]
  | a :: l, 0, _ => by
    rw [flatY, List.flatMap_cons, Nat.mul_zero, List.drop_zero]; exact List.take_left' (length_bytesOf a)
  | a :: l, k + 1, h => by
    rw [flatY, List.flatMap_cons, show 64 * (k + 1) = 64 + 64 * k by omega, ← List.drop_drop, List.drop_left' (length_bytesOf a)]
    exact cut_flatY l k (by simpa using h)
theorem idx_listed {i : Place} {t : E2E.Head} {n : Nat} (h : i ∈ listed U t n) : (listed U t n).idxOf i = (U.par t).places.idxOf i := by
  unfold RO.listed at h ⊢
  split
  · next c => rw [if_pos c] at h; rw [Par.places, List.idxOf_append, if_pos h]
  · rfl
theorem head4 (a n : Nat) : (wr (wr (Lang.zeros 4) 0 a) 3 n).toList = [a, 0, 0, n] :=
  toList_of_rd (by simp) fun i hi => by
    have : i < 4 := by simpa using hi
    rw [rd_wr, rd_wr, rd_zeros]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
theorem has_all {a : Vec} {x : Bytes} (h : Has a 0 x) (e : a.size = x.length) : a.toList = x := by
  rw [← h.slice, slice_all e]
theorem lenP_512 (b : Nat) : lenP (512 * b) = 2304 * b := by unfold lenP; omega
theorem split_at {X H A B : Bytes} {n : Nat} (h : X.take n = H ++ (A ++ B)) (hH : H.length = 8) (hn : 8 + A.length ≤ n) :
    X.take 8 = H ∧ cut X (8 + A.length) (n - (8 + A.length)) = B := by
  constructor
  · have := congrArg (List.take 8) h
    rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left' hH] at this
  · have := congrArg (List.drop (8 + A.length)) h
    rwa [List.drop_take, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hH])] at this
theorem tab_sq (l : List FP) (k m : Nat) (h : m ≤ 512 ∧ k + m ≤ l.length ∧ (m = 512 ∨ k + m = l.length)) :
    tab m (fun t => (l.drop k).getD t 0 * (l.drop k).getD t 0) = ((l.drop k).take 512).map fun x => x * x := by
  apply List.ext_getElem
  · simp [tab]; omega
  · intro t h1 h2
    have : t < m := by simpa [tab] using h1
    simp [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + t < l.length by omega)]
end Fm
open Fm

/-- The tests of receive. -/
def Received (o : Ops) (U : Setup) (P : SP) (y : Got) : Prop :=
  let pl := listed U P.hd P.round
  y.2.2.length = pl.length ∧ y.2.2[pl.idxOf P.i]? = some (o.ro (.key [] (.rcpt (.later { y.1.x.prv with ok := fun _ => false } y.1.tags) y.2.1))).y ∧
    y.2.1 = if P.round = 2 then [] else P.sk
theorem j_receive.spec {o : Ops} (T : Tied O o) {p : Plan} {y : Got} (ks hd inp ix pl : Vec) (h : Params (U.par P.hd) P.i hd) (hp : IsPlan p pl)
    (hl : Located p y inp ix) (hk : ks.size = 75048 ∧ Bnd ks 256) (hi : P.i ∈ listed U P.hd P.round) (hc : p.rc = (listed U P.hd P.round).length)
    (hy : p.key = (if P.round = 2 then 0 else 64) ∧ (P.round ≠ 2 → Has ks 1256 P.sk ∧ P.sk.length = 64)) :
    j_receive.Does O [] [ks, hd, inp, ix] fun r _ => r = bit (Received o U P y) := by
  revert hl
  generalize y = g
  intro hl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hl.cuts
  have s1 := hl.size; have s2 := hl.small; have s3 := hl.bnd; have s4 := h.size; have s5 := h.bnd
  obtain ⟨k1, k2⟩ := hk
  have kk : p.key = 0 ∨ p.key = 64 := by rw [hy.1]; split <;> omega
  have ix10 : rd hd 10 = (listed U P.hd P.round).idxOf P.i := by rw [idx_listed hi]; exact h.par.2.2.2.2.2.2.2.2
  have pos : rd hd 10 < p.rc := by rw [ix10, hc]; exact List.idxOf_lt_length_of_mem hi
  obtain ⟨-, -, -, -, -, -, -, f8, f9⟩ := hl.fits
  have w : Wf (.key [] (.rcpt (.later { g.1.x.prv with ok := fun _ => false } g.1.tags) g.2.1)) := by
    refine ⟨rfl, ?_, priv_ok hp hl.fits⟩
    rcases kk with e | e
    · exact .inl (List.eq_nil_of_length_eq_zero (f8.1.trans e))
    · exact .inr (e ▸ f8)
  have ty := Tied.y T w rfl
  vc_start
  vc
  have en : n = p.key := by omega
  have a1 : (slice inp (rd ix 5) n).toList = g.2.1 := by rw [toList_slice, en]; exact c10
  have a2 : (slice inp (rd ix 4) (rd ix 5 - rd ix 4)).toList = encR g.1.x.prv g.1.tags := by rw [toList_slice]; exact c9
  rw [head4, a1, a2, en, ← f8.1] at xof_y
  have ey : y.toList = bytesOf (o.ro (.key [] (.rcpt (.later { g.1.x.prv with ok := fun _ => false } g.1.tags) g.2.1))).y := xof_y.trans ty
  have lt : rd hd 10 < g.2.2.length := by omega
  have a3 : (slice inp (rd ix 6 + 64 * rd hd 10) 64).toList = bytesOf g.2.2[rd hd 10] := by
    rw [toList_slice, ← List.drop_drop, c11]; exact cut_flatY _ _ lt
  have a4 : (slice ks 1256 n).toList = if P.round = 2 then [] else P.sk := by
    by_cases e : P.round = 2
    · have z : n = 0 := by rw [en, hy.1, if_pos e]
      rw [if_pos e, z, slice_zero]
    · have z : n = P.sk.length := by rw [en, hy.1, if_neg e, (hy.2 e).2]
      rw [if_neg e, z]; exact (hy.2 e).1.slice
  rw [h_same_0, h_same, bit_and]
  refine bit_congr ?_
  unfold Received
  dsimp only
  rw [← ix10, List.getElem?_eq_getElem lt, ← Array.toList_inj, ← Array.toList_inj, ey, a3, a1, a4]
  exact ⟨fun ⟨x, z⟩ => ⟨f9.trans hc, congrArg some (E2E.PF.bytesOf_inj x).symm, z⟩,
    fun ⟨_, x, z⟩ => ⟨by rw [Option.some.inj x], z⟩⟩

theorem rootsq_spec (z s : Vec) (l : List FP) (n : Nat) (e : n = l.length) (hz : z.size = lenP n) (hs : s.toList = encP l) (hn : n < 2 ^ 28) :
    j_rootsq.Does O [n] [z, s] fun _ out => (out 0).toList = encP (l.map fun x => x * x) := by
  subst e
  have ss : s.size = lenP l.length := by rw [size_of_toList hs, length_encP]
  have hS : Has s 0 (encZ l) := by rw [encZ_P, ← hs]; exact ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  vc_start
  vc
  vc_for Has z 0 (encP ((l.take (512 * b)).map fun x => x * x))
  · exact ⟨Nat.zero_le _, rfl⟩
  · vc_step 1
    vc_cut m ≤ 512 ∧ 512 * b + m ≤ l.length ∧ (m = 512 ∨ 512 * b + m = l.length)
    · vc
      all_goals omega
    · have ch := Has.chunk (k := 512 * b) (m := m) hS (by omega) hcut.2.1
      rw [lenZ_P, lenZ_P, lenP_512, Nat.zero_add] at ch
      have c1 := ch.1
      have m1 := hcut.1
      vc_call j_lenp.spec O _ (by omega)
      subst h_j_lenp
      vc_call unpack_spec O Md.P (l := l.drop (512 * b)) (n := m) (size_slice (by omega)) (by rw [lenZ_P]; exact size_slice c1)
        (by rw [List.length_drop]; omega) ch.2 (by omega)
      have U1 := h_j_unpack
      have U2 := U1.size
      vc_for ∀ k, k < m → rd t k = (if k < i then (l.drop (512 * b)).getD k 0 * (l.drop (512 * b)).getD k 0 else (l.drop (512 * b)).getD k 0 : FP).val
      · intro k hk
        rw [if_neg (by omega), rd_splice_in (by omega) (by omega) (by omega)]
        exact U1.get hk
      · have ti := inv i hi_i
        rw [if_neg (by omega)] at ti
        have tb : rd t i < Fields.P := by rw [ti]; exact val_lt _
        vc_call j_mul.spec O (p := Fields.P) _ _ Md.P tb tb
        have r1 : j_mul_r < 16291530649 := h_j_mul.1
        vc
        intro k hk
        rw [rd_wr]
        split
        · next c =>
          rw [c.1, if_pos (by omega), ← val_nat h_j_mul.1, h_j_mul.2, ti, nat_val]
        · next c =>
          rw [inv k hk]
          by_cases d : k < i
          · rw [if_pos d, if_pos (by omega)]
          · rw [if_neg d, if_neg (by omega)]
      · vc_call j_lenp.spec O _ (by omega)
        subst h_j_lenp
        have V : IsV (slice t 0 m) m fun k => ((l.drop (512 * b)).getD k 0 * (l.drop (512 * b)).getD k 0 : FP) :=
          ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add, inv k hk, if_pos hk]⟩
        vc_call pack_spec O Md.P V (by rw [lenZ_P]; exact size_slice (by omega)) (by omega)
        vc
        rw [tab_sq l _ m hcut, encZ_P] at h_j_pack
        have lk : ((l.take (512 * b)).map fun x => x * x).length = 512 * b := by rw [List.length_map, List.length_take]; omega
        rw [show 512 * (b + 1) = 512 * b + 512 by omega, List.take_add, List.map_append, ← encZ_P, encZ_append (by omega), encZ_P, encZ_P,
          Has.append, length_encP, lk, lenP_512, Nat.zero_add, ← h_j_pack]
        refine ⟨inv_0.keep size_splice fun k _ hk => rd_splice_out (.inl ?_), Has.splice (by omega)⟩
        rwa [length_encP, lk, lenP_512, Nat.zero_add] at hk
  · vc
    rw [List.take_of_length_le (by omega)] at inv
    exact has_all inv (by rw [length_encP, List.length_map]; omega)

/-- Only th changes in hd. -/
theorem j_nextth.spec {o : Ops} (T : Tied O o) {p : Plan} {y : Got} (t : Y) (hd room th inp ix pl : Vec) (hh : hd.size = 608 ∧ Bnd hd 256)
    (ht : th.toList = bytesOf t) (hp : IsPlan p pl) (hl : Located p y inp ix) (hr : Bnd room 256 ∧ (p.roots = true → lenP p.sum.1 ≤ room.size)) :
    j_nextth.Does O [] [hd, room, th, inp, ix, pl] fun _ out => (out 0).size = 608 ∧ Bnd (out 0) 256 ∧
      Has (out 0) 544 (bytesOf (pubH o (.view t { y.1.x.com with aux := [y.2.2] }))) ∧ (∀ n, n < 544 → rd (out 0) n = rd hd n) ∧
      (out 1).size = room.size ∧ Bnd (out 1) 256 := by
  revert hl
  intro hL
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hL.cuts
  have s1 := hL.size; have s2 := hL.small; have s3 := hL.bnd
  have p1 := hp.1.1; have p2 := hp.2.2.1; have p3 := p2 0; have p4 := hp.2.1.1
  have p5 : rd pl 0 = p.sum.1 := congrArg Prod.fst hp.1.2.1
  have f1 : y.1.x.com.sum.p.length = p.sum.1 := hL.fits.1.1
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨r1, r2⟩ := hr
  have w := com_ok hp hL.fits y.2.2
  obtain ⟨L, e1, e2, e3, e4, e5⟩ : ∃ L : List FP, rd pl 2 * rd pl 0 = L.length ∧ rd pl 2 * lenP (rd pl 0) = lenP L.length ∧
      lenP L.length ≤ room.size ∧ 8 + lenP L.length ≤ rd ix 4 ∧ (slice inp 8 (lenP L.length)).toList = encP L ∧
      inp.toList.take 8 ++ encP (L.map fun x => x * x) ++ cut inp.toList (8 + lenP L.length) (rd ix 4 - (8 + lenP L.length)) =
        encC { y.1.x.com with aux := [y.2.2] } := by
    by_cases c : p.roots = true
    · have l1 : (y.1.x.com.sum.p.map LK.lowRoot).length = p.sum.1 := by rw [List.length_map, f1]
      have hs := hL.sum.1
      rw [if_pos c] at c8 hs
      rw [c5] at hs
      have sq : ((y.1.x.com.sum.p.map LK.lowRoot).map fun x => x * x) = y.1.x.com.sum.p := by
        rw [List.map_map]
        exact (List.map_congr_left fun a ha => (LK.lowRoot_spec (hL.fits.2.1 c a ha)).1).trans (List.map_id _)
      have sp := split_at (H := Moulin.le 4 y.1.x.com.sum.p.length ++ Moulin.le 4 y.1.x.com.sum.q.length) (A := encP (y.1.x.com.sum.p.map LK.lowRoot))
        (B := encQ y.1.x.com.sum.q ++ encE y.1.x.com.ents ++ encW y.1.x.com.word) (c8.trans (by simp only [encC, Moulin.encV, body, List.length_map, List.append_assoc]))
        (by rw [List.length_append, length_le, length_le]) (by rw [length_encP, l1]; exact c6)
      rw [length_encP] at sp
      refine ⟨_, by rw [p4, bit_pos c, l1]; omega, by rw [p4, bit_pos c, l1, p5]; omega, by rw [l1]; exact r2 c, by rw [l1]; exact c6,
        by rw [← length_encP]; exact hs.slice, ?_⟩
      rw [sp.1, sp.2, sq]
      simp only [encC, Moulin.encV, body, List.append_assoc]
    · rw [if_neg c] at c8
      have sp := split_at (H := Moulin.le 4 y.1.x.com.sum.p.length ++ Moulin.le 4 y.1.x.com.sum.q.length) (A := [])
        (B := body y.1.x.com.sum ++ encE y.1.x.com.ents ++ encW y.1.x.com.word) (c8.trans (by simp only [encC, Moulin.encV, List.append_assoc, List.nil_append]))
        (by rw [List.length_append, length_le, length_le]) (by show 8 + 0 ≤ _; omega)
      refine ⟨[], by rw [p4, bit_neg c]; simp, by rw [p4, bit_neg c]; simp [lenP], Nat.zero_le _, by show 8 + 0 ≤ _; omega, by rw [show lenP ([] : List FP).length = 0 from rfl, slice_zero]; rfl, ?_⟩
      rw [show lenP ([] : List FP).length = ([] : Bytes).length from rfl, sp.1, sp.2]
      simp only [encC, Moulin.encV, List.append_assoc, List.map_nil, encP, List.nil_append]
  obtain ⟨e5, e6⟩ := e5
  have st : th.size = 64 := by rw [size_of_toList ht, length_bytesOf]
  have q1 : rd pl 2 ≤ 1 := by rw [p4]; exact bit_le
  have q2 : L.length < 2 ^ 28 := by rw [← e1]; have := Nat.mul_le_mul_right (rd pl 0) q1; omega
  vc_start
  vc_call j_lenp.spec O _ (by omega)
  have q3 : j_lenp_r ≤ 2 ^ 29 := by rw [h_j_lenp]; unfold lenP; omega
  vc_step 1
  have el : l = lenP L.length := by rw [hl, h_j_lenp, e2]
  subst el
  vc_call rootsq_spec O _ _ L _ e1 (by rw [e1]; exact size_slice (by omega)) e5 (by omega)
  have sz : (encP (L.map fun x => x * x)).length = lenP L.length := by rw [length_encP, List.length_map]
  have br := Pf.bnd_of_bytes h_j_rootsq (by rw [← encZ_P]; exact encZ_bytes _)
  vc_call j_view.spec O T t { y.1.x.com with aux := [y.2.2] } _ _ _ _ _ _ _ _ (size_slice (by omega)) ht ⟨by omega, e4, by omega⟩ w
    (by first
      | (rw [h_j_rootsq]; exact e6)
      | (rw [slice_splice_same (by omega) (by omega), h_j_rootsq]; exact e6))
    (by rw [toList_slice, c11, List.take_of_length_le (by rw [← c11, List.length_drop, length_toList']; omega)]; rfl)
  vc
  have sv := size_of_toList h_j_view
  rw [length_bytesOf] at sv
  exact ⟨by rw [size_splice, h1], h2.splice (Pf.bnd_of_bytes h_j_view (Pf.bytesOf_lt _)), h_j_view ▸ Has.splice (by omega),
    fun n hn => rd_splice_out (.inl hn), size_splice, r1.splice br⟩
end Threshold.JPf
