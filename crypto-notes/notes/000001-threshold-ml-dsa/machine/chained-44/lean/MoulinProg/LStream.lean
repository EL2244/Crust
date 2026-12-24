import MoulinProg.LStreamA
/-! Contracts for streams and pads. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem chunk_cut {a : Vec} {d : Dom} {x : Bytes} {v w : Nat} (hs : 64 * v + 64 ≤ a.size)
    (h : ∀ t, t < 64 → rd a (64 * v + t) = byteAt O d x (64 * w + t)) : cut a.toList (64 * v) 64 = Chunk.bytes (O (d, x, w)) := by
  apply List.ext_getElem (by simp [cut, Chunk.bytes]; omega)
  intro t h1 h2
  have ht : t < 64 := by simpa [Chunk.bytes] using h2
  have e := h t ht
  rw [rd_of_lt (by omega), byteAt] at e
  simp only [cut, Chunk.bytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_finRange, Array.getElem_toList, e]
  congr 2
  · congr 2; omega
  · apply Fin.ext; simp; omega
theorem head3 {a b : Nat} : (wr (wr (wr (Lang.zeros 3) 0 a) 1 (b % 2 ^ 8)) 2 (b / 2 ^ 8 % 2 ^ 8)).toList = a :: le 2 b := by
  rw [toList_eq_map (n := 3) (by simp)]; simp [List.range_succ, rd_wr, le, tab]
theorem label_lt (c : KCall K) : (encKeyed c).1 < 256 := by
  cases c <;> first | decide | (rename_i x _; cases x <;> simp [encKeyed]) | simp [encKeyed]
section
variable {o : Ops} (hO : Tied O o) (hp : Md p) {a key : Vec} {b : Nat}
include hO hp
theorem draw_spec {tail : Vec} {c : KCall K} {st : Nat → Zp p} {lab : Nat} (ha : a.size = 512) (hk : key.size = 64)
    (h : Src o key.toList c st) (he : encKeyed c = (lab, tail.toList)) (hb : b < 8192) :
    j_draw.Does O [lab, p, b] [a, key, tail] fun _ out => IsV (out 0) 512 fun t => st (512 * b + t) := by
  have hl : lab < 256 := by have := label_lt c; rwa [he] at this
  have inp : ∀ n, input (.key key.toList c) n = lab :: le 2 n ++ key.toList ++ tail.toList := fun n => by simp only [input, he]
  obtain ⟨w, u, v⟩ := h
  have lt := hp.lt
  vc_start
  vc_step 1
  vc_split
  · have hq : p = 8380417 := by simpa using hc
    vc_step 2
    have ei : (wr (wr (wr (Lang.zeros 3) 0 lab) 1 (b / 2 ^ 1 % 2 ^ 8)) 2 (b / 2 ^ 9 % 2 ^ 8)).toList ++ (key.toList ++ tail.toList) =
        input (.key key.toList c) (b / 2) := by
      rw [inp, show b / 2 ^ 9 = b / 2 / 2 ^ 8 by omega, show b / 2 ^ 1 = b / 2 by omega, head3]; simp
    vc_cut Bnd s 256 ∧ ∀ t, t < 2048 * (b % 2 + 1) → rd s t = byteAt O .cshake (input (.key key.toList c) (b / 2)) t
    · vc_split
      · vc
        refine ⟨(Bnd.zeros (by decide)).splice bnd_s', fun t ht => ?_⟩
        rw [rd_splice, if_pos (by simp; omega), ← ei]; exact rd_of_stream xof_s' (by omega)
      · vc
        exact ⟨bnd_s, fun t ht => by rw [← ei]; exact rd_of_stream xof_s (by omega)⟩
    · obtain ⟨bs, hs⟩ := hcut
      vc_call digits_spec
      vc
      refine h_j_digits.congr fun t ht => ?_
      rw [chunk_cut O (w := 32 * (b % 2) + t / 16) (by rw [size_slice (by omega)]; omega) fun z hz => by
        rw [rd_slice, if_pos (by omega), hs _ (by omega)]; congr 1; omega, v, if_pos hq, valQ, dif_pos (show 512 * b + t < 2 ^ 22 by omega),
        ← hO.modQ _ ⟨512 * b + t, by omega⟩ w (by rw [u, if_pos hq]), hq]
      show _ = digit q (num (Chunk.bytes (O (.cshake, input _ ((512 * b + t) / 1024), (512 * b + t) % 1024 / 16)))) ((512 * b + t) % 16)
      rw [show (512 * b + t) / 1024 = b / 2 by omega, show (512 * b + t) % 1024 / 16 = 32 * (b % 2) + t / 16 by omega,
        show (512 * b + t) % 16 = t % 16 by omega]
  · vc
    vc_call digits_spec
    vc_call digits_spec
    vc
    have hP : p = 16291530649 := hp.resolve_right hc
    rw [head3, ← List.append_assoc, ← inp] at xof_s
    have k : ∀ t, t < 512 → (st (512 * b + t)).val = digit p (num (Chunk.bytes (O (.cshake, input (.key key.toList c) b, t / 8)))) (t % 8) := fun t ht => by
      rw [v, if_neg hc, valP, dif_pos (show 512 * b + t < 2 ^ 22 by omega), ← hO.modP _ ⟨512 * b + t, by omega⟩ w (by rw [u, if_neg hc]), hP]
      show digit Fields.P (num (Chunk.bytes (O (.cshake, input _ ((512 * b + t) / 512), (512 * b + t) % 512 / 8)))) ((512 * b + t) % 8) = _
      rw [show (512 * b + t) / 512 = b by omega, show (512 * b + t) % 512 / 8 = t / 8 by omega, show (512 * b + t) % 8 = t % 8 by omega]
    refine ⟨by simp [ha], fun t ht => ?_⟩
    show _ = (st (512 * b + t)).val
    rw [k t ht, rd_splice]; split
    · rw [h_j_digits.2 _ (by omega)]; dsimp only
      rw [chunk_cut O (w := t / 8) (by rw [size_slice (by omega)]; omega) fun z hz => by
        rw [rd_slice, if_pos (by omega), rd_of_stream xof_s (by omega)]; congr 1; omega,
        show (t - 256) % 8 = t % 8 by omega]
    · next e =>
      simp only [size_splice] at e
      rw [rd_splice, if_pos (by omega), Nat.sub_zero, h_j_digits_0.2 _ (by omega)]; dsimp only
      rw [chunk_cut O (w := t / 8) (by rw [size_slice (by omega)]; omega)
        fun z hz => by rw [rd_slice, if_pos (by omega), rd_of_stream xof_s (by omega)]; congr 1; omega]
theorem strm_spec {l : E2E.Lab} {x y : Place} {st : Nat → Zp p} (ha : a.size = 512) (hk : key.size = 64)
    (h : Src o key.toList (.strm l x y (decide (p = 8380417))) st) (hb : b < 8192) :
    j_strm.Does O [labByte l, x.val, y.val, p, b] [a, key] fun _ out => IsV (out 0) 512 fun t => st (512 * b + t) := by
  vc_start
  vc_step 4
  vc_call draw_spec O hO hp (c := .strm l x y (decide (p = 8380417))) (st := st)
  · vc; exact h_j_draw
  · rw [toList_eq_map (n := 4) (by simp)]
    by_cases e : p = 8380417 <;> simp [encKeyed, List.range_succ, rd_wr, bit, e]
variable {R : Par} {i : Place} {rid : Y} {hd ks : Vec} {l : E2E.Lab} {n : Nat} {st : E2E.Lab → Place → Place → Nat → Zp p} {f : Nat → Zp p}
omit hO hp in
theorem lab_late : labByte l = 37 ↔ l = .late := by
  rcases l with ⟨a, b⟩ | r
  · cases a <;> cases b <;> simp [labByte, E2E.Lab.late]
  · simp only [labByte, E2E.Lab.late, Sum.inr.injEq]; constructor
    · intro h; apply Fin.ext; show r.val = 33; omega
    · rintro rfl; rfl
omit hO hp in
theorem lab_lt : labByte l < 256 := by
  rcases l with ⟨a, b⟩ | r
  · cases a <;> cases b <;> simp [labByte]
  · have := r.isLt; simp only [labByte]; omega
theorem pad_spec (hh : Params R i hd) (hr : Has hd 480 (bytesOf rid)) (hk : ks.size = 67872) (bk : Bnd ks 256) (hn : n ≤ R.places.length)
    (hn' : n ≤ 256) (h : PadSrc o i (R.places.take n) l rid ks st) (ha : IsV a 512 f) (hb : b < 8192) :
    j_pad.Does O [labByte l, n, p, b] [a, hd, ks] fun _ out => IsV (out 0) 512 fun t => f t + padAt st l (R.places.take n) i (512 * b + t) := by
  have s1 := hh.size; have b1 := hh.bnd; have sa := ha.size; have ll : labByte l < 256 := lab_lt
  have me_eq : rd hd 2 = i.val := hh.par.2.1
  have lr : (bytesOf rid).length = 64 := by simp [bytesOf]
  obtain ⟨lb, rfl⟩ : ∃ lb, lb = l := ⟨_, rfl⟩
  vc_start
  vc_step 3
  vc_for (∀ z, z < 64 → rd t z = (bytesOf rid).getD z 0) ∧ rd t 66 = bit (p = 8380417) ∧
    IsV a 512 fun z => f z + padAt st lb ((R.places.take n).take k) i (512 * b + z)
  · refine ⟨fun z hz => ?_, by rw [rd_wr_same (by simp)], ha.congr fun z _ => by simp only [List.take_zero, padAt, pad, lsum]; grind⟩
    rw [rd_wr_ne (by omega), rd_splice, if_pos (by rw [size_slice (by omega)]; simp; omega), rd_slice, if_pos (by omega), ← hr.get (by omega)]; rfl
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · have kn : k < n := by simpa using hc
      obtain ⟨g, eg⟩ : ∃ g : Place, g = R.places[k] := ⟨_, rfl⟩
      have mg : g ∈ R.places.take n := by rw [eg]; exact List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩
      have rj : rd hd (16 + k) = g.val := by rw [hh.places.get (by simp; omega), eg]; simp [List.getD_eq_getElem?_getD, show k < R.places.length by omega]
      have tk : ∀ z, padAt st lb ((R.places.take n).take (k + 1)) i z = padAt st lb ((R.places.take n).take k) i z +
          if i.val < g.val then st lb i g z else if g.val < i.val then - st lb g i z else 0 := fun z => by
        rw [List.take_add_one, List.getElem?_take_of_lt kn, List.getElem?_eq_getElem (by omega), ← eg]
        simp only [padAt, pad, Option.toList, lsum_append, lsum]; grind
      have gl := g.isLt
      vc_step 1
      vc_split
      · have ne : g ≠ i := fun e => by rw [e] at rj; omega
        have hs := h g mg ne
        have elo : (if me < j then me else j) = (lo i g).val := by
          rw [hme, hj, me_eq, rj, lo]; exact (apply_ite Fin.val ..).symm
        have ehi : (if me < j then j else me) = (hi i g).val := by
          rw [hme, hj, me_eq, rj, hi]; exact (apply_ite Fin.val ..).symm
        vc_step 2
        rw [elo, ehi]
        vc_cut IsV v 512 fun z => st lb (lo i g) (hi i g) (512 * b + z)
        · vc_split
          · have el : lb = .late := lab_late.1 (by simpa using hc)
            rw [if_pos el] at hs
            vc_call draw_spec O hO hp (c := .late rid (lo i g) (hi i g) (decide (p = 8380417))) (st := st lb (lo i g) (hi i g))
            · vc; exact h_j_draw
            · rw [toList_slice, hj, rj]; exact hs
            · refine Prod.ext rfl (show bytesOf rid ++ [(lo i g).val, (hi i g).val, (decide (p = 8380417)).toNat] = _ from ?_)
              dsimp only
              apply List.ext_getElem (by simp [lr, sz_t])
              intro z h1 h2
              refine Eq.trans ?_ ((Array.getElem_toList _).trans (rd_of_lt (by simpa using h2)).symm).symm
              rw [rd_wr, rd_wr]
              simp only [size_wr, sz_t]
              by_cases c1 : z < 64
              · rw [List.getElem_append_left (by omega), if_neg (by omega), if_neg (by omega), i1 z c1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
              · have : z = 64 ∨ z = 65 ∨ z = 66 := by simp [lr] at h1; omega
                rw [List.getElem_append_right (by omega)]
                rcases this with rfl | rfl | rfl <;> simp [lr, i2, bit]
                split <;> simp [*]
          · have el : lb ≠ .late := fun e => by have := lab_late.2 e; omega
            rw [if_neg el] at hs
            vc_call strm_spec O hO hp (l := lb) (x := lo i g) (y := hi i g) (st := st lb (lo i g) (hi i g))
            · vc; exact h_j_strm
            · rw [toList_slice, hj, rj]; exact hs
        · vc_split
          · vc_call vadd_spec O hp i3 hcut
            vc
            refine ⟨fun z hz => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i1 z hz, by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i2,
              h_j_vadd.congr fun z _ => ?_⟩
            have c1 : i < g := by show i.val < g.val; omega
            rw [tk, if_pos (show i.val < g.val from c1), lo, hi, if_pos c1, if_pos c1]; grind
          · vc_call vsub_spec O hp i3 hcut
            vc
            refine ⟨fun z hz => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i1 z hz, by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i2,
              h_j_vsub.congr fun z _ => ?_⟩
            have c1 : ¬ i < g := by show ¬ i.val < g.val; omega
            rw [tk, if_neg (show ¬ i.val < g.val from c1), if_pos (by omega), lo, hi, if_neg c1, if_neg c1]; grind
      · vc
        exact ⟨i1, i2, i3.congr fun z _ => by rw [tk, if_neg (by omega), if_neg (by omega)]; grind⟩
    · vc
      refine ⟨i1, i2, ?_⟩
      rwa [List.take_of_length_le (l := R.places.take n) (by simp; omega), ← List.take_of_length_le (l := R.places.take n) (i := k) (by simp; omega)]
  · vc
    rw [List.take_of_length_le (l := R.places.take n) (by simp; omega)] at inv
    exact inv.2.2
theorem padw_spec {w : Vec} {c : Nat} (hh : Params R i hd) (hr : Has hd 480 (bytesOf rid)) (hk : ks.size = 67872) (bk : Bnd ks 256)
    (hn : n ≤ R.places.length) (hn' : n ≤ 256) (h : PadSrc o i (R.places.take n) l rid ks st) (hw : w.size = 8 * c) (bw : Bnd w 256)
    (ha : Wd 8 w 0 c f) (hc : c ≤ 2 ^ 22) : j_padw.Does O [labByte l, n, p] [w, hd, ks] fun _ out => (out 0).size = 8 * c ∧ Bnd (out 0) 256 ∧
      Wd 8 (out 0) 0 c fun t => f t + padAt st l (R.places.take n) i t := by
  have s1 := hh.size; have ll : labByte l < 256 := lab_lt
  obtain ⟨c0, e0⟩ : ∃ c0, c0 = c := ⟨_, rfl⟩
  rw [← e0] at hw ha hc ⊢
  clear e0
  obtain ⟨lb, rfl⟩ : ∃ lb, lb = l := ⟨_, rfl⟩
  vc_start
  vc_step 1
  vc_for Bnd w 256 ∧ Wd 8 w 0 c0 fun t => if t < 512 * b then f t + padAt st lb (R.places.take n) i t else f t
  · exact ⟨bw, ha.congr fun t _ => by rw [if_neg (by omega)]⟩
  · obtain ⟨i1, i2⟩ := inv
    vc_split
    · vc_step 2
      have hm' : 512 * b + m ≤ c0 ∧ m ≤ 512 ∧ (m = 512 ∨ 512 * b + m = c0) := by rw [hm]; split <;> omega
      have w1 : Wd 8 (slice w (4096 * b) (8 * m)) 0 m fun t => f (512 * b + t) := by
        have := (i2.sub (k := 512 * b) hm'.1).slice (u := 4096 * b) (l := 8 * m) (by omega) (by omega) (by omega)
        rw [show 0 + 8 * (512 * b) - 4096 * b = 0 by omega] at this
        exact this.congr fun t _ => by rw [if_neg (by omega)]
      vc_call ld_spec O hp (n := m) (f := fun t => f (512 * b + t))
      have v1 : IsV (splice (Lang.zeros a_0.size) 0 a') 512 fun t => if t < m then f (512 * b + t) else 0 :=
        ⟨by simp [sz_a_0], fun t ht => by
          rw [rd_splice]; dsimp only; split
          · rw [if_pos (by omega)]; exact h_j_ld.2 _ (by omega)
          · next e => simp only [size_zeros] at e; rw [if_neg (by omega), rd_zeros]; rfl⟩
      vc_call pad_spec O hO hp hh hr hk bk hn hn' h v1
      have v2 := h_j_pad.slice (o := 0) (m := m) (by omega)
      vc_call st_spec O hp v2
      vc
      obtain ⟨u1, u2, u3⟩ := h_j_st
      refine ⟨i1.splice u2, by simp; omega, fun t ht => ?_⟩
      by_cases c1 : 512 * b ≤ t ∧ t < 512 * b + m
      · have := (u3.splice (a := w) (u := 4096 * b) (by omega)).2 (t - 512 * b) (by omega)
        rw [show 0 + 8 * t = 4096 * b + 0 + 8 * (t - 512 * b) by omega, this]
        simp only [Nat.zero_add, if_pos (show t - 512 * b < m by omega), if_pos (show t < 512 * (b + 1) by omega), show 512 * b + (t - 512 * b) = t by omega]
      · rw [le_same (c := w.toList) (p := 0 + 8 * t) fun z hz => by rw [getD_toList, getD_toList, rd_splice, if_neg (by omega)], i2.2 t ht]
        simp only [show t < 512 * b ↔ t < 512 * (b + 1) by omega]
    · vc
      exact ⟨i1, i2.congr fun t ht => by rw [if_pos (by omega), if_pos (by omega)]⟩
  · vc
    exact ⟨by omega, inv.1, inv.2.congr fun t ht => by rw [if_pos (by omega)]⟩
end
end Threshold.JPf
