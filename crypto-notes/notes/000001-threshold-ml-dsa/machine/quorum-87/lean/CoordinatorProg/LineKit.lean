import CoordinatorProg.LineKitB
/-! Parts that several entries use. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}

theorem bk_did {s : Store} {a b r : Bytes} {Q : Store → Prop} (h : Q (a, b)) : Out.Did s [.commit (a, b), .reply r []] r Q :=
  ⟨by simp, .tail _ (.head _), rfl, h⟩
theorem Fine.nums (f : Fine c) : c.R.places.length ≤ 128 ∧ c.R.places.length = c.R.S.length + c.R.N.length ∧ 2 * c.R.f < c.R.S.length ∧ 1 ≤ c.R.f ∧
    c.R.places.Nodup ∧ (∀ j ∈ c.R.places, j.val < 128) ∧ c.R.k = 10 ∧ c.R.K = 32 ∧ c.R.S.headD 0 ∈ c.R.S := by
  obtain ⟨e1, -, -, -, -, e6, -, -, -, -, a, b, -, -, d, k⟩ := Pk.task_eq f.ok.2.1 f.ok.1
  have l := f.ok.1.S_len
  refine ⟨by omega, List.length_append, by omega, f.ok.1.f_pos, a, b, d, (f.ok.1.K_ok k).1, ?_⟩
  cases e : c.R.S with
  | nil => rw [e] at l; simp at l
  | cons _ _ => exact List.mem_cons_self
theorem bk_at {k : Nat} (f : Fine c) (hk : k < c.R.places.length) : c.at k = c.R.places[k] ∧ c.R.places.idxOf (c.at k) = k := by
  have e : c.at k = c.R.places[k] := by rw [Lot.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  exact ⟨e, e ▸ f.nums.2.2.2.2.1.idxOf_getElem k hk⟩
theorem bk_y (y : Y) : (bytesOf y).length = 64 := by simp [bytesOf]
theorem bk_word {a b : Vec} {x y : Nat} (h : ∀ k, k < 8 → rd a (x + k) = rd b (y + k)) : word a x = word b y :=
  le_same fun k hk => by rw [getD_toList, getD_toList]; exact h k hk
/-- A process with the task of c, for contracts that are stated on processes. -/
noncomputable def mock (c : Lot) (i : Place) : SP :=
  { p := (0, 0), hd := c.hd, name := none, i := i, nonce := fun _ => 0, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => [] }

theorem head_spec {hd bk : Vec} {k : Nat} (h : BRep c B bk) (hk : k < c.R.places.length) (hs : hd.size = 608) :
    l_head.Does O [k] [hd, bk] fun _ out => HeadOf c B (c.at k) (out 0) ∧ rd (out 0) 10 = k := by
  obtain ⟨n1, -⟩ := h.fine.nums
  obtain ⟨e1, e2⟩ := bk_at h.fine hk
  obtain ⟨sb, bb⟩ := h.size
  obtain ⟨r1, r2, r3, -⟩ := h.round
  obtain ⟨p, w, id⟩ := h.hd
  have pa := p.at hk
  rw [rd_slice_lt (by omega), ← e1, show 64 + (16 + k) = 80 + k by omega] at pa
  have ns := (h.ns k hk).slice
  have th := (h.ths B.round (by omega)).slice
  rw [bk_y] at ns th
  vc_start
  vc
  generalize hA : wr (wr (wr (slice bk 64 608) 2 (rd bk (80 + k))) 9 (rd bk 0)) 10 k = A
  have sA : A.size = 608 := by rw [← hA]; simp only [size_wr]; exact p.size
  have bA : Bnd A 256 := hA ▸ ((p.bnd.wr (bb _)).wr (bb _)).wr (by omega)
  have rA : ∀ u, rd A u = if u = 10 then k else if u = 9 then B.round else if u = 2 then (c.at k).val else rd (slice bk 64 608) u := fun u => by
    rw [← hA, ← r1, ← pa]; simp only [rd_wr, size_wr, p.size, Nat.reduceLT, and_true]
  have s1 : (slice bk (16384 + 64 * k) 64).size = 64 := size_slice (by omega)
  have s2 : (slice bk (24576 + 64 * rd bk 0) 64).size = 64 := size_slice (by omega)
  have kp : ∀ u, u < 416 ∨ (480 ≤ u ∧ u < 544) → rd (splice (splice A 416 (slice bk (16384 + 64 * k) 64)) 544 (slice bk (24576 + 64 * rd bk 0) 64)) u = rd A u :=
    fun u hu => by rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  have kq : ∀ u, (11 ≤ u ∧ u < 416) ∨ (480 ≤ u ∧ u < 544) → rd (splice (splice A 416 (slice bk (16384 + 64 * k) 64)) 544 (slice bk (24576 + 64 * rd bk 0) 64)) u =
      rd (slice bk 64 608) u := fun u hu => by rw [kp u (by omega), rA, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have sz : (splice (splice A 416 (slice bk (16384 + 64 * k) 64)) 544 (slice bk (24576 + 64 * rd bk 0) 64)).size = 608 := by simp only [size_splice, sA]
  obtain ⟨q1, -, q3, q4, q5, q6, q7, q8, -⟩ := p.par
  refine ⟨⟨⟨e1 ▸ List.getElem_mem hk, sz, (bA.splice bb.slice).splice bb.slice, ?_, p.places.keep (sz.trans p.size.symm) fun u a b => kq u ?_⟩,
    ⟨by rw [kp 9 (by omega), rA]; rfl, ?_⟩, ?_, ?_, ?_⟩, by rw [kp 10 (by omega), rA]; rfl⟩
  · rw [kp 1 (by omega), kp 2 (by omega), kp 3 (by omega), kp 4 (by omega), kp 5 (by omega), kp 6 (by omega), kp 7 (by omega), kp 8 (by omega),
      kp 10 (by omega), e2]
    exact ⟨(rA 1).trans q1, rA 2, (rA 3).trans q3, (rA 4).trans q4, (rA 5).trans q5, (rA 6).trans q6, (rA 7).trans q7, (rA 8).trans q8, rA 10⟩
  · rw [List.length_map] at b; omega
  · exact (bk_word fun u hu => by rw [kq _ (by omega), rd_slice_lt (by omega), show 64 + (280 + u) = 344 + u by omega]).trans w
  · rw [Lot.nonce, e2, ← ns]
    exact (Has.splice (by omega)).keep size_splice fun u a b => rd_splice_out (by rw [length_toList'] at b; omega)
  · exact ((Has.shift (o := 64) (n := 608) (x := 480) (by omega) (by rw [bk_y]; omega)).2 id).keep (sz.trans p.size.symm) fun u a b => kq u (by rw [bk_y] at b; omega)
  · rw [← th, ← r1]; exact Has.splice (by rw [size_splice]; omega)
theorem bk_strip {p : Plan} {a : Vec} (h : IsPlan p a) :
    IsPlan { p with gS := 0, gW := (0, 0), tag := fun _ => False, key := 0 } (splice (splice a 5 (Lang.zeros 4)) 2064 (Lang.zeros 256)) := by
  obtain ⟨⟨s, e1, e2, -, -, e5⟩, ⟨f1, -, f3, f4⟩, b, g⟩ := h
  have k : ∀ u, u < 5 ∨ (9 ≤ u ∧ u < 2064) → rd (splice (splice a 5 (Lang.zeros 4)) 2064 (Lang.zeros 256)) u = rd a u := fun u hu => by
    rw [rd_splice_out (by omega), rd_splice_out (by rw [size_zeros]; omega)]
  have z : ∀ u, (5 ≤ u ∧ u < 9) ∨ (2064 ≤ u ∧ u < 2320) → rd (splice (splice a 5 (Lang.zeros 4)) 2064 (Lang.zeros 256)) u = 0 := fun u hu => by
    simp only [rd_splice, size_zeros, size_splice, rd_zeros, s]
    split
    · rfl
    · rw [if_pos (by omega)]
  refine ⟨⟨by simp only [size_splice, s], ?_, ?_, z 5 (by omega), ?_, fun j => ?_⟩, ⟨?_, z 8 (by omega), ?_, fun j => ?_⟩,
    (b.splice (Bnd.zeros (by decide))).splice (Bnd.zeros (by decide)), g⟩
  · rw [k 0 (by omega), k 1 (by omega)]; exact e1
  · rw [k 3 (by omega), k 4 (by omega)]; exact e2
  · rw [z 6 (by omega), z 7 (by omega)]
  · have := j.isLt
    rw [k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega)]; exact e5 j
  · rw [k 2 (by omega)]; exact f1
  · rw [k 9 (by omega)]; exact f3
  · have := j.isLt
    rw [k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega), z _ (by omega)]
    exact ⟨(f4 j).1, (f4 j).2.1, Fm.bn id⟩
theorem bare_spec {pl hd : Vec} {n : Nat} (f : Fine c) (h : Params c.R (c.R.S.headD 0) hd) (hn : rd hd 9 = n ∧ 2 ≤ n ∧ n ≤ 20) (hz : pl = Lang.zeros 2320) :
    l_bare.Does O [] [pl, hd] fun _ out => IsPlan (c.bare n) (out 0) := by
  obtain ⟨n1, n2, n3, n4, -, -, k, -, m⟩ := f.nums
  obtain ⟨h1, h2, h3⟩ := hn
  have ok := f.ok.1
  have so := f.sorted
  have sh := h.size
  have bh := h.bnd
  have q3 := h.par.2.2.1
  have q7 := h.par.2.2.2.2.2.2.1
  have sp : pl.size = 2320 := by rw [hz, size_zeros]
  have st : c.R.stop (c.R.S.headD 0) = 17 := by
    unfold Par.stop
    rw [if_neg (by rw [f.ok.2.1.1]; decide), if_neg fun z => z.2 m, k]
  vc_start
  vc_step 1
  vc_split
  · vc_call runform_run O (U := c.U) (P := mock c (c.R.S.headD 0)) pl (Lang.zeros 9) hd (n - 2) hz size_zeros h ok so
      ⟨by omega, by show _ < c.R.stop (c.R.S.headD 0); omega⟩
    vc
    have e : RO.listed c.U c.hd (n - 2 + 2) = c.R.places := if_neg fun z => by have : c.R.k + 8 < _ := z.2; omega
    have := bk_strip h_j_runform.1
    rw [Lot.bare, if_pos (by omega), size_slice (by omega), size_slice (by omega), ← e]
    exact this
  · have g1 : (3840 + f) / (f + 1) ≤ 3840 + f := Nat.div_le_self ..
    have g2 : (65536 + f) / (f + 1) ≤ 65536 + f := Nat.div_le_self ..
    have e : ((n - 19) * ((3840 + f) / (f + 1)), (n - 19) * ((65536 + f) / (f + 1))) = if n = 19 then (0, 0) else c.lens := by
      split
      · rw [show n - 19 = 0 by omega, Nat.zero_mul, Nat.zero_mul]
      · rw [show n - 19 = 1 by omega, Nat.one_mul, Nat.one_mul, hf, q3]; rfl
    have u : n - 19 ≤ 1 := by omega
    have g3 := Nat.mul_le_mul u g1
    have g4 := Nat.mul_le_mul u g2
    vc_call j_form.spec O c.R _ pl hd 0 (rd hd 7) _ _ 16 0 (rd hd 7) h so hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
    vc
    have := bk_strip h_j_form
    rw [if_pos rfl, e, q7, Pl.span_S] at this
    rw [Lot.bare, if_neg (by omega), size_slice (by omega), size_slice (by omega)]
    exact this
end Threshold.JPf.Ln
