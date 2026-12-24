import MoulinProg.CEval
/-! Messages of the checks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem c_ids_nil : ids.flatMap (fun _ : Place => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
theorem c_plain_ent (v : E2E.Vec) : plain (({ ent := v } : Msg), []) [] = List.replicate 64 0 ++ (encP v.p ++ encQ v.q) := by
  show List.replicate 64 0 ++ [] ++ ([] ++ body v ++ [] ++ [] ++ ids.flatMap (fun _ : Place => ([] : Bytes)) ++ []) = _
  rw [c_ids_nil]; simp only [List.append_nil, List.nil_append]; rfl
theorem c_plain_sum (l : List FP) : plain (({ sum := ⟨l, []⟩ } : Msg), []) [] = List.replicate 64 0 ++ encP l := by
  show List.replicate 64 0 ++ [] ++ (encP l ++ [] ++ [] ++ [] ++ [] ++ ids.flatMap (fun _ : Place => ([] : Bytes)) ++ []) = _
  rw [c_ids_nil]; simp only [List.append_nil]
theorem c_tab_getD {α : Type} (l : List α) (d : α) : tab l.length (l.getD · d) = l :=
  List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab, List.getD_eq_getElem?_getD, h2]
theorem c_addPad_tab (st : E2E.Lab → Place → Place → Nat → FP) (l : E2E.Lab) (G : List Place) (i : Place) (n : Nat) (f : Nat → FP) :
    addPad st l G i (tab n f) = tab n fun t => f t + padAt st l G i t :=
  List.ext_getElem (by simp [addPad, tab]) fun i h1 h2 => by simp [addPad, tab]
theorem c_has_put {a b : Vec} {o : Nat} {x : Bytes} (h : b.toList = x) (ha : o + b.size ≤ a.size) : Has (splice a o b) o x := h ▸ Has.splice ha
theorem Has.over {a b : Vec} {o u : Nat} {x : Bytes} (h : Has a o x) (e : o + x.length ≤ u ∨ u + b.size ≤ o) : Has (Lang.splice a u b) o x :=
  h.keep size_splice fun _ _ _ => rd_splice_out (by omega)
theorem But.cput {p : Nat → Prop} {a0 a s : Vec} {u : Nat} (h : But p a0 a) (bs : Bnd s 256) (hu : u + s.size ≤ a0.size)
    (hp : ∀ n, u ≤ n → n < u + s.size → p n) : But p a0 (Lang.splice a u s) :=
  h.trans ((But.splice h.bnd bs (by rw [h.size]; exact hu)).mono fun n k => hp n k.1 k.2)
theorem c_word_spec {hd : Vec} {o : Nat} (hs : o + 8 ≤ hd.size) (hb : Bnd hd 256) : Code.load64.Does O [] [slice hd o 8] fun r _ => r = word hd o :=
  (Code.load64.spec O _ (size_slice hs) hb.slice).mono fun _ _ h => h.1.trans (le_slice_zero (Nat.le_refl _))
theorem bzero48 {a : Vec} (h : a.size = 64) : Code.bzero.Does O [] [a] fun _ out => out 0 = zeros 64 := (Code.bzero.spec O a).mono fun _ _ e => h ▸ e
theorem c_isV_nil {p : Nat} [FermatPrime p] {a : Vec} {f : Nat → Zp p} (h : a.size = 0) : IsV a 0 f := ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem c_sorted_len {hi : Nat} : ∀ (l : List Place) (lo : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x.val ∧ x.val < hi) → l.length ≤ hi - lo
  | [], _, _, _ => Nat.zero_le _
  | a :: l, lo, h, b => by
    have h' := List.pairwise_cons.1 h
    have := c_sorted_len l (a.val + 1) h'.2 fun x hx => ⟨h'.1 x hx, (b x (List.mem_cons_of_mem _ hx)).2⟩
    have := b a List.mem_cons_self
    rw [List.length_cons]; omega
theorem c_idx_take {l : List Place} {i : Place} (h : i ∈ l) (n : Nat) : l.idxOf i < n ↔ i ∈ l.take n := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.mem_cons, List.idxOf_cons, ← Bool.cond_eq_ite]
      by_cases e : a = i
      · simp [e]
      · have m : i ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm e)
        have b : (a == i) = false := by simp [e]
        rw [b, cond_false, Nat.succ_lt_succ_iff, ih m]
        exact ⟨.inr, fun k => k.resolve_left (Ne.symm e)⟩
theorem c_places_sorted {R : Par} (ok : R.Ok) (hk : R.kind ≠ .reshare) : R.places.Pairwise (· < ·) ∧ ∀ j ∈ R.places, j.val < 128 := by
  by_cases p : R.pk
  · exact ⟨(ok.P_ok p).2.2.1, fun j hj => (List.mem_append.1 hj).elim (ok.S_old j) ((ok.P_ok p).2.2.2 j)⟩
  · have e : R.places = R.S := by rw [Par.places, ok.N_nil hk p, List.append_nil]
    rw [e]; exact ⟨ok.S_sorted, ok.S_old⟩
theorem c_places_le {R : Par} (ok : R.Ok) : R.places.length ≤ 256 := by
  by_cases hk : R.kind = .reshare
  · have a := c_sorted_len (hi := 128) R.S 0 ok.S_sorted fun x hx => ⟨Nat.zero_le _, ok.S_old x hx⟩
    have b := c_sorted_len (hi := 256) R.N 128 (ok.N_ok hk).2.1 fun x hx => ⟨(ok.N_ok hk).2.2.1 x hx, x.isLt⟩
    rw [Par.places, List.length_append]; omega
  · have := c_sorted_len (hi := 128) R.places 0 (c_places_sorted ok hk).1 fun x hx => ⟨Nat.zero_le _, (c_places_sorted ok hk).2 x hx⟩
    omega
/-- The test of the programs for a dealer. -/
theorem dealer_iff {R : Par} {i : Place} {hd : Vec} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare) :
    (rd hd 10 ≤ 2 * rd hd 3 ↔ i ∈ R.D) ∧ (rd hd 10 < rd hd 7 ↔ i ∈ R.S) ∧ R.places.take (2 * R.f + 1) = R.D ∧ R.places.take R.S.length = R.S ∧
      R.places.length ≤ 128 ∧ R.places.Nodup ∧ ∀ j ∈ R.places, j.val < 128 := by
  obtain ⟨_, _, p3, _, _, _, p7, _, p10⟩ := H.par
  have s := c_places_sorted ok hk
  have d : R.places.take (2 * R.f + 1) = R.D := by rw [Par.places, List.take_append_of_le_length ok.S_len, Par.D, if_neg hk]
  have t : R.places.take R.S.length = R.S := List.take_left
  refine ⟨?_, ?_, d, t, ?_, s.1.imp fun h => Fin.ne_of_lt h, s.2⟩
  · rw [p10, p3, ← d, ← c_idx_take H.me]; omega
  · have := c_idx_take H.me R.S.length
    rw [t] at this; rw [p10, p7]; exact this
  · have := c_sorted_len (hi := 128) R.places 0 s.1 fun x hx => ⟨Nat.zero_le _, s.2 x hx⟩
    omega
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res : Vec} (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000)
include H hr h0
theorem list_spec {a b : Vec} {v : E2E.Vec} (ha : IsV a v.p.length v.sec.p) (hb : IsV b v.q.length v.sec.q) (hl : v.p.length ≤ 84 ∧ v.q.length ≤ 32) :
    j_list.Does O [] [sx, res, hd, a, b] fun _ out => But (fun n => n < 8192 ∨ word hd 288 ≤ n) sx (out 0) ∧
      Wrote { ent := v } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have sh := H.size
  have bs := H.bsx
  have sa : a.size = v.p.length := ha.1
  have sb : b.size = v.q.length := hb.1
  have tp : encZ (tab v.p.length v.sec.p) = encP v.p := by rw [encZ_P]; exact congrArg encP (c_tab_getD v.p 0)
  have tq : encZ (tab v.q.length v.sec.q) = encQ v.q := by rw [encZ_Q]; exact congrArg encQ (c_tab_getD v.q 0)
  have lp : (encP v.p).length = lenZ Fields.P v.p.length := by rw [← encZ_P, length_encZ]
  have lq : (encQ v.q).length = 3 * v.q.length := by rw [← encZ_Q, length_encZ, lenZ_Q]
  have lz : lenZ Fields.q v.q.length = 3 * v.q.length := lenZ_Q _
  have bp : IsBytes (encP v.p) := encZ_P v.p ▸ encZ_bytes v.p
  have bq : IsBytes (encQ v.q) := encZ_Q v.q ▸ encZ_bytes v.q
  vc_start
  vc_call c_word_spec O (o := 288) (by omega) H.bnd
  vc_step 1
  vc_step 1
  have en : n = lenZ Fields.P v.p.length := by first | exact h_j_bytes.1 | exact sa ▸ h_j_bytes.1
  have bn : n ≤ 504 := by have := h_j_bytes.2; omega
  vc_call bzero48 O (size_slice (by omega))
  vc_call pack_spec O Md.P ha (by rw [size_slice (by first | omega | (simp only [size_splice]; omega))]; exact en) (by omega)
  have p1 := h_j_pack.trans tp
  vc_call pack_spec O Md.q hb (by rw [size_slice (by first | omega | (simp only [size_splice]; omega))]; omega) (by omega)
  have q1 := h_j_pack.trans tq
  vc_call pack_spec O Md.P ha (by rw [size_slice (by first | omega | (simp only [size_splice]; omega))]; exact en) (by omega)
  have p2 := h_j_pack.trans tp
  vc_call pack_spec O Md.q hb (by rw [size_slice (by first | omega | (simp only [size_splice]; omega))]; omega) (by omega)
  have q2 := h_j_pack.trans tq
  vc
  have s1 := size_of_toList p1
  have s2 := size_of_toList q1
  have s3 := size_of_toList p2
  have s4 := size_of_toList q2
  have ex : x = word hd 288 + rd res 0 := by omega
  have z : (zeros 64).toList = List.replicate 64 0 := toList_zeros
  refine ⟨(((((But.refl bs).cput (Bnd.zeros (by decide)) (by rw [size_zeros]; omega) fun _ _ _ => by omega).cput (Pf.bnd_of_bytes p1 bp) (by omega)
    fun _ _ _ => by omega).cput (Pf.bnd_of_bytes q1 bq) (by omega) fun _ _ _ => by omega).cput (Pf.bnd_of_bytes p2 bp) (by omega)
    fun _ _ _ => by omega).cput (Pf.bnd_of_bytes q2 bq) (by omega) fun _ _ _ => by omega, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [c_plain_ent, ← ex, Has.append, Has.append, List.length_replicate, lp, ← en]
    exact ⟨((((c_has_put z (by rw [size_zeros]; omega)).over (by rw [List.length_replicate]; omega)).over (by rw [List.length_replicate]; omega)).over
        (by omega)).over (by omega),
      (((c_has_put p1 (by simp only [size_splice]; omega)).over (by omega)).over (by omega)).over (by omega),
      ((c_has_put q1 (by simp only [size_splice]; omega)).over (by omega)).over (by omega)⟩
  · show Has _ 0 (encP v.p ++ encQ v.q)
    rw [Has.append, Nat.zero_add, lp, ← en]
    exact ⟨(c_has_put p2 (by simp only [size_splice]; omega)).over (by omega), c_has_put q2 (by simp only [size_splice]; omega)⟩
  · show (encP v.p ++ encQ v.q).length ≤ 8192
    rw [List.length_append]; omega
  · rw [c_plain_ent, List.length_append, List.length_append, List.length_replicate]
    simp only [size_wr, rd_wr, hr]
    simp; omega
  · rw [c_plain_ent, List.length_append, List.length_append, List.length_replicate]; omega
theorem sum_spec {o : Ops} (T : Tied O o) {ks : Vec} {rid : Y} {s : Strm} {key : E2E.Vec} (hk : Keys o R i rid s key hd ks) {u n g r : Nat} {f : Nat → FP}
    (h9 : rd hd 9 + 1 = r) (hg : g ≤ R.places.length) (hG : ∀ j ∈ R.places.take g, j ≠ i → j ∈ partners R i) (hf : W8 sx u n f)
    (hu : 8192 ≤ u ∧ u + 8 * n ≤ word hd 288) (hn : lenP n + 64 ≤ mx ∧ n ≤ 2 ^ 22) (h8 : r < 256) :
    j_sum.Does O [u, n, g] [sx, res, hd, ks] fun _ out => But (fun z => Ico u (u + 8 * n) z ∨ word hd 288 ≤ z) sx (out 0) ∧
      Wrote { sum := ⟨addPad s.p (.show r) (R.places.take g) i (tab n f), []⟩ } [] (rd res 0) mx hd (out 0) (out 1) := by
  subst h9
  obtain ⟨e1, e2, e3, e4⟩ := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have sh := H.size
  have bh := H.bnd
  have bs := H.bsx
  have sk := hk.size
  have pl := c_places_le H.ok
  have lab : E2E.Lab.show (rd hd 9 + 1) ∈ padLabels := List.mem_cons_of_mem _ (List.mem_map.2
    ⟨(rd hd 9 + 1) % 32, List.mem_range.2 (Nat.mod_lt _ (by decide)), by simp only [E2E.Lab.show, Nat.mod_mod]⟩)
  have w0 : Wd 8 (slice sx u (8 * n)) 0 n f := by
    have := Wd.slice (u := u) (l := 8 * n) (w8_iff.1 hf) (Nat.le_refl _) (Nat.le_refl _) (by omega)
    rwa [Nat.sub_self] at this
  have F : j_padw.Does O [4 + (rd hd 9 + 1) % 2 ^ 5, g, 16291530649] [slice sx u (8 * n), hd, ks] _ :=
    padw_spec O T Md.P H.toParams hk.rid_at sk hk.bnd hg (by omega) (hk.pads hG lab).1 (size_slice (by omega)) bs.slice w0 hn.2
  have lz : lenZ Fields.P n = lenP n := lenZ_P n
  vc_start
  vc_call c_word_spec O (o := 288) (by omega) H.bnd
  vc_step 1
  have ex : x = word hd 288 + rd res 0 := by omega
  vc_call F
  obtain ⟨c1, c2, c3⟩ := h_j_padw
  vc_call bzero48 O (size_slice (by first | omega | (rw [size_splice]; omega)))
  have k1 := ((But.refl (p := fun z => Ico u (u + 8 * n) z ∨ word hd 288 ≤ z) bs).cput (u := u) c2 (by omega)
    fun _ _ _ => .inl ⟨by omega, by omega⟩).cput (u := x) (s := zeros 64) (Bnd.zeros (by decide)) (by rw [size_zeros]; omega) fun _ _ _ => .inr (by omega)
  have w1 := (Wd.splice (a := sx) (u := u) c3 (by omega)).keep (b := splice (splice sx u sx'_0) x (zeros 64)) size_splice
    fun _ _ _ => rd_splice_out (.inl (by omega))
  have z : Has (splice (splice sx u sx'_0) x (zeros 64)) x (List.replicate 64 0) := c_has_put toList_zeros (by rw [size_zeros, size_splice]; omega)
  vc_call packw_spec O Md.P (o := u) w1 k1.bnd (by rw [k1.size]; omega) (.inr (by omega)) (by rw [k1.size]; omega)
  obtain ⟨d1, d2, d3⟩ := h_j_packw
  vc
  have ln : (encP (addPad s.p (.show (rd hd 9 + 1)) (R.places.take g) i (tab n f))).length = lenP n := by
    rw [← encZ_P, length_encZ, lenZ_P, c_addPad_tab]; simp [tab]
  refine ⟨k1.trans ⟨d2.1, d3, fun m hm => d2.2 m (by unfold Ico at hm; omega)⟩, ?_, ⟨⟨Nat.zero_le _, rfl⟩, Nat.zero_le _⟩, ?_, ?_⟩
  · rw [c_plain_sum, ← ex, Has.append, List.length_replicate, c_addPad_tab, ← encZ_P]
    exact ⟨z.keep d2.1 fun m _ h => d2.2 m (.inl (by simpa using h)), d1⟩
  · rw [c_plain_sum, List.length_append, List.length_replicate, ln]
    have : lenZ 16291530649 n = lenP n := lz
    simp only [size_wr, rd_wr, hr]
    simp [E2E.Vec.nil]; omega
  · rw [c_plain_sum, List.length_append, List.length_replicate, ln]; omega
theorem elt_spec {u : Nat} {e : EP} (hu : i ∈ R.D → WE sx u 1 fun _ => e) (hk : R.kind ≠ .reshare) :
    j_elt.Does O [u] [sx, res, hd] fun _ out => But (fun n => n < 8192 ∨ word hd 288 ≤ n) sx (out 0) ∧
      Wrote (if i ∈ R.D then { ent := ⟨coords XP e, []⟩ } else {}) [] (rd res 0) mx hd (out 0) (out 1) := by
  have D := (dealer_iff H.toParams H.ok hk).1
  have sh := H.size
  have bh := H.bnd
  have bs := H.bsx
  have e4 := H.eng.2.2.2
  have f63 : rd hd 3 ≤ 63 := by rw [H.par.2.2.1]; exact H.ok.f_le
  have lc : (coords XP e).length = 12 := by simp [coords, tab, dim8]
  vc_start
  vc_split
  · have w := hu (D.1 hc)
    have su : u + 8 * (12 * 1) ≤ sx.size := w.1
    vc_call ld_spec O Md.P (n := 12) (s := slice sx u 96) size_zeros (w.row (k := 0) (by decide)) bs.slice (by decide)
    vc_call list_spec O H hr h0 (v := ⟨coords XP e, []⟩) (by rw [lc]; exact (IsE.coords (X := XP)).1 h_j_ld) (c_isV_nil (by first | rfl | simp [slice])) (by rw [lc]; simp)
    vc
    rw [if_pos (D.1 hc)]; exact h_j_list
  · vc_call list_spec O H hr h0 (v := .nil) (c_isV_nil (by first | rfl | simp [slice])) (c_isV_nil (by first | rfl | simp [slice])) ⟨Nat.zero_le _, Nat.zero_le _⟩
    vc
    rw [if_neg fun h => hc (D.2 h)]; exact h_j_list
end
end Threshold.JPf
