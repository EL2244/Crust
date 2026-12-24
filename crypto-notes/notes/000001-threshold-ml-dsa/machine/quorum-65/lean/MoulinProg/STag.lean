import MoulinProg.SBase
/-! Hashes of transcripts, tags and their tests. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

/-- The next th on the common part c. -/
theorem j_view.spec {o : Ops} (T : Tied O o) (y : Y) (c : Common) (next th inp z rc : Vec) (m n aux : Nat) (hn : next.size = 64)
    (ht : th.toList = bytesOf y) (hm : 8 ≤ m ∧ m ≤ n ∧ n ≤ inp.size) (w : ComOk c)
    (e : inp.toList.take 8 ++ z.toList ++ cut inp.toList m (n - m) = encC c) (ea : aux :: rc.toList = encAux c.aux) :
    j_view.Does O [m, n, aux] [next, th, inp, z, rc] fun _ out => (out 0).toList = bytesOf (pubH o (.view y c)) := by
  have hx : aux ≤ 1 := by
    unfold encAux at ea
    split at ea <;> (have := (List.cons.inj ea).1; omega)
  vc_start
  vc
  rw [xof_next, pubH, ← Tied.y (c := .pub (.view y c)) T w rfl]
  congr 1
  have a1 : (slice (wr (zeros 4) 0 66) 0 3).toList = [66, 0, 0] := by decide +kernel
  have a2 : (slice (wr (wr (zeros 4) 0 66) 3 aux) 3 1).toList = [aux] :=
    toList_of_rd (size_slice (by simp)) fun i hi => by
      rw [size_slice (by simp)] at hi
      rw [rd_slice_lt hi, show i = 0 by omega, rd_wr_same (by simp)]; rfl
  rw [a1, a2, ht, toList_slice_zero, toList_slice]
  show _ = 66 :: Moulin.le 2 0 ++ (bytesOf y ++ encC c ++ encAux c.aux)
  rw [← e, ← ea, cut]
  simp only [List.append_assoc]
  rfl
theorem j_tag.spec {o : Ops} (T : Tied O o) (y : Y) (name : Tn) (a b : Place) (v : E2E.Vec) (t key th nm x : Vec) (ht : t.size = 32)
    (hk : key.size = 64 ∧ Bnd key 256) (hh : th.toList = bytesOf y) (hn : nm.toList = encTn name ∧ TnOk name) (hx : x.toList = body v ∧ VecOk v) :
    j_tag.Does O [a.val, b.val, v.p.length, v.q.length] [t, key, th, nm, x] fun _ out =>
      (out 0).toList = (o.ro (.key key.toList (.echo name a b y v))).take 32 := by
  have ba := a.isLt
  have bb := b.isLt
  vc_start
  vc
  have w : Wf (.key key.toList (.echo name a b y v)) := ⟨⟨by rw [length_toList', hk.1], fun _ h => hk.2.mem h⟩, hn.2, hx.2⟩
  rw [xof_t, ← Tied.take T w rfl (by decide)]
  congr 1
  have a1 : (slice (wr (zeros 13) 0 74) 0 3).toList = [74, 0, 0] := by decide +kernel
  have a2 : (slice (wr (wr (wr (zeros 13) 0 74) 3 ↑a) 4 ↑b) 3 2).toList = [a.val, b.val] :=
    toList_of_rd (size_slice (by simp)) fun i hi => by
      rw [size_slice (by simp)] at hi
      rw [rd_slice_lt hi]
      by_cases c : i = 0
      · subst c; rw [rd_wr_ne (by omega), rd_wr_same (by simp)]; rfl
      · rw [show i = 1 by omega, rd_wr_same (by simp)]; rfl
  have a3 : (slice (splice (splice (wr (wr (wr (zeros 13) 0 74) 3 ↑a) 4 ↑b) 5 h'_0) 9 h') 5 8).toList = h'_0.toList ++ h'.toList := by
    rw [toList_slice_add (n := 4) (m := 4), slice_splice_out (by omega), slice_splice_same sz_h'_0 (by simp),
      slice_splice_same sz_h' (by simp)]
  rw [a1, a2, a3, hh, hn.1, hx.1, h_store32_0, h_store32]
  show _ = 74 :: Moulin.le 2 0 ++ key.toList ++ (bytesOf y ++ [a.val, b.val] ++ encTn name ++ Moulin.encV v)
  rw [Moulin.encV]
  simp only [List.append_assoc]
  rfl
theorem j_tag_at {o : Ops} (T : Tied O o) (y : Y) (name : Tn) (a b : Place) (v : E2E.Vec) {t key th nm x : Vec} {a' b' np nq : Nat}
    (e : a' = a.val ∧ b' = b.val ∧ np = v.p.length ∧ nq = v.q.length) (ht : t.size = 32)
    (hk : key.size = 64 ∧ Bnd key 256) (hh : th.toList = bytesOf y) (hn : nm.toList = encTn name ∧ TnOk name) (hx : x.toList = body v ∧ VecOk v) :
    j_tag.Does O [a', b', np, nq] [t, key, th, nm, x] fun _ out =>
      (out 0).toList = (o.ro (.key key.toList (.echo name a b y v))).take 32 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact j_tag.spec O T y name a b v t key th nm x ht hk hh hn hx
theorem take_bytes (b : Big) (n : Nat) : ∀ x ∈ b.take n, x < 256 := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  unfold Big.byte; split
  · exact Fin.isLt _
  · decide
theorem length_take' (b : Big) (n : Nat) : (b.take n).length = n := by simp [Big.take, tab]
/-- r is the least place below j with B, or 256. -/
def Least (B : Place → Prop) (j r : Nat) : Prop :=
  (r = 256 ∧ ∀ q : Place, q.val < j → ¬ B q) ∨ ∃ q : Place, r = q.val ∧ q.val < j ∧ B q ∧ ∀ q' : Place, q'.val < q.val → ¬ B q'
theorem Least.skip {B : Place → Prop} {j r : Nat} (h : Least B j r) (hj : j < 256) (c : ¬ B ⟨j, hj⟩ ∨ r < 256) : Least B (j + 1) r := by
  rcases h with ⟨a, b⟩ | ⟨q, a, b, d⟩
  · refine .inl ⟨a, fun q hq => ?_⟩
    by_cases e : q.val = j
    · rw [show q = ⟨j, hj⟩ from Fin.ext e]; exact c.resolve_right (by omega)
    · exact b q (by omega)
  · exact .inr ⟨q, a, by omega, d⟩
theorem Least.hit {B : Place → Prop} {j r : Nat} (h : Least B j r) (hj : j < 256) (c : B ⟨j, hj⟩) (hr : ¬ r < 256) : Least B (j + 1) j := by
  rcases h with ⟨_, b⟩ | ⟨q, a, _⟩
  · exact .inr ⟨⟨j, hj⟩, rfl, Nat.lt_succ_self _, c, b⟩
  · have := q.isLt; omega
theorem Least.head {G : List Place} {f : Place → Bool} {r : Nat} (hG : G.Pairwise (· < ·)) (h : Least (fun q => q ∈ G ∧ f q = true) 256 r) :
    r = (((G.filter f).head?).map (·.val)).getD 256 := by
  rcases h with ⟨a, b⟩ | ⟨q, a, _, c, d⟩
  · rw [List.filter_eq_nil_iff.2 fun q hq e => b q q.isLt ⟨hq, e⟩, a]; rfl
  · have m : q ∈ G.filter f := List.mem_filter.2 c
    have s := hG.filter f
    cases e : G.filter f with
    | nil => rw [e] at m; cases m
    | cons q0 l =>
      have m0 : q0 ∈ G.filter f := e ▸ List.mem_cons_self
      rw [e] at m s
      have := d q0
      rcases List.mem_cons.1 m with k | k
      · rw [a, k]; rfl
      · exact absurd (List.mem_filter.1 m0) (this ((List.pairwise_cons.1 s).1 q k))
/-- G lists the senders of tags by rising place; e gives the entries (sym 0) or the symbols (sym 1). -/
theorem j_checks.spec {o : Ops} (T : Tied O o) (P : SP) (p : Plan) (y : Got) (th : Y) (name : Tn) (G : List Place) (ks t nm inp ix pl : Vec) (sym : Nat)
    (hk : ks.size = 75048 ∧ Bnd ks 256) (ht : t.toList = bytesOf th) (hn : nm.toList = encTn name ∧ TnOk name) (hp : IsPlan p pl)
    (hl : Located p y inp ix) (hs : sym ≤ 1) (hG : G.Pairwise (· < ·) ∧ ∀ j, p.tag j ↔ j ∈ G) (pk : ∀ j ∈ G, pkAt ks j = P.pk j) :
    j_checks.Does O [P.i.val, sym] [ks, t, nm, inp, ix, pl] fun r _ =>
      r = (((G.filter fun j => y.1.tags j ≠ tag o P th name j P.i j (if sym = 0 then y.1.x.com.ents j else y.1.x.prv.sym j)).head?).map (·.val)).getD 256 := by
  have sp := hp.1.1
  have bp := hp.2.2.1
  have si := hl.size
  have bi := hl.bnd
  have sm := hl.small
  have sk := hk.1
  have bk := hk.2
  have bme := P.i.isLt
  have st : t.size = 64 := by rw [size_of_toList ht, E2E.PF.bytesOf_length]
  obtain ⟨B, hB⟩ : ∃ B : Place → Prop, B = fun q => q ∈ G ∧
    decide (y.1.tags q ≠ tag o P th name q P.i q (if sym = 0 then y.1.x.com.ents q else y.1.x.prv.sym q)) = true := ⟨_, rfl⟩
  vc_start
  vc
  vc_for Least B j r
  · exact .inl ⟨rfl, fun _ h => nomatch h⟩
  · have br : r ≤ 256 := by
      rcases inv with ⟨a, _⟩ | ⟨q, a, _⟩
      · omega
      · have := q.isLt; omega
    obtain ⟨p1, p2, p3⟩ := hp.2.1.2.2.2 ⟨j, hi_j⟩
    obtain ⟨f1, -, -, f2, -, f3⟩ := hl.fits.2.2.2.2.1 ⟨j, hi_j⟩
    obtain ⟨l1, -, -, l2, l3⟩ := hl.parts ⟨j, hi_j⟩
    dsimp only at p1 p2 p3 l1 l2 l3
    have hBj := congrFun hB ⟨j, hi_j⟩
    generalize he : (if sym = 0 then y.1.x.com.ents ⟨j, hi_j⟩ else y.1.x.prv.sym ⟨j, hi_j⟩) = e at hBj
    have k : rd pl (16 + 1536 * sym + 2 * j) = e.p.length ∧ rd pl (17 + 1536 * sym + 2 * j) = e.q.length ∧
        HasV inp (rd ix (8 + 768 * sym + j)) e := by
      by_cases c : sym = 0
      · rw [if_pos c] at he
        subst c he
        rw [← p1] at f1
        exact ⟨f1.1.symm, f1.2.symm, l1⟩
      · rw [if_neg c] at he
        obtain rfl : sym = 1 := by omega
        subst he
        rw [← p2] at f2
        exact ⟨f2.1.symm, f2.2.symm, l2⟩
    have hb := k.2.2.body
    have hb1 := hb.1
    have lb := length_body e
    have b1 := bp (16 + 1536 * sym + 2 * j)
    have b2 := bp (17 + 1536 * sym + 2 * j)
    have ll : lenP e.p.length ≤ 6 * e.p.length := by unfold lenP; omega
    vc
    · have tg : p.tag ⟨j, hi_j⟩ := Classical.byContradiction fun c => hc (by rw [p3, bit_neg c])
      have mG := (hG.2 _).1 tg
      rw [if_pos tg] at f3
      have t1 := l3.1
      have t2 := f3.1
      have ex : (slice inp (rd ix (8 + 768 * sym + j)) (lenP np + 3 * nq)).toList = body e := by
        rw [hnp, hnq, k.1, k.2.1, ← lb]; exact hb.slice
      have lp : lenP np = lenP e.p.length := by rw [hnp, k.1]
      have k2 := k.2.1
      have k1 := k.1
      vc_call (j_lenp.spec O np (by omega))
      rw [← h_j_lenp] at ex
      vc_call (j_tag_at O T th name ⟨j, hi_j⟩ P.i e (a' := j) ⟨rfl, rfl, hnp.trans k.1, hnq.trans k.2.1⟩ sz_t
        ⟨size_slice (a := ks) (o := 1320 + 64 * j) (by omega), bk.slice⟩ ht hn ⟨ex, by omega, by omega⟩)
      have bt : Bnd t 256 := Pf.bnd_of_bytes h_j_tag (take_bytes _ _)
      vc
      have eq : t = slice inp (rd ix (1032 + j)) 32 ↔ y.1.tags ⟨j, hi_j⟩ = tag o P th name ⟨j, hi_j⟩ P.i ⟨j, hi_j⟩ e := by
        have s := l3.slice
        rw [t2] at s
        rw [← Array.toList_inj, s, h_j_tag, tag, ← pk _ mG, pkAt, cut, toList_slice]
        exact eq_comm
      by_cases c1 : t = slice inp (rd ix (1032 + j)) 32
      · rw [hr, h_same, bit_pos c1, if_pos (by unfold bit; split <;> rfl)]
        exact inv.skip hi_j (.inl (by rw [hBj]; exact fun c => of_decide_eq_true c.2 (eq.1 c1)))
      · by_cases c2 : r_0 < 256
        · rw [hr, h_same, bit_neg c1, bit_pos c2, if_pos (by rfl)]
          exact inv.skip hi_j (.inr c2)
        · rw [hr, h_same, bit_neg c1, bit_neg c2, if_neg (by decide)]
          exact inv.hit hi_j (by rw [hBj]; exact ⟨mG, decide_eq_true fun c => c1 (eq.2 c)⟩) c2
    · refine inv.skip hi_j (.inl fun c => hc ?_)
      rw [hBj] at c
      rw [p3, bit_pos ((hG.2 _).2 c.1)]; decide
  · vc
    rw [hB] at inv
    exact inv.head hG.1
/-- Tags on v, whose body stands at the start of sx, for the places of span R a n other than P.i. -/
theorem j_tags.spec {o : Ops} (T : Tied O o) (R : Par) (P : SP) (th : Y) (name : Tn) (v : E2E.Vec) (sx ks hd nm : Vec) (a n x : Nat)
    (h : Params R P.i hd) (ha : a + n ≤ R.places.length) (h256 : n ≤ 256) (hk : ks.size = 75048 ∧ Bnd ks 256) (ht : Has hd 544 (bytesOf th))
    (hn : nm.toList = encTn name ∧ TnOk name) (hv : Has sx 0 (body v) ∧ (body v).length ≤ 8192) (bs : Bnd sx 256)
    (hx : 8192 ≤ x ∧ x + 8192 ≤ sx.size ∧ sx.size < 2 ^ 40) (pk : ∀ j ∈ span R a n, j ≠ P.i → pkAt ks j = P.pk j) :
    j_tags.Does O [a, n, v.p.length, v.q.length, x] [sx, ks, hd, nm] fun r out =>
      let l := (mkTags o P th (((span R a n).filter (· ≠ P.i)).map fun j => (name, j, v))).flatMap fun g => g.2.map (· % 256)
      r = x + l.length ∧ l.length ≤ 8192 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x l ∧ ∀ k, k < x ∨ x + 8192 ≤ k → rd (out 0) k = rd sx k := by
  have sh := h.size
  have bh := h.bnd
  have sk := hk.1
  have bk := hk.2
  have pl := h.places.1
  rw [List.length_map] at pl
  have me := h.par.2.1
  have lb := length_body v
  have ll : v.p.length ≤ lenP v.p.length := by unfold lenP; omega
  have l2 : v.p.length < 2 ^ 32 ∧ v.q.length < 2 ^ 32 := by have := hv.2; omega
  have l3 := l2.1
  have st := ht.slice
  rw [E2E.PF.bytesOf_length] at st
  vc_start
  vc
  vc_for (let l := (mkTags o P th ((((span R a n).take k).filter (· ≠ P.i)).map fun j => (name, j, v))).flatMap fun g => g.2.map (· % 256)
    y = x + l.length ∧ l.length ≤ 32 * k ∧ Bnd sx 256 ∧ Has sx x l ∧ ∀ m, m < x ∨ x + 8192 ≤ m → rd sx m = rd sx₀ m)
  · exact ⟨rfl, Nat.le_refl _, bs, ⟨by show x + 0 ≤ _; omega, rfl⟩, fun _ _ => rfl⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have ls : (span R a n).length = n := by rw [span, List.length_take, List.length_drop]; omega
    have tk : ∀ c : k < n, (span R a n).take (k + 1) = (span R a n).take k ++ [R.places[a + k]] := fun c => by
      rw [List.take_succ_eq_append_getElem (by omega)]; simp [span]
    have hv' : Has sx 0 (body v) := hv.1.keep sz_sx fun m _ hm => i5 m (by omega)
    vc
    · have ej : j = (R.places[a + k]).val := by rw [hj, Nat.add_assoc]; exact h.at (by omega)
      have ne : R.places[a + k] ≠ P.i := fun c => hc (by rw [ej, c, me])
      have mm : R.places[a + k] ∈ span R a n := List.mem_of_mem_take (i := k + 1) (by rw [tk hc_0]; simp)
      have ex : (slice sx 0 (lenP v.p.length + 3 * v.q.length)).toList = body v := by rw [← lb]; exact hv'.slice
      vc_call (j_lenp.spec O _ l3)
      rw [← h_j_lenp] at ex
      vc_call (j_tag_at O T th name P.i (R.places[a + k]) v ⟨me, ej, rfl, rfl⟩ sz_t
        ⟨size_slice (a := ks) (o := 1320 + 64 * j) (by omega), bk.slice⟩ st hn ⟨ex, by omega, by omega⟩)
      have bt : Bnd t 256 := Pf.bnd_of_bytes h_j_tag (take_bytes _ _)
      vc
      have et : t.toList = (tag o P th name P.i (R.places[a + k]) (R.places[a + k]) v).map (· % 256) := by
        rw [h_j_tag, tag, ← pk _ mm ne, pkAt, cut, toList_slice, ej]
        exact (List.map_congr_left (g := id) (fun z hz => Nat.mod_eq_of_lt (take_bytes _ _ z hz))).trans (List.map_id _) |>.symm
      rw [tk hc_0, List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil, List.map_append, Spec.mkTags,
        List.map_append, List.flatMap_append, ← Spec.mkTags]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← et, List.length_append, length_toList' (a := t), sz_t]
      refine ⟨by omega, by omega, i3.splice bt, has_append.2 ⟨i4.keep size_splice fun m _ hm => rd_splice_out (by omega), ?_⟩, fun m hm => ?_⟩
      · rw [← i1]; exact Has.splice (by omega)
      · rw [rd_splice_out (by omega), i5 m hm]
    · have ej : j = (R.places[a + k]).val := by rw [hj, Nat.add_assoc]; exact h.at (by omega)
      have e : R.places[a + k] = P.i := Fin.ext (by omega)
      rw [tk hc_0, List.filter_append, e, List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]
      exact ⟨i1, by omega, i3, i4, i5⟩
    · rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at i1 i2 i4
      exact ⟨i1, by omega, i3, i4, i5⟩
  · vc
    have ls : (span R a n).length = n := by rw [span, List.length_take, List.length_drop]; omega
    rw [List.take_of_length_le (by omega)] at inv
    exact ⟨inv.1, inv.2.1, sz_sx, inv.2.2⟩
end Threshold.JPf
