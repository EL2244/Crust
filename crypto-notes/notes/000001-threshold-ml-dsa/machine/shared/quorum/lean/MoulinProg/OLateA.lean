import MoulinProg.OForm0
import MoulinProg.STag
import MoulinProg.ORowCode
/-! Pair values of one pair, keys, terms and tickets. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops}

theorem lt_digit (x k : Nat) : digit 16291530649 x k < 16291530649 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos 512)) (by decide))
theorem late_head {a : Vec} {x : Nat} (h : x + 3 ≤ a.size) : (slice a x 3).toList = [rd a x, rd a (x + 1), rd a (x + 2)] := by
  rw [toList_slice_map h]; rfl
theorem late_at (T : Tied O o) {v key rid : Vec} {g : Y} {i j : Place} {l k p : Nat} (e : l = i.val ∧ k = j.val) (hv : v.size = 256)
    (hk : key.size = 64 ∧ Bnd key 256) (hr : rid.toList = bytesOf g) (hn : p < 32) :
    j_late.Does O [l, k, p] [v, key, rid] fun _ out => (out 0).size = 256 ∧ Bnd (out 0) 16291530649 ∧
      ∀ z, z < 128 → rd (out 0) z = (valP o key.toList (.late g (lo i j) (hi i j) false) (rowNo i j p 0 - 60 + z)).val := by
  have bl : l < 256 := e.1 ▸ i.isLt
  have bk : k < 256 := e.2 ▸ j.isLt
  have w : Wf (.key key.toList (.late g (lo i j) (hi i j) false)) := ⟨by rw [length_toList', hk.1], fun _ h => hk.2.mem h⟩
  have elo : (if l < k then l else k) = (lo i j).val := by rw [e.1, e.2, lo]; exact (apply_ite Fin.val ..).symm
  have ehi : (if l < k then k else l) = (hi i j).val := by rw [e.1, e.2, hi]; exact (apply_ite Fin.val ..).symm
  have eb : rowNo i j p 0 - 60 = 512 * ((if l < k then 527 else 1039) + 16 * p) := by
    unfold rowNo
    by_cases c : i < j
    · rw [if_pos c, if_pos (show l < k by have : i.val < j.val := c; omega)]; omega
    · rw [if_neg c, if_neg (show ¬ l < k by have : ¬ i.val < j.val := c; omega)]; omega
  have l1 : (if l < k then l else k) < 256 := by split <;> omega
  have l2 : (if l < k then k else l) < 256 := by split <;> omega
  have l3 : (if l < k then 527 else 1039) ≤ 1039 := by split <;> omega
  vc_start
  vc
  have bs : Bnd (splice (Lang.zeros 2048) 0 s') 256 := (Bnd.zeros (by decide)).splice bnd_s'
  vc_call digits_spec
  vc
  rw [← hb] at eb
  have xs : s'.toList = stream O .cshake (input (.key key.toList (.late g (lo i j) (hi i j) false)) b) 1024 := by
    rw [xof_s']
    congr 1
    rw [late_head (by simp), late_head (by simp), hr]
    show _ = 75 :: Moulin.le 2 b ++ key.toList ++ (bytesOf g ++ [(lo i j).val, (hi i j).val, false.toNat])
    have : b / 256 % 256 = b / 256 := by omega
    simp [rd_wr, Moulin.le, tab, List.range_succ, elo, ehi, this]
  refine ⟨h_j_digits.1, h_j_digits.bnd (by decide) fun _ _ => lt_digit _ _, fun z hz => ?_⟩
  rw [h_j_digits.2 _ (by omega), eb]; dsimp only
  rw [chunk_cut O (w := z / 8) (by simp; omega) fun u hu => by
    rw [rd_splice_in (by omega) (by omega) (by simp; omega), Nat.sub_zero, rd_of_stream xs (by omega)],
    valP, dif_pos (show 512 * b + z < 2 ^ 22 by omega), ← T.modP _ ⟨512 * b + z, by omega⟩ w rfl]
  show _ = digit Fields.P (num (Chunk.bytes (O (.cshake, input _ ((512 * b + z) / 512), (512 * b + z) % 512 / 8)))) ((512 * b + z) % 8)
  rw [show (512 * b + z) / 512 = b by omega, show (512 * b + z) % 512 / 8 = z / 8 by omega, show (512 * b + z) % 8 = z % 8 by omega]
theorem late_tab {α : Type} {n k : Nat} (g : Nat → α) (d : α) (h : k < n) : (tab n g).getD k d = g k := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem key_spec {y xi : Vec} {z : Sec} {n j s : Nat} (hy : y.size = 10) (hx : IsV xi 60 (xiAt z n)) (hj : j < 3) (hs : s < 3) :
    j_key.Does O [j, s] [y, xi] fun _ out => IsV (out 0) 10 ((keyO z n j (if s = 0 then 1 else if s = 1 then -1 else 0)).getD · 0) := by
  have sx := hx.size
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have A := hx.slice (o := 20 * j) (m := 10) (by omega)
  vc_start
  vc_step 1
  vc_for IsV x 10 fun e => lsum (List.range u) fun c => xiAt z n (20 * c + 10 + e)
  · rw [hy]; exact IsV.zeros.congr fun _ _ => rfl
  · vc_call vadd_spec O Md.P inv (hx.slice (o := 20 * u + 10) (m := 10) (by omega))
    vc
    exact h_j_vadd.congr fun e _ => by rw [List.range_succ, lsum_append]; simp only [lsum]; grind
  · vc_split
    · have c : s = 0 := by simpa using hc
      vc_call vadd_spec O Md.P inv A
      vc
      exact h_j_vadd.congr fun e he => by rw [keyO, late_tab _ _ he, if_pos c]; grind
    · have c : ¬ s = 0 := by simpa using hc
      vc_split
      · have d : s = 1 := by simpa using hc
        vc_call vsub_spec O Md.P inv A
        vc
        exact h_j_vsub.congr fun e he => by rw [keyO, late_tab _ _ he, if_neg c, if_pos d]; grind
      · have d : ¬ s = 1 := by simpa using hc
        vc
        exact inv.congr fun e he => by rw [keyO, late_tab _ _ he, if_neg c, if_neg d]; grind
theorem term_alg {m u r : Nat} {a b y : FP} (hu : (nat u : FP) = sc Fields.P * nat y.val) (hm : (nat m : FP) * sc Fields.P = nat a.val * nat u)
    (hr : r < 16291530649 ∧ (nat r : FP) = nat m + nat b.val) : r = (a * y + b).val := by
  rw [nat_val] at hu hm
  rw [nat_val] at hr
  have : (nat m : FP) = a * y := cancel_sc Md.P (by rw [hm, hu]; grind)
  rw [← this, ← hr.2]; exact (val_nat (p := Fields.P) hr.1).symm
theorem term_at (T : Tied O o) {r key rid : Vec} {g : Y} {a b : Place} {x i k p j : Nat} {y : FP} (q : x = y.val ∧ i = a.val ∧ k = b.val) (hv : r.size = 10)
    (hk : key.size = 64 ∧ Bnd key 256) (hr : rid.toList = bytesOf g) (hn : p < 24) (hj : j < 3) : j_term.Does O [x, i, k, p, j] [r, key, rid] fun _ out =>
      IsV (out 0) 10 ((termIn (o.ro (.key key.toList (.late g (lo a b) (hi a b) false))) a b p j y).getD · 0) := by
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have sr : rid.size = 64 := by rw [size_of_toList hr, E2E.PF.bytesOf_length]
  have bx : x < 16291530649 := q.1 ▸ valP_lt y
  obtain ⟨F, hF⟩ : ∃ F, F = valP o key.toList (.late g (lo a b) (hi a b) false) := ⟨_, rfl⟩
  have en : ∀ z, rowNo a b p 0 - 60 + (60 + z) = rowNo a b p z := fun z => by unfold rowNo; omega
  vc_start
  vc_call late_at O T q.2 size_zeros hk hr (show p < 32 by omega)
  obtain ⟨v1, v2, v3⟩ := h_j_late
  rw [← hF] at v3
  vc_call j_up.spec O (p := Fields.P) x Md.P bx
  have u1 : u < 16291530649 := h_j_up.1
  vc_for Fill r r₀ (fun e => (F (rowNo a b p (20 * j + e)) * y + F (rowNo a b p (20 * j + 10 + e))).val) e
  · exact Fill.start
  · have b1 := v2 (60 + 20 * j + e)
    have b2 := v2 (70 + 20 * j + e)
    vc_call j_montp.spec O (rd v (60 + 20 * j + e)) u (by omega) u1
    vc_call j_add.spec O (p := Fields.P) _ _ Md.P h_j_montp.1 b2
    vc
    refine inv.wr (by omega) (term_alg (m := j_montp_r) (q.1 ▸ h_j_up.2) ?_ ?_)
    · rw [← en, ← v3 _ (by omega), ← Nat.add_assoc]; exact h_j_montp.2
    · rw [← en, ← v3 _ (by omega), show 60 + (20 * j + 10 + e) = 70 + 20 * j + e by omega]; exact h_j_add
  · vc
    exact (inv.is (by omega)).congr fun e he => by rw [termIn]; dsimp only; rw [late_tab _ _ he, hF]; rfl
theorem ticket_at (T : Tied O o) {t key rid y : Vec} {g : Y} {a c : Place} {i k p j : Nat} {ys : List FP} (q : i = a.val ∧ k = c.val) (hv : t.size = 32)
    (hk : key.size = 64 ∧ Bnd key 256) (hr : rid.toList = bytesOf g) (hy : ys.length = 11 ∧ IsV y 11 (ys.getD · 0)) (hn : p < 256 ∧ j < 256) :
    j_ticket.Does O [i, k, p, j] [t, key, rid, y] fun _ out => (out 0).toList = (o.ro (.key key.toList (ticketCall g a c p j ys))).take 32 := by
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have bk : k < 256 := q.2 ▸ c.isLt
  have sr : rid.size = 64 := by rw [size_of_toList hr, E2E.PF.bytesOf_length]
  have sy := hy.2.size
  obtain ⟨L, hL⟩ : ∃ L : List FP, L = nat c.val :: nat p :: nat j :: ys := ⟨_, rfl⟩
  have ll : L.length = 14 := by rw [hL]; simp [hy.1]
  have iu : IsV (splice (wr (wr (wr (Lang.zeros 14) 0 k) 1 p) 2 j) 3 y) 14 (L.getD · 0) := ⟨by simp, fun z hz => by
    show _ = (L.getD z 0).val
    rw [hL]
    match z, hz with
    | 0, _ => rw [rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by simp), ← q.2]; exact (val_nat (p := Fields.P) (Nat.lt_trans bk (by decide))).symm
    | 1, _ => rw [rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_same (by simp)]; exact (val_nat (p := Fields.P) (Nat.lt_trans hn.1 (by decide))).symm
    | 2, _ => rw [rd_splice_out (by omega), rd_wr_same (by simp)]; exact (val_nat (p := Fields.P) (Nat.lt_trans hn.2 (by decide))).symm
    | z + 3, hz => rw [rd_splice_in (by omega) (by omega) (by simp; omega)]; exact hy.2.get (i := z) (by omega)⟩
  have et : tab 14 (L.getD · 0) = L := List.ext_getElem (by simp [tab, ll]) fun z h1 h2 => by
    simp [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  vc_start
  vc_step 4
  vc_call pack_spec O Md.P iu (show (Lang.zeros 63).size = _ by rw [size_zeros, lenZ_P]; rfl) (by decide)
  rw [et, encZ_P] at h_j_pack
  vc_step 1
  vc_call j_tag_at O T g .acc a a ⟨L, []⟩ ⟨q.1, q.1, ll.symm, rfl⟩ hv hk hr ⟨show (wr (Lang.zeros 1) 0 14).toList = [14] by decide +kernel, trivial⟩
    ⟨h_j_pack.trans (List.append_nil _).symm, show L.length < _ by omega, show 0 < _ by decide⟩
  vc
  rw [h_j_tag, hL]; rfl
end Threshold.JPf
