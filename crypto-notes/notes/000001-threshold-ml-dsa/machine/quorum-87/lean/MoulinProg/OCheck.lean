import MoulinProg.ODid
import MoulinProg.OLate
/-! The check of terms. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {V I : List Nat} {e x t : Nat} {φ : RPhase}

/-- The answer for one peer. -/
noncomputable def slotOf (o : Ops) (P : SP) (rid : Y) (p h : Nat) (ys : List FP) (x : Place × Nat) : Bytes :=
  if TermOk P.out p h x.1 (slot11 ys x.2) then List.replicate 32 0 else (o.ro (.key (P.pk x.1) (ticketCall rid P.i x.1 p h (slot11 ys x.2)))).take 32
theorem slot_get (ys : List FP) (c : Nat) {z : Nat} (hz : z < 11) : (slot11 ys c).getD z 0 = ys.getD (11 * c + z) 0 := by
  simp [slot11, List.getD_eq_getElem?_getD, List.getElem?_take, hz]
theorem list_iff {a b : Vec} {l m : List FP} (ha : IsV a 10 (l.getD · 0)) (hb : IsV b 10 (m.getD · 0)) (hl : l.length = 10) (hm : m.length = 10) :
    a = b ↔ m = l := by
  refine ⟨fun e => List.ext_getElem (by omega) fun z h1 h2 => ?_, fun e => Is.eq ha (e ▸ hb)⟩
  have := val_inj ((hb.get (i := z) (by omega)).symm.trans (e ▸ ha.get (i := z) (by omega)))
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this
set_option maxRecDepth 8000 in
private theorem said_shown (l : List Bytes) : l <+: Spec.shown .phase (.said l) := by
  unfold Spec.shown
  rw [if_neg (by simp)]
  exact List.prefix_refl _
theorem check_mono {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {A B : Nat → (Nat → Vec) → Events → Prop} (h : q.Shows O xs bs A)
    (g : ∀ r out ms, A r out ms → B r out ms) : q.Shows O xs bs B := fun u =>
  wp_mono (h u) (fun _ _ _ ⟨ms, e, r, h1, h2⟩ => ⟨ms, e, r, h1, g _ _ _ h2⟩) fun _ h => h
set_option maxRecDepth 8000 in
theorem check_raw (T : Tied O o) {x : Vec} {p h : Nat} {ys : List FP} (cx : HCtx U P hd sx) (hs : 85672 ≤ sec.size ∧ Bnd sec 256)
    (pk : ∀ g ∈ (U.par P.hd).S, g ≠ P.i → (slice sec (1704 + 64 * g.val) 64).toList = P.pk g) (hr : Has hd 480 (bytesOf rid)) (pr : Priv o U P rid)
    (hp : p < 24 ∧ h < 3) (hy : ys.length = 11 * (mates U P.hd P.i).length ∧ x.toList = encP ys) (ho : 108800 + word hd 272 + 4064 ≤ pub.size ∧ pub.size < 2 ^ 41) :
    j_check.Shows O [p, h] [pub, sec, hd, x] fun l out ms => ∃ b : Vec, b.toList = (mates U P.hd P.i).zipIdx.flatMap (slotOf o P rid p h ys) ∧
      ms = [.reveal b.toList] ∧ l = b.size ∧ b.size ≤ 4064 ∧ Bnd b 256 ∧ out 0 = splice pub (108800 + word hd 272) b := by
  obtain ⟨sk, bk⟩ := hs
  obtain ⟨n2, -, -, n7, -, -, m7, m3, -⟩ := cx.nums
  have s1 := cx.par.size; have b1 := cx.par.bnd
  have sr : (slice hd 480 64).toList = bytesOf rid := by have := hr.slice; rwa [E2E.PF.bytesOf_length] at this
  have ps := peer_step cx
  have pe := before_end cx
  have ml := mates_len cx
  have ok' := cx.ok
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have w2 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have ly : ys.length = 11 * (rd hd 7 - 1) := by omega
  have sx' : x.size = lenZ Fields.P (11 * (rd hd 7 - 1)) := by rw [size_of_toList hy.2, length_encP, lenZ_P, ly]
  clear cx
  vc_start
  vc_step 1
  vc_call unpack_spec O Md.P (l := ys) (n := 11 * (rd hd 7 - 1)) (a := Lang.zeros (11 * (rd hd 7 - 1))) size_zeros sx'
    (by omega) (by rw [hy.2, encZ_P]; exact List.prefix_refl _) (by omega)
  have su := h_j_unpack.size
  obtain ⟨Y, hY⟩ : ∃ Y, Y = splice (Lang.zeros 1397) 0 y' := ⟨_, rfl⟩
  have sY : Y.size = 1397 := by rw [hY, size_splice, size_zeros]
  have bY : Bnd Y 16291530649 := hY ▸ (Bnd.zeros (by decide)).splice h_j_unpack.bnd
  have vY : ∀ m, m < ys.length → rd Y m = (ys.getD m 0).val := fun m hm => by
    rw [hY, rd_splice_in (by omega) (by omega) (by rw [size_zeros]; omega)]; exact h_j_unpack.get (by omega)
  rw [← hY]
  vc_for c = (before U P k).length ∧ Bnd z 256 ∧ Has z 0 ((before U P k).zipIdx.flatMap (slotOf o P rid p h ys)) ∧
    ((before U P k).zipIdx.flatMap (slotOf o P rid p h ys)).length = 32 * c
  · exact ⟨by simpa [before], Bnd.zeros (by decide), ⟨Nat.zero_le _, rfl⟩, by simpa [before]⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_split
    · obtain ⟨g, mg, rj, gl, -, g1, g2⟩ := ps k (by simpa using hc)
      vc_step 1
      vc_split
      · have ne : g ≠ P.i := fun e => by rw [e] at rj; omega
        obtain ⟨g3, g4⟩ := g2 ne
        have ej : j = g.val := hj.trans rj
        have kk : (slice sec (1704 + 64 * j) 64).size = 64 ∧ Bnd (slice sec (1704 + 64 * j) 64) 256 := ⟨size_slice (by omega), bk.slice⟩
        have ek : (slice sec (1704 + 64 * j) 64).toList = P.pk g := ej ▸ pk g mg ne
        have l11 : (slot11 ys c).length = 11 := by rw [slot11, List.length_take, List.length_drop]; omega
        have S : IsV (slice Y (11 * c) 11) 11 ((slot11 ys c).getD · 0) := ⟨size_slice (by omega), fun m hm => by
          rw [rd_slice_lt hm, vY _ (by omega), ← slot_get ys c hm]⟩
        have S1 : IsV (slice Y (11 * c + 1) 10) 10 ((slot11 ys c).tail.getD · 0) := ⟨size_slice (by omega), fun m hm => by
          rw [rd_slice_lt hm, vY _ (by omega), Nat.add_assoc, ← slot_get ys c (by omega), Nat.add_comm 1]
          simp [List.getD_eq_getElem?_getD]⟩
        have S0 : rd Y (11 * c) = ((slot11 ys c).headD 0).val := by
          rw [vY _ (by omega), ← Nat.add_zero (11 * c), ← slot_get ys c (by omega)]; cases slot11 ys c <;> rfl
        vc_call term_at O T (a := P.i) (b := g) ⟨S0, n2, ej⟩ sz_r kk sr hp.1 hp.2
        rw [ek] at h_j_term
        have q : r = slice Y (11 * c + 1) 10 ↔ TermOk P.out p h g (slot11 ys c) :=
          (list_iff h_j_term S1 (by simp [termIn, tab]) (by rw [List.length_tail, l11])).trans
            (term_own pr (List.mem_filter.2 ⟨mg, by simpa using ne⟩) ok' hp.1 hp.2).symm
        vc_call j_same.spec O r (slice Y (11 * c + 1) 10) (h_j_term.size.trans S1.size.symm) (h_j_term.bnd.mono (by decide)) (S1.bnd.mono (by decide))
        have o1 : ok ≤ 1 := h_j_same ▸ bit_le
        vc_call ticket_at O T (a := P.i) (c := g) ⟨n2, ej⟩ sz_t kk sr ⟨l11, S⟩ ⟨by omega, by omega⟩
        rw [ek] at h_j_ticket
        have bt : Bnd t 256 := Pf.bnd_of_bytes h_j_ticket (take_bytes _ _)
        have lF : (slotOf o P rid p h ys (g, c)).length = 32 := by
          unfold slotOf; split
          · exact List.length_replicate
          · rw [← h_j_ticket, length_toList']; exact sz_t
        have vF : ∀ m, m < 32 → (slotOf o P rid p h ys (g, c)).getD m 0 = if ok = 1 then 0 else rd t m := fun m hm => by
          unfold slotOf
          by_cases y : TermOk P.out p h g (slot11 ys c)
          · rw [if_pos y, if_pos (h_j_same.trans (bit_pos (q.2 y))), ← toList_zeros, getD_toList, rd_zeros]
          · rw [if_neg y, if_neg (by rw [h_j_same, bit_neg (mt q.1 y)]; decide), ← h_j_ticket, getD_toList]
        clear h_j_same
        vc_for Bnd z 256 ∧ (∀ m, m < 32 * c → rd z m = rd z₀ m) ∧ ∀ m, m < i → rd z (32 * c + m) = if ok = 1 then 0 else rd t m
        · exact ⟨i2, fun _ _ => rfl, fun m hm => by omega⟩
        · have := bt i
          vc
          refine ⟨inv.1.wr (by split <;> omega), fun m hm => by rw [rd_wr_ne (by omega)]; exact inv.2.1 m hm, fun m hm => ?_⟩
          by_cases y : m = i
          · rw [y, rd_wr_same (by omega)]; all_goals (split <;> split <;> omega)
          · rw [rd_wr_ne (by omega)]; exact inv.2.2 m (by omega)
        · vc
          rw [g3, List.zipIdx_append, List.flatMap_append, ← i1]
          simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, List.length_append, List.length_singleton]
          refine ⟨by omega, inv.1, has_append.2 ⟨i3.keep (by omega) fun m _ hm => inv.2.1 m (by omega), has_iff.2 ⟨by omega, fun m hm => ?_⟩⟩, by omega⟩
          rw [i4, Nat.zero_add, vF m (by omega)]; exact inv.2.2 m (by omega)
      · vc
        rw [g1 (Fin.ext (by omega))]
        exact ⟨i1, i2, i3, i4⟩
    · vc
      have q : rd hd 7 ≤ k := by simpa using hc
      rw [(pe _ (by omega)).1, ← (pe k q).1]
      exact ⟨i1, i2, i3, i4⟩
  · rw [(pe 128 m7).1] at inv
    obtain ⟨i1, i2, i3, i4⟩ := inv
    have bc : c ≤ 127 := by omega
    vc_step 2
    have ew : w = 108800 + word hd 272 := by rw [hw, h_load64.1, w2]
    vc
    have sb : (slice z 0 (32 * c)).size = 32 * c := size_slice (by omega)
    exact ⟨slice z 0 (32 * c), by rw [← i4]; exact i3.slice, rfl, by omega, by omega, i2.slice, by rw [← ew]⟩
set_option maxRecDepth 8000 in
theorem check_spec (T : Tied O o) (h : Up W U o P rid pub sec) (hφ : P.phases[t]? = some φ ∧ φ.over = false) {y : Vec} {j : Nat} {ys : List FP}
    (r3 : φ.r = 3 ∧ j < (nonces φ.I).length) (hy : ys.length = 11 * (mates U P.hd P.i).length ∧ y.toList = encP ys) :
    j_check.Shows O [phNo φ.I, j] [pub, sec, hdOf pub, y] fun l out ms => Did W U o .phase (check o U P rid φ j ys) pub (out 0) sec l ms := by
  obtain ⟨-, cs, k, -, -, -, sh, -⟩ := h.ready.batch
  have sp := sh.apart.shape φ (List.mem_of_getElem? hφ.1)
  have l3 : (nonces φ.I).length ≤ 3 := by have := sp.1.2.2.1; rw [length_nonces]; omega
  have f := h.st.fctx h.live h.keyed h.ready
  have s := h.st.base.size
  obtain ⟨-, z1, z2, z3, -⟩ := h.st.sizes
  have wd : word (hdOf pub) 272 = word pub 9008 := word_hdOf (by omega)
  refine check_mono O (check_raw O T (pub := pub) f.toHCtx ⟨s.2, h.st.base.bnd.2⟩ (fun g mg ne => ?_) f.late.1 f.late.2 ⟨by have := sp.2.1; omega, by omega⟩ hy
    ⟨by omega, z3⟩) fun l out ms ⟨b, e1, e2, e3, e4, e5, e6⟩ => ?_
  · have := g.isLt
    rw [← f.pk g mg ne, pkAt, cut, ← toList_slice, ksOf, slice_slice (by omega), Nat.zero_add]
  · have er : check o U P rid φ j ys = (.said [b.toList], P, none) := by rw [Spec.check, if_neg (fun c => c r3), e1]; rfl
    have eo : outOf (.said [b.toList]) = b.toList := by simp [outOf]
    have kp : ∀ z, z < 108800 + word pub 9008 → rd (splice pub (108800 + word pub 9008) b) z = rd pub z := fun z hz => rd_splice_out (.inl hz)
    rw [er, e6, wd]
    exact ⟨⟨[b.toList], e2, said_shown _⟩, by rw [eo, length_toList']; exact e3, by rw [eo]; exact Has.splice (by omega), rfl, nofun,
      (kp 0 (by omega)).trans h.st.four, word_keep fun z _ _ => kp z (by omega),
      (h.same ⟨size_splice, h.st.base.bnd.1.splice e5⟩ fun z hz => .inl (kp z hz)).rep⟩
end Threshold.JPf
