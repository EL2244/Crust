import MoulinProg.OPick2
import Prog.Proof.Sample
import Prog.Proof.Tests3
/-! Contracts of the selection. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (O : Oracle)

theorem next_cand {s : Nat → Int} {v : Nat → Nat} {t k : Nat} (ht : t < 32) (hk : k < 8192) (hs : ∀ i, i < 8192 → s i < 4294967295)
    (hv : ∀ i, i < 8192 → (v i : Int) = if i ∈ ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before s)).take t then 4294967295 else s i)
    (h : ∀ i, i < 8192 → v k < v i ∨ (v k = v i ∧ k ≤ i)) :
    ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before s))[t]? = some k := by
  have b : ∀ a b, Sig.Assemble.before s a b = true ↔ (s a < s b ∨ (s a = s b ∧ a ≤ b)) := fun a b => by
    simp [Sig.Assemble.before]
  have pw := List.pairwise_mergeSort (le := Sig.Assemble.before s) (fun x y z h1 h2 => by rw [b] at h1 h2 ⊢; omega)
    (fun x y => by rw [Bool.or_eq_true, b, b]; omega) (List.range (2 ^ 13))
  have pm := List.mergeSort_perm (List.range (2 ^ 13)) (Sig.Assemble.before s)
  have mem : ∀ x, x ∈ (List.range (2 ^ 13)).mergeSort (Sig.Assemble.before s) ↔ x < 8192 := fun x => by
    rw [List.mem_mergeSort, List.mem_range, show 2 ^ 13 = 8192 from rfl]
  have nd := pm.nodup_iff.2 List.nodup_range
  have ln := pm.length_eq
  rw [List.length_range] at ln
  generalize (List.range (2 ^ 13)).mergeSort (Sig.Assemble.before s) = l at *
  have lt : t < l.length := by omega
  have sp : l = l.take t ++ l[t] :: l.drop (t + 1) := by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  rw [List.getElem?_eq_getElem lt]
  have hx := (mem l[t]).1 (List.getElem_mem lt)
  have mk := (mem k).2 hk
  generalize l[t] = x at *
  generalize l.take t = u at *
  generalize l.drop (t + 1) = r at *
  subst sp
  have nx : x ∉ u := fun c => (List.nodup_append.1 nd).2.2 x c x (by simp) rfl
  have vx := hv x hx
  have vk := hv k hk
  have := h x hx
  have := hs x hx
  rw [if_neg nx] at vx
  have nk : k ∉ u := fun c => by rw [if_pos c] at vk; omega
  rw [if_neg nk] at vk
  rcases List.mem_append.1 mk with c | c
  · exact absurd c nk
  · rcases List.mem_cons.1 c with c | c
    · rw [c]
    · have := (b _ _).1 ((List.pairwise_cons.1 (List.pairwise_append.1 pw).2.1).1 k c)
      congr 1; omega
theorem take_cut (y : Y) : bytesOf (Vecs.cut48 y) = (bytesOf y).take 48 := by
  apply List.ext_getElem <;> simp [bytesOf, Vecs.cut48]
theorem sib_cut {o : Ops} (T : Tied O o) (y : Y) : Pf.sib O (bytesOf (Vecs.cut48 y)) = o.E.chal y := by
  have e : bytesOf (fun i : Fin 32 => y ⟨i.val, by omega⟩) = (bytesOf y).take 32 := by
    apply List.ext_getElem <;> simp [bytesOf]
  have a : Pf.sib O (bytesOf (Vecs.cut48 y)) = Pf.sib O ((bytesOf y).take 32) := by
    unfold Pf.sib; rw [take_cut, List.take_take, List.take_take]; rfl
  rw [a, ← e, T.sib, e]; rfl
/-- The pair that the points give under the oracle H. -/
noncomputable def selH (o : Ops) (pts : List Bytes) : Option (Sig.NP Int × Sig.NP Int) := selOf o.E pts (pts.map o.H)
/-- Row t of p is the packed w1 of candidate t. -/
def Cands (p : Vec) (A : Mat) (wt : Nat → Nat → Int) (n : Nat) : Prop := ∀ t, t < n → ∃ k, (best32 A wt)[t]? = some k ∧
  (slice p (768 * t) 768).toList = Sig.Encode.w1Encode (Sig.Assemble.w1Of A wt k)
attribute [local irreducible] Sig.Assemble.score Sig.Assemble.w1Of in
theorem cands_spec {p e w : Vec} {A : Mat} {wt : Nat → Nat → Int} (hp : p.size = 24576) (bp : Bnd p 256) (he : Pf.IsE e A) (hw : IsWt w wt) :
    j_cands.Does O [] [p, e, w] fun _ out => (out 0).size = 24576 ∧ Bnd (out 0) 256 ∧ Cands (out 0) A wt 32 := by
  have se : e.size = 6144 := he.1
  have sw : w.size = 1024 := hw.1.1
  vc_start
  vc_call scores_spec O size_zeros he hw
  have hs : ∀ i, i < 8192 → Sig.Assemble.score A wt i < 4294967295 := fun i hi => by
    have := h_j_scores.2.1 i; rw [← h_j_scores.2.2 i hi]; omega
  vc_for Bnd p 256 ∧ Bnd sc (2 ^ 32) ∧ Cands p A wt t ∧
      ∀ i, i < 8192 → (rd sc i : Int) = if i ∈ ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before (Sig.Assemble.score A wt))).take t
        then 4294967295 else Sig.Assemble.score A wt i
  · exact ⟨bp, h_j_scores.2.1.mono (by decide), fun _ h => by omega,
      fun i hi => by rw [List.take_zero, if_neg List.not_mem_nil]; exact h_j_scores.2.2 i hi⟩
  · obtain ⟨i2, i3, i5, i4⟩ := inv
    vc_step 2
    have kk : k < 8192 := h_j_least.1
    have nc := next_cand hi_t kk hs i4 h_j_least.2
    vc_call high_spec O sz_w1 he hw kk
    have b16 : Bnd w1 (2 ^ 6) := h_j_high.bnd (by decide) fun n _ => by
      have := Sig.Pack.high_range (Sig.Assemble.pk A wt k (n / 256) (n % 256))
      unfold Sig.Assemble.w1Of; omega
    vc
    have b1 : Bnd p' 256 := Pf.bnd_of_bytes h_pack Pm.pack_bytes
    rw [sz_w1, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_high] at h_pack
    refine ⟨i2.splice b1, i3.wr (by decide), fun u hu => ?_, fun i hi => ?_⟩
    · by_cases eu : u = t
      · subst eu
        exact ⟨k, by rw [best32, List.getElem?_take, if_pos hi_t, nc], by rw [slice_splice_same sz_p' (by omega), h_pack]⟩
      · rw [slice_splice_out (by omega)]; exact i5 u (by omega)
    · have := i4 i hi
      rw [List.take_add_one, nc, rd_wr]
      by_cases e : i = k
      · rw [if_pos (by omega), if_pos (by simp [e])]; rfl
      · rw [if_neg (by omega), this]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, e, or_false]
  · vc
    exact ⟨sz_p, inv.1, inv.2.2.1⟩
theorem distinct_spec {p : Vec} (hp : p.size = 24576) (bp : Bnd p 256) :
    j_distinct.Does O [] [p] fun r _ => r = bit (∀ t, t < 32 → ∀ u, u < t → slice p (768 * u) 768 ≠ slice p (768 * t) 768) := by
  vc_start
  vc
  vc_for ok = bit (∀ t', t' < t → ∀ u, u < t' → slice p (768 * u) 768 ≠ slice p (768 * t') 768)
  · exact (bit_pos fun _ h => by omega).symm
  · vc_for ok = bit ((∀ t', t' < t → ∀ u, u < t' → slice p (768 * u) 768 ≠ slice p (768 * t') 768) ∧
      ∀ u', u' < u → slice p (768 * u') 768 ≠ slice p (768 * t) 768)
    · exact inv.trans (bit_congr ⟨fun h => ⟨h, fun _ h => by omega⟩, And.left⟩)
    · vc_call same.spec O _ _ (by rw [size_slice (by omega), size_slice (by omega)]) bp.slice bp.slice
      vc_split
      · have e := bit_eq_one.1 (h_same ▸ hc)
        vc!
        exact (bit_neg fun h => h.2 u (by omega) e).symm
      · have e : slice p (768 * u) 768 ≠ slice p (768 * t) 768 := fun e => hc (h_same.trans (bit_pos e))
        vc!
        refine inv.trans (bit_congr ⟨fun h => ⟨h.1, fun v hv => ?_⟩, fun h => ⟨h.1, fun v hv => h.2 v (by omega)⟩⟩)
        by_cases ev : v = u
        · exact ev ▸ e
        · exact h.2 v (by omega)
    · vc!
      refine inv.trans (bit_congr ⟨fun h t' ht' => ?_, fun h => ⟨fun t' ht' => h t' (by omega), h t (by omega)⟩⟩)
      by_cases ev : t' = t
      · exact ev ▸ h.2
      · exact h.1 t' (by omega)
  · vc
    exact inv.trans (bit_same Iff.rfl)
theorem pts_at {p : Vec} {A : Mat} {wt : Nat → Nat → Int} (μ : Y) (h : Cands p A wt 32) {t : Nat} (ht : t < 32) :
    (pickPts A μ wt)[t]? = some (bytesOf μ ++ (slice p (768 * t) 768).toList) := by
  obtain ⟨k, e1, e2⟩ := h t ht
  rw [pickPts, List.getElem?_map, e1, e2]; rfl
theorem pts_len {p : Vec} {A : Mat} {wt : Nat → Nat → Int} (μ : Y) (h : Cands p A wt 32) : (pickPts A μ wt).length = 32 := by
  have a := (List.getElem?_eq_some_iff.1 (pts_at μ h (t := 31) (by decide))).1
  have b : (pickPts A μ wt).length ≤ 32 := by rw [pickPts, List.length_map, best32, List.length_take]; omega
  omega
theorem pts_nodup {p : Vec} {A : Mat} {wt : Nat → Nat → Int} (μ : Y) (h : Cands p A wt 32) :
    (pickPts A μ wt).Nodup ↔ ∀ t, t < 32 → ∀ u, u < t → slice p (768 * u) 768 ≠ slice p (768 * t) 768 := by
  have l := pts_len μ h
  have g : ∀ t (ht : t < (pickPts A μ wt).length), (pickPts A μ wt)[t] = bytesOf μ ++ (slice p (768 * t) 768).toList := fun t ht =>
    (List.getElem?_eq_some_iff.1 (pts_at μ h (by omega))).2
  rw [List.Nodup, List.pairwise_iff_getElem]
  refine ⟨fun H t ht u hu e => H u t (by omega) (by omega) hu (by rw [g, g, e]), fun H u t hu ht hl e => ?_⟩
  rw [g, g] at e
  exact H t (by omega) u hl (Array.toList_inj.1 (List.append_cancel_left e))
/-- The challenges S stand in seen. -/
def Seen (seen : Vec) (S : List (Sig.NP Int)) : Prop :=
  ∀ u (hu : u < S.length), (slice seen (256 * u) 256).toList = encChal S[u] ∧ Tern S[u].coeff
theorem mate_spec {seen x : Vec} {n : Nat} {S : List (Sig.NP Int)} {c : Sig.NP Int} (hs : seen.size = 8192) (h : Seen seen S) (hn : n = S.length) (l : n ≤ 32)
    (hx : x.toList = encChal c) (tc : Tern c.coeff) :
    j_mate.Does O [n] [seen, x] fun r _ => r ≤ n ∧ (S.find? fun c' => decide (rowL.Pairs c' c)) = S[r]? := by
  have sx := size_chal hx
  subst hn
  vc_start
  vc
  vc_for r ≤ S.length ∧ (r < S.length → r < u ∧ rowL.Pairs (S.getD r 0) c) ∧ ∀ v, v < r → v < u → ¬ rowL.Pairs (S.getD v 0) c
  · exact ⟨by omega, fun h => by omega, fun _ _ h => by omega⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have g : S.getD u 0 = S[u] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_u]; rfl
    vc_split
    · vc_call twin_spec O (h u hi_u).1 hx (h u hi_u).2 tc
      rw [← g] at h_j_twin
      vc_split
      · have e := bit_eq_one.1 (h_j_twin ▸ hc)
        vc!
        exact ⟨by omega, fun _ => ⟨by omega, e⟩, fun v a _ => i3 v (by omega) a⟩
      · have e : ¬ rowL.Pairs (S.getD u 0) c := fun e => hc (h_j_twin.trans (bit_pos e))
        vc!
        refine ⟨i1, fun a => by omega, fun v a b => ?_⟩
        by_cases ev : v = u
        · exact ev ▸ e
        · exact i3 v a (by omega)
    · vc!
      have := i2 (by omega)
      exact ⟨i1, fun _ => ⟨by omega, this.2⟩, fun v a _ => i3 v a (by omega)⟩
  · vc
    obtain ⟨i1, i2, i3⟩ := inv
    have g : ∀ v (hv : v < S.length), S.getD v 0 = S[v] := fun v hv => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
    refine ⟨i1, ?_⟩
    by_cases e : r < S.length
    · rw [List.getElem?_eq_getElem e, List.find?_eq_some_iff_getElem]
      refine ⟨decide_eq_true (g r e ▸ (i2 e).2), r, e, rfl, fun j hj => ?_⟩
      have := i3 j hj (by omega)
      rw [g j (by omega)] at this
      simpa using this
    · rw [List.getElem?_eq_none (by omega), List.find?_eq_none]
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have := i3 j (by omega) hj
      rw [g j hj] at this
      simpa using this
/-- The challenges that pass the filter, from candidate t on. -/
noncomputable def restC (o : Ops) (pts : List Bytes) (t : Nat) : List (Sig.NP Int) :=
  (((pts.drop t).map o.H).map o.E.chal).filter fun c => decide (rowL.Passes c)
theorem restC_step {o : Ops} {pts : List Bytes} {t : Nat} {x : Bytes} (h : pts[t]? = some x) :
    restC o pts t = if rowL.Passes (o.E.chal (o.H x)) then o.E.chal (o.H x) :: restC o pts (t + 1) else restC o pts (t + 1) := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [restC, List.drop_eq_getElem_cons l, e, List.map_cons, List.map_cons, List.filter_cons]
  simp only [decide_eq_true_eq]; rfl
attribute [local irreducible] pickPts Sig.Assemble.score Sig.Assemble.w1Of restC selH in
theorem pick_spec {o : Ops} (T : Tied O o) {d e w mu : Vec} {A : Mat} {wt : Nat → Nat → Int} {μ : Y} (hd : d.size = 512) (bd : Bnd d 256)
    (he : Pf.IsE e A) (hw : IsWt w wt) (hm : mu.toList = bytesOf μ) :
    j_pick.Does O [] [d, e, w, mu] fun r out => (out 0).size = 512 ∧ Bnd (out 0) 256 ∧
      match selH o (pickPts A μ wt) with
      | none => r = 0
      | some y => r = 1 ∧ (out 0).toList = encChal y.1 ++ encChal y.2 ∧ Tern y.1.coeff ∧ Tern y.2.coeff := by
  have se : e.size = 6144 := he.1
  have sw : w.size = 1024 := hw.1.1
  have sm : mu.size = 64 := by rw [size_of_toList hm, E2E.PF.bytesOf_length]
  vc_start
  vc_call cands_spec O size_zeros (Bnd.zeros (by decide)) he hw
  obtain ⟨p1, p2, p3⟩ := h_j_cands
  vc_call distinct_spec O p1 p2
  have ek : ok = bit (pickPts A μ wt).Nodup := h_j_distinct.trans (bit_same (pts_nodup μ p3).symm)
  have at' := fun t ht => pts_at μ p3 (t := t) ht
  have ln := pts_len μ p3
  have g1 : ok = 1 → selH o (pickPts A μ wt) = firstPair [] (restC o (pickPts A μ wt) 0) := fun h => by
    unfold selH restC; rw [selOf, if_pos (bit_eq_one.1 (ek ▸ h))]; rfl
  have g0 : ok ≠ 1 → selH o (pickPts A μ wt) = none := fun h => by
    unfold selH; rw [selOf, if_neg fun c => h (ek.trans (bit_pos c))]
  have g2 : restC o (pickPts A μ wt) 32 = [] := by unfold restC; rw [List.drop_of_length_le (by omega)]; rfl
  clear h_j_distinct ek p3
  generalize selH o (pickPts A μ wt) = G at *
  generalize pickPts A μ wt = pts at *
  vc
  vc_for got ≤ 1 ∧ n ≤ t ∧ Bnd d 256 ∧ Bnd seen 256 ∧ (got = 0 → ok = 1 → ∃ S, n = S.length ∧ Seen seen S ∧ G = firstPair S (restC o pts t)) ∧
    (got = 1 → ∃ y, G = some y ∧ d.toList = encChal y.1 ++ encChal y.2 ∧ Tern y.1.coeff ∧ Tern y.2.coeff)
  · exact ⟨by omega, by omega, bd, Bnd.zeros (by decide), fun _ h => ⟨[], rfl, nofun, g1 h⟩, nofun⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    vc_split
    · obtain ⟨S, s1, s2, s3⟩ := i5 hc.2 hc.1
      have g00 := hc.2
      vc_step 2
      have ht := sib_tern O ct.toList
      vc_call narrow.spec O _ _ _ sz_x h_ball ht
      have lp : (mu.toList ++ (slice p (768 * t) 768).toList).length ≠ 32 := by
        rw [List.length_append, hm, E2E.PF.bytesOf_length, length_toList', size_slice (by omega)]; omega
      rw [Pf.stream_48, T.H _ lp, hm] at xof_ct
      rw [restC_step (at' t hi_t)] at s3
      generalize o.H (bytesOf μ ++ (slice p (768 * t) 768).toList) = y at xof_ct s3
      have ec : Pf.sib O ct.toList = o.E.chal y := by rw [xof_ct]; exact sib_cut O T y
      rw [ec] at ht h_narrow
      have ed : x.toList = encChal (o.E.chal y) := h_narrow.toList
      have bx : Bnd x 256 := h_narrow.bnd (by decide) fun _ _ => enc_lt (by decide)
      generalize o.E.chal y = z at *
      vc_call filter_spec O ed ht
      vc_split
      · rw [if_pos (bit_eq_one.1 (h_j_filter ▸ hc)), firstPair] at s3
        vc_call mate_spec O sz_seen s2 s1 (by omega) ed ht
        obtain ⟨m1, m2⟩ := h_j_mate
        rw [m2] at s3
        vc_split
        · have lu : u < S.length := by omega
          rw [List.getElem?_eq_getElem lu] at s3
          have su : (slice seen (256 * u) 256).size = 256 := size_slice (by omega)
          vc
          refine ⟨by omega, by omega, (i3.splice i4.slice).splice bx, i4.splice bx, nofun, fun _ => ⟨_, s3, ?_, (s2 u lu).2, ht⟩⟩
          rw [toList_split (n := 256) (m := 256) (by rw [size_splice, size_splice, sz_d]), slice_splice_out (by omega),
            slice_splice_same su (by omega), slice_splice_same sz_x (by rw [size_splice]; omega), (s2 u lu).1, ed]
        · rw [List.getElem?_eq_none (by omega)] at s3
          vc!
          refine ⟨i1, by omega, i3, i4.splice bx, fun _ _ => ⟨S ++ [z], by rw [List.length_append, ← s1]; rfl, fun v hv => ?_, s3⟩, i6⟩
          by_cases ev : v < S.length
          · rw [List.getElem_append_left ev, slice_splice_out (by omega)]; exact s2 v ev
          · have e : 256 * v = 256 * n := by rw [List.length_append, List.length_singleton] at hv; omega
            rw [List.getElem_append_right (by omega), e, slice_splice_same sz_x (by omega)]
            simp only [List.getElem_singleton]
            exact ⟨ed, ht⟩
      · rw [if_neg fun a => hc (h_j_filter.trans (bit_pos a))] at s3
        vc
        exact ⟨i1, by omega, i3, i4, fun _ _ => ⟨S, s1, s2, s3⟩, i6⟩
    · vc
      exact ⟨i1, by omega, i3, i4, fun a b => absurd ⟨b, a⟩ hc, i6⟩
  · vc
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    refine ⟨sz_d, i3, ?_⟩
    by_cases c : got = 1
    · obtain ⟨y, e1, e2⟩ := i6 c
      rw [e1]; exact ⟨c, e2⟩
    · have z : got = 0 := by omega
      by_cases k : ok = 1
      · obtain ⟨S, -, -, e⟩ := i5 z k
        rw [e, g2, firstPair]; exact z
      · rw [g0 k]; exact z
end Threshold.JPf
