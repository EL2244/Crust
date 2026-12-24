import CoordinatorProg.RBase
import MoulinProg.SBase
/-! Buffers that are written from left to right, and the form of replies. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
variable {y e f n v : Nat} {p q : Bytes} {c t : Vec}

theorem Blank.mono (B : Blank a y) (h : y ≤ e) : Blank a e := ⟨B.1, B.2.1, fun z hz => B.2.2 z (by omega)⟩
theorem Blank.put (B : Blank a y) (P : Put a b y p e) : Blank b e := ⟨P.size.trans B.1, P.bnd, P.zero⟩
theorem Put.trans (P : Put a b y p e) (Q : Put b c e q f) : Put a c y (p ++ q) f := by
  have h1 := P.has.2
  have h2 := Q.has.2
  refine ⟨Q.size.trans P.size, Q.bnd, ⟨has_append.2 ⟨P.has.1.keep Q.size fun z _ hz => Q.keep z (by omega), h1 ▸ Q.has.1⟩, ?_⟩,
    fun z hz => (Q.keep z (by omega)).trans (P.keep z hz), Q.zero⟩
  rw [List.length_append]; omega
theorem Put.cast (P : Put a b y p e) (h : p = q) (g : e = f) : Put a b y q f := h ▸ g ▸ P
theorem Blank.zeros (B : Blank a y) (h : y + n ≤ 12288) : Put a a y (Out.zeros n) (y + n) := by
  have l : (Out.zeros n).length = n := List.length_replicate
  refine ⟨rfl, B.2.1, ⟨has_iff.2 ⟨by rw [l, B.1]; exact h, fun z hz => ?_⟩, by rw [l]⟩, fun _ _ => rfl, fun z hz => B.2.2 z (by omega)⟩
  rw [B.2.2 _ (by omega), Out.zeros, ← toList_zeros, getD_toList, rd_zeros]
theorem Blank.nil (B : Blank a y) (h : y ≤ 12288) : Put a a y [] y := B.zeros (n := 0) h
theorem Blank.wr (B : Blank a y) (h : y < 12288) (hv : v < 256) : Put a (wr a y v) y [v] (y + 1) := by
  have s := B.1
  refine ⟨size_wr, B.2.1.wr hv, ⟨has_iff.2 ⟨by rw [size_wr]; show y + 1 ≤ _; omega, fun z hz => ?_⟩, rfl⟩, fun z hz => rd_wr_ne (by omega),
    fun z hz => (rd_wr_ne (by omega)).trans (B.2.2 z (by omega))⟩
  obtain rfl : z = 0 := by simpa using hz
  exact rd_wr_same (by omega)
theorem Blank.splice (B : Blank a y) (ht : t.size = n) (h : y + n ≤ 12288) (bt : Bnd t 256) : Put a (splice a y t) y t.toList (y + n) := by
  have s := B.1
  exact ⟨size_splice, B.2.1.splice bt, ⟨Has.splice (by omega), by rw [length_toList', ht]⟩, fun z hz => rd_splice_out (by omega),
    fun z hz => (rd_splice_out (by omega)).trans (B.2.2 z (by omega))⟩
/-- m zeros, the byte v, and n zeros. -/
theorem Blank.mid (B : Blank a y) {z m : Nat} (hz : z = y + m) (h : z + 1 + n ≤ 12288) (hv : v < 256) :
    Put a (Lang.wr a z v) y (Out.zeros m ++ [v] ++ Out.zeros n) (z + 1 + n) := by
  subst hz
  have p1 := B.zeros (n := m) (by omega)
  have p2 := (B.put p1).wr (by omega) hv
  exact (p1.trans p2).trans (((B.put p1).put p2).zeros h)
theorem Put.whole (P : Put a b 0 p e) : (slice b 0 e).toList = p := by
  have := P.has.1.slice
  rwa [← Nat.zero_add p.length, ← P.has.2] at this

theorem ec_ids {L : List Place} (h : L.Pairwise (· < ·)) {P : Place → Bool} (g : ∀ z, P z = true ↔ z ∈ L) : ids.filter P = L := by
  have s : (ids.filter P).Pairwise (· < ·) := (List.pairwise_lt_finRange 256).sublist List.filter_sublist
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ u v => absurd u (Fin.lt_asymm v)) s h ?_
  refine (List.perm_ext_iff_of_nodup (s.imp fun u => Fin.ne_of_lt u) (h.imp fun u => Fin.ne_of_lt u)).2 fun z => ?_
  rw [List.mem_filter, g]
  exact ⟨And.right, fun m => ⟨List.mem_finRange z, m⟩⟩
theorem ec_le2 (h : n < 256) : le 2 n = [n] ++ Out.zeros 1 := by
  show [n / 256 ^ 0 % 256, n / 256 ^ 1 % 256] = [n, 0]
  rw [show n / 256 ^ 0 % 256 = n by omega, show n / 256 ^ 1 % 256 = 0 by omega]
theorem ec_vec (z : List FP) (h : z.length < 256) : encV ⟨z, []⟩ = Out.zeros 0 ++ [z.length] ++ Out.zeros 7 ++ encP z := by
  have e : le 4 z.length = [z.length, 0, 0, 0] := by
    generalize z.length = n at h
    show [n / 256 ^ 0 % 256, n / 256 ^ 1 % 256, n / 256 ^ 2 % 256, n / 256 ^ 3 % 256] = _
    rw [show n / 256 ^ 0 % 256 = n by omega, show n / 256 ^ 1 % 256 = 0 by omega, show n / 256 ^ 2 % 256 = 0 by omega, show n / 256 ^ 3 % 256 = 0 by omega]
  rw [encV, e, body]
  show _ ++ le 4 0 ++ (encP z ++ []) = _
  rw [List.append_nil, show le 4 0 = [0, 0, 0, 0] by decide]; rfl
theorem ec_ent {z : Place} (hz : z ∈ s.S) : (common s D k).ents z = ⟨tab (s.len k) ((val D k (ptP z)).getD · 0), []⟩ := if_pos hz
theorem ec_common (H : Hd o s hd) : encC (common s D k) = Out.zeros 8 ++ [s.S.length] ++ Out.zeros 1 ++
    (s.S.flatMap fun z => [z.val] ++ encV ((common s D k).ents z)) ++ Out.zeros 1 := by
  have w := H.ok.2.2.1
  have l := (H.sizes.2.2.2.1 k).1
  have f : (ids.filter fun j => ((common s D k).ents j).p ≠ [] ∨ ((common s D k).ents j).q ≠ []) = s.S := ec_ids H.sorted.1 fun z => by
    rw [decide_eq_true_iff]
    by_cases c : z ∈ s.S
    · rw [ec_ent c]
      exact ⟨fun _ => c, fun _ => .inl fun e => by have := congrArg List.length e; rw [length_tab] at this; simp at this; omega⟩
    · rw [show (common s D k).ents z = .nil from if_neg c]
      exact ⟨fun e => e.elim (fun e => absurd rfl e) fun e => absurd rfl e, fun e => absurd e c⟩
  rw [encC, encE, f, ec_le2 (by omega), show encV (common s D k).sum = Out.zeros 8 from (by decide : encV .nil = Out.zeros 8)]
  simp only [List.append_assoc]
  rfl
theorem ec_nil : encE (fun _ => E2E.Vec.nil) = [0, 0] := by
  have f : ids.filter (fun _ => decide ((E2E.Vec.nil).p ≠ [] ∨ (E2E.Vec.nil).q ≠ [])) = [] := List.filter_eq_nil_iff.2 fun _ _ => by simp [E2E.Vec.nil]
  rw [encE, f]; rfl
theorem ec_slab (z : Bytes) : (slab z y n).length = n := length_tab ..
theorem ec_echo (H : Hd o s hd) (hi : i < s.S.length) (z : Bytes) : echo s D k (s.at i) z = encC (common s D k) ++
    (Out.zeros 22 ++ [s.S.length - 1] ++ Out.zeros 1) ++ ((s.peers (s.at i)).flatMap fun w =>
      (if 1 = 1 then [w.val] else []) ++ if (D.partySlot (s.at i)).gave w then etag s D k w (s.at i) else Out.zeros 32) ++ z := by
  have w := H.ok.2.2.1
  generalize ht : (fun u => if u ∈ s.peers (s.at i) then (if (D.partySlot (s.at i)).gave u then etag s D k u (s.at i) else Out.zeros 32) else []) = t
  have f : ids.filter (t · ≠ []) = s.peers (s.at i) := ec_ids (H.sorted.1.sublist List.filter_sublist) fun u => by
    rw [decide_eq_true_iff, ← ht]
    by_cases c : u ∈ s.peers (s.at i)
    · refine ⟨fun _ => c, fun _ e => ?_⟩
      have := congrArg List.length e
      simp only [if_pos c] at this
      split at this
      · rw [etag, ec_slab] at this; cases this
      · cases this
    · exact ⟨fun e => absurd (if_neg c) e, fun e => absurd e c⟩
  have g : ((s.peers (s.at i)).flatMap fun j => j.val :: t j) = (s.peers (s.at i)).flatMap fun w =>
      (if 1 = 1 then [w.val] else []) ++ if (D.partySlot (s.at i)).gave w then etag s D k w (s.at i) else Out.zeros 32 := by
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    rw [← ht]; simp only [if_pos hj, if_true]; rfl
  show encC (common s D k) ++ (encE (fun _ => E2E.Vec.nil) ++ encE (fun _ => E2E.Vec.nil) ++ encE (fun _ => E2E.Vec.nil) ++ encV ⟨[], []⟩ ++ encV .nil ++ encT _) ++ z ++ [] = _
  rw [ht, encT, f, g, ec_nil, (H.peer hi hi).2, ec_le2 (by omega), List.append_nil]
  simp only [List.append_assoc]
  rfl
/-- The peers of i among the first u holders. -/
noncomputable def ecBefore (s : Sheet) (i u : Nat) : List Place := (s.S.take u).filter (· ≠ s.at i)
theorem ec_step (H : Hd o s hd) (hi : i < s.S.length) (hu : u < s.S.length) :
    ecBefore s i (u + 1) = ecBefore s i u ++ if u = i then [] else [s.at u] := by
  rw [ecBefore, H.take hu, List.filter_append, ecBefore]
  split
  · next c => rw [c, List.filter_cons_of_neg (by simp)]; rfl
  · next c => rw [List.filter_cons_of_pos (by simpa using mt (H.inj hu hi).1 c)]; rfl
theorem ec_end : ecBefore s i s.S.length = s.peers (s.at i) := by rw [ecBefore, List.take_length]; rfl
theorem ec_len (H : Hd o s hd) (hi : i < s.S.length) (u : Nat) : (ecBefore s i u).length ≤ 127 := by
  have : (ecBefore s i u).length ≤ (s.peers (s.at i)).length := ((List.take_sublist ..).filter _).length_le
  have := (H.peer hi hi).2
  have := H.ok.2.2.1
  omega
theorem ec_gave (H : Hd o s hd) (S : PartySlots s D sec) (hi : i < s.S.length) (hu : u < s.S.length) :
    rd sec (262144 * i + 128 + u) = 1 ↔ (D.partySlot (s.at i)).gave (s.at u) = true := by
  have w := H.ok.2.2.1
  have g := (S.2.2 i hi).data.gave u hu
  rw [← partySlot_rd (by omega), ← Nat.add_assoc] at g
  rw [g]; exact @bit_eq_one _ (_)
theorem ec_grow {A R : List FP} {z : FP} (hn : n = A.length) (hR : R.length = 10) (h0 : ∀ w, rd a w = (A.getD w 0).val) (h1 : rd b n = z.val)
    (h2 : ∀ w, w < 10 → rd b (n + 1 + w) = (R.getD w 0).val) (h3 : ∀ w, w < n ∨ n + 11 ≤ w → rd b w = rd a w) (w : Nat) :
    rd b w = ((A ++ z :: R).getD w 0).val := by
  simp only [List.getD_eq_getElem?_getD] at *
  by_cases c : w < n
  · rw [h3 w (.inl c), h0, List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by omega), ← hn]
  by_cases d : w = n
  · rw [d, h1, Nat.sub_self]; rfl
  obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - n - 1, by omega⟩
  rw [show n + 1 + r - n = r + 1 by omega, List.getElem?_cons_succ]
  by_cases g : r < 10
  · exact h2 r g
  · rw [h3 _ (.inr (by omega)), h0, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
/-- The term of position u for row j of position i. -/
theorem ec_term (H : Hd o s hd) (S : PartySlots s D sec) (hi : i < s.S.length) (hu : u < s.S.length) (hj : j < 3) (hn : n = s.slot (s.at u) (s.at i))
    (lt : n < s.S.length - 1) : Wd 8 (slice sec (262144 * u + 4104 + 30720 * j + 80 * n) 80) 0 10 ((term s D (s.at i) j (s.at u)).getD · 0) := by
  obtain ⟨z1, z2, -⟩ := H.sizes
  have d := (S.2.2 u hu).data
  have g := d.ent (2 + j) (by omega)
  rw [entAt, cap, if_neg (by omega), if_neg (by omega)] at g
  have g2 := (g.sub (k := 1 + 10 * n) (m := 10) (by omega)).slice (u := 4104 + 30720 * j + 80 * n) (l := 80) (by omega) (by omega) (by rw [d.size]; omega)
  rw [show 4096 + 30720 * (2 + j - 2) + 8 * (1 + 10 * n) - (4104 + 30720 * j + 80 * n) = 0 by omega, ← partySlot_slice (by omega)] at g2
  rw [show 262144 * u + 4104 + 30720 * j + 80 * n = 262144 * u + (4104 + 30720 * j + 80 * n) by omega]
  exact g2.congr fun e he => by rw [Out.term, sf_get he, hn]
end Threshold.RPf
