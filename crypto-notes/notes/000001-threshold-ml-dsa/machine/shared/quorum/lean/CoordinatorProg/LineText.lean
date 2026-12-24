import CoordinatorProg.LineLens
/-! The tests on one answer. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {i : Place}
open Seal

theorem fc_bit {p : Prop} {_ : Decidable p} : bit p ≤ 1 := by unfold bit; split <;> omega
theorem fc_and {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) : bit p &&& bit q = bit r := by
  by_cases a : p <;> by_cases b : q <;> by_cases d : r <;> simp_all [bit]
theorem among_spec {R : Par} {hd : Vec} {m y : Nat} (h : Params R i hd) (hm : m ≤ R.places.length) :
    l_among.Does O [m, y] [hd] fun r _ => r = bit (∃ u ∈ span R 0 m, u ≠ i ∧ y = u.val) := by
  have sh := h.size; have bh := h.bnd; have me := h.par.2.1
  have pl : R.places.length ≤ 592 := by have := h.places.1; simp at this; omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y := ⟨_, rfl⟩
  vc_start
  vc
  vc_for r = bit (∃ u ∈ span R 0 k, Y = u.val)
  · exact (bit_neg fun ⟨_, m, _⟩ => by simp [span] at m).symm
  · have : r ≤ 1 := inv ▸ fc_bit
    have lt : k < R.places.length := by omega
    have sp : span R 0 (k + 1) = span R 0 k ++ [R.places[k]] := by have := Seal.span_succ R (a := 0) (k := k) (by omega); simpa using this
    vc
    rw [hr, inv, bor, h.at lt, sp, hY]
    refine bit_congr ⟨fun z => z.elim (fun ⟨u, a, b⟩ => ⟨u, List.mem_append_left _ a, b⟩) fun e => ⟨_, by simp, e.symm⟩, fun ⟨u, a, b⟩ => ?_⟩
    exact (List.mem_append.1 a).imp (fun a => ⟨u, a, b⟩) fun a => by rw [← List.mem_singleton.1 a, b]
  · have : r ≤ 1 := inv ▸ fc_bit
    vc
    rw [inv, band, hY, me]
    exact bit_congr ⟨fun ⟨⟨u, a, b⟩, d⟩ => ⟨u, a, fun e => d (e ▸ b), b⟩, fun ⟨u, a, d, b⟩ => ⟨⟨u, a, b⟩, fun e => d (Fin.ext (b.symm.trans e))⟩⟩
theorem seeds_spec (T : Tied O o) {hd s hs : Vec} {m : Nat} {y : Y} (sh : hd.size = 608) (me : rd hd 2 = i.val) (hy : Has hd 416 (bytesOf y))
    (ss : s.size = 512) (bs : Bnd s 256) (st : hs.size = 7680) (bt : Bnd hs 256) (hm : m ≤ 8) :
    l_seeds.Does O [m] [hd, s, hs] fun r _ => r = bit (∀ t, t < m → ∃ u, u < 40 ∧
      (o.ro (.key (cut s.toList (64 * t) 64) (.seedHash y i u))).take 192 = cut hs.toList (192 * u) 192) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat → Nat → Prop, Q = fun t u =>
    (o.ro (.key (cut s.toList (64 * t) 64) (.seedHash y i u))).take 192 = cut hs.toList (192 * u) 192 := ⟨_, rfl⟩
  have ey : (slice hd 416 64).toList = bytesOf y := by have := hy.slice; rwa [Fm.length_bytesOf] at this
  have il := i.isLt
  obtain ⟨I, hI⟩ : ∃ I, I = i.val := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = m := ⟨_, rfl⟩
  vc_start
  vc
  vc_for rd h 0 = 78 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = I ∧ Bnd h 256 ∧ ok = bit (∀ a, a < t → a < M → ∃ u, u < 40 ∧ Q a u)
  · exact ⟨by simp [rd_wr], by simp [rd_wr], by simp [rd_wr], by simp [rd_wr, hI, me], ((Bnd.zeros (by decide)).wr (by decide)).wr (by omega),
      (bit_pos nofun).symm⟩
  · obtain ⟨i0, i1, i2, i3, bH, ik⟩ := inv
    have : ok ≤ 1 := ik ▸ fc_bit
    vc_split
    · vc
      vc_for rd h 0 = 78 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = I ∧ Bnd h 256 ∧ hit = bit (∃ b, b < u ∧ Q t b)
      · exact ⟨i0, i1, i2, i3, bH, (bit_neg fun ⟨_, a, _⟩ => nomatch a).symm⟩
      · obtain ⟨j0, j1, j2, j3, bJ, jk⟩ := inv
        have : hit ≤ 1 := jk ▸ fc_bit
        vc
        have ev : v.toList = (o.ro (.key (cut s.toList (64 * t) 64) (.seedHash y i u))).take 192 := by
          rw [xof_v, cut, ← toList_slice, ← Tied.take T (c := .key (slice s (64 * t) 64).toList (.seedHash y i u))
            ⟨octs_of (size_slice (by omega)) bs.slice, by omega⟩ rfl (by decide), slice3 (by simp [sz_h]), slice2 (by simp [sz_h]), ey]
          refine congrArg (stream O .cshake · 192) ?_
          simp [rd_wr, sz_h, input, encKeyed, le2, j0, j1, j2, j3, hI]
        refine ⟨by simp [rd_wr, j0], by simp [rd_wr, j1], by simp [rd_wr, j2], by simp [rd_wr, j3], bJ.wr (by omega), ?_⟩
        have q : v = slice hs (192 * u) 192 ↔ Q t u := by
          rw [hQ]; dsimp only
          rw [← ev, cut, ← toList_slice]
          exact Array.toList_inj.symm
        rw [hhit, jk, h_same, bor]
        refine bit_congr ⟨fun z => z.elim (fun ⟨b, x, w⟩ => ⟨b, by omega, w⟩) fun e => ⟨u, by omega, q.1 e⟩, fun ⟨b, x, w⟩ => ?_⟩
        by_cases e : b = u
        · exact .inr (q.2 (e ▸ w))
        · exact .inl ⟨b, by omega, w⟩
      · obtain ⟨j0, j1, j2, j3, bJ, jk⟩ := inv
        have : hit ≤ 1 := jk ▸ fc_bit
        vc
        refine ⟨j0, j1, j2, j3, bJ, ?_⟩
        rw [hok, ik, jk]
        refine fc_and ⟨fun z a x w => ?_, fun z => ⟨fun a x w => z a (by omega) w, z t (by omega) (by omega)⟩⟩
        by_cases e : a = t
        · exact e ▸ z.2
        · exact z.1 a (by omega) w
    · vc
      exact ⟨i0, i1, i2, i3, bH, ik.trans (Fm.bc ⟨fun z a _ w => z a (by omega) w, fun z a x w => z a (by omega) w⟩)⟩
  · vc
    refine inv.2.2.2.2.2.trans (Fm.bc ?_)
    rw [hQ, hM]
    exact ⟨fun z a x => z a (by omega) x, fun z a _ x => z a x⟩
theorem fc_has {a : Vec} {x : Nat} {b : Bytes} (h : Has a 0 b) (hx : x ≤ b.length) : Has a x (b.drop x) := by
  have := (has_append.1 (show Has a 0 (b.take x ++ b.drop x) by rwa [List.take_append_drop])).2
  rwa [List.length_take_of_le hx, Nat.zero_add] at this
theorem fc_in {a : Vec} {x n : Nat} {b : Bytes} (h : Has a 0 b) (hx : x + n ≤ b.length) : cut a.toList x n = cut b x n := by
  rw [← h.2, fc_cut _ hx, Nat.zero_add]
/-- A process of the task at place i that is about to send message n. -/
noncomputable def fcAt (c : Lot) (i : Place) (n : Nat) : SP :=
  { p := (0, 0), hd := c.hd, name := none, i := i, nonce := default, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => [], round := n - 1 }
theorem peers_at {to hd : Vec} {n : Nat} (f : Fine c) (h : Params c.R i hd) (ht : to.size = 4) (hn : 1 ≤ n) :
    j_peers.Does O [n] [to, hd] fun _ out => (out 0).size = 4 ∧ rd (out 0) 2 = (peers c.U c.hd i n).length ∧ rd (out 0) 2 ≤ 255 ∧
      rd (out 0) 3 = bit (n = 18 ∧ i ∉ c.R.S) :=
  (j_peers.spec O c.U (fcAt c i n) to hd n ht h f.ok.1 f.sorted).mono fun _ _ x => ⟨x.1, x.2.2.2.1, x.2.2.2.2.1,
    (x.2.2.2.2.2.1 (show n = n - 1 + 1 by omega)).trans (bit_congr (by
      have k : c.R.k = 10 := (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      show (c.hd.kind = .reshare ∧ _) ∨ (c.hd.kind = .batch ∧ n - 1 = c.R.k + 7 ∧ i ∉ c.R.S) ↔ _
      rw [f.ok.2.2.1, k]
      exact ⟨fun z => z.elim (nomatch ·.1) fun z => ⟨by omega, z.2.2⟩, fun z => .inr ⟨rfl, by omega, z.2⟩⟩))⟩
theorem fc_listed (f : Fine c) (n : Nat) : RO.listed c.U c.hd n = (if 18 < n then c.R.S else c.R.places) ∧
    peers c.U c.hd i n = (RO.listed c.U c.hd n).filter (· ≠ i) := by
  have k : (c.U.par c.hd).k = 10 := (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, by rw [peers, if_neg fun z => by rw [f.ok.2.2.1] at z; exact nomatch z.1]⟩
  unfold RO.listed
  simp only [k, f.ok.2.2.1, true_and]
  rfl
theorem fc_seeds (f : Fine c) : (if c.R.kind = .batch ∧ i ∈ c.R.D then nPairs c.R else 0) = c.seedNo i := by
  obtain ⟨-, -, -, e4, -, e6, -, -, -, -, -, -, -, np, -, kb⟩ := Pk.task_eq f.ok.2.1 f.ok.1
  have K := (f.ok.1.K_ok kb).1
  have : c.R.task.Kc = 40 := by unfold Index.Task.Kc Index.Task.Ka; omega
  simp only [kb, true_and, np, this, Lot.seedNo]
end Threshold.JPf.Ln
