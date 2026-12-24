import Refine.GyreHelpedBatch.Proof.Circuit.SettleCopy
import Refine.GyreHelpedBatch.Proof.Circuit.SettleChars
/-! # The work after each round -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r : ℕ} {x : circuit.Attempts}
theorem weight_same (h : ∀ j : Fin 3, r ≠ 7 + 2 * j.val) : weightAt an (r + 1) = weightAt an r := funext fun p => by
  cases p <;> simp only [weightAt]
  rename_i k j
  have := h j
  exact if_congr (by omega) rfl rfl
theorem void_tests (h : ∀ j : Fin 3, r ≠ 7 + 2 * j.val) (s : Fin κ) :
    (∃ j k, 7 + 2 * j.val < r + 1 ∧ ans an (.inr (.test j k)) s = 0) ↔ ∃ j k, 7 + 2 * j.val < r ∧ ans an (.inr (.test j k)) s = 0 :=
  exists_congr fun j => exists_congr fun _ => and_congr_left fun _ => by have := h j; omega
theorem Rooted.next (h : Rooted t an r x) (hr : ∀ j : Fin 3, r ≠ 7 + 2 * j.val) : Rooted t an (r + 1) x :=
  ⟨weight_same hr ▸ h.delta, weight_same hr ▸ h.point, h.root⟩
/-- The state after the work of round `r`, which leaves the kept points and the drawn values as they are. -/
theorem Inv.next (h : Inv t A kid τ an r 2 x) (i : Usize) (hi : i.val = x.round.val + 1) {dl dp rt o1 o2 px pr sx sr d vd}
    (x' : circuit.Attempts) (e : x' = { x with round := i, delta := dl, delta_point := dp, root := rt, over_s := o1, over_s2 := o2,
                                               pick_xi := px, pick_r := pr, same_xi := sx, same_r := sr, d := d, void := vd })
    (hl : dl.val.length = 85334 * κ ∧ dp.val.length = 85334 ∧ rt.val.length = 4608 * κ ∧ o1.val.length = 5632 ∧ o2.val.length = 5632 ∧
      px.val.length = 1280 * κ ∧ pr.val.length = 1536 * κ ∧ sx.val.length = 1280 ∧ sr.val.length = 1536 ∧ d.val.length = 1536 * κ ∧
      vd.val.length = κ)
    (rooted : Rooted t an (r + 1) x') (cubed : 1 < r + 1 → Cubed t an x') (picked : 3 < r + 1 → Picked an x')
    (hd : 5 < r + 1 → ∀ (k : NK) (s : Fin κ), Is d.val[k * κ + s]! (an.o6 k s))
    (hv : ∀ s : Fin κ, vd.val[s.val]! = true ↔ voidAt an (r + 1) s) : Inv t A kid τ an (r + 1) 0 x' := by
  subst e
  have D := h.drawn (.inr (by norm_num))
  have L := h.fix.len
  refine ⟨⟨h.fix.range, h.fix.view, h.fix.lanes, h.fix.mat, h.fix.kid, h.fix.handed, fun F => by have := h.fix.sizes F; cases F <;> exact this,
    by simp only [hl, L]⟩, hi.trans (by rw [h.round]), fun _ => ⟨D.bit, D.trit, D.coin⟩, fun _ => rooted, cubed, picked, hd, hv,
    fun k hk => ?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num)⟩
  have := h.kept k ⟨by have := hk.1; omega, fun q => by have := hk.2 q; omega⟩
  unfold cell at this ⊢
  generalize slot k = c at this ⊢
  obtain ⟨F, n⟩ := c
  cases F <;> exact this
/-- The opened lanes of a round as one list of values. -/
theorem opened_cells (h : Inv t A kid τ an r 2 x) {X : Type} {l : List X} {f : X → ℕ} (hl : l.map f = List.range (nOpen r))
    (hn : nOpen r ≠ 0) (e : X → Opn) (he : ∀ p, rndO (e p) = r ∧ oi (e p) = f p) :
    ∃ o, Cells x.opened.val (nOpen r * κ) o ∧ ∀ p (s : Fin κ), o (f p * κ + s) = ans an (.inr (e p)) s := by
  have H (p) (s : Fin κ) : Is x.opened.val[f p * κ + s]! (ans an (.inr (e p)) s) := (he p).2 ▸ h.opened rfl _ (he p).1 s
  refine ⟨fun i => (x.opened.val[i]!.val : Fq), ⟨h.room (by norm_num) hn, fun i hi => ?_⟩, fun p s => (H p s).cast⟩
  obtain ⟨p, s, rfl⟩ := idx_onto hl hi
  exact is_of_lt (H p s).lt
/-- Flags by place are flags by name. -/
theorem flags_names {X : Type} {l : List X} {f : X → ℕ} {n : ℕ} (hl : l.map f = List.range n) (hm : ∀ p, p ∈ l) (P : ℕ → Prop)
    (s : Fin κ) : (∃ i < n * κ, i % κ = s ∧ P i) ↔ ∃ p, P (f p * κ + s) := by
  refine ⟨fun ⟨i, a, b, c⟩ => ?_, fun ⟨p, c⟩ => ⟨_, idx_lt (num_lt hl hm p) s.2, idx_mod s.2, c⟩⟩
  obtain ⟨p, u, rfl⟩ := idx_onto hl a
  rw [idx_mod u.2] at b
  exact ⟨p, b ▸ c⟩
variable [Wide]
theorem succ_round (h : x.round.val < 13) : x.round + 1#usize ⦃ i => i.val = x.round.val + 1 ⦄ :=
  spec_mono (uadd _ _ (by simp; omega)) fun _ e => by simpa using e
theorem then_round {m : Result circuit.Attempts} {P : circuit.Attempts → Prop} (hr : x.round.val < 13)
    (h : m ⦃ y => y.round = x.round ∧ ∀ i : Usize, i.val = x.round.val + 1 → P { y with round := i } ⦄) :
    (do let y ← m; let i ← y.round + 1#usize; ok { y with round := i }) ⦃ P ⦄ :=
  spec_bind h fun _ ⟨e, hy⟩ => spec_bind (succ_round (e ▸ hr)) fun i hi => (spec_ok _).2 (hy i (e ▸ hi))

theorem settle0 (hR : Roots) (h : Inv t A kid τ an 0 2 x) :
    x.roots ⦃ y => y.round = x.round ∧ ∀ i : Usize, i.val = x.round.val + 1 → Inv t A kid τ an 1 0 { y with round := i } ⦄ := by
  obtain ⟨h1, h2⟩ := h.fix.range
  have L := h.fix.len
  have hk := h.fix.lanes
  obtain ⟨o, ho, eo⟩ := opened_cells h (f := bi) map_bi (by decide) .square fun _ => ⟨rfl, rfl⟩
  simp only [circuit.Attempts.roots, all_bits, all_tests, bind_tc_ok, roots0_eq]
  step with umul 85334#usize x.lanes (by simp [hk]; omega) as ⟨n, hn⟩
  have hn : n.val = 85334 * κ := by simpa [hk] using hn
  step with zeros_spec n as ⟨z, hz⟩
  step with umul 85334#usize x.lanes (by simp [hk]; omega) as ⟨n', hn'⟩
  have hn' : n'.val = 85334 * κ := by simpa [hk] using hn'
  step with root_loop (low_root_is hR) x.lanes n' hk h1 x.opened o (hn' ▸ ho) x.void L.2.2.2.2.2.2.2.2.2.2.2.2.2 z
    (by simp [hz, hn, hn']) as ⟨vd, rs, a1, a2⟩
  rw [hn'] at a1 a2
  step with inverses_cells hR rs a2 (by omega) as ⟨dl, b⟩
  step with roots1_spec x.view h.fix.view x.lanes 85334#usize hk h2 (by simp) dl x.delta_point _ b L.2.2.1 as ⟨dp, c⟩
  step with umul 4608#usize x.lanes (by simp [hk]; omega) as ⟨m, hm⟩
  have hm : m.val = 4608 * κ := by simpa [hk] using hm
  step with roots2_spec x.lanes m hk h2 hm x.root rs _ a2 (hm ▸ L.2.2.2.1) as ⟨rt, d⟩
  intro i hi
  have w (p) (s : Fin κ) : (sqRoot (o (bi p * κ + s)))⁻¹ = weightAt an 1 p s := by
    rw [eo]; cases p <;> simp only [weightAt] <;> first | rfl | (rw [if_neg (by omega)]; rfl)
  refine h.next i hi _ rfl ⟨b.1, c.1, hm ▸ d.1, by simp only [L, a1.1, and_self]⟩ ⟨fun p s => ?_, fun p => ?_, fun g s => ?_⟩
    (by omega) (by omega) (by omega) fun s => ?_
  · exact w p s ▸ b.2 _ (idx_lt (bi_lt p) s.2)
  · have := c.2 _ (bi_lt p)
    simp only [w] at this; exact this
  · have := d.2 _ (hm ▸ idx_lt (gi_lt g) s.2)
    dsimp only at this
    rw [show 80726 * κ + (gi g * κ + s.val) = bi (.test g.1 g.2) * κ + s by simp only [bi, gi]; ring, eo] at this
    exact this
  · rw [a1.2 s s.2, h.void, flags_names map_bi mem_bitList]
    simp only [voidAt, eo, sqRoot_zero, ans]
    simp
theorem settle1 (hR : Roots) (h : Inv t A kid τ an 1 2 x) :
    x.cube_roots ⦃ y => y.round = x.round ∧ ∀ i : Usize, i.val = x.round.val + 1 → Inv t A kid τ an 2 0 { y with round := i } ⦄ := by
  obtain ⟨h1, h2⟩ := h.fix.range
  have L := h.fix.len
  have hk := h.fix.lanes
  obtain ⟨o, ho, eo⟩ := opened_cells h (f := ti) map_ti (by decide) .cube fun _ => ⟨rfl, rfl⟩
  simp only [circuit.Attempts.cube_roots, all_trits, bind_tc_ok, cubes0_eq]
  step with umul 5632#usize x.lanes (by simp [hk]; omega) as ⟨n, hn⟩
  have hn : n.val = 5632 * κ := by simpa [hk] using hn
  step with zeros_spec n as ⟨z, hz⟩
  step with umul 5632#usize x.lanes (by simp [hk]; omega) as ⟨n', hn'⟩
  have hn' : n'.val = 5632 * κ := by simpa [hk] using hn'
  step with root_loop (cube_root_is hR) x.lanes n' hk h1 x.opened o (hn' ▸ ho) x.void L.2.2.2.2.2.2.2.2.2.2.2.2.2 z
    (by simp [hz, hn, hn']) as ⟨vd, rs, a1, a2⟩
  rw [hn'] at a1 a2
  step with inverses_cells hR rs a2 (by omega) as ⟨dl, b⟩
  step with inverse_is (show Is field.ROOT_MINUS_3 sqrtMinus3 from
    is_lit (n := 1898495) (by simp [field.ROOT_MINUS_3]) (by norm_num [q])) as ⟨c, hc⟩
  step with zeros_spec x.lanes as ⟨one, e1⟩
  step with zeros_spec x.lanes as ⟨two, e2⟩
  step with cubes1_spec x.view h.fix.view x.lanes hk h2 x.over_s x.over_s2 dl one two _ b hc (by simp [e1, hk]) (by simp [e2, hk])
    L.2.2.2.2.2.1 L.2.2.2.2.2.2.1 as ⟨p1, p2, d1, d2⟩
  intro i hi
  have R := (h.rooted (by norm_num)).next fun j => by omega
  refine h.next i hi _ rfl (by simp only [L, a1.1, d1.1, d2.1, and_self]) ⟨R.delta, R.point, R.root⟩ (fun _ => ⟨fun p => ?_, fun p => ?_⟩)
    (by omega) (by omega) fun s => ?_
  · have := d1.2 _ (ti_lt p)
    simp only [eo] at this
    convert this using 2
    funext s; simp [sroot, ans, mul_comm]
  · have := d2.2 _ (ti_lt p)
    simp only [eo] at this
    convert this using 2
    funext s; simp [sroot, ans, pow_two, mul_comm, mul_left_comm]
  · rw [a1.2 s s.2, h.void, flags_names map_ti mem_tritList]
    simp only [voidAt, eo, cubeRoot_zero, ans]
    simp [show ∀ j : ℕ, ¬ 7 + 2 * j ≤ 1 by omega]
theorem settle3 (hR : Roots) (h : Inv t A kid τ an 3 2 x) :
    x.choose ⦃ y => y.round = x.round ∧ ∀ i : Usize, i.val = x.round.val + 1 → Inv t A kid τ an 4 0 { y with round := i } ⦄ := by
  obtain ⟨h1, h2⟩ := h.fix.range
  have L := h.fix.len
  have hk := h.fix.lanes
  obtain ⟨o, ho, eo⟩ := opened_cells h (f := ci) map_ci (by decide) .range fun _ => ⟨rfl, rfl⟩
  simp only [circuit.Attempts.choose, all_cands, bind_tc_ok]
  step with umul 2842#usize x.lanes (by simp [hk]; omega) as ⟨n, hn⟩
  have hn : n.val = 2842 * κ := by simpa [hk] using hn
  step with alloc.vec.from_elem_spec core.clone.CloneBool false n rfl as ⟨z, hz0, hz⟩
  step with umul 2842#usize x.lanes (by simp [hk]; omega) as ⟨n', hn'⟩
  have hn' : n'.val = 2842 * κ := by simpa [hk] using hn'
  step with choose0_spec hR x.lanes n' hk h1 x.opened o (hn' ▸ ho) x.void z L.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by rw [hn', ← hn]; exact hz) as ⟨vd, ps, a1, a2, a3⟩
  rw [hn'] at a1 a2 a3
  have pass (c : Cand) (s : Fin κ) : (!decide (IsSquare (an.o4 c s))) = ps.val[ci c * κ + s]! := by
    rw [Bool.eq_iff_iff, a3 _ (idx_lt (ci_lt c) s.2), eo]; simp [ans]
  step with choose1_spec x.lanes hk h2 x.pick_xi x.pick_r vd ps L.2.2.2.2.2.2.2.2.1 L.2.2.2.2.2.2.2.2.2.1 a1.1 a2
    (fun s i => !decide (IsSquare (an.o4 (.inl i) s))) (fun s i => !decide (IsSquare (an.o4 (.inr i) s)))
    (fun s i => pass (.inl i) s) (fun s i => pass (.inr i) s) as ⟨px, pr, v, b1, b2, b3, b4⟩
  have hv (s : Fin κ) : v.val[s.val]! = true ↔ live an s = false := by
    rw [(b4 s).2.2, a1.2 s s.2, h.void, flags_names map_ci mem_cands]
    simp only [voidAt, eo, ans, live, early, ownX, ownR, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    simp [or_assoc, show ∀ j : ℕ, ¬ 7 + 2 * j < 3 by omega]
  step with choose2_spec x.lanes hk v b3 as ⟨l, hl⟩
  step with choose3_spec x.lanes l hk h2 px pr v b1 b2 b3 (fun q => (hl.resolve_left fun z => by omega).2.1) as ⟨px', pr', c1, c2⟩
  have l1 : px'.val.length = 1280 * κ := c1.1.trans b1
  have l2 : pr'.val.length = 1536 * κ := c2.1.trans b2
  step with all_same_spec px'.deref x.lanes key.N1 hk h1 h2 (by simp) (by rw [deref_val, l1, n1_val]) as ⟨sx, d1, d2⟩
  step with all_same_spec pr'.deref x.lanes key.N2 hk h1 h2 (by simp) (by rw [deref_val, l2, n2_val]) as ⟨sr, f1, f2⟩
  intro i hi
  rw [deref_val, n1_val] at d2; rw [deref_val, n2_val] at f2; rw [n1_val] at d1; rw [n2_val] at f1
  have lv (s) (q : live an s = true) : (ownX an s).isSome = true ∧ (ownR an s).isSome = true := by
    simp only [live, Bool.and_eq_true] at q; exact ⟨q.1.2, q.2⟩
  have X (c : Fin (5 * 256)) (s : Fin κ) : px'.val[c * κ + s]!.val = 0 + pickX an s c :=
    picks_eq (own := ownX an) (fun s => (b4 s).1) c1 hl hv (fun s q => (lv s q).1) (fun _ => rfl) s c
  have Y (c : NK) (s : Fin κ) : pr'.val[c * κ + s]!.val = 1292 + pickR an s c :=
    picks_eq (own := ownR an) (fun s => (b4 s).2.1) c2 hl hv (fun s q => (lv s q).2) (fun _ => rfl) s c
  have R := (h.rooted (by norm_num)).next fun j => by omega
  have C := h.cubed (by norm_num)
  refine h.next i hi _ rfl (by simp only [L, l1, l2, d1, f1, b3, and_self]) ⟨R.delta, R.point, R.root⟩ (fun _ => ⟨C.one, C.two⟩)
    (fun _ => ⟨fun c s => (X c s).trans (Nat.zero_add _), Y, fun c q s s' => ?_, fun c q s s' => ?_⟩) (by omega) fun s => ?_
  · have a := X c s
    have b := X c s'
    rw [d2 c c.2 q s s.2] at a; rw [d2 c c.2 q s' s'.2] at b
    exact Fin.ext (by omega)
  · have a := Y c s
    have b := Y c s'
    rw [f2 c c.2 q s s.2] at a; rw [f2 c c.2 q s' s'.2] at b
    exact Fin.ext (by omega)
  · rw [hv]
    refine ⟨fun q => .inr (.inr (.inl ⟨by norm_num, q⟩)), ?_⟩
    rintro (⟨-, q⟩ | ⟨-, q⟩ | ⟨-, q⟩ | ⟨j, k, q, -⟩)
    · simp only [live, early, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; exact .inl (.inl (.inl q))
    · simp only [live, early, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; exact .inl (.inl (.inr (.inl q)))
    · exact q
    · omega
omit [Wide] in
theorem void_late (h : r = 2 ∨ 3 < r) (s : Fin κ) : voidAt an (r + 1) s ↔ voidAt an r s ∨
    ∃ j k, 7 + 2 * j.val = r ∧ ans an (.inr (.test j k)) s = 0 := by
  unfold voidAt
  rw [show 0 < r + 1 ↔ 0 < r by omega, show 1 < r + 1 ↔ 1 < r by omega, show 3 < r + 1 ↔ 3 < r by omega, or_assoc, or_assoc, or_assoc]
  refine or_congr_right (or_congr_right (or_congr_right ⟨fun ⟨j, k, a, b⟩ => ?_, ?_⟩))
  · by_cases q : 7 + 2 * j.val = r
    exacts [.inr ⟨j, k, q, b⟩, .inl ⟨j, k, by omega, b⟩]
  · rintro (⟨j, k, a, b⟩ | ⟨j, k, a, b⟩) <;> exact ⟨j, k, by omega, b⟩
omit [Wide] in
/-- A round with no work but, in round 5, the copy of `D`. -/
theorem Inv.plain (h : Inv t A kid τ an r 2 x) (h0 : r = 2 ∨ 3 < r) (hj : ∀ j : Fin 3, r ≠ 7 + 2 * j.val) (i : Usize)
    (hi : i.val = x.round.val + 1) (d : alloc.vec.Vec U32) (hl : d.val.length = 1536 * κ)
    (hd : 5 < r + 1 → ∀ (k : NK) (s : Fin κ), Is d.val[k * κ + s]! (an.o6 k s)) :
    Inv t A kid τ an (r + 1) 0 { x with round := i, d := d } := by
  have L := h.fix.len
  have R := (h.rooted (by omega)).next hj
  have C := h.cubed (by omega)
  refine h.next i hi _ rfl (by simp only [L, hl, and_self]) ⟨R.delta, R.point, R.root⟩ (fun _ => ⟨C.one, C.two⟩)
    (fun q => have P := h.picked (by omega); ⟨P.xi, P.r, P.sameX, P.sameR⟩) hd fun s => ?_
  rw [h.void, void_late h0]
  exact ⟨.inl, fun q => q.resolve_right fun ⟨j, _, a, _⟩ => hj j a.symm⟩
theorem settle_test (hR : Roots) (G : Fin 3) (h : Inv t A kid τ an (7 + 2 * G.val) 2 x) (g : Usize) (hg : g.val = G) :
    x.characters g ⦃ y => y.round = x.round ∧ ∀ i : Usize, i.val = x.round.val + 1 →
      Inv t A kid τ an (7 + 2 * G.val + 1) 0 { y with round := i } ⦄ := by
  have L := h.fix.len
  have R := h.rooted (by omega)
  have C := h.cubed (by omega)
  have P := h.picked (by omega)
  have no : nOpen (7 + 2 * G.val) = 1536 := by fin_cases G <;> rfl
  unfold circuit.Attempts.characters
  step with chars_spec hR x.view h.fix.view x.lanes g h.fix.lanes h.fix.range.2 G hg x.opened x.delta x.delta_point x.root x.void
    (fun j => ans an (.inr (.test G j))) (fun j => beta an (.test j G)) (weightAt an (7 + 2 * G.val))
    (no ▸ h.room (by norm_num) (by omega)) L.2.1 L.2.2.2.1 L.2.2.2.2.2.2.2.2.2.2.2.2.2 L.2.2.1
    (fun j s => h.opened rfl (.test G j) rfl s) (fun j s => R.root (j, G) s) R.delta R.point as ⟨dl, dp, vd, a1, a2, a3, a4, a5, a6⟩
  intro i hi
  have w : upTo G (weightAt an (7 + 2 * G.val)) (fun j s => charStep (ans an (.inr (.test G j)) s) (beta an (.test j G) s)
      (weightAt an (7 + 2 * G.val) (.test j G) s)) 1536 = weightAt an (7 + 2 * G.val + 1) := funext fun p => by
    cases p <;> simp only [upTo, weightAt]
    rename_i k j
    by_cases q : j = G
    · subst q
      rw [if_pos ⟨rfl, k.2⟩, if_neg (by omega), if_pos (by omega)]; rfl
    · have : j.val ≠ G.val := fun e => q (Fin.ext e)
      rw [if_neg fun e => q e.1]
      exact if_congr (by omega) rfl rfl
  rw [w] at a4 a5
  refine h.next i hi _ rfl (by simp only [L, a1, a2, a3, and_self]) ⟨a4, a5, R.root⟩ (fun _ => ⟨C.one, C.two⟩)
    (fun _ => ⟨P.xi, P.r, P.sameX, P.sameR⟩) (fun _ => h.d (by omega)) fun s => ?_
  rw [a6, h.void, void_late (by omega)]
  refine or_congr_right ⟨fun ⟨k, q⟩ => ⟨G, k, rfl, q⟩, fun ⟨j, k, a, q⟩ => ⟨k, ?_⟩⟩
  obtain rfl : j = G := Fin.ext (by omega)
  exact q

theorem settles (hR : Roots) (κ r : ℕ) (hr : r < 13) : Settles κ r := by
  intro t A kid τ an x h
  have e := h.round
  have plain (h0 : r = 2 ∨ 3 < r) (h5 : r ≠ 5) (hj : ∀ j : Fin 3, r ≠ 7 + 2 * j.val) :
      (do let i ← x.round + 1#usize; ok { x with round := i }) ⦃ x' => Inv t A kid τ an (r + 1) 0 x' ⦄ := by
    step with succ_round (x := x) (by omega) as ⟨i, hi⟩
    exact h.plain h0 hj i hi x.d h.fix.len.2.2.2.2.2.2.2.2.2.2.2.2.1 fun _ => h.d (by omega)
  have eqv (c : Usize) : x.round = c ↔ r = c.val := ⟨fun q => by rw [← q, e], fun q => UScalar.eq_of_val_eq (e.trans q)⟩
  unfold circuit.Attempts.settle
  simp only [eqv, gt_iff_lt, UScalar.lt_equiv, e, circuit.SQUARES, circuit.CUBES, circuit.RANGE, circuit.OPEN_D, circuit.DIGITS,
    circuit.FORMS, UScalar.ofNatCore_val_eq]
  split_ifs with c0 c1 c3 c5 c6 c12
  · subst c0; exact then_round (by omega) (settle0 hR h)
  · subst c1; exact then_round (by omega) (settle1 hR h)
  · subst c3; exact then_round (by omega) (settle3 hR h)
  · subst c5
    obtain ⟨o, ho, eo⟩ := opened_cells h (l := lK) (f := Fin.val) (val_fin _) (by decide) .d fun _ => ⟨rfl, rfl⟩
    have := h.fix.range
    step with umul key.N2 x.lanes (by rw [h.fix.lanes, n2_val]; omega) as ⟨n, hn⟩
    rw [h.fix.lanes, n2_val] at hn
    step with copy_spec n x.opened x.d o (hn ▸ ho) (hn ▸ h.fix.len.2.2.2.2.2.2.2.2.2.2.2.2.1) as ⟨d, hd⟩
    step with succ_round (x := x) (by omega) as ⟨i, hi⟩
    rw [hn] at hd
    exact h.plain (by omega) (fun j => by omega) i hi d hd.1 fun _ k s => by
      have := hd.2 _ (idx_lt k.2 s.2)
      rwa [eo] at this
  · simp only [bind_assoc_eq]
    step as ⟨i, hi⟩
    step as ⟨m, hm⟩
    have hi : i.val = r - 6 := by rw [hi, e]
    by_cases q : m = 1#usize
    · have q' : (r - 6) % 2 = 1 := by rw [← hi]; simpa [q] using hm.symm
      simp only [if_pos q, bind_assoc_eq]
      step as ⟨i2, hi2⟩
      step as ⟨g, hg⟩
      have hg : g.val = (r - 6) / 2 := by rw [hg, hi2, e]
      obtain ⟨G, rfl⟩ : ∃ G : Fin 3, r = 7 + 2 * G.val := ⟨⟨(r - 6) / 2, by omega⟩, by dsimp only; omega⟩
      exact then_round (by omega) (settle_test hR G h g (by omega))
    · have q' : (r - 6) % 2 ≠ 1 := fun z => q (UScalar.eq_of_val_eq (by rw [hm, hi]; simpa using z))
      simp only [if_neg q, bind_tc_ok]
      exact plain (by omega) c5 fun j => by omega
  · simp only [bind_tc_ok]; exact plain (by omega) c5 fun j => by omega
  · simp only [bind_tc_ok]; exact plain (by omega) c5 fun j => by omega
end Refine.GyreHelpedBatch.Attempt
