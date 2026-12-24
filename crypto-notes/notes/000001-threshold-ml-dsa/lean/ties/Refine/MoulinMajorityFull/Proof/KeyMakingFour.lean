import Refine.MoulinMajorityFull.Proof.CircuitLess
import Refine.MoulinMajorityFull.Proof.KeyMakingFlow
import Refine.MoulinMajorityFull.Proof.KeyMakingFourLoop
import Refine.MoulinMajorityFull.Proof.KeyMakingGram
import Refine.MoulinMajorityFull.Proof.KeyMakingPure
import Refine.MoulinMajorityFull.Proof.KeyMakingVecNum
import Refine.MoulinMajorityFull.Proof.PortKeyOf
import MoulinMajority.Proof.Packed.SizeForms
open Moulin MoulinMajority
open moulin_majority_full.key moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem holds_slice {w w' : program.Wires} {B k a b : ℕ} {f : Ys → ℕ → Fp} (h : Holds m w k f) (hw : wv w = Wv.run B k)
    (hw' : wv w' = Wv.run (B + a) (b - a)) (ab : a ≤ b) (hb : b ≤ k) : Holds m w' (b - a) fun ys => after a (f ys) := by
  have e : wv w' = (wv w).slice a b := by rw [hw', hw]; simp [Wv.slice, Wv.run]
  refine ⟨by rw [hw']; rfl, e ▸ h.has.slice ab hb, e ▸ ready_slice h.ready (by rw [hw]; exact hb)⟩

theorem len_k_four : fips.LEN_K ⦃ r => r.val = 1536 ⦄ := by
  unfold fips.LEN_K fips.K fips.N; step as ⟨r, e⟩; simpa using e

theorem val_concat2 {x y : Wv} {n k : ℕ} {fx fy : Ys → ℕ → Fp} (hx : m.Has x n fx) (hy : m.Has y k fy) {i : ℕ} (hi : i < n + k) :
    m.Val (([x, y].flatMap (·.all m.lists)).getD i 0) (fun ys => if i < n then fx ys i else fy ys (i - n)) := by
  have lx : (x.all m.lists).length = n := by simp [Wv.all, hx.len]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases q : i < n
  · rw [List.getD_append _ _ _ _ (by omega)]
    simp only [if_pos q]
    have := hx.val i q
    simpa [Wv.all, List.getD_eq_getElem?_getD, hx.len, q] using this
  · rw [List.getD_append_right _ _ _ _ (by omega), lx]
    simp only [if_neg q]
    have := hy.val (i - n) (by omega)
    simpa [Wv.all, List.getD_eq_getElem?_getD, hy.len, show i - n < k by omega] using this

theorem tie_steps (f : m.Fine pts) {vt : Wv} {fT : Ys → ℕ → Fp} (ht : m.Has vt 4352 fT) (pt : m.PreTake true vt.len)
    (u : ℕ → Fp) (ys : Ys) (hu : ∀ k < 4352, fT ys k = u k) :
    Steps pts ys m (m.tie vt).2 [maskedOpen true 4352 [] u]
      [Program.done (below 4352 fun i => pts true (m.taken true + i) + ys (m.count + i))] := by
  obtain ⟨base, len, step, listed⟩ := vt
  have hl : len = 4352 := ht.len
  subst hl
  obtain ⟨-, -, -, -, mb⟩ := masked_calls (per := 0) (o := some ⟨base, 4352, step, listed⟩) (f := fT) f pt
    (has_none m fun _ _ => 0) (has_none m fun _ _ => 0) ht
  refine (mb ys).masked (n := 4352) (b := true) (P := []) (u := u) ?_
  unfold lanesOf
  refine List.map_congr_left fun k hk => ?_
  simp only [List.mem_range] at hk
  simp [hu k hk]

theorem gates_steps {m' m'' : Prog} {ys : Ys} {e g : ℕ → Fp} {pv : ℕ → ℕ → Fp} (hg : ∀ j, g (30720 + j) = keyB e (30720 + j))
    (h : Steps pts ys m' m'' ((List.range 6).map fun i => MoulinMajority.paired 22 (after (44 * i) (after 30720 g)) >>= gateRest e i)
      ((List.range 6).map fun i => gateRest e i (pv i))) :
    Steps pts ys m' m'' [gatesP e] [all 6 fun i => gateRest e i (pv i)] := by
  have e1 : ((List.range 6).map fun i => MoulinMajority.paired 22 (after (44 * i) (after 30720 g)) >>= gateRest e i) =
      (List.range 6).map (gateP e) := by
    refine List.map_congr_left fun i _ => ?_
    have : after (44 * i) (after 30720 g) = after (30720 + 44 * i) (keyB e) := by
      funext j; simp only [after]; rw [show 30720 + 44 * i + j = 30720 + (44 * i + j) by ring]; exact hg _
    rw [this]; rfl
  rw [e1] at h
  have := h.beside.map_one (fun l i => l.getD i 0)
  simpa only [gatesP, all_eq] using this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem round4_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) (hs : 30984 ≤ m.signs)
    (tp : m.PreTake false 5764) (tk : m.PreTake true 5632) (fit : m.Fits 100000)
    (hq : m.count + 5764 < 2 ^ 31 ∧ m.products + 5764 < 2 ^ 32) :
    round4 c ⦃ x c' => ∃ m' m1, ∃ sq : Ys → ℕ → Fp, ∃ pv : ℕ → Ys → ℕ → Fp, Went pts c m c' m' 100000 ∧
      m'.taken false = m.taken false + 5764 ∧ m'.taken true = m.taken true + 5632 ∧ m'.count = m.count + 5764 ∧
      m'.products = m.products + 5764 ∧ m'.kept = m.kept ∧ FourthAt m' x (m.sign pts) pv ∧
      SourcesAt m' x (after (m.taken true) (pts true)) (m.sign pts) sq ∧
      ∀ ys, Steps pts ys (m.take true 5632).2 m1 [mulShared 5632 (after (m.taken true) (pts true)) (after (m.taken true) (pts true))] [Program.done (sq ys)] ∧
        Steps pts ys m1 m' [gatesP (m.sign pts)] [all 6 fun i => gateRest (m.sign pts) i (pv i ys)] ⦄ := by
  unfold round4
  have kt : KEY_TRITS.val = 5632 := by simp [KEY_TRITS]
  have hks2 : dealt.Sizes.KEY.signs.val = 30984 := by simp [dealt.Sizes.KEY]
  step with take_spec h program.Dealt.Kept KEY_TRITS (by rw [kt]; exact tk) as ⟨src, c1, i1', wsrc, x1⟩
  simp only [dealtKind, kt] at i1' wsrc
  obtain ⟨g01, f1, cl1, hsrc, rsrc⟩ := take_calls f tk
  have wsrc' : wv src = Wv.run (m.first true + m.taken true) 5632 := wsrc.1.symm
  have tk1 : (m.take true 5632).2.taken false = m.taken false ∧ (m.take true 5632).2.taken true = m.taken true + 5632 := by
    simp [Prog.take]
  have kk1 : (m.take true 5632).2.kept = m.kept := rfl
  have ww1 : (m.take true 5632).2.wires = m.wires ∧ (m.take true 5632).2.lists = m.lists := ⟨rfl, rfl⟩
  have ev : (m.take true 5632).1 = wv src := wsrc.1
  rw [ev] at hsrc rsrc
  generalize (m.take true 5632).2 = m1 at *
  have r1 : m1.Rooted := r.grows g01
  have sg1 : m1.signs = m.signs := g01.same.2.1
  step with Wires.dealt_spec c1 as ⟨w1, hw1⟩
  have hw1' : wv w1 = Wv.run 0 30984 := by rw [← hw1.1, hks2]
  step with signs_new_spec i1' r1 hw1' (by omega) as ⟨s1, hs1a, hs1b⟩
  have fit1 : m1.Fits 100000 := by unfold Fits at fit ⊢; rw [ww1.1, ww1.2]; exact fit
  step with bits_spec i1' f1 r1 hs1b (by omega) (by norm_num) (fit1.mono (by norm_num)) as ⟨bits, c2, m2, a2, hb2, hbits, kb2⟩
  have s1e : m1.sign pts = m.sign pts := by funext n; simp only [Prog.sign, kk1]
  have hqb : key.QM_BITS.val = 20 := by simp [key.QM_BITS]
  have := big
  step with len_k_four as ⟨lk, hlk⟩
  step as ⟨i1, hi1⟩
  have wn : m1.wires + 30984 < 2 ^ 32 := by have := fit1.1; omega
  step with slice_run c2 hb2 ⟨0#usize, i1⟩ (by simp) (by simp only; rw [hi1, hqb, hlk]; norm_num) wn as ⟨qmb, hqmb⟩
  step with len_k_four as ⟨lk', hlk'⟩
  step as ⟨i3, hi3⟩
  step with Wires.len_spec (isW_run c2 hb2) as ⟨i4, hi4⟩
  step with slice_run c2 hb2 ⟨i3, i4⟩ (by simp only; rw [hi3, hi4, hqb, hlk']; simp [Wv.run]) (by simp only; rw [hi4]; simp [Wv.run]) wn as ⟨rest, hrest⟩
  have i34 : i4.val - i3.val = 264 := by rw [hi3, hi4, hqb, hlk']; simp [Wv.run]
  step with candidates_spec c2 (by rw [hrest, i34]) (le_refl 264) (by rw [hi3, hqb, hlk']; omega) as ⟨cands, hcl, hcw⟩
  have hqmb' : wv qmb = Wv.run m1.wires 30720 := by rw [hqmb, hi1, hqb, hlk]; simp
  have hbq : Holds m2 qmb (30720 - 0) fun ys => after 0 fun i => bit (m1.sign pts (0 + i)) :=
    holds_slice (a := 0) (b := 30720) hbits hb2 (by rw [hqmb']; simp) (by norm_num) (by norm_num)
  have g12 := a2.adds.grows
  have q2 := a2.adds.quiet
  have fit2 : m2.Fits 69016 := Fits.after (n := 30984) (by simpa using fit1) g12
  have ct2 : m2.count = m.count := by rw [q2.count]; simp only [Prog.count, cl1]
  have pr2 : m2.products = m.products := by rw [q2.products]; simp only [Prog.products, cl1]
  have d2 : m2.dealt = m.dealt := by rw [g12.same.2.2.1, g01.same.2.2.1]
  have sw : IsW c2 src (wv src) := isW_plain c2 rfl (by rw [wsrc']; rfl)
  step with times_kept a2.is a2.adds.fine sw sw (hsrc.grows g12) (hsrc.grows g12) (hsrc.ready g12 rsrc) (hsrc.ready g12 rsrc)
    (by unfold PreTake at tp ⊢; rw [q2.2, tk1.1, d2]; omega) (fit2.mono (by norm_num)) ⟨by rw [ct2]; omega, by rw [pr2]; omega⟩
    as ⟨sqw, c3, m3, sq, k3, wt3, tk3, wsq, hsq, st3⟩
  obtain ⟨t3f, t3t, t3c, t3p⟩ := tk3
  have hi3 : i3.val = 30720 := by rw [hi3, hqb, hlk']
  have hrest' : wv rest = Wv.run (m1.wires + 30720) (30984 - 30720) := by rw [hrest, i34, hi3]
  have hRH : Holds m2 rest (30984 - 30720) fun ys => after 30720 fun i => bit (m1.sign pts (0 + i)) :=
    holds_slice hbits hb2 hrest' (by norm_num) le_rfl
  have hcH : ∀ i < 6, Holds m3 cands.val[i]! 44 fun ys => after (44 * i) (after 30720 fun i => bit (m1.sign pts (0 + i))) := by
    intro i hi
    have e := holds_slice (a := 44 * i) (b := 44 * i + 44) hRH hrest' (by rw [hcw i hi]; congr 1 <;> omega) (by omega) (by omega)
    simpa using e.grows wt3.grows
  have d3 : m3.dealt = m.dealt := by rw [wt3.grows.same.2.2.1, d2]
  have fit3 : m3.Fits 57752 := Fits.after (n := 2 * 5632) (by simpa using fit2) wt3.grows
  have hcw' : ∀ i < 6, wv cands.val[i]! = Wv.run (m1.wires + 30720 + 44 * i) 44 := fun i hi => by rw [hcw i hi, hi3]
  step with round4_loop_spec (fun i p => gateRest (m.sign pts) i p) wt3.is wt3.fine cands hcl hcw' hcH
    (by unfold PreTake at tp ⊢; rw [t3f, q2.2, tk1.1, d3]; omega) (fit3.mono (by norm_num)) (by rw [t3c, ct2]; omega) (by rw [t3p, pr2]; omega)
    as ⟨c7, paired, m7, pv, k7, wt7, t7f, t7t, c7c, p7, pl7, hp7, st7⟩
  have W : Went pts c m c7 m7 100000 :=
    ((((⟨i1', x1, g01, f1⟩ : Went pts c m c1 m1 0).trans a2.went).trans wt3).trans wt7).mono (by norm_num)
  have g27 := wt3.grows.trans wt7.grows
  refine ⟨m7, m3, sq, pv, W, by rw [t7f, t3f, q2.2, tk1.1], by rw [t7t, t3t, q2.2, tk1.2], by rw [c7c, t3c, ct2], by rw [p7, t3p, pr2],
    by rw [k7, k3, kb2, kk1], ⟨hcl, pl7, fun i hi => ⟨?_, ⟨_, hcw i hi⟩, (hp7 i hi).1, (hp7 i hi).2⟩⟩,
    ⟨⟨⟨_, wsrc'⟩, ⟨_, wsq⟩, _, hqmb'⟩, (hsrc.grows g12).grows g27, hsq.grows wt7.grows, (hbq.has.grows g27).congr fun ys j _ => ?_⟩,
    fun ys => ⟨?_, gates_steps (g := fun i => bit (m1.sign pts (0 + i))) (fun j => by simp only [keyB, s1e, zero_add]) (st7 ys)⟩⟩
  · refine holds_congr ((hcH i hi).grows wt7.grows) fun ys j hj => ?_
    simp only [after, keyB, s1e]
    congr 2; ring
  · simp only [after, keyB, s1e, zero_add]
  · exact (st3 ys).before (a2.adds.boards f1 ys)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem round6_spec (h : Is c m) (f : m.Fine pts) (hw : ∀ w, m.wait w = false) {x : key.Fourth} {A e : ℕ → Fp} {sq : Ys → ℕ → Fp}
    (hx : SourcesAt m x A e sq) (v : Slice U64) {y : ℕ → Fp} (hy : Fps v.val 5632 y) (h0 : ∀ i < 5632, y i ≠ 0)
    (cls : Params) (row : Row) (hc : ScalesOf cls row) (hsc : ∀ b, (scaleAt cls b).natAbs < 2 ^ 31)
    (b : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf b) (K ys)) (hfree : m.SegsFree (segsOf b))
    (rs : roundSize (segsOf b) = 60) (rr : roundRoom (segsOf b) ≤ 1000)
    (tp : m.PreTake false 60) (tk : m.PreTake true 4480)
    (hk : m.kept.length + 14080 < 2 ^ 31) (fit : m.Fits 100000) (hq : m.count + 4540 < 2 ^ 31 ∧ m.products + 1468 < 2 ^ 32) :
    key.round6 c x v cls b ⦃ z => ∃ m' m1 m2, ∃ tv hv : Ys → ℕ → Fp, ∃ K' : Ys → List (List (Fp × Fp)), Went pts c m z.2.1 m' 100000 ∧
      m'.taken false = m.taken false + 60 ∧ m'.taken true = m.taken true + 4480 ∧ m'.count = m.count + 4540 ∧
      m'.products = m.products + 1468 ∧
      (∀ ys k, k < 4352 → tv ys k = pts true (m.taken true + k) + ys (m.count + k)) ∧
      (∀ ys k, k < 128 → hv ys k = pts true (m.taken true + 4352 + k) + ys (m.count + 4352 + k)) ∧
      m'.Has (wv z.1.2.values) 128 hv ∧ (wv z.1.2.values).listed = 0 ∧
      IsMasked z.2.1 z.1.1 (wv z.1.1.values, (m.taken true, m.taken true + 4352), (m.count, m.count + 4352)) ∧
      IsMasked z.2.1 z.1.2 (wv z.1.2.values, (m.taken true + 4352, m.taken true + 4480), (m.count + 4352, m.count + 4480)) ∧
      (segsOf z.2.2).map (·.length) = (segsOf b).map (fun l => (l.length + 1) / 2) ∧
      ∀ ys, m'.SegsAt ys (segsOf z.2.2) (K' ys) ∧ Steps pts ys m m1 [tiedP e (MoulinMajority.keyOf A (sq ys) y)] [Program.done (tv ys)] ∧
        Steps pts ys m1 m2 [MoulinMajority.gram row (MoulinMajority.keyOf A (sq ys) y)] [gramRest row (hv ys)] ∧
        ∀ n, Steps pts ys m2 m' ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) ⦄ := by
  unfold key.round6
  obtain ⟨⟨B, wa⟩, ⟨B', ws⟩, Bq, wq⟩ := hx.runs
  have free (u : Wv) : ¬ m.Waits u := fun ⟨_, _, q⟩ => by rw [hw] at q; cases q
  step with key_of_spec h f wa ws ⟨by rw [wa]; rfl, hx.sources, free _⟩ ⟨by rw [ws]; rfl, hx.squares, free _⟩ v hy h0 (by omega)
    (fit.mono (by omega)) as ⟨s, c1, m1, a1, hs1', kk1⟩
  obtain ⟨vs, hvs'⟩ : ∃ vs, vs = wv s := ⟨_, rfl⟩
  have hs1 : IsW c1 s vs := hvs' ▸ hs1'.isW c1
  have hvs : m1.Has vs 2816 fun ys => MoulinMajority.keyOf A (sq ys) y := hvs' ▸ hs1'.has
  have hrs : ¬ m1.Waits vs := hvs' ▸ hs1'.ready
  have hqb : key.QM_BITS.val = 20 := by simp [key.QM_BITS]
  have fit1 : m1.Fits 97184 := Fits.after (n := 2816) (by simpa using fit) a1.adds.grows
  have hbq : Holds m1 x.qm_bits (key.QM_BITS.val * 1536) fun _ => keyB e := by
    rw [hqb]; exact Holds.grows ⟨by rw [wq]; rfl, hx.qm, free _⟩ a1.adds.grows
  step with numbers_spec a1.is a1.adds.fine key.QM_BITS (by rw [hqb]; exact wq) hbq (by rw [hqb]; norm_num) (by rw [hqb]; norm_num)
    (by norm_num) (fit1.mono (by norm_num)) as ⟨qm, c3, m3, a3, hqm, hqmv, kq3⟩
  have g23 := a3.adds.grows
  have hvs3 : m3.Has vs 2816 (fun ys => MoulinMajority.keyOf A (sq ys) y) := hvs.grows g23
  have hrs3 : ¬ m3.Waits vs := hvs.ready g23 hrs
  have hs3 : IsW c3 s vs := hs1.ext a3.ext
  step as ⟨s2, hs2⟩
  have hqmW : IsW c3 qm (wv qm) := hqmv.isW c3
  have hsl : s2.val = [s, qm] := by rw [hs2]; rfl
  have fit3 : m3.Fits 95648 := Fits.after (n := 1536) (by simpa using fit1) a3.adds.grows
  have lvs : vs.len = 2816 := hvs3.len
  have lq : (wv qm).len = 1536 := hqmv.has.len
  step with concat_spec a3.is s2 [vs, wv qm] (by rw [hsl]; exact .cons hs3 (.cons hqmW .nil))
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl
        · exact hvs3.made
        · exact hqmv.has.made)
    (by show m3.lists.length + _ < _; simp [Wv.all, lvs, lq]; have := fit3.2; omega) as ⟨tied, c4, i4, w4, e4⟩
  have f3 := a3.adds.fine
  set L := [vs, wv qm].flatMap (·.all m3.lists) with hL
  have lL : L.length = 4352 := by simp [hL, Wv.all, lvs, lq]
  set m4 := (m3.concat [vs, wv qm]).2 with hm4
  set vt := (m3.concat [vs, wv qm]).1 with hvt
  have cm : m3.concat [vs, wv qm] = m3.list L := rfl
  have ad4 : Adds pts m3 m4 4352 := by rw [hm4, cm, ← lL]; exact list_adds f3 L
  let fT : Ys → ℕ → Fp := fun ys i => if i < 2816 then MoulinMajority.keyOf A (sq ys) y i else
    ∑ j ∈ Finset.range key.QM_BITS.val, 2 ^ j * keyB e (key.QM_BITS.val * (i - 2816) + j)
  have ht4 : m4.Has vt 4352 fT := by
    rw [hm4, hvt, cm]
    exact list_has lL fun i hi => val_concat2 hvs3 hqmv.has (by omega)
  have hr4 : ¬ m4.Waits vt := by
    rw [hm4, hvt, cm]
    refine list_ready fun w hw => ?_
    simp only [hL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ready_all hrs3 w hw
    · exact ready_all hqmv.ready w hw
  have q1 := a1.adds.quiet
  have q3 := a3.adds.quiet
  have q4 := ad4.quiet
  have tk4 : m4.taken = m.taken := by rw [q4.2, q3.2, q1.2]
  have ct4 : m4.count = m.count := by rw [q4.count, q3.count, q1.count]
  have d4 : m4.dealt = m.dealt := by rw [ad4.grows.same.2.2.1, g23.same.2.2.1, a1.adds.grows.same.2.2.1]
  have fit4 : m4.Fits 91296 := Fits.after (n := 4352) (by simpa using fit3) ad4.grows
  have lvt : vt.len = 4352 := ht4.len
  have pr4 : m4.products = m.products := by rw [q4.products, q3.products, q1.products]
  have pt4 : m4.PreTake true vt.len := by unfold PreTake at tk ⊢; rw [lvt, tk4, d4]; omega
  have hu4 : ∀ k < vt.len, m4.first true + m4.taken true + k ∉ m4.used := fun k hk => by
    rw [add_assoc]; exact ad4.fine.unused true _ (by omega) (by unfold PreTake at pt4; omega)
  step with tie_spec i4 w4 pt4 hu4 ⟨ht4.made, hr4⟩ (by unfold PreNode; rw [lvt]; have := fit4.1; omega)
    (by rw [ct4]; omega) ⟨by rw [ct4, lvt]; omega, by rw [pr4]; omega⟩ as ⟨tied1, c5, i5, k5, e5⟩
  set m5 := (m4.tie vt).2 with hm5
  obtain ⟨mg5, mf5, mp5, mh5, mb5⟩ := masked_calls (per := 0) (o := some vt) (f := fT) ad4.fine pt4
    (has_none m4 fun _ _ => 0) (has_none m4 fun _ _ => 0) (lvt ▸ ht4)
  have tk5 : m5.taken true = m4.taken true + 4352 ∧ m5.taken false = m4.taken false ∧ m5.count = m4.count + 4352 ∧
      m5.kept = m4.kept ∧ m5.products = m4.products ∧ m5.dealt = m4.dealt := by
    simp [hm5, Prog.tie, Prog.masked, Prog.take, Prog.showLess, Prog.claim, Prog.unmasked, Prog.lanes, Prog.node,
      Prog.combine, Prog.count, Prog.products, lvt, Wv.run, Function.comp_def]
  obtain ⟨tT, tF, tC, tK, tP, tD⟩ := tk5
  have hs5 : IsW c5 s vs := hs3.ext (e4.trans e5)
  have hv5 : m5.Has vs 2816 (fun ys => MoulinMajority.keyOf A (sq ys) y) := (hvs3.grows ad4.grows).grows mg5
  have hr5 : ¬ m5.Waits vs := (hvs3.grows ad4.grows).ready mg5 (hvs3.ready ad4.grows hrs3)
  have g45 : m4.Grows m5 (2 * 4352) := by have g : m4.Grows m5 (2 * vt.len) := mg5; rwa [lvt] at g
  have fit5 : m5.Fits 82592 := Fits.after (n := 2 * 4352) (by simpa using fit4) g45
  have d5 : m5.dealt = m.dealt := by rw [tD, d4]
  have f5 : m5.Fine pts := mf5
  have pt5 : m5.PreTake true 128 := by unfold PreTake at tk ⊢; rw [tT, d5, tk4]; omega
  step with gram_spec i5 f5 hs5 hv5 hr5 cls row hc hsc pt5
    (fun k hk => by rw [add_assoc]; exact f5.unused true _ (by omega) (by unfold PreTake at pt5; omega))
    (by rw [tK, show m4.kept = m3.kept from rfl, kq3]; omega) (fit5.mono (by norm_num)) ⟨by rw [tC, ct4]; omega, by rw [tP, pr4]; omega⟩
    as ⟨half, c6, m6, hv6, wt6, tt6, tf6, tc6, im6, hh6, st6, pp6, hl6, hvf⟩
  have tF6 : m6.taken false = m.taken false := by rw [tf6, tF, tk4]
  have d6 : m6.dealt = m.dealt := by rw [wt6.grows.same.2.2.1, d5]
  have c6c : m6.count = m.count + 4480 := by rw [tc6, tC, ct4]
  have p6 : m6.products = m.products + 1408 := by rw [pp6, tP, pr4]
  have fit6 : m6.Fits 66208 := Fits.after (n := 16384) (by simpa using fit5) wt6.grows
  have W4 : Added pts c m c4 m4 (2816 + 1536 + 4352) := (a1.trans a3).trans ⟨i4, e4, ad4⟩
  have W5 : Went pts c4 m4 c5 m5 (2 * 4352) := ⟨i5, e5, g45, f5⟩
  have W6 := (W4.went.trans W5).trans wt6
  step with round_spec wt6.is wt6.fine b (fun ys => (hK ys).grows W6.grows) (fun l hl => (hfree l hl).grows W6.grows)
    (by unfold PreTake at tp ⊢; rw [rs, tF6, d6]; exact tp) (fit6.mono (by omega)) ⟨by rw [rs, c6c]; omega, by rw [rs, p6]; omega⟩
    as ⟨b1, c7, m7, wt7, tk7, ln7, K', hK'⟩
  obtain ⟨t7f, t7t, c7c, p7⟩ := tk7
  rw [rs] at t7f c7c p7
  have ev5 : wv tied1.values = (m4.tie vt).1.1 := k5.1.1.symm
  have pl5 : (m4.tie vt).1.2 = ((m4.taken true, m4.taken true + vt.len), m4.count, m4.count + vt.len) := mp5
  let tv : Ys → ℕ → Fp := fun ys => below 4352 fun i => pts true (m4.taken true + i) + ys (m4.count + i)
  refine ⟨m7, m5, m6, tv, hv6, K', (W6.trans wt7).mono (by omega), by rw [t7f, tF6], by rw [t7t, tt6, tT, tk4], by rw [c7c, c6c],
    by rw [p7, p6], fun ys k hk => by simp [tv, below, hk, tk4, ct4],
    fun ys k hk => by rw [hvf ys k hk, tT, tC, tk4, ct4], hh6.grows wt7.grows, hl6, ?_, ?_, ln7,
    fun ys => ⟨(hK' ys).1, ?_, st6 ys, (hK' ys).2⟩⟩
  · have x1 := k5.1.ext (wt6.ext.trans wt7.ext)
    rw [← ev5] at x1
    have x2 := k5.2.1
    have x3 := k5.2.2
    rw [pl5] at x2 x3
    simp only [Places] at x2 x3 ⊢
    refine ⟨x1, ⟨x2.1.trans (by rw [tk4]), x2.2.trans (by rw [tk4, lvt])⟩, ⟨x3.1.trans (by rw [ct4]), x3.2.trans (by rw [ct4, lvt])⟩⟩
  · have x1 := im6.1.ext wt7.ext
    have x2 := im6.2.1
    have x3 := im6.2.2
    simp only [Places] at x2 x3 ⊢
    refine ⟨x1, ⟨x2.1.trans (by rw [tT, tk4]), x2.2.trans (by rw [tT, tk4])⟩, ⟨x3.1.trans (by rw [tC, ct4]), x3.2.trans (by rw [tC, ct4])⟩⟩
  · refine (tie_steps ad4.fine ht4 pt4 _ ys fun k hk => ?_).before (W4.adds.boards f ys)
    simp only [fT, hqb, smul_eq_mul]

end Refine.MoulinMajorityFull.Key
