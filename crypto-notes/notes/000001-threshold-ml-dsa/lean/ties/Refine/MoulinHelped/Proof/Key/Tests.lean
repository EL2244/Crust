import Refine.MoulinHelped.Proof.Compare
import Refine.MoulinHelped.Proof.Key.Writer
open Refine.Moulin Moulin MoulinHelped
/-! # The relations of the key test -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Key
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp} {W : engine.Engine → List (Relation S) → List (S × S) → Prop} {np nk : ℕ}
  {kept e : ℕ → S} {p : ℕ → ℕ → S}

theorem cmpClaims_eq (n : ℕ) (L : ℕ → List (S × S)) : cmpClaims n L = ((List.range n).map L).flatMap roundClaims := by
  rw [List.flatMap_map]; rfl
theorem range_getD {α : Type} (n : ℕ) (L : ℕ → α) (d : α) {i : ℕ} (h : i < n) : ((List.range n).map L).getD i d = L i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem joinAll_range (n : ℕ) (L : ℕ → List (S × S)) (r : List S) : joinAll ((List.range n).map L) r = (List.range n).map (cmpNext L r) := by
  refine List.ext_getElem (by simp [joinAll_length]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  rw [← List.getD_eq_getElem _ [], ← List.getD_eq_getElem _ [], joinAll_getD _ _ _ (by simpa using hi), range_getD _ _ _ hi, range_getD _ _ _ hi,
    cmpNext, piece, usedBy, ← List.map_take, List.take_range, Nat.min_eq_left hi.le, List.map_map]
  rfl
theorem used_range {n m : ℕ} {L : ℕ → List (S × S)} (h : ∀ c < n, (L c).length = m) :
    (((List.range n).map L).map fun l => l.length - 1).sum = n * (m - 1) := by
  rw [← tests_length, ← cmpClaims_eq, cmpClaims_length h]

/-- The bits and pair products that a dealer holds. -/
structure Holds (a : S → Fp) (pr : key.Program) (e : ℕ → S) (p : ℕ → ℕ → S) : Prop where
  bits : Fps pr.bits.val 30984 fun i => a (bitAt e i)
  pairs : Fps pr.pairs.val 132 fun i => a (p (i / 22) (i % 22))
theorem candidate_spec {pr : key.Program} (hb : Fps pr.bits.val 30984 fun i => a (bitAt e i)) (c : Usize) (hc : c.val < 6) :
    key.Program.candidate pr c ⦃ r => Fps r.val 44 fun i => a (cand e c.val i) ⦄ := by
  have := quotient_val; have cb := cand_bits
  unfold key.Program.candidate
  refine spec_bind len_k fun m hm => ?_
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i4, e4⟩
  rw [cb] at e2
  have : i3.val = 30720 + 44 * c.val := by scalar_tac
  exact spec_mono (fps_vec_range hb i3 i4 44 (by omega) (by omega)) fun r h => by simpa only [this, cand, after] using h
theorem compare_spec (E : Evals a) {pr : key.Program} (h : Holds a pr e p) {t L} (ht : ComparesIs a t L) (hL : L.length < 6) (c : Usize) (hc : c.val < 6)
    (k : U64) : key.Program.compare pr t c k ⦃ r => ComparesIs a r (L ++ [(num e p c.val).segments k.val]) ⦄ := by
  unfold key.Program.compare
  refine spec_bind (candidate_spec h.bits c hc) fun s hs => ?_
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  refine spec_bind (fps_vec_range h.pairs i1 i3 22 (by omega) (by omega)) fun u hu =>
    push_spec E ht s u k (num e p c.val) (by simp [num]) (by simp [num]) hs (hu.congr fun i hi => ?_) (by omega)
  have hi : i < 22 := hi
  rw [show (i1.val + i) / 22 = c.val by omega, show (i1.val + i) % 22 = i by omega]; rfl
/-- Round 5: each candidate against P. -/
theorem comparisons_five (E : Evals a) {pr : key.Program} (h : Holds a pr e p) (o : key.Opened) :
    key.Program.comparisons pr 5#usize o ⦃ r => ComparesIs a r ((List.range 6).map fun c => (num e p c).segments P) ⦄ := by
  have cv := cands_val
  unfold key.Program.comparisons key.Program.comparisons_loop0
  refine spec_bind (compares_default (a := a)) fun t ht => ?_
  rw [if_pos rfl]
  refine span_loop _ (fun i r => ComparesIs a r ((List.range i).map fun c => (num e p c).segments P)) _ _ _ _ (by simp) ht
    (fun i it it' s _ hi q I => ?_) fun it it' s q I => ?_
  · unfold key.Program.comparisons_loop0.body
    simp only [q, bind_tc_ok]
    exact spec_bind p_spec fun k hk => spec_bind (compare_spec E h I (by simp; omega) i (by omega) k) fun u hu =>
      (spec_ok _).2 ⟨u, rfl, by rw [List.range_succ, List.map_append]; rw [hk] at hu; exact hu⟩
  · unfold key.Program.comparisons_loop0.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, cv ▸ I⟩
theorem cap_spec (n : Usize) (hn : n.val < 2) {β : Type} (f : U64 → Result β) {post : β → Prop}
    (h : ∀ x : U64, x.val = capOf Class.c32.row n.val → f x ⦃ post ⦄) :
    (do let p ← suite.PARAMS; let i ← Array.index_usize p.caps n; f i) ⦃ post ⦄ := by
  refine spec_bind params_spec fun p hp => ?_
  obtain ⟨-, -, -, -, h0, h1, -⟩ := hp
  step as ⟨x, hx⟩
  refine h x ?_
  have : n.val = 0 ∨ n.val = 1 := by omega
  rcases this with c | c <;> simp only [hx, c, capOf] <;> simp_all [at2]
/-- What the key test has opened: the good candidates, and the masked values. -/
def GoodIs (o : key.Opened) (good : ℕ → ℕ) : Prop := nats o.good.val = [good 0, good 1] ∧ good 0 < 6 ∧ good 1 < 6
theorem good_at {o : key.Opened} {good} (h : GoodIs o good) (n : Usize) (hn : n.val < 2) :
    Array.index_usize o.good n ⦃ r => r.val = good n.val ∧ r.val < 6 ⦄ := by
  step as ⟨x, hx⟩
  have := congrArg (·.getD n.val 0) h.1
  have b := h.2
  have c : n.val = 0 ∨ n.val = 1 := by omega
  have l : o.good.val.length = 2 := by simp
  rcases c with c | c <;> simp [nats, List.getD_eq_getElem?_getD, c, l] at this <;> simp only [hx, c, this] <;> simp [b]
/-- Round 12: each mask against the two bounds. -/
theorem comparisons_twelve (E : Evals a) {pr : key.Program} (h : Holds a pr e p) {o : key.Opened} {good} (hg : GoodIs o good) {y : ℕ → Fp}
    (hy : Fps o.masked.val 2 y) : key.Program.comparisons pr 12#usize o ⦃ r =>
      ComparesIs a r ((List.range 4).map fun n => (num e p (good (n / 2))).segments (bound Class.c32.row y n)) ⦄ := by
  unfold key.Program.comparisons key.Program.comparisons_loop1
  refine spec_bind (compares_default (a := a)) fun t ht => ?_
  rw [if_neg (by decide)]
  refine span_loop _ (fun i r => ComparesIs a r ((List.range (2 * i)).map fun n => (num e p (good (n / 2))).segments (bound Class.c32.row y n)))
    _ _ _ _ (by simp) ht (fun i it it' s _ hi q I => ?_) fun it it' s q I => ?_
  · have hi : i.val < 2 := hi
    unfold key.Program.comparisons_loop1.body
    simp only [q, bind_tc_ok]
    refine spec_bind (fps_vec hy i hi) fun x hx => cap_spec i hi _ fun cp hcp => ?_
    have small : cp.val < 2 ^ 40 := by rw [hcp, capOf]; split_ifs <;> decide
    step as ⟨c1, e1⟩
    have e1' : c1.val = (cp.val : ℤ) := by
      rw [e1]; simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 cp (by scalar_tac)
    refine spec_bind (from_p c1 e1') fun cf hcf => spec_bind (good_at hg i hi) fun g ⟨g1, g2⟩ => spec_bind (value_p x hx) fun v hv => ?_
    have : v.val < P := hv ▸ ZMod.val_lt _
    have : P < 2 ^ 44 := by decide
    step as ⟨v1, hv1⟩
    refine spec_bind (compare_spec E h I (by simp; omega) g g2 v1) fun t1 ht1 => spec_bind (good_at hg i hi) fun g' ⟨g3, g4⟩ =>
      spec_bind (sub_spec _ _ _ _ hx hcf) fun d hd => spec_bind (value_p d hd) fun w hw =>
      spec_bind (compare_spec E h ht1 (by simp; omega) g' g4 w) fun t2 ht2 => (spec_ok _).2 ⟨t2, rfl, ?_⟩
    rw [mul_add, mul_one, List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      show (2 * i.val + 1) / 2 = i.val by omega, show 2 * i.val / 2 = i.val by omega, bound, bound, if_pos (by omega), if_neg (by omega),
      show (2 * i.val + 1) / 2 = i.val by omega, show 2 * i.val / 2 = i.val by omega]
    rw [g1, hv1, hv, g3, hw, hcp] at ht2
    simpa using ht2
  · unfold key.Program.comparisons_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, I⟩
theorem seg_at {c n} {L : ℕ → List (S × S)} (h : ComparesIs a c ((List.range n).map L)) (i j : Usize) (hi : i.val < n) (hj : j.val < (L i.val).length) :
    coins.Comparisons.segment c i j ⦃ r => Fps r.val 2 fun e => if e = 0 then a ((L i.val).getD j.val 0).1 else a ((L i.val).getD j.val 0).2 ⦄ := by
  have := segment_spec h i j (by simpa using hi) (by rw [range_getD _ _ _ hi]; exact hj)
  rwa [segAt, range_getD _ _ _ hi] at this
theorem arr_at {x : Array U64 2#usize} {f : ℕ → Fp} (h : Fps x.val 2 f) (i : Usize) (hi : i.val < 2) : Array.index_usize x i ⦃ r => Fp1 r (f i.val) ⦄ := by
  step as ⟨r, e⟩; exact e ▸ h.at _
/-- Round 16: one bit of the key test under a kept mask. -/
theorem within_cap_spec (E : Evals a) (T : Writer a W np nk) (hk : 2 ≤ nk) {pr : key.Program} {L : ℕ → List (S × S)}
    (h : ComparesIs a pr.tests ((List.range 4).map L)) (hL : ∀ c < 4, (L c).length = 2) (n : Usize) (hn : n.val < 2) (x : U64) {y : ℕ → Fp}
    (hx : Fp1 x (y n.val)) {g : engine.Engine} (hw : W g (claimList true n.val (capPairs L) (capVal Class.c32.row L y)) []) :
    key.Program.within_cap pr g n x ⦃ g' => W g' (claimList true (n.val + 1) (capPairs L) (capVal Class.c32.row L y)) [] ⦄ := by
  unfold key.Program.within_cap
  step as ⟨i, e0⟩
  refine spec_bind (seg_at h i 0#usize (by omega) (by rw [hL _ (by omega)]; simp)) fun lo hlo => ?_
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  refine spec_bind (seg_at h i2 0#usize (by omega) (by rw [hL _ (by omega)]; simp)) fun hi hhi => spec_bind (arr_at hlo 1#usize (by simp)) fun f hf => ?_
  step as ⟨i3, e3⟩
  refine spec_bind (seg_at h i3 1#usize (by omega) (by rw [hL _ (by omega)]; simp)) fun u hu => spec_bind (arr_at hu 0#usize (by simp)) fun f1 hf1 => ?_
  rw [e0] at hf hlo; rw [e3] at hf1; rw [e2, e1] at hhi
  refine spec_bind (T.product _ _ _ f f1 _ _ hw (by simp; omega) (by simp) hf hf1) fun r hr => spec_bind (arr_at hhi 1#usize (by simp)) fun f2 hf2 =>
    spec_bind (neg_p _ hf2) fun f3 hf3 => ?_
  step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
  refine spec_bind (seg_at h i5 1#usize (by omega) (by rw [hL _ (by omega)]; simp)) fun u1 hu1 => spec_bind (arr_at hu1 0#usize (by simp)) fun f4 hf4 => ?_
  rw [e5, e4] at hf4
  refine spec_bind (T.product _ _ _ f3 f4 (-((L (2 * n.val + 1)).getD 0 0).2) _ hr (by simp; omega) (by simp) (E.neg _ ▸ hf3) hf4) fun r1 hr1 =>
    spec_bind (arr_at hlo 0#usize (by simp)) fun f5 hf5 => spec_bind (arr_at hhi 0#usize (by simp)) fun f6 hf6 =>
    spec_bind (sub_spec _ _ _ _ hf5 hf6) fun f7 hf7 => spec_bind (value_p x hx) fun v hv => cap_spec n hn _ fun cp hcp => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (from_p _ (k := if (y n.val).val < capOf Class.c32.row n.val then 1 else 0) ?_) fun f8 hf8 =>
    spec_bind (add_spec _ _ _ _ hf7 hf8) fun f9 hf9 => spec_mono (T.tie _ _ _ f9 (capVal Class.c32.row L y n.val) hr1 (by simp; omega)
      (by rw [masksIn_claimList]; simp; omega) (fp1_congr hf9 ?_)) fun g' q => by rw [claimList_succ]; exact q
  · rw [← hv, ← hcp]
    by_cases c : v < cp
    · rw [decide_eq_true c, if_pos (by scalar_tac)]; rfl
    · rw [decide_eq_false c, if_neg (by scalar_tac)]; rfl
  · rw [capVal, E.add, E.sub]
    by_cases c : (y n.val).val < capOf Class.c32.row n.val <;> simp [c, E.one, E.zero]
theorem ten_loop (T : Writer a W np nk) {pr : key.Program} {L : ℕ → List (S × S)} (h : ComparesIs a pr.tests ((List.range 6).map L))
    (hL : ∀ c < 6, (L c).length = 1) {g : engine.Engine} (hw : W g [] []) :
    key.Program.test_step_loop0 ⟨0#usize, key.CANDIDATES⟩ pr g ⦃ r => r.1 = pr ∧ W r.2 (claimList none 6 [] fun c => ((L c).headD 0).1) [] ⦄ := by
  have cv := cands_val
  unfold key.Program.test_step_loop0
  refine span_loop _ (fun i g' => W g' (claimList none i [] fun c => ((L c).headD 0).1) []) _ _ _ _ (by simp) hw
    (fun i it it' s _ hi q I => ?_) fun it it' s q I => ?_
  · unfold key.Program.test_step_loop0.body
    simp only [q, bind_tc_ok]
    refine spec_bind (seg_at h i 0#usize (by omega) (by rw [hL _ (by omega)]; simp)) fun u hu => spec_bind (arr_at hu 0#usize (by simp)) fun f hf =>
      spec_bind (T.close _ _ _ f ((L i.val).headD 0).1 I (by simp; omega) (by rw [List.headD_eq_getD]; exact hf)) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, by rw [claimList_succ]; exact hr⟩
  · unfold key.Program.test_step_loop0.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, cv ▸ I⟩
theorem eleven_loop (E : Evals a) (T : Writer a W np nk) {pr : key.Program} (h : Holds a pr e p) {x : Made S}
    (ht : Fps pr.tested.val 2 fun i => a (tested Class.c32.row x i)) {o : key.Opened} {good} (hg : GoodIs o good) {g : engine.Engine} (hw : W g [] []) :
    key.Program.test_step_loop1 ⟨0#usize, 2#usize⟩ pr g o ⦃ r => r.1 = pr ∧
      W r.2 (claimList none 2 [] fun i => tested Class.c32.row x i + (num e p (good i)).val) [] ⦄ := by
  have cb := cand_bits
  unfold key.Program.test_step_loop1
  refine span_loop _ (fun i g' => W g' (claimList none i [] fun i => tested Class.c32.row x i + (num e p (good i)).val) []) _ _ _ _ (by simp) hw
    (fun i it it' s _ hi q I => ?_) fun it it' s q I => ?_
  · have hi : i.val < 2 := hi
    unfold key.Program.test_step_loop1.body
    simp only [q, bind_tc_ok, secret_deref]
    refine spec_bind (good_at hg i hi) fun c ⟨c1, c2⟩ => spec_bind (candidate_spec h.bits c c2) fun u hu =>
      spec_bind (number_spec u _ hu (by omega) (by omega)) fun m hm => spec_bind (fps_vec ht i hi) fun f hf =>
      spec_bind (add_spec _ _ _ _ hf hm) fun f1 hf1 => spec_bind (T.close _ _ _ f1 (tested Class.c32.row x i.val + (num e p (good i.val)).val) I
        (by simp; omega) (fp1_congr hf1 ?_)) fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [claimList_succ]; exact hr⟩
    rw [E.add, E.numVal, cb, c1]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [Nat.mod_eq_of_lt (show j < 44 from mem_range.1 hj)]; rfl)
  · unfold key.Program.test_step_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I⟩
end Refine.Helped.Key
