import Refine.SeedEngineFirm.Proof.Words.Rows
import Refine.SeedEngineFirm.Proof.Sweep.Combine
/-! # Jobs, tables and words -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.words (Ask Rows Swept)
open Common (Bytes)
variable {m size : ℕ} {e : small.Small} {asks : Slice Ask} {wanted : Slice Bool} {k : keys.Keys}

theorem prodOn_none (f : ℕ → Weights) : prodOn ∅ f = 1 := by simp only [prodOn, prod_empty]; rfl
theorem prodOn_succ {a i : ℕ} (h : a ≤ i) (f : ℕ → Weights) : prodOn (Ico a (i + 1)) f = prodOn (Ico a i) f * f i := by
  simp only [prodOn, prod_Ico_succ_top h]; rfl
/-- The factor that is zero on the slots σ, and the factor of holder u in the weights of the words of j. -/
def scaleOf (t : keys.Terms) (σ : ℕ × ℕ) (j : ℕ) : Weights := prodOn (Ico σ.1 (σ.1 + σ.2)) fun s => holderAt (degreeOf t) j - slotAt t s
def factorOf (k : keys.Keys) (P j u : ℕ) : Weights :=
  let x := holderAt (degreeOf k.terms)
  if P.testBit u then x k.me.val - x u else (x k.me.val - x u) * (x j - x u)⁻¹
theorem holder_lt (hk : Keyed k) {j : ℕ} (h : j < k.terms.n.val) : j + 1 < 2 ^ degreeOf k.terms := by
  have := (degree_of hk.valid).2
  have := hk.valid.2.2.2.2.1
  omega
theorem scale_spec (hk : Keyed k) (j : Usize) (hj : j.val < k.terms.n.val) (σ : Usize × Usize) (h : σ.1.val + σ.2.val ≤ k.terms.slots.val) :
    firm.words.scale k j σ ⦃ r => IsUnits (degreeOf k.terms) r (scaleOf k.terms (σ.1.val, σ.2.val) j.val) ⦄ := by
  obtain ⟨a, b⟩ := σ
  have hm := (degree_of hk.valid).1
  unfold firm.words.scale
  refine spec_bind (small_spec _ hk.valid) fun e he => ?_
  dsimp only at h
  step as ⟨c, ec⟩
  unfold firm.words.scale_loop
  refine index_loop _ (fun i (r : Units) => a.val ≤ i ∧ IsUnits (degreeOf k.terms) r (prodOn (Ico a.val i) fun s => holderAt (degreeOf k.terms) j.val - slotAt k.terms s))
    _ _ _ _ (by omega) ⟨le_rfl, by rw [Ico_self, prodOn_none]; exact one_spec hm⟩ ?_ ?_
  · rintro s it it' r hs nx ⟨g1, g2⟩
    simp only [firm.words.scale_loop.body, nx, bind_tc_ok]
    exact spec_bind (holder_spec hm j (holder_lt hk hj)) fun u hu => spec_bind (slot_units hk.valid s (show s.val < k.terms.slots.val by omega)) fun u1 h1 =>
      spec_bind (minus_spec hm hu h1) fun u2 h2 => spec_bind (times_spec he g2 h2) fun r' hr => (spec_ok _).2 ⟨_, rfl, by omega, by rwa [prodOn_succ g1]⟩
  · rintro it it' r nx ⟨_, g⟩
    simp only [firm.words.scale_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [ec] at g⟩
theorem factors_spec (hk : Keyed k) (P : U32) (j : Usize) (hj : j.val < k.terms.n.val) : firm.words.factors k P j
    ⦃ r => r.val.length = k.terms.n.val ∧ ∀ u (h : u < r.val.length), IsUnits (degreeOf k.terms) r.val[u] (factorOf k P.val j.val u) ⦄ := by
  have hm := (degree_of hk.valid).1
  have hn := hk.valid.2.2.1
  have := usize_big
  letI : Inhabited Units := ⟨Units.ONE⟩
  unfold firm.words.factors firm.words.factors_loop
  refine spec_bind (small_spec _ hk.valid) fun e he => spec_mono (fill_list _ (fun u v => IsUnits (degreeOf k.terms) v (factorOf k P.val j.val u)) _ _ rfl ?_ ?_)
    fun r ⟨l, g⟩ => ⟨l, fun u h => getElem!_pos r.val u h ▸ g u (l ▸ h)⟩
  · intro u it it' y hu nx l
    simp only [firm.words.factors_loop.body, nx, bind_tc_ok]
    refine spec_bind (holder_spec hm _ (holder_lt hk hk.me)) fun u1 h1 => spec_bind (holder_spec hm u (holder_lt hk hu)) fun u2 h2 =>
      spec_bind (minus_spec hm h1 h2) fun f hf => ?_
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have := bit_one ea eb
    refine spec_bind (Pₘ := fun v => IsUnits (degreeOf k.terms) v (factorOf k P.val j.val u.val)) ?_ fun v hv => ?_
    · have c : b = 0#u32 ↔ P.val.testBit u.val = false := by cases d : P.val.testBit u.val <;> simp [d] at this ⊢ <;> scalar_tac
      cases d : P.val.testBit u.val <;> simp only [factorOf, c, d, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
      · exact spec_bind (holder_spec hm j (holder_lt hk hj)) fun u3 h3 => spec_bind (holder_spec hm u (holder_lt hk hu)) fun u4 h4 =>
          spec_bind (minus_spec hm h3 h4) fun u5 h5 => spec_bind (inverse_spec he h5) fun u6 h6 => times_spec he hf h6
      · exact (spec_ok _).2 hf
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, hv⟩
  · intro it it' y nx
    simp only [firm.words.factors_loop.body, nx, bind_tc_ok]; rfl
theorem tables_spec (hk : Keyed k) (P : U32) (all : Slice Usize) (h : ∀ j ∈ all.val, j.val < k.terms.n.val) : firm.words.tables k P all ⦃ r =>
    r.val.length = all.val.length ∧ ∀ a < all.val.length, IsTable (degreeOf k.terms) k.terms.n.val r.val[a]! (factorOf k P.val (all.val[a]!).val) ⦄ := by
  have := all.property
  have hn := hk.valid.2.2.1
  unfold firm.words.tables firm.words.tables_loop
  refine spec_bind (small_spec _ hk.valid) fun e he => spec_bind (logs_spec he) fun L hL =>
    fill_list _ (fun a T => IsTable (degreeOf k.terms) k.terms.n.val T (factorOf k P.val (all.val[a]!).val)) _ _ rfl ?_ ?_
  · intro a it it' y ha nx l
    have ha : a.val < all.val.length := ha
    simp only [firm.words.tables_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice all a ha) fun j ej => spec_bind (factors_spec hk P j (ej ▸ get_of_all h ha)) fun v ⟨lv, gv⟩ =>
      spec_bind (table_spec he.1 hL v.deref _ (by simp; omega) (by simpa using gv)) fun T hT => ?_
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, by rwa [deref_val, lv, ej] at hT⟩
  · intro it it' y nx
    simp only [firm.words.tables_loop.body, nx, bind_tc_ok]; rfl

/-- J sums the rows of class c for prover number a, with the lengths x. -/
structure WordJob (m : ℕ) (all : List Usize) (x : ℕ → ℕ) (c a : ℕ) (J : Job) : Prop where
  kind : J.«class».val = c ∧ J.table.val = a ∧ a < all.length ∧ J.family = .Known all[a]! 0#u32 ∧ J.own = false
  place : J.«at».val = perBlock c * c * classRange
  step : IsUnits m J.step (holderAt m (all[a]!).val)
  lens : J.lens.val.length ≤ 32 ∧ 0 < x 0 ∧ ∀ i, (nats J.lens.val)[i]! = x i
theorem jobs_of_spec (W : Words64) (hm : Degree m) (c : Usize) (hc : c.val < 4) (l all : Slice Usize) (h : ∀ j ∈ all.val, j.val + 1 < 2 ^ m) {x : ℕ → ℕ}
    (hl : l.val.length ≤ 32 ∧ 0 < x 0 ∧ ∀ i, (nats l.val)[i]! = x i) (jobs : alloc.vec.Vec Job) (hj : jobs.val.length + all.val.length < 2 ^ 20) :
    firm.words.jobs_of c l all jobs ⦃ r => ∃ t, r.val = jobs.val ++ t ∧ t.length = all.val.length ∧ ∀ a < all.val.length, WordJob m all.val x c.val a t[a]! ⦄ := by
  have := umax W
  unfold firm.words.jobs_of firm.words.jobs_of_loop
  refine spec_mono (push_loop (·.val) _ (WordJob m all.val x c.val) (fun _ _ => True) _ _ jobs (by simp) trivial ?_ ?_) fun r ⟨_, t, e, g⟩ =>
    ⟨t, e, by simpa using g.length_eq, fun a ha => by
      have := g.get (i := a) (by simpa [g.length_eq] using ha) (by simpa using ha)
      simpa [getElem!_pos t a (by simpa [g.length_eq] using ha)] using this⟩
  · intro a it it' y _ ha nx ly _
    have ha : a.val < all.val.length := ha
    simp only [firm.words.jobs_of_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice all a ha) fun j ej => spec_bind (at_slice all a ha) fun j' ej' => spec_bind (holder_spec hm j' (ej' ▸ get_of_all h ha)) fun u hu =>
      spec_bind (ring_at c hc) fun r er => spec_bind (class_spec r) fun ⟨_, p⟩ ⟨_, ep⟩ => ?_
    have ep : p.val = perBlock c.val := by rw [ep, er]; interval_cases c.val <;> rfl
    have := Nat.mul_le_mul (perBlock_bounds (show c.val < 5 by omega)).2 hc.le
    rw [← ep] at this
    step as ⟨i3, e3⟩
    refine spec_bind (range_spec W) fun i4 e4 => ?_
    have : i3.val * i4.val ≤ 48 * (68 * 2 ^ 34) := Nat.mul_le_mul (by omega) (by rw [e4, classRange])
    step as ⟨p', ep'⟩
    refine spec_bind (toVec_spec _ (fun _ => rfl) l) fun v hv => ?_
    have : y.val.length < 2 ^ 20 := by simp at ly; omega
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, ⟨rfl, rfl, ha, by rw [ej], rfl⟩, by rw [ep', e3, e4, ep], ej' ▸ hu, hv ▸ hl⟩
  · intro it it' y nx
    simp only [firm.words.jobs_of_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
/-- The lengths of the rows of class c. -/
def lensOf (m size : ℕ) (l : List Ask) (c x : ℕ) : ℕ := classUnits m l c fun a => askSpan l[a]! + x < size
theorem jobs_spec (W : Words64) (hm : Degree m) {l : List Ask} {w} (r : Rows) (h : RowsAt m size l w (fun _ => True) r) (hs : size ≤ 32)
    (h1 : ∀ a ∈ l, a.«class» ≠ .Large ∧ 1 ≤ askSpan a ∧ askSpan a < size) (all : Slice Usize) (ha : ∀ j ∈ all.val, j.val + 1 < 2 ^ m) (hl : all.val.length ≤ 32) :
    Rows.jobs r all ⦃ p r' => r'.«at» = r.«at» ∧ (∀ J ∈ p.1.val, ∃ c < 4, ∃ a, WordJob m all.val (lensOf m size l c) c a J) ∧ ∀ c < 4, r.used.val[c]! = true →
      ∀ a < all.val.length, (p.2.val[c]!).val + a < p.1.val.length ∧ WordJob m all.val (lensOf m size l c) c a p.1.val[(p.2.val[c]!).val + a]! ⦄ := by
  obtain ⟨l1, l2⟩ := h.lens
  unfold Rows.jobs
  refine spec_bind (Pₘ := fun y : Rows × alloc.vec.Vec Job × Array Usize 4#usize => y.1.at = r.at ∧ (∀ J ∈ y.2.1.val, ∃ c < 4, ∃ a,
    WordJob m all.val (lensOf m size l c) c a J) ∧ ∀ c < 4, r.used.val[c]! = true → ∀ a < all.val.length, (y.2.2.val[c]!).val + a < y.2.1.val.length ∧
      WordJob m all.val (lensOf m size l c) c a y.2.1.val[(y.2.2.val[c]!).val + a]!) ?_ fun ⟨_, _, _⟩ h => (spec_ok _).2 h
  unfold Rows.jobs_loop
  refine index_loop _ (fun i (y : Rows × alloc.vec.Vec Job × Array Usize 4#usize) => y.1.at = r.at ∧ y.1.used = r.used ∧ y.1.lens.val.length = 4 ∧
    (∀ c, i ≤ c → y.1.lens.val[c]! = r.lens.val[c]!) ∧ y.2.1.val.length ≤ 32 * i ∧ (∀ J ∈ y.2.1.val, ∃ c < 4, ∃ a, WordJob m all.val (lensOf m size l c) c a J) ∧
    ∀ c < i, r.used.val[c]! = true → ∀ a < all.val.length, (y.2.2.val[c]!).val + a < y.2.1.val.length ∧
      WordJob m all.val (lensOf m size l c) c a y.2.1.val[(y.2.2.val[c]!).val + a]!) _ _ _ _ (by simp) ⟨rfl, rfl, l1, fun _ _ => rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro c it it' ⟨y, jobs, first⟩ hc nx ⟨g1, g2, g3, g4, g5, g6, g7⟩
    have hc : c.val < 4 := hc
    dsimp only at *
    simp only [Rows.jobs_loop.body, nx, bind_tc_ok]
    step as ⟨_, back, _, hb⟩
    refine spec_bind (Residue.at_spec _ c hc) fun b eb => ?_
    have fst (d) : (back jobs.len).val[d]! = if d = c.val then jobs.len else first.val[d]! := by rw [hb, set_get _ _ _ _ hc]
    split <;> rename_i u
    · step as ⟨v, b1, ev, hb1⟩
      rw [← getElem!_pos y.lens.val c.val (by omega), g4 _ le_rfl] at ev
      obtain ⟨p1, p2⟩ := l2 _ hc
      have ex (x : ℕ) : (v.val[x]!).val = lensOf m size l c.val x := by
        by_cases d : x < size - 1
        · rw [ev, p2 x d]; exact classUnits_congr fun _ _ => by simp
        · rw [ev, getElem!_neg _ x (by omega)]
          exact (classUnits_none fun a ha => by have := get_of_all h1 ha; omega).symm
      have pos : 0 < lensOf m size l c.val 0 := by
        obtain ⟨a, ha, -, q1, -, q2⟩ := (h.used _ hc).1 (g2 ▸ eb ▸ u)
        have := get_of_all h1 ha
        exact ((askUnits_le hm this.1).2.1 q2).trans_le (classUnits_ge ha q1 this.2.2)
      refine spec_bind (trim_spec v (ex 0 ▸ pos)) fun v1 ⟨_, t1, t2⟩ => spec_bind (cell_spec _ c (by simp [hb1]; omega)) fun v3 e3 => ?_
      rw [hb1, alloc.vec.Vec.set_val_eq, get_set _ (by omega), if_pos rfl] at e3
      refine spec_bind (jobs_of_spec W hm c hc v3.deref all ha ⟨by rw [deref_val, e3]; rw [ev] at t1; omega, pos, fun i => by rw [Gr.nats_at, deref_val, e3, t2, ex]⟩
        jobs (by omega)) fun jobs' ⟨t, et, lt, gt⟩ => (spec_ok _).2 ⟨_, rfl, g1, g2, by simp [hb1, g3], fun d hd => ?_, by simp [et]; omega,
          fun J hJ => (List.mem_append.1 (et ▸ hJ)).elim (g6 J) fun hJ => ?_, fun d hd o a ha => ?_⟩
      · dsimp only; rw [hb1, alloc.vec.Vec.set_val_eq, get_set _ (by omega), if_neg (by omega), g4 d (by omega)]
      · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hJ
        exact ⟨_, hc, a, getElem!_pos t a ha ▸ gt a (lt ▸ ha)⟩
      · dsimp only
        rw [fst, et]
        split
        · subst d
          rw [vec_len_val, List.getElem!_append_right _ _ _ (by omega), Nat.add_sub_cancel_left]
          exact ⟨by simp; omega, gt a ha⟩
        · have := g7 d (by omega) o a ha
          rw [List.getElem!_append_left _ _ _ this.1]
          exact ⟨by rw [List.length_append]; omega, this.2⟩
    · refine (spec_ok _).2 ⟨_, rfl, g1, g2, g3, fun d hd => g4 d (by omega), by dsimp only; omega, g6, fun d hd o a ha => ?_⟩
      have : d ≠ c.val := fun f => u (by rw [eb, g2, ← f, o])
      dsimp only
      rw [fst, if_neg this]
      exact g7 d (by omega) o a ha
  · rintro it it' ⟨y, jobs, first⟩ nx ⟨g1, _, _, _, _, g6, g7⟩
    simp only [Rows.jobs_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g6, g7⟩

end Refine.SeedEngineFirm.Proof.Pass
