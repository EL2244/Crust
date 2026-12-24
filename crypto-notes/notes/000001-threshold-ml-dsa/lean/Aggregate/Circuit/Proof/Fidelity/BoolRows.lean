import Aggregate.Circuit.Proof.Fidelity.BoolFits
import Aggregate.Circuit.Proof.Fidelity.GadgetSel

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}
  {C : Cn R} {B : Bool8 K R}

theorem ev_nth (l : List (Lc R)) (i : ℕ) : ev σ (nth l i) = evs σ l i := rfl

theorem evs_range {n i : ℕ} (f : ℕ → Lc R) (h : i < n) :
    evs σ ((List.range n).map f) i = ev σ (f i) := by
  simp [evs, h]

theorem ev_sum_range (n : ℕ) (f : ℕ → Lc R) :
    ev σ (sum X.O ((List.range n).map f)) = ∑ i ∈ range n, ev σ (f i) := by
  rw [ev_sum, List.map_map]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem spec_prodLoop (xs : List (Lc R)) :
    Spec X σ (prodLoop X.O xs) fun c => ev σ c = (xs.map (ev σ)).prod := by
  cases xs with
  | nil => exact .pure fun h => by simp [ev_one h]
  | cons f r =>
    refine (spec_eachFold_val (ev σ) (fun v a => v * ev σ a) _ r f fun b i _ => spec_mul b i).mono
      fun c _ h => ?_
    rw [h, List.map_cons, List.prod_cons]
    generalize ev σ f = s
    clear h
    induction r generalizing s with
    | nil => simp
    | cons a r ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem ev_scaled (x : List (Lc R)) (n : ℕ) (e : ℕ → R) :
    ev σ (scaled X.O x n e) = ∑ i ∈ range n, evs σ x i * e i := by
  unfold scaled
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ev_add, ih, ev_scale,
      sum_range_succ, ev_nth]

theorem spec_rowsNew (F : FitsR X C B) (lag al rt zt zy : List (Lc R)) :
    Spec X σ (rowsNew X.O C lag al rt zt zy) fun rw =>
      (rw.lag = lag ∧ rw.al = al ∧ rw.rt = rt ∧ rw.zt = zt ∧ rw.zy = zy) ∧
      ∀ D : Drawn R, Tab σ lag 64 D.lag → Tab σ al 6 D.al → Tab σ rt 8 D.rt → Tab σ zt 8 D.zt →
        Tab σ zy 5 D.zy → Agree σ B rw D := by
  refine (spec_eqWires zy).bind fun yt => (spec_each_tab 25 _ _ fun i _ => spec_mul _ _).bind
    fun wb => .pure fun _ hw hy => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun D h1 h2 h3 h4 h5 =>
      ⟨h1, h2, h3, h4, h5, hw.congr fun i hi => ?_⟩⟩
  have hq : i / 5 < 2 ^ zy.length := by rw [h5.1]; omega
  rw [ev_scale, ev_nth, hy.2 _ hq, h5.1, eqv_congr h5.2, F.d _ (Nat.mod_lt _ (by norm_num)),
    Bool8.wb1, mul_assoc]
  congr 2
  have a0 := h2.2 0 (by norm_num)
  have a1 := h2.2 1 (by norm_num)
  have a2 := h2.2 2 (by norm_num)
  have a3 := h2.2 3 (by norm_num)
  have : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize i % 5 = k at this
  interval_cases k <;>
    simp only [nth, List.getD_cons_zero, List.getD_cons_succ, ev_add, ← a0, ← a1, ← a2, ← a3] <;> rfl

theorem spec_slotTables (rw : Rows R) :
    Spec X σ (slotTables X.O rw) fun tk => ∀ D, Agree σ B rw D → Slots σ tk D :=
  (spec_scope (spec_eqWires _)).bind fun _ => (spec_scope (spec_eqWires _)).bind fun _ =>
    .pure fun _ hb ha D A => by
      rw [A.rt.1] at ha; rw [A.zt.1] at hb
      exact ⟨ha.congr fun i _ => eqv_congr A.rt.2 i, hb.congr fun i _ => eqv_congr A.zt.2 i⟩

def Corr (σ : ℕ → K) (r : List (Lc R)) (D : Drawn R) (a : ℕ → R) : Prop :=
  Tab σ r 64 fun d => ∑ z ∈ range 64, eqv 6 a ((z + d) % 64) * D.lag z

theorem Corr.cr {r : List (Lc R)} {D : Drawn R} {a : ℕ → R} (h : Corr σ r D a) (d : ℕ) :
    evs σ r ((64 - d % 64) % 64) = Bool8.cr D a d := by
  rw [h.2 _ (Nat.mod_lt _ (by norm_num)), Bool8.cr]
  refine sum_nbij' (fun z => (z + (64 - d % 64) % 64) % 64) (fun b => (b + d) % 64) ?_ ?_ ?_ ?_ ?_
  · intro z _; simp only [mem_range]; omega
  · intro z _; simp only [mem_range]; omega
  · intro z hz; simp only [mem_range] at hz; omega
  · intro z hz; simp only [mem_range] at hz; omega
  · intro z hz
    simp only [mem_range] at hz
    congr 2; omega

theorem Corr.zero {r : List (Lc R)} {D : Drawn R} {a : ℕ → R} (h : Corr σ r D a) :
    evs σ r 0 = Bool8.cr D a 0 := h.cr 0

theorem spec_corr (ps lag : List (Lc R)) : Spec X σ (correlate X.O ps lag) fun r =>
    ∀ (D : Drawn R) (a : ℕ → R), Tab σ lag 64 D.lag → (∀ k < 6, evs σ ps k = a k) → Corr σ r D a :=
  (spec_correlate ps lag).mono fun _ _ h _ _ hl ha => h.congr fun _ _ =>
    sum_congr rfl fun z hz => by rw [eqv_congr ha, hl.2 z (mem_range.1 hz)]

def pulledV (D : Drawn R) (a w : ℕ → R) (i : ℕ) : R :=
  Bool8.cr D a (rotOf i) * (w i + ∑ y ∈ range 5, w ((i % 5 + 4) % 5 + 5 * y)) +
    Bool8.cr D a (rotOf i + 1) * ∑ y ∈ range 5, w ((i % 5 + 1) % 5 + 5 * y)

theorem spec_pulled (r w : List (Lc R)) : Spec X σ (pulled X.O r w) fun u =>
    ∀ (D : Drawn R) (a wv : ℕ → R), Corr σ r D a → Tab σ w 25 wv → Tab σ u 25 (pulledV D a wv) := by
  refine (spec_seq _ (fun x c => ev σ c = ∑ y ∈ range 5, evs σ w (x + 5 * y)) _ fun x _ =>
    (spec_fix _).mono fun _ _ h => h.trans (ev_sum_range 5 _)).bind fun cs => ?_
  refine (spec_each_tab 25 _ (fun m => evs σ r ((64 - rho m % 64) % 64) *
      (evs σ w m + evs σ cs ((m % 5 + 4) % 5)) +
      evs σ r ((64 - (rho m + 1) % 64) % 64) * evs σ cs ((m % 5 + 1) % 5)) fun m _ =>
    (spec_dot _ _).mono fun _ _ h => ?_).mono fun u _ hu hc D a wv hr hw => hu.congr fun m hm => ?_
  · rw [h.2]
    simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero, zero_add, evs,
      List.getD_cons_zero, List.getD_cons_succ, ev_add, nth]
  · have hc := tab_of_range hc
    have e : ∀ x < 5, evs σ cs x = ∑ y ∈ range 5, wv (x + 5 * y) := fun x hx => by
      rw [hc.2 x hx]
      exact sum_congr rfl fun y hy => hw.2 _ (by have := mem_range.1 hy; omega)
    rw [hr.cr, hr.cr, hw.2 m hm, e _ (Nat.mod_lt _ (by norm_num)), e _ (Nat.mod_lt _ (by norm_num))]
    rfl

theorem dst_lt (i : ℕ) (h : i < 25) : dst i < 25 := by unfold dst; omega

theorem spec_bySide (L : Laws X lb) (F : FitsR X C B) (rw : Rows R) (u : List (Lc R)) :
    Spec X σ (bySide X.O C rw u) fun s => ∀ (D : Drawn R) (a wv : ℕ → R), Agree σ B rw D →
      Tab σ u 25 (pulledV D a wv) →
      ev σ s.1 = Bool8.pulled D B.wb0 a wv ∧ ev σ s.2 = Bool8.pulled D (B.wb1 D) a wv := by
  refine (spec_dot _ _).bind fun _ => .pure fun _ h D a wv A hu => ⟨?_, ?_⟩
  · rw [ev_scaled]
    exact sum_congr rfl fun i hi => by
      rw [hu.2 i (mem_range.1 hi), wb0_eq L.wdXor F]; rfl
  · rw [h.2, List.length_map, List.length_range]
    exact sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [evs_range _ hi, ev_nth, A.wb1.2 _ (dst_lt i hi), hu.2 i hi, mul_comm]; rfl

end Aggregate.Iop.Fidelity.BoolHalf
