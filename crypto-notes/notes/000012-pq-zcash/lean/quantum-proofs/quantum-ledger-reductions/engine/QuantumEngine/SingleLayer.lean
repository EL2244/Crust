import QuantumEngine.LayerAbstractSteps
/-! One layer: queries at distinct addresses that all steps of the layer keep. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {Dg : Type} [Fintype Dg] {cut : Y → Dg} {p κ : ℝ} {k : ℕ}
theorem Ct.uq {D : DB X Y} {x : X} {d d' : Dg} (a : Ct cut D x d) (b : Ct cut D x d') : d = d' := a.fn.2.symm.trans b.fn.2
/-- D without the cells a 0, …, a (n−1). -/
def ers (a : ℕ → X) (n : ℕ) (D : DB X Y) : DB X Y := fun x => if ∃ j < n, a j = x then none else D x
theorem ers_upd {a : ℕ → X} {n m : ℕ} (h : m < n) (D : DB X Y) (v : Option Y) :
    ers a n (Function.update D (a m) v) = ers a n D := funext fun x => by
  unfold ers; split_ifs with c
  exacts [rfl, Function.update_of_ne (fun e => c ⟨m, h, e.symm⟩) _ _]
theorem Ct_ers {a : ℕ → X} {n : ℕ} {D : DB X Y} {x : X} {d : Dg} :
    Ct cut (ers a n D) x d ↔ (¬ ∃ j < n, a j = x) ∧ Ct cut D x d := by
  unfold Ct ers; split_ifs with c <;> simp [c]
theorem nfill_ers (a : ℕ → X) (n : ℕ) (D : DB X Y) : nfill (ers a n D) ≤ nfill D ∧ nfill D ≤ nfill (ers a n D) + n := by
  refine ⟨Finset.card_le_card fun x h => ?_, le_trans (Finset.card_le_card (t := _ ∪ (range n).image a) fun x h => ?_)
    ((Finset.card_union_le _ _).trans (add_le_add le_rfl (Finset.card_image_le.trans (card_range n).le)))⟩
  all_goals by_cases c : ∃ j < n, a j = x <;> simp_all [ers]
namespace Stage
variable (𝒮 : Stage W X Y)
def ads (w : W) (j : ℕ) : X := 𝒮.ad j w
/-- A layer of width q: no step changes an address, and the q addresses are distinct. -/
structure Lay : Prop where
  v : ∀ t w w', 𝒮.v t w w' ≠ 0 → ∀ j, 𝒮.ad j w = 𝒮.ad j w'
  n : ∀ t H w w', qm (𝒮.ad t) (𝒮.n t) H w w' ≠ 0 → ∀ j, 𝒮.ad j w = 𝒮.ad j w'
  inj : ∀ w, ∀ j < 𝒮.q, ∀ j' < 𝒮.q, 𝒮.ad j w = 𝒮.ad j' w → j = j'
abbrev PP (q : (ℕ → X) → DB X Y → Prop) : S1 W X Y →ₗ[ℂ] S1 W X Y := pj fun b => q (𝒮.ads b.1.1) b.1.2
variable {𝒮} (l : 𝒮.Lay) (h : 𝒮.Bal κ) (f : Flat cut p)
include l
theorem Lay.cV (q : (ℕ → X) → DB X Y → Prop) (t : ℕ) : Commute (𝒮.PP q) (𝒮.V t) :=
  pj_onW fun D g w w' ne => by rw [show 𝒮.ads w = 𝒮.ads w' from funext (l.v t w w' ne)]
theorem Lay.cq (q : (ℕ → X) → DB X Y → Prop) (t : ℕ) (H : DB X Y → X → Y) :
    Commute (𝒮.PP q) (onW fun D _ => qm (𝒮.ad t) (𝒮.n t) (H D)) :=
  pj_onW fun D g w w' ne => by rw [show 𝒮.ads w = 𝒮.ads w' from funext (l.n t _ w w' ne)]
theorem Lay.cO (q : (ℕ → X) → DB X Y → Prop) (t : ℕ) : Commute (𝒮.PP q) (𝒮.O t) := by
  rw [O_eq]; exact Commute.mul_right (pj_comm _ _) (l.cq q t fn)
theorem Lay.cC (q : (ℕ → X) → DB X Y → Prop) (t : ℕ)
    (k : ∀ w D v, q (𝒮.ads w) (Function.update D (𝒮.ads w t) v) ↔ q (𝒮.ads w) D) : Commute (𝒮.PP q) (𝒮.C t) :=
  cq_comm (Qd_comm _ ((at' (𝒮.ad t)).pj_op (fun b v => k b.1.1 b.1.2 v) _)) (l.cO q t)
theorem Lay.cE (q : (ℕ → X) → DB X Y → Prop) (n : ℕ) : Commute (𝒮.PP fun a D => q a (ers a n D)) (prd 𝒮.V 𝒮.C n) :=
  prd_comm' (l.cV _) n fun m hm => l.cC _ m fun w D v => by rw [ers_upd hm]
theorem Lay.ne {j m : ℕ} (hj : j < 𝒮.q) (hm : m < 𝒮.q) (ne : m ≠ j) (w : W) : 𝒮.ads w j ≠ 𝒮.ads w m :=
  fun e => ne (l.inj w j hj m hm e).symm
include h
theorem Lay.cross (q : (ℕ → X) → DB X Y → Prop) (t : ℕ) {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) (h0 : ∀ a D, q a D → D (a t) ≠ none)
    (k : ∀ w D, ((univ.filter fun y => q (𝒮.ads w) (Function.update D (𝒮.ads w t) (some y))).card : ℝ) ≤ ϱ * Fintype.card Y) :
    Bd (𝒮.PP q * 𝒮.C t * 𝒮.PP fun a D => ¬ q a D) √((2 * κ ^ 2 + 1) * ϱ) ∧
    Bd ((𝒮.PP fun a D => ¬ q a D) * 𝒮.C t * 𝒮.PP q) √((2 * κ ^ 2 + 1) * ϱ) := by
  have a : Commute (𝒮.PP q) (𝒮.A t) := (Commute.sum_right _ _ _ fun y _ => l.cq q t fun _ _ => y).smul_right _
  have th : Thin (𝒮.Q t) (𝒮.O t) (𝒮.A t) (𝒮.O1 t - 𝒮.A t) (𝒮.PP q) √(ϱ / 2) :=
    { p := pj_proj _
      s0 := Real.sqrt_nonneg _
      qs := Qd_thin (at' (𝒮.ad t)) ϱ0
        (fun b c => h0 (𝒮.ads b.1.1) (Function.update b.1.2 (𝒮.ads b.1.1 t) none) c (by simp)) fun b => k b.1.1 b.1.2
      so := l.cO q t
      sa := a
      sk := Commute.sub_right (l.cq q t fn) a
      k := by
        rw [sub_mul, sub_mul, O_eq', mul_assoc,
          pj_mul_of' (p := fun b : B1 W X Y => q (𝒮.ads b.1.1) b.1.2) (q := fun b => b.1.2 (𝒮.ad t b.1.1) ≠ none)
            fun b c => h0 _ _ c] }
  have := th.cross (h.qry t)
  rwa [← pj_not, root_eq _ _ ϱ0] at this
include f
theorem Lay.cell (d : Dg) (j : ℕ) :
    Bd (𝒮.PP (fun a D => Ct cut D (a j) d) * 𝒮.C j * 𝒮.PP fun a D => ¬ Ct cut D (a j) d) √((2 * κ ^ 2 + 1) * p) ∧
    Bd ((𝒮.PP fun a D => ¬ Ct cut D (a j) d) * 𝒮.C j * 𝒮.PP fun a D => Ct cut D (a j) d) √((2 * κ ^ 2 + 1) * p) :=
  l.cross h _ j f.p0 (fun a D c => c.fn.1) fun w D => (f.many {()} (fun _ => d) (m := 1) (by simp)
    fun y c => ⟨(), by simp, (Ct_some _ _ _ _).1 c⟩).trans_eq (by rw [one_mul])
theorem Lay.mv (d : Dg) {n : ℕ} (hn : n ≤ 𝒮.q) :
    Mv (prd 𝒮.V 𝒮.C n) (fun j b => Ct cut b.1.2 (𝒮.ads b.1.1 j) d) n √((2 * κ ^ 2 + 1) * p) := by
  have c : ∀ j < n, ∀ m < n, m ≠ j → Commute (𝒮.PP fun a D => Ct cut D (a j) d) (𝒮.C m) ∧
      Commute (𝒮.PP fun a D => ¬ Ct cut D (a j) d) (𝒮.C m) := fun j hj m hm ne =>
    ⟨l.cC _ m fun w D v => Ct_upd (l.ne (by omega) (by omega) ne w) _ _,
      l.cC _ m fun w D v => not_congr (Ct_upd (l.ne (by omega) (by omega) ne w) _ _)⟩
  have a := fun t => (h.qry t).cq_bd
  have e := Real.sqrt_nonneg ((2 * κ ^ 2 + 1) * p)
  have x := fun j => l.cV fun a D => Ct cut D (a j) d
  have y := fun j => l.cV fun a D => ¬ Ct cut D (a j) d
  exact ⟨e, fun j hj => prd_one 𝒮.V_bd a e hj (x j) (y j) (c j hj) (l.cell h f d j).1,
    fun j hj => prd_one 𝒮.V_bd a e hj (y j) (x j) (fun m a b => (c j hj m a b).symm) (l.cell h f d j).2,
    fun j hj j' hj' ne => prd_two 𝒮.V_bd a e hj (x j) (y j) (c j hj) (l.cell h f d j).1 hj' ne (x j') (y j')
      (c j' hj') (l.cell h f d j').1 ⟨pj_comm _ _, pj_comm _ _, pj_comm _ _, pj_comm _ _⟩,
    fun j hj j' hj' ne => prd_two 𝒮.V_bd a e hj (y j) (x j) (fun m a b => (c j hj m a b).symm) (l.cell h f d j).2
      hj' ne (y j') (x j') (fun m a b => (c j' hj' m a b).symm) (l.cell h f d j').2
      ⟨pj_comm _ _, pj_comm _ _, pj_comm _ _, pj_comm _ _⟩⟩
omit f in
theorem Lay.one (q : (ℕ → X) → DB X Y → Prop) {j n : ℕ} (hj : j < n) {ε : ℝ} (ε0 : 0 ≤ ε)
    (b : Bd (𝒮.PP q * 𝒮.C j * 𝒮.PP fun a D => ¬ q a D) ε)
    (k : ∀ m < n, m ≠ j → ∀ w D v, q (𝒮.ads w) (Function.update D (𝒮.ads w m) v) ↔ q (𝒮.ads w) D) :
    Bd (𝒮.PP q * prd 𝒮.V 𝒮.C n * 𝒮.PP fun a D => ¬ q a D) ε :=
  prd_one 𝒮.V_bd (fun t => (h.qry t).cq_bd) ε0 hj (l.cV q) (l.cV fun a D => ¬ q a D) (fun m hm ne =>
    ⟨l.cC q m (k m hm ne), l.cC (fun a D => ¬ q a D) m fun w D v => not_congr (k m hm ne w D v)⟩) b
/-- Collisions made by one layer. -/
theorem Lay.co {i : ℕ} {χ : S1 W X Y} (i2 : pj (fun b => nfill b.1.2 ≤ i) χ = χ) :
    pj (fun b => nfill b.1.2 ≤ i + 𝒮.q) (prd 𝒮.V 𝒮.C 𝒮.q χ) = prd 𝒮.V 𝒮.C 𝒮.q χ ∧
    ‖pj (fun b => Co cut b.1.2) (prd 𝒮.V 𝒮.C 𝒮.q χ)‖
      ≤ ‖pj (fun b => Co cut b.1.2) χ‖ + √((2 * κ ^ 2 + 1) * 𝒮.q * (i + 2 * 𝒮.q) * p) * ‖χ‖ := by
  have p0 := f.p0
  have a := fun t => (h.qry t).cq_bd
  have fix : ∀ (q : DB X Y → Prop) (x : S1 W X Y), (∀ b, x b ≠ 0 → q (ers (𝒮.ads b.1.1) 𝒮.q b.1.2)) →
      ∀ b, prd 𝒮.V 𝒮.C 𝒮.q x b ≠ 0 → q (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) := fun q x s => pj_fix_iff.1
    ((LinearMap.congr_fun (l.cE (fun _ => q) 𝒮.q).eq x).trans (congrArg _ (pj_fix_iff.2 s)))
  have s := pj_fix_iff.1 i2
  refine ⟨pj_fix_iff.2 fun b hb => (nfill_ers _ _ _).2.trans (Nat.add_le_add_right
    (fix (fun D => nfill D ≤ i) χ (fun b hb => (nfill_ers _ _ _).1.trans (s b hb)) b hb) _), ?_⟩
  set x := pj (fun b : B1 W X Y => ¬ Co cut b.1.2) χ with hx
  have g := gainL (L := prd 𝒮.V 𝒮.C 𝒮.q) (n := 𝒮.q) (v := x) (ε := √((2 * κ ^ 2 + 1) * (i * p)))
    (P := fun j b => nfill (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) ≤ i ∧
      ∃ z d, Ct cut (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) z d ∧ Ct cut b.1.2 (𝒮.ads b.1.1 j) d)
    (fun j hj => l.one h (fun a D => nfill (ers a 𝒮.q D) ≤ i ∧ ∃ z d, Ct cut (ers a 𝒮.q D) z d ∧ Ct cut D (a j) d) hj
      (Real.sqrt_nonneg _) (l.cross h (fun a D => nfill (ers a 𝒮.q D) ≤ i ∧ ∃ z d, Ct cut (ers a 𝒮.q D) z d ∧ Ct cut D (a j) d) j
        (by positivity) (fun a D ⟨_, _, _, _, c⟩ => c.fn.1) fun w D => by
          by_cases c : nfill (ers (𝒮.ads w) 𝒮.q D) ≤ i
          · refine f.many (univ.filter fun z => ers (𝒮.ads w) 𝒮.q D z ≠ none) (fun z => cut (fn (ers (𝒮.ads w) 𝒮.q D) z))
              (by exact_mod_cast c) fun y ⟨_, z, d, k, k'⟩ => ?_
            rw [ers_upd hj] at k
            exact ⟨z, mem_filter.2 ⟨mem_univ _, k.fn.1⟩, ((Ct_some _ _ _ _).1 k').trans k.fn.2.symm⟩
          · exact f.many ∅ (fun z : X => cut (fn D z)) (by simp) fun y k => (c (ers_upd hj D _ ▸ k.1)).elim).1
      fun m hm ne w D v => by simp only [ers_upd hm, Ct_upd (l.ne hj hm ne w)])
    fun b hb j hj ⟨_, z, d, k, k'⟩ => (pj_ne hb).1
      ⟨z, _, d, fun e => (Ct_ers.1 k).1 ⟨j, hj, e.symm⟩, (Ct_ers.1 k).2, k'⟩
  have e : ∀ j' < 𝒮.q, ∀ j < j', ‖𝒮.PP (fun a D => ∃ d, Ct cut D (a j) d ∧ Ct cut D (a j') d) (prd 𝒮.V 𝒮.C 𝒮.q x)‖ ^ 2
      ≤ 4 * ((2 * κ ^ 2 + 1) * p) * ‖x‖ ^ 2 := fun j' hj' j lt => by
    have hj := lt.trans hj'
    have k := prd_grow (pj_proj _) 𝒮.V_bd a (l.cV fun a D => ∃ d, Ct cut D (a j) d ∧ Ct cut D (a j') d)
      (e := fun m => (if m = j then √((2 * κ ^ 2 + 1) * p) else 0) + if m = j' then √((2 * κ ^ 2 + 1) * p) else 0)
      (fun m => by split_ifs <;> positivity) x 𝒮.q fun m hm => by
        rw [← pj_not]
        by_cases c : m = j
        · subst c
          rw [if_pos rfl, if_neg lt.ne, add_zero]
          exact (l.cross h (fun a D => ∃ d, Ct cut D (a m) d ∧ Ct cut D (a j') d) m p0 (fun a D ⟨_, c, _⟩ => c.fn.1)
            fun w D => (f.many {()} (fun _ => cut (fn D (𝒮.ads w j'))) (m := 1) (by simp) fun y ⟨d, c, c'⟩ => ⟨(), by simp,
              ((Ct_some _ _ _ _).1 c).trans ((Ct_upd (l.ne hj' hm lt.ne w) _ _).1 c').fn.2.symm⟩).trans_eq
              (by rw [one_mul])).1
        by_cases c' : m = j'
        · subst c'
          rw [if_neg c, if_pos rfl, zero_add]
          exact (l.cross h (fun a D => ∃ d, Ct cut D (a j) d ∧ Ct cut D (a m) d) m p0 (fun a D ⟨_, _, c⟩ => c.fn.1)
            fun w D => (f.many {()} (fun _ => cut (fn D (𝒮.ads w j))) (m := 1) (by simp) fun y ⟨d, c', c''⟩ => ⟨(), by simp,
              ((Ct_some _ _ _ _).1 c'').trans ((Ct_upd (l.ne hj hm c w) _ _).1 c').fn.2.symm⟩).trans_eq
              (by rw [one_mul])).1
        · have z := (l.cC (fun a D => ∃ d, Ct cut D (a j) d ∧ Ct cut D (a j') d) m fun w D v => by
            simp only [Ct_upd (l.ne hj hm c w), Ct_upd (l.ne hj' hm c' w)]).eq
          rw [C] at z
          rw [z, mul_assoc, pj_mul, pj_false fun b k => k.2 k.1]
          intro y; simp [c, c']
    rw [pj_supp (x := x) (q := fun _ => False) fun b hb => iff_false_intro fun ⟨d, c, c'⟩ => (pj_ne hb).1
      ⟨_, _, d, l.ne hj hj' lt.ne' _, c, c'⟩, pj_false fun _ => not_false] at k
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_range, hj, hj', if_true, LinearMap.zero_apply, norm_zero,
      zero_add] at k
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq ?_
    rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have e2 := (pj_le_range (n := 𝒮.q) (q := fun b : B1 W X Y => ∃ j' < 𝒮.q, ∃ j < j',
      ∃ d, Ct cut b.1.2 (𝒮.ads b.1.1 j) d ∧ Ct cut b.1.2 (𝒮.ads b.1.1 j') d) (fun b k => k) (prd 𝒮.V 𝒮.C 𝒮.q x)).trans
    (Finset.sum_le_sum fun j' hj' => (pj_le_range (fun b k => k) _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun j hj => e j' (mem_range.1 hj') j (mem_range.1 hj)))
  have e3 : ∀ n : ℕ, ∑ j ∈ range n, (j : ℝ) ≤ n ^ 2 / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; push_cast; nlinarith
  simp only [card_range, nsmul_eq_mul, ← Finset.sum_mul] at e2
  have k : ‖pj (fun b => Co cut b.1.2) (prd 𝒮.V 𝒮.C 𝒮.q x)‖ ≤ √((2 * κ ^ 2 + 1) * 𝒮.q * (i + 2 * 𝒮.q) * p) * ‖x‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity)]
    refine (pj_le_or' _ fun b hb ⟨z, z', d, ne, c, c'⟩ => ?_).trans ((add_le_add g (e2.trans
      (mul_le_mul_of_nonneg_right (e3 𝒮.q) (by positivity)))).trans_eq (by rw [Real.sq_sqrt (by positivity)]; ring))
    have u := fix (fun D => nfill D ≤ i ∧ ¬ Co cut D) x (fun b hb => ⟨(nfill_ers _ _ _).1.trans (s b (pj_ne hb).2),
      fun ⟨z, z', d, ne, c, c'⟩ => (pj_ne hb).1 ⟨z, z', d, ne, (Ct_ers.1 c).2, (Ct_ers.1 c').2⟩⟩) b hb
    by_cases o : ∃ j < 𝒮.q, 𝒮.ads b.1.1 j = z <;> by_cases o' : ∃ j < 𝒮.q, 𝒮.ads b.1.1 j = z'
    · obtain ⟨j, hj, rfl⟩ := o
      obtain ⟨j', hj', rfl⟩ := o'
      rcases lt_trichotomy j j' with t | t | t
      exacts [Or.inr ⟨j', hj', j, t, d, c, c'⟩, absurd (by rw [t]) ne, Or.inr ⟨j, hj, j', t, d, c', c⟩]
    · obtain ⟨j, hj, rfl⟩ := o
      exact Or.inl ⟨j, hj, u.1, z', d, Ct_ers.2 ⟨o', c'⟩, c⟩
    · obtain ⟨j, hj, rfl⟩ := o'
      exact Or.inl ⟨j, hj, u.1, z, d, Ct_ers.2 ⟨o, c⟩, c'⟩
    · exact absurd ⟨z, z', d, ne, Ct_ers.2 ⟨o, c⟩, Ct_ers.2 ⟨o', c'⟩⟩ u.2
  have k4 := (proj_bd (pj_proj fun b : B1 W X Y => Co cut b.1.2)).con (prd_bd 𝒮.V_bd a 𝒮.q) (pj (fun b => Co cut b.1.2) χ)
  rw [one_mul] at k4
  nth_rw 1 [show χ = pj (fun b => Co cut b.1.2) χ + x by rw [hx, pj_not]; simp]
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add k4 (k.trans (mul_le_mul_of_nonneg_left ((pj_proj _).le' χ) (Real.sqrt_nonneg _))))
omit h f in
/-- Leaving I. -/
theorem Lay.leave (d : Fin k → Dg) {L : S1 W X Y →ₗ[ℂ] S1 W X Y} {ε : ℝ}
    (mv : ∀ δ, Mv L (fun j b => Ct cut b.1.2 (𝒮.ads b.1.1 j) δ) 𝒮.q ε)
    (c : ∀ q : DB X Y → Prop, Commute (𝒮.PP fun a D => q (ers a 𝒮.q D)) L) :
    Bd ((1 - pj fun b => Sole (cfg cut d b.1.2)) * L * pj fun b => Sole (cfg cut d b.1.2))
      √(k * (3.02 * (𝒮.q * ε ^ 2) + 101 * (𝒮.q * ε ^ 2) ^ 2)) := (bd_sq (Real.sqrt_nonneg _)).2 fun v => by
  rw [Real.sq_sqrt (by positivity), ← pj_not]
  refine (pj_union (r := fun i (b : B1 W X Y) => ¬ ∃ x, ∀ x', Ct cut b.1.2 x' (d i) ↔ x' = x) (fun b k => not_forall.1 k)
    _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (mv (d i)).leave
      (O := fun b => ∃ z, Ct cut (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) z (d i))
      (O2 := fun b => ∃ z z', z ≠ z' ∧ Ct cut (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) z (d i) ∧ Ct cut (ers (𝒮.ads b.1.1) 𝒮.q b.1.2) z' (d i))
      (c fun D => (∃ z, Ct cut D z (d i)) ∧ ¬ ∃ z z', z ≠ z' ∧ Ct cut D z (d i) ∧ Ct cut D z' (d i))
      (c fun D => ¬ ∃ z, Ct cut D z (d i)) (fun b => ?_) fun b hb =>
        (pj_ne (q := fun b : B1 W X Y => Sole (cfg cut d b.1.2)) (x := v) hb).1 i).trans ?_)
  · simp only [Ct_ers]
    constructor
    · rintro ⟨x, e⟩
      by_cases o : ∃ j < 𝒮.q, 𝒮.ads b.1.1 j = x
      · exact Or.inr ⟨fun ⟨z, n, k⟩ => n ((e z).1 k ▸ o), o.imp fun j a => ⟨a.1, (e _).2 a.2⟩,
          fun j hj j' hj' a a' => l.inj _ j hj j' hj' (((e _).1 a).trans ((e _).1 a').symm)⟩
      · exact Or.inl ⟨⟨⟨x, o, (e x).2 rfl⟩, fun ⟨z, z', ne, a, a'⟩ => ne (((e _).1 a.2).trans ((e _).1 a'.2).symm)⟩,
          fun j hj a => o ⟨j, hj, (e _).1 a⟩⟩
    · rintro (⟨⟨⟨x, o⟩, n⟩, a⟩ | ⟨n, ⟨j, hj, a⟩, u⟩)
      · exact ⟨x, fun x' => ⟨fun k => by_contra fun ne => n ⟨x', x, ne, ⟨fun ⟨j, hj, e⟩ => a j hj (e ▸ k), k⟩, o⟩,
          fun e => e ▸ o.2⟩⟩
      · refine ⟨_, fun x' => ⟨fun k => ?_, fun e => e ▸ a⟩⟩
        obtain ⟨j', hj', rfl⟩ : ∃ j < 𝒮.q, 𝒮.ads b.1.1 j = x' := by_contra fun o => n ⟨x', o, k⟩
        rw [u j' hj' j hj k a]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pj_proj _).le v) (by positivity)
end Stage

end QueryEngine
