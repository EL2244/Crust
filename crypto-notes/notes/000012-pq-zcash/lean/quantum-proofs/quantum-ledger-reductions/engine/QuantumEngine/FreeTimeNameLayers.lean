import QuantumEngine.FreeTimeBudgets
/-! Free times with name layers. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
theorem Std.Hyp.F1F {σ : Sig} {M : Data σ} {𝒜 : LayerBudget.Lay σ.A σ.Pt σ.Val} {d qc : ℕ} (L : LayerBudget.Flags 𝒜 d) {rb g q Q : ℝ}
    (hr : 0 < qc + rb) (hg : 0 < g) [Nonempty σ.Rs] {S : Std M} {e cb p : ℝ} {cm : ℕ → ℝ} (s : (S.on L hr hg).Hyp e cm) {r n t lb : ℕ}
    (h : M.Hyp r n t lb) (hc : ∀ i, cm i ≤ cb) {c : ℕ → ℝ} (Λ : LayerBudget.Labels 𝒜 M.Lab c) (hl : Λ.lab = M.lab)
    {𝒵 : Finset σ.Pt} (B : L.Mean 𝒵 q qc Q) {cn : ℕ → ℝ} {cq : ℝ} (sp : Λ.Split L cn cq)
    (hq : q ≤ d * g ^ 2) (hz : ∀ z a, M.shows z a → z ∈ 𝒵)
    (hs : ∀ a, ((univ.filter fun z => M.shows z a).card : ℝ) ≤ rb) (ok0 : Finset σ.Val) (h0 : ∀ Z i, M.ok Z i ⊆ ok0)
    (p0 : 0 ≤ p) (hp : (ok0.card : ℝ) ≤ p * Fintype.card σ.Val) :
    (S.on L hr hg).ops.F1 𝒜.φ ≤ 1.03 * ((2 * d * g + √(qc + rb)) ^ 2 * e
      + cb * ((∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q))) := by
  have o := s.ok h
  have k := Λ.forksF L hr hg s.e0 B sp hq (fun z Z => M.ok Z (M.lvl z)) (fun _ _ => h.ok_ne _ _) (fun _ => ok0)
    (fun _ _ => h0 _ _) p0 (fun _ => hp) (fun β Z => M.Sel (M.fst β) Z) M.shows
    (fun a => le_trans (Nat.cast_le.2 (Finset.card_le_card (filter_subset_filter _ (subset_univ _)))) (hs a))
    (fun β Z b k k' => by
      have q := h.only _ _ _ k k'
      have := h.zero _ _ _ k _ q.1
      rwa [Data.coin, q.2] at this)
    (τ := fun β Z => S.τ Z (M.lvl β)) (w := fun β Z => (S.on L hr hg).ops.c Z (M.lvl β)) (cb := cb) (fun _ _ => s.τ0 _ _)
    (fun _ _ => o.c0 _ _) (fun _ _ => (s.cm _ _).trans (hc _)) ((s.cm0 0).le.trans (hc 0)) fun β Z => s.e _ _
  rw [mul_comm e] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by norm_num))
  rw [Ops.F1, ← Finset.sum_subset (subset_univ 𝒵) fun z _ n => Finset.sum_eq_zero fun Z _ => by
    rw [pj_false fun b k => n (hz _ _ k.1.2)]; simp, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [mul_left_comm, ← pj_mul, Module.End.mul_apply, LayerBudget.Labels.M, hl]
  exact mul_le_mul_of_nonneg_left ((Frames.ft_Pi _ (pj_proj _) _ _ _).trans_le (s.bounds h β Z _).2) (o.c0 _ _)

variable {W X Y Pt Val Pl : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [LinearOrder X]
namespace Wide
variable (𝒯 : Wide W X Y Pt Val)
theorem near_on {Lab : Type} [Fintype Lab] (t : ℕ) (lab : (Pt → Val) → DB X Y → Lab) {c : ℝ} {k' : ℕ}
    (h : ∀ g s, s.card ≤ k' → Near (fun l => (PD fun D => lab g D = l : S2 W X Y Pt Val →ₗ[ℂ] _)) (Call s) c)
    (v : S2 W X Y Pt Val) (hv : ∀ b, v b ≠ 0 → (𝒯.nad t b.1.1).card ≤ k') :
    ∑ l, ‖pj (fun b => lab b.2 b.1.2 = l) ((Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) v)
      - (Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) (pj (fun b => lab b.2 b.1.2 = l) v)‖ ^ 2
      ≤ (2 * c) ^ 2 * ‖v‖ ^ 2 := by
  rw [← pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) v, Finset.mul_sum,
    Finset.sum_congr rfl fun l _ => (pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) _).symm, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : ∀ l, ∀ u : S2 W X Y Pt Val, pj (fun b => (𝒯.nad t b.1.1, b.2) = j) (pj (fun b => lab b.2 b.1.2 = l) u)
      = PD (fun D => lab j.2 D = l) (pj (fun b => (𝒯.nad t b.1.1, b.2) = j) u) := fun l u => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, pj_mul, pj_mul]
    congr 1
    exact pj_congr fun b => and_comm.trans (and_congr_left fun e => by rw [← e])
  by_cases k : j.1.card ≤ k'
  · have n := (((h j.2 j.1 k).mul (Near.of_comm fun l => 𝒯.pj_N t fun _ D _ => lab j.2 D = l) (Call_uni _) (𝒯.N_uni t)).mul
      (h j.2 j.1 k) ((Call_uni _).mul (𝒯.N_uni t)) (Call_uni _)).2 (pj (fun b => (𝒯.nad t b.1.1, b.2) = j) v)
    rw [add_zero, ← two_mul] at n
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) n
    rw [map_sub, e, blk_ap, blk_ap, e]; rfl
  · simp only [map_sub, e, blk_ap, norm_eq_zero.1 (pj_zero (v := v) (q := fun b => (𝒯.nad t b.1.1, b.2) = j)
      fun b hb e => k (e ▸ hv b hb)), map_zero, sub_self, norm_zero]
    simp
theorem rep_on (t : ℕ) {j k' : ℕ} {v : S2 W X Y Pt Val} (h : ∀ b, v b ≠ 0 → nfill b.1.2 ≤ j)
    (hv : ∀ b, v b ≠ 0 → (𝒯.nad t b.1.1).card ≤ k') :
    (∀ b, (Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val) v b ≠ 0 → nfill b.1.2 ≤ j + (𝒯.nad t b.1.1).card) ∧
    ‖PD Rep ((Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) (PD (fun D => ¬ Rep D) v))‖
      ≤ 2 * √(2 * k' * (j + 2 * k') / Fintype.card Y) * ‖v‖ := by
  have kC : ∀ (s : Finset X) (u : S2 W X Y Pt Val), (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ∀ b, Call s u b ≠ 0 → nfill (off s b.1.2) ≤ j := fun s u k => pj_fix_iff.1 ((LinearMap.congr_fun (Call_comm (s := s)
    fun x hx => PD_Cx (q := fun D => nfill (off s D) ≤ j) fun D v => by rw [off_upd hx]).eq u).trans
      (congrArg (Call s) (pj_fix_iff.2 k)))
  have kN : ∀ (s : Finset X) (u : S2 W X Y Pt Val), (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ∀ b, 𝒯.N t u b ≠ 0 → nfill (off s b.1.2) ≤ j := fun s u k => pj_fix_iff.1 ((LinearMap.congr_fun
    (𝒯.pj_N t fun _ D _ => nfill (off s D) ≤ j).eq u).trans (congrArg (𝒯.N t) (pj_fix_iff.2 k)))
  constructor
  · intro b hb
    refine (nfill_off (𝒯.nad t b.1.1) _).2.trans (add_le_add (kC _ _ (kN _ _ (kC _
      (pj (fun b' => (𝒯.nad t b'.1.1, b'.2) = (𝒯.nad t b.1.1, b.2)) v)
      fun b hb => (nfill_off _ _).1.trans (h b (pj_ne hb).2))) b ?_) le_rfl)
    rwa [← 𝒯.blk_ap t (𝒯.nad t b.1.1, b.2), pj_ap, if_pos rfl]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = √(2 * k' * (j + 2 * k') / Fintype.card Y) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ Real.sqrt_nonneg _
  have gr : ∀ s : Finset X, s.card ≤ k' → ∀ u : S2 W X Y Pt Val, (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ‖PD Rep (Call s u)‖ ≤ ‖PD Rep u‖ + ε * ‖u‖ := fun s hs u k => by
    have a := rep_call hs (j := j) (v := PD (fun D => ¬ Rep D) u) fun b hb => ⟨k b (pj_ne hb).2, (pj_ne hb).1⟩
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k' * (j + 2 * k') / Fintype.card Y by positivity), ← hε, ← mul_pow,
      pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero] at a
    nth_rw 1 [show u = PD Rep u + PD (fun D => ¬ Rep D) u by rw [PD, PD, pj_not]; simp]
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (((pj_proj _).le' _).trans_eq (uni_eq (Call_uni s) _))
      (a.trans (mul_le_mul_of_nonneg_left ((pj_proj _).le' u) ε0)))
  rw [← hε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((pj_proj fun b : B2 W X Y Pt Val => ¬ Rep b.1.2).le' v) (by positivity))
  have h' : ∀ b, PD (fun D => ¬ Rep D) v b ≠ 0 → nfill b.1.2 ≤ j ∧ ¬ Rep b.1.2 := fun b hb => ⟨h b (pj_ne hb).2, (pj_ne hb).1⟩
  have hx : ∀ b, PD (fun D => ¬ Rep D) v b ≠ 0 → (𝒯.nad t b.1.1).card ≤ k' := fun b hb => hv b (pj_ne hb).2
  generalize PD (fun D => ¬ Rep D) v = x at h' hx
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    ← pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) x, Finset.mul_sum,
    ← pj_parts fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases k : i.1.card ≤ k'
  · rw [← Module.End.mul_apply (pj _), pj_comm, Module.End.mul_apply, blk_ap, ← mul_pow]
    have s0 : ∀ b, pj (fun b => (𝒯.nad t b.1.1, b.2) = i) x b ≠ 0 → nfill b.1.2 ≤ j ∧ ¬ Rep b.1.2 :=
      fun b hb => h' b (pj_ne hb).2
    generalize pj (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2) = i) x = y at s0
    have s1 := fun b hb => (nfill_off i.1 _).1.trans (s0 b hb).1
    have a := gr _ k y s1
    have b := gr _ k _ (kN _ _ (kC _ y s1))
    rw [pj_zero (v := y) fun b hb => (s0 b hb).2] at a
    rw [show PD Rep (𝒯.N t (Call i.1 y)) = 𝒯.N t (PD Rep (Call i.1 y)) from
      LinearMap.congr_fun (𝒯.pj_N t fun _ D _ => Rep D).eq _, uni_eq (𝒯.N_uni t), uni_eq (𝒯.N_uni t),
      uni_eq (Call_uni _)] at b
    exact pow_le_pow_left₀ (norm_nonneg _) (b.trans (by linarith)) 2
  · rw [← Module.End.mul_apply (pj _), pj_comm, Module.End.mul_apply, blk_ap, norm_eq_zero.1 (pj_zero (v := x)
      (q := fun b => (𝒯.nad t b.1.1, b.2) = i) fun b hb e => k (e ▸ hx b hb))]
    simp
variable {𝒯} {d : ℕ} (f : 𝒯.Fl d)
/-- The name layer of step t has width k under an unset flag and wd t under a set one. -/
def Fl.Names (k : ℕ) (wd : ℕ → ℕ) : Prop := ∀ t w, (𝒯.nad t w).card ≤ if f.cl t w = none then k else wd t
/-- The same for the coin layers, on 𝒵. -/
structure Fl.Coins (𝒵 : Finset Pt) (k : ℕ) (wd : ℕ → ℕ) (qc : ℕ) : Prop where
  use : ∀ z ∈ 𝒵, ∀ t w s, f.cl t w = some s → (z ∈ 𝒯.asks t w ↔ z ∈ s)
  wide : ∀ t w, (𝒵 ∩ 𝒯.asks t w).card ≤ if f.cl t w = none then k else wd t
  few : ∀ H g w, 𝒯.real H g w ≠ 0 → (𝒵.filter fun z => ∃ t < 𝒯.q, ∃ s, f.cl t w = some s ∧ z ∈ s).card ≤ qc
variable {f} {k : ℕ} {wd : ℕ → ℕ}
theorem Fl.Coins.mean {𝒵 : Finset Pt} {qc : ℕ} (h : f.Coins 𝒵 k wd qc) :
    f.flags.Mean 𝒵 (d * k) qc (d * k + ∑ t ∈ range 𝒯.q, wd t) :=
  f.flags.mean_of (fun z hz t a => h.use z hz t a.1) (fun t a => by convert h.wide t a.1 <;> rfl) fun b hb => by
    obtain ⟨H, n⟩ := 𝒯.comp_supp hb
    convert h.few H _ _ n <;> rfl
theorem Fl.Names.rep (h : f.Names k wd) : ‖pj (fun b => Rep b.1.2) 𝒯.comp.φ‖ ^ 2
    ≤ 16 * (∑ t ∈ range 𝒯.q, √(wd t) + d * √k) ^ 2 * (d * k + ∑ t ∈ range 𝒯.q, wd t : ℕ) / Fintype.card Y := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * k + ∑ t ∈ range 𝒯.q, wd t := ⟨_, rfl⟩
  let fl : ℕ → W → ℕ := fun t w => ∑ i ∈ range t, if f.cl i w = none then k else wd i
  have fc : ∀ t w w', (∀ i ∈ range t, f.cl i w = f.cl i w') → fl t w = fl t w' := fun t w w' e =>
    sum_congr rfl fun i hi => by rw [e i hi]
  have keep : ∀ (m : DB X Y → (Pt → Val) → Matrix W W ℂ) (p : B2 W X Y Pt Val → Prop) (x : S2 W X Y Pt Val),
      (∀ D g w w', m D g w w' ≠ 0 → (p ((w, D), g) ↔ p ((w', D), g))) → (∀ b, x b ≠ 0 → p b) → ∀ b, onW m x b ≠ 0 → p b :=
    fun m p x c s => pj_fix_iff.1 ((LinearMap.congr_fun (pj_onW c).eq x).trans (congrArg _ (pj_fix_iff.2 s)))
  refine (f.flags.bad_free (fun b => Rep b.1.2) (fun t b => nfill b.1.2 ≤ fl t b.1.1)
    (fun t => √(wd t) * (2 * √(4 * Q / Fintype.card Y))) (aq := √k * (2 * √(4 * Q / Fintype.card Y)))
    (fun _ => by positivity) (by positivity) (fun b hb => ?_) (fun t ht x s => ?_) fun t ht c x s => ?_).trans_eq ?_
  · have := pj_fix_iff.1 (𝒯.rep_ind 0).2.1 b hb
    refine ⟨this, fun ⟨x, _, _, a, _⟩ => ?_⟩
    simp only [tot, range_zero, sum_empty, nfill, Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at this
    exact this (mem_univ x) a
  · rw [comp_U, comp_O]
    have s1 := keep (fun _ g => 𝒯.o t g) (fun b => nfill b.1.2 ≤ fl t b.1.1) x (fun D g w w' ne => by
      simp only [fc _ w w' fun i hi => f.ko i t (mem_range.1 hi).le ht g w w' ne]) s
    refine keep (fun _ _ => 𝒯.v (t + 1)) (fun b => nfill b.1.2 ≤ fl (t + 1) b.1.1) _ (fun D g w w' ne => by
      simp only [fc _ w w' fun i hi => f.kv i t (Nat.lt_succ_iff.1 (mem_range.1 hi)) ht w w' ne])
      fun b hb => ?_
    have c := pjW_Call (X := X) (Y := Y) (fun w (_ : Pt → Val) => fl t w = fl t b.1.1) univ
    have c2 := (c.mul_right (show Commute _ (𝒯.N t) from pj_onW fun D g w w' ne => by
      simp only [fc _ w w' fun i hi => f.kn i t (mem_range.1 hi).le ht D w w' ne])).mul_right c
    refine ((𝒯.rep_on t (v := pj (fun b' => fl t b'.1.1 = fl t b.1.1) (𝒯.O t x)) (fun b' k => (s1 b' (pj_ne k).2).trans_eq
      (pj_ne k).1) fun b' _ => 𝒯.wide t _).1 b ?_).trans ?_
    · rwa [← Module.End.mul_apply, ← c2.eq, Module.End.mul_apply, pj_ap, if_pos rfl]
    · simp only [fl, sum_range_succ]; exact add_le_add le_rfl (h t _)
  · by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨u, hu⟩ : ∃ u, u = if c then k else wd t := ⟨_, rfl⟩
    have s0 : ∀ b, x b ≠ 0 → (nfill b.1.2 + u ≤ Q ∧ ¬ Rep b.1.2) ∧ (f.cl t b.1.1 = none ↔ c) := fun b hb => by
      obtain ⟨a1, a2, a3, a4⟩ := s b hb
      refine ⟨⟨(add_le_add a1 le_rfl).trans (le_trans (le_of_eq ?_) (show fl (t + 1) b.1.1 ≤ Q from ?_)), a2⟩, a4⟩
      · simp only [fl, sum_range_succ, hu]; congr 1; exact if_congr a4.symm rfl rfl
      · simp only [fl, sum_ite, sum_const, smul_eq_mul, hQ]
        exact add_le_add (Nat.mul_le_mul_right k (by convert a3 <;> rfl)) (sum_le_sum_of_subset
          ((filter_subset _ _).trans (range_subset_range.2 ht)))
    obtain ⟨b0, n0⟩ : ∃ b, x b ≠ 0 := by by_contra n; push Not at n; exact x0 (by ext b; exact n b)
    have uQ : u ≤ Q := le_trans (Nat.le_add_left _ _) (s0 b0 n0).1.1
    have s1 := keep (fun _ g => 𝒯.o t g) _ x (fun D g w w' ne => by simp only [f.ko t t le_rfl ht g w w' ne]) s0
    have r := (𝒯.rep_on t (v := 𝒯.O t x) (j := Q - u) (k' := u) (fun b hb => Nat.le_sub_of_add_le (s1 b hb).1.1)
      fun b hb => (h t _).trans_eq (hu ▸ if_congr (s1 b hb).2 rfl rfl)).2
    rw [show PD (fun D => ¬ Rep D) (𝒯.O t x) = 𝒯.O t x from pj_fix_iff.2 fun b hb => (s1 b hb).1.2, uni_eq (𝒯.O_uni t)] at r
    rw [comp_U, comp_O, Module.End.mul_apply, V, Two.pjD fun D _ => Rep D, show ‖onW _ _‖ ^ 2 = _ from (𝒯.V_uni _).norm _,
      ← mul_pow, show (if c then √k * _ else √(wd t) * _) = √u * (2 * √(4 * Q / Fintype.card Y)) by rw [hu]; split_ifs <;> rfl]
    refine pow_le_pow_left₀ (norm_nonneg _) (r.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) 2
    have b : (((Q - u : ℕ) : ℝ) + 2 * u) ≤ 2 * Q := by exact_mod_cast (by omega : Q - u + 2 * u ≤ 2 * Q)
    rw [mul_left_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((show _ ≤ 2 * u * (2 * Q) / (Fintype.card Y : ℝ) by
      gcongr).trans_eq (by ring))) two_pos.le
  · rw [← sum_mul, ← mul_assoc (d : ℝ), ← add_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hQ,
      show 𝒯.comp.q = 𝒯.q from rfl]; ring
theorem Fl.Names.record (hn : f.Names k wd) (pl : X → Pl) (log : W → DB X Y) {n : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ n) (tr : 𝒯.True' log) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * n + 16 * (∑ t ∈ range 𝒯.q, √(wd t) + d * √k) ^ 2
      * (d * k + ∑ t ∈ range 𝒯.q, wd t : ℕ)) / Fintype.card Y := by
  rw [add_div]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add (𝒯.logged log hk fun b hb x ne => by
    obtain ⟨H, e, n⟩ := 𝒯.pure_supp hb
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
    rw [e, hy, ← tr H _ _ n x y hy]) hn.rep)
  by_contra c
  push Not at c
  refine h fun x y e => ?_
  have e' : b.1.2 x = some y := (c.1 x (by simp [e])).trans e
  rw [lk, ← Finset.min_singleton]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun a => ?_, fun a => by rw [a]; exact ⟨rfl, e'⟩⟩
  by_contra ne
  exact c.2 ⟨x', x, ne, by simp [a.2], a.2.trans e'.symm⟩

end Wide

variable {Lab : Type} [Fintype Lab] {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ) {𝒯 : Wide W X Y Pt Val}
theorem Reading.call1 (z : Pt) (k : ℕ) (g : Pt → Val) (s : Finset X) (hs : s.card ≤ k) :
    Near (fun l => (PD fun D => (R.rd z g).eval (lk pl D) = l : S2 W X Y Pt Val →ₗ[ℂ] _)) (Call s)
      (k * (2 * √(Γ / Fintype.card Y))) :=
  Near.mono (c := s.card * (2 * √(Γ / Fintype.card Y))) (by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact (Near.of_comm fun l => Commute.one_right _).mono (by simp)
    | insert x s hx ih =>
      rw [show (Call (insert x s) : S2 W X Y Pt Val →ₗ[ℂ] _) = Cx x * Call s from
        Finset.noncommProd_insert_of_notMem _ _ _ _ hx, card_insert_of_notMem hx]
      exact ((near_sw (ℓ := at' fun _ => x) (lab := fun b : B2 W X Y Pt Val => (R.rd z g).eval (lk pl b.1.2)) (Γ := Γ)
        (fun b => by
          have := (Tr.few pl b.1.2 x (R.rd z g)).trans (R.few _ _ _ _)
          exact_mod_cast this) (Nat.cast_nonneg _)).mul ih (sw_uni _) (Call_uni s)).mono (le_of_eq (by push_cast; ring)))
    (by gcongr)
/-- A reading moves by 4j√(Γ/N), or by √(40Λj/N) if it lists its answers, j the width that the flag sets. -/
theorem Reading.split {d k : ℕ} {wd : ℕ → ℕ} {f : 𝒯.Fl d} (h : f.Names k wd) :
    ∃ (c : ℕ → ℝ) (Λ : LayerBudget.Labels 𝒯.comp Lab c), Λ.lab = R.val ∧
      Λ.Split f.flags (fun t => 2 * (wd t * (2 * √(Γ / Fintype.card Y)))) (2 * (k * (2 * √(Γ / Fintype.card Y)))) ∧
      ∀ lam L, R.Lists lam L →
        Λ.Split f.flags (fun t => 2 * √(10 * L * wd t / Fintype.card Y)) (2 * √(10 * L * k / Fintype.card Y)) := by
  obtain ⟨c, Λ, e, -⟩ := Reading.Res.labels (R := R) (𝒯 := 𝒯) (Or.inl le_rfl)
  have mk : ∀ cf : ℕ → ℝ, (∀ j, 0 ≤ cf j) → (∀ z j g s, s.card ≤ j → Near (fun l => (PD fun D =>
      (R.rd z g).eval (lk pl D) = l : S2 W X Y Pt Val →ₗ[ℂ] _)) (Call s) (cf j)) →
      Λ.Split f.flags (fun t => 2 * cf (wd t)) (2 * cf k) := fun cf c0 n => by
    have on : ∀ t z j (v : S2 W X Y Pt Val), (∀ b, v b ≠ 0 → (𝒯.nad t b.1.1).card ≤ j) →
        ∑ l, ‖Λ.M z l (𝒯.comp.U (t + 1) v) - 𝒯.comp.U (t + 1) (Λ.M z l v)‖ ^ 2 ≤ (2 * cf j) ^ 2 * ‖v‖ ^ 2 :=
      fun t z j v hv => le_trans (le_of_eq (sum_congr rfl fun l _ => by
        refine Eq.trans ?_ ((𝒯.V_uni (t + 1)).norm _)
        rw [LayerBudget.Labels.M, e, Wide.comp_U, Module.End.mul_apply, Module.End.mul_apply (𝒯.V _), map_sub, Wide.V,
          ← Two.pjD fun D g => (R.rd z g).eval (lk pl D) = l]
        rfl)) (𝒯.near_on t (fun g D => (R.rd z g).eval (lk pl D)) (n z j) v hv)
    exact ⟨fun t => mul_nonneg two_pos.le (c0 _), mul_nonneg two_pos.le (c0 _),
      fun t _ z v s => on t z _ v fun b hb => (h t _).trans_eq (if_neg (s b hb)),
      fun t _ z v s => on t z _ v fun b hb => (h t _).trans_eq (if_pos (s b hb))⟩
  exact ⟨c, Λ, e, mk (fun j => j * (2 * √(Γ / Fintype.card Y))) (fun _ => by positivity) R.call1, fun lam L l =>
    mk (fun j => √(10 * L * j / Fintype.card Y)) (fun _ => Real.sqrt_nonneg _) fun z j g s hs =>
      tree_near l.pos hs (l.lists z g) (l.wt z g) (l.few z g)⟩
theorem kappaF {d qc kc kn : ℕ} {wc wn : ℕ → ℕ} {f : 𝒯.Fl d} (hn : f.Names kn wn) {rb ϵ k g p cq : ℝ} {c cn : ℕ → ℝ}
    (Λ : LayerBudget.Labels 𝒯.comp Lab c) (e : Λ.lab = R.val) (sp : Λ.Split f.flags cn cq)
    (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : f.Coins 𝒵 kc wc qc)
    (hq : d * kc ≤ d * g ^ 2) (shows : Pt → W → Prop) (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √((∑ t ∈ range 𝒯.q, cn t + d * cq) ^ 2
        * (min 1 (2 * √p + p) * (d * kc + ∑ t ∈ range 𝒯.q, wc t)))) ^ 2
        + (2 * k + 16 * (∑ t ∈ range 𝒯.q, √(wn t) + d * √kn) ^ 2 * (d * kn + ∑ t ∈ range 𝒯.q, wn t : ℕ)) / Fintype.card Y := by
  have a := Λ.badF f.flags hr hg hϵ B.mean sp hq (fun z a => shows z a.1) (fun a => by convert hshow a.1) ok0 ne p0 hp
    Bad sub hB
  rw [e] at a
  rw [sub_le_iff_le_add', ← 𝒯.comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl ((pj_le_or (fun b h => h) _).trans
    (add_le_add a (hn.record pl log hk tr))))
  by_contra c
  push Not at c
  exact c.1 h c.2.2 (RB b h c.2.2 c.2.1)

end QueryEngine
