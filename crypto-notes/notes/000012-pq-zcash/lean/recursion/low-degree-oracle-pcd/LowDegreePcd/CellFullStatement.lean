import LowDegreePcd.CellEventBounds
import LowDegreePcd.RunTools
/-! The compiler with cells: event P and the full statement. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N Non : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype W]

lemma PRun.sumM_le' (R : PRun F Φ Y) {ι : Type*} [Fintype ι] (n B : ℕ) (C : ι → (Φ →ₗ[F] Y) → Prop)
    (G : (Φ →ₗ[F] Y) → Prop) (hG : ∀ i f, C i f → G f)
    (hB : ∀ f, (univ.filter fun i => C i f).card ≤ B) : ∑ i, R.M n (C i) ≤ B * R.M n G := by
  simp only [PRun.M_eq]
  rw [← sum_div, sum_comm, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun f _ => ?_) (by positivity)
  split_ifs with c
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (R.wt_nonneg n f)
    exact_mod_cast (by convert hB f)
  · rw [sum_eq_zero fun i _ => if_neg fun x => c (hG i f x), mul_zero]

namespace LRun
variable {Lc : Locator F Φ W Pt} (R : LRun Y Lc) (hd : W → W) (X : ℕ → (Φ →ₗ[F] Y) → W → Finset Pt)
def Uq (i : ℕ) (f : Φ →ₗ[F] Y) : Submodule F Φ := R.S i f ⊔ Submodule.span F (Lc.e ''
  {x | ∃ j < i, ¬ (R.prog j f).isSome ∧ R.Open hd (j+1) f (hd x)})
def FrB (i : ℕ) (f : Φ →ₗ[F] Y) : Prop := ∀ k < i, R.FrAt hd X k f
/-- the cells that a simulation starting at step i+1 must miss -/
def Cov (i : ℕ) (f : Φ →ₗ[F] Y) (c : W) : Prop := R.Open hd i f c ∨
  ∃ j < i, ¬ (R.prog j f).isSome ∧ ∃ a, R.NewO hd j f a ∧ ∃ x ∈ Lc.R' (X j f a), hd x = c
variable {R hd X}
lemma state_congr {R' : LRun Y Lc} {X' k f g} (hQ : ∀ i ≤ k, R'.Q i g = R.Q i f)
    (hp : ∀ i < k, R'.prog i g = R.prog i f) (hX : ∀ j < k, ¬ (R.prog j f).isSome → X' j g = X j f) :
    (∀ c, R.Cov hd X k f c → R'.Cov hd X' k g c) ∧
    (R'.prog k g = R.prog k f → R'.pt k g = R.pt k f → R.FrAt hd X k f → R'.FrAt hd X' k g) := by
  have o : ∀ i ≤ k, R'.Open hd i g = R.Open hd i f := fun i hi => by
    funext a; simp only [Open, loc, hQ i hi]
  constructor
  · rintro c (h | ⟨j, hj, s, a, nw, h⟩)
    · exact .inl (o k le_rfl ▸ h)
    · exact .inr ⟨j, hj, hp j hj ▸ s, a, by unfold NewO; rw [o _ hj, o _ hj.le]; exact nw, hX j hj s ▸ h⟩
  · intro e1 e2 h s
    rw [e1] at s
    refine ⟨by unfold loc; rw [e2, hQ k le_rfl]; exact (h s).1, fun j hj s' => ?_⟩
    rw [hp j hj] at s'
    unfold NewO
    rw [e2, o _ hj, o _ hj.le, hX j hj s']
    exact (h s).2 j hj s'
lemma Uq_mono (f) {i j} (h : i ≤ j) : R.Uq hd i f ≤ R.Uq hd j f :=
  sup_le_sup (R.mono' f h) (Submodule.span_mono (Set.image_mono fun _ ⟨k, a, b⟩ => ⟨k, by omega, b⟩))
lemma Uq_meas {i f g} (b : Agree (R.S i f) f g) : R.Uq hd i g = R.Uq hd i f := by
  unfold Uq
  rw [R.meas0 i f g b]
  congr 3
  ext x
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have b0 := b.mono (R.mono' f hj.le)
  rw [R.prog_meas j f g b0, (open_meas b0).1]
lemma st_meas (mX : ∀ j f g, Agree (R.Ss hd j f) f g → X j g = X j f) {k f g} (b : Agree (R.Uq hd k f) f g) :
    (∀ c, R.Cov hd X k f c → R.Cov hd X k g c) ∧ (R.FrAt hd X k f → R.FrAt hd X k g) := by
  have b0 : Agree (R.S k f) f g := b.mono le_sup_left
  have := state_congr (R := R) (R' := R) (hd := hd) (X := X) (X' := X) (k := k) (f := f) (g := g)
    (fun i hi => Q_meas0 (b0.mono (R.mono' f hi))) (fun i hi => R.prog_meas i f g (b0.mono (R.mono' f hi.le)))
    fun j hj s => mX j f g (b.mono (sup_le_sup (R.mono' f hj.le) (Submodule.span_mono (Set.image_mono
      fun x o => ⟨j, hj, s, Open.mono o (Nat.le_succ j)⟩))))
  exact ⟨this.1, this.2 (R.prog_meas k f g b0) (R.pt_meas k f g b0)⟩
lemma FrAt.missU {k f} (h : R.FrAt hd X k f) (s : (R.prog k f).isSome) : R.pφ k f ∉ R.Uq hd k f := by
  rw [(R.pt_eq k f s).1]
  refine miss (h s).1 _ ?_ le_rfl
  exact fun ⟨j, hj, s', o⟩ => ((h s).2 j hj s').1 o
lemma FrB_meas (mX : ∀ j f g, Agree (R.Ss hd j f) f g → X j g = X j f) {k f g} (b : Agree (R.Uq hd k f) f g)
    (h : R.FrB hd X (k+1) f) : R.FrB hd X (k+1) g :=
  fun i hi => (st_meas mX (b.mono (Uq_mono f (by omega)))).2 (h i hi)
lemma tele (mX : ∀ j f g, Agree (R.Ss hd j f) f g → X j g = X j f) {k m} (h : k ≤ m) (A : (Φ →ₗ[F] Y) → Prop)
    (mA : ∀ f g, A f → Agree (R.Uq hd k f) f g → A g) :
    ∑ i ∈ Ico k m, R.M i (fun f => (R.FrB hd X i f ∧ A f) ∧ ¬ R.FrAt hd X i f) +
      R.M m (fun f => R.FrB hd X m f ∧ A f) = R.M k (fun f => R.FrB hd X k f ∧ A f) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [sum_Ico_succ_top h, ← ih, R.M_step m _ (R.Uq hd m) (fun f g a b =>
      ⟨⟨FrB_meas mX b a.1, mA f g a.2 (b.mono (Uq_mono f h))⟩, Uq_meas (b.mono le_sup_left)⟩)
      (fun _ _ => le_sup_left) (fun f a s _ => (a.1 m (by omega)).missU s),
      R.M_split m (fun f => R.FrB hd X m f ∧ A f) (R.FrAt hd X m), add_assoc, add_comm (R.M m _)]
    congr 3
    funext f
    refine propext ⟨fun a => ⟨⟨fun k hk => a.1 k (by omega), a.2⟩, a.1 m (by omega)⟩, fun a => ⟨fun k hk => ?_, a.1.2⟩⟩
    rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
    · exact a.2
    · exact a.1.1 k hk
lemma cov_card (hB : R.T ≤ Lc.B) (ux : ℕ) (hB' : ux ≤ Lc.B') (hX : ∀ j f a, (X j f a).card ≤ ux) (f) {i}
    (hi : i ≤ R.n) : (univ.filter (R.Cov hd X i f)).card ≤ R.T * (1 + ux) := by
  have oc := open_card (hd := hd) hB f hi
  refine le_trans (card_le_card (t := univ.filter (R.Open hd i f) ∪ (univ.filter (R.Open hd i f)).biUnion fun a =>
    (Lc.R' (X (if h : ∃ j, R.NewO hd j f a then h.choose else 0) f a)).image hd) fun c hc => ?_)
    ((card_union_le _ _).trans ?_)
  · rcases (mem_filter.1 hc).2 with h | ⟨j, hj, _, a, nw, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, nw.1.mono hj⟩, mem_image.2 ?_⟩)
      have ex : ∃ j, R.NewO hd j f a := ⟨j, nw⟩
      rw [dif_pos ex, time_uniq (A := fun j => R.Open hd j f a) (fun _ _ l o => o.mono l) ex.choose_spec nw]
      exact h
  · rw [mul_add, mul_one]
    refine add_le_add oc (card_biUnion_le.trans ((sum_le_card_nsmul _ _ ux fun a _ => card_image_le.trans
      ((Lc.R'_card _ ((hX _ _ _).trans hB')).trans (hX _ _ _))).trans (Nat.mul_le_mul_right _ oc)))
end LRun

/-- Adversary with the simulator. om j is the nonce coin of a call whose Programs start at step j+1;
all other coins are fixed. A call programs consecutive steps at distinct points; each cell holds the
call's nonce or the digest of an earlier point of the call. -/
structure SimRunNonce (Y Non : Type*) [AddCommGroup Y] [Module F Y] [Fintype Y] (Lc : Locator F Φ W Pt)
    (hd : W → W) (h : W → Y → Dig) where
  n : ℕ
  T : ℕ
  nS : ℕ
  R : (Fin n → Non) → LRun Y Lc
  R_n : ∀ om, (R om).n = n
  R_T : ∀ om, (R om).T = T
  start : (Fin n → Non) → Fin n → (Φ →ₗ[F] Y) → Prop
  start_meas : ∀ om j f g, start om j f → Agree ((R om).S j f) f g → start om j g
  start_card : ∀ om f, (univ.filter fun j => start om j f).card ≤ nS
  late_Q : ∀ om j v i, i ≤ j.1 → (R (Function.update om j v)).Q i = (R om).Q i
  late_prog : ∀ om j v i, i < j.1 → (R (Function.update om j v)).prog i = (R om).prog i
  late_pt : ∀ om j v i, i < j.1 → (R (Function.update om j v)).pt i = (R om).pt i
  late_start : ∀ om j v, start (Function.update om j v) j = start om j
  hasN : W → Prop
  sv : W → Dig
  nn : Non → Dig
  pred : (Fin n → Non) → Fin n → (Φ →ₗ[F] Y) → W → ℕ
  pred_meas : ∀ om (j : Fin n) f g, Agree ((R om).S j f) f g → pred om j g = pred om j f
  call : ∀ om i f, i < n → ((R om).prog i f).isSome → ∃ j : Fin n, j.1 ≤ i ∧ start om j f ∧
    (∀ k, j.1 ≤ k → k < i → ((R om).prog k f).isSome ∧ (R om).pt k f ≠ (R om).pt i f) ∧
    (hasN (hd ((R om).pt i f)) → nn (om j) = sv (hd ((R om).pt i f))) ∧
    (¬ hasN (hd ((R om).pt i f)) → ∃ k, pred om j f (hd ((R om).pt i f)) = k ∧ j.1 ≤ k ∧ k < i ∧
      h ((R om).pt k f) (f (Lc.e ((R om).pt k f))) = sv (hd ((R om).pt i f)))

namespace SimRunNonce
variable {Lc : Locator F Φ W Pt} {hd : W → W} {h : W → Y → Dig} (Q : SimRunNonce Y Non Lc hd h)
  [Fintype Non] [Nonempty Non]
def Pr (A : (Fin Q.n → Non) → (Φ →ₗ[F] Y) → Prop) : ℝ :=
  (∑ om, (Q.R om).M Q.n (A om)) / Fintype.card (Fin Q.n → Non)

lemma Pr_mono {A B : (Fin Q.n → Non) → (Φ →ₗ[F] Y) → Prop} (h : ∀ om f, A om f → B om f) : Q.Pr A ≤ Q.Pr B :=
  div_le_div_of_nonneg_right (sum_le_sum fun om _ => (Q.R om).M_mono (h om)) (by positivity)

theorem P_le (ux : ℕ) (hB : Q.T ≤ Lc.B) (hB' : ux ≤ Lc.B') (η : ℝ) (h0 : 0 ≤ η)
    (hN : ∀ s, P (fun v => Q.nn v = s) ≤ η) (hν : ∀ om, (Q.R om).NuFresh Lc.e h η)
    (X : (Fin Q.n → Non) → ℕ → (Φ →ₗ[F] Y) → W → Finset Pt) (hX : ∀ om j f a, (X om j f a).card ≤ ux)
    (mX : ∀ om j f g, Agree ((Q.R om).Ss hd j f) f g → X om j g = X om j f)
    (lX : ∀ om om' i, (Q.R om').Q i = (Q.R om).Q i → X om' i = X om i) :
    Q.Pr (fun om f => ¬ (Q.R om).Fr hd (X om) f) ≤ η * (Q.nS * (Q.T * (1 + ux)) : ℕ) := by
  let Cc : Fin Q.n → W × Fin Q.n → (Fin Q.n → Non) → (Φ →ₗ[F] Y) → Prop := fun j i om f =>
    (Q.start om j f ∧ (Q.R om).Cov hd (X om) j f i.1) ∧ (i.2 : ℕ) = if Q.hasN i.1 then j.1 else Q.pred om j f i.1
  have Cm : ∀ j i om f g, Cc j i om f → Agree ((Q.R om).Uq hd j f) f g → Cc j i om g := by
    intro j i om f g a b
    have b0 : Agree ((Q.R om).S j f) f g := b.mono le_sup_left
    simp only [Cc, Q.pred_meas om _ f g b0]
    exact ⟨⟨Q.start_meas _ _ _ _ a.1.1 b0, (LRun.st_meas (mX om) b).1 _ a.1.2⟩, a.2⟩
  let H : Fin Q.n × W × Fin Q.n → (Fin Q.n → Non) → (Φ →ₗ[F] Y) → Prop := fun i om f => Cc i.1 i.2 om f ∧
    if Q.hasN i.2.1 then Q.nn (om i.1) = Q.sv i.2.1 else (i.1.1 ≤ i.2.2.1 ∧ ((Q.R om).prog i.2.2 f).isSome) ∧
      h ((Q.R om).pt i.2.2 f) (f (Lc.e ((Q.R om).pt i.2.2 f))) = Q.sv i.2.1
  let s : Fin Q.n × W × Fin Q.n → ℕ := fun i => if Q.hasN i.2.1 then i.1.1 else i.2.2.1 + 1
  have Hm : ∀ i om f g, H i om f → Agree ((Q.R om).Uq hd (s i) f) f g → H i om g := by
    rintro ⟨j, x, k⟩ om f g a b
    by_cases c : Q.hasN x
    · simp only [H, s, c, if_true] at a b ⊢
      exact ⟨Cm _ _ _ f g a.1 b, a.2⟩
    · simp only [H, s, c, if_false] at a b ⊢
      have b1 : Agree ((Q.R om).S (k+1) f) f g := b.mono le_sup_left
      have b0 := b1.mono ((Q.R om).mono k f)
      rw [(Q.R om).prog_meas k f g b0, (Q.R om).pt_meas k f g b0, ← b1 _ (by
        rw [PRun.span_eq a.2.1.2, ((Q.R om).pt_eq k f a.2.1.2).1]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
      exact ⟨Cm _ _ _ f g a.1 (b.mono (LRun.Uq_mono f (by have := a.2.1.1; omega))), a.2⟩
  have red : ∀ om f i, i < Q.n → ¬ (Q.R om).FrAt hd (X om) i f → ∃ t, s t ≤ i ∧ H t om f := by
    intro om f i hi bad
    have sp : ((Q.R om).prog i f).isSome := by by_contra c; exact bad fun s => absurd s c
    obtain ⟨j, ji, st, cl, c1, c2⟩ := Q.call om i f hi sp
    have cov : (Q.R om).Cov hd (X om) j f (hd ((Q.R om).pt i f)) := by
      by_contra nc
      refine bad fun _ => ⟨?_, fun k hk q => ?_⟩
      · have : ∀ k, j.1 ≤ k → k ≤ i → (Q.R om).pt i f ∉ (Q.R om).loc k f := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact fun _ l => nc (.inl ⟨_, l, rfl⟩)
          | succ k hk ih =>
            intro ki
            rw [LRun.loc_prog (cl k hk ki).1, mem_insert, not_or]
            exact ⟨(cl k hk ki).2.symm, ih (by omega)⟩
        exact this i ji le_rfl
      · have kj : k < j.1 := by by_contra c; exact q (cl k (by omega) hk).1
        exact ⟨fun o => nc (.inl (o.mono kj)), fun a nw m => nc (.inr ⟨k, kj, q, a, nw, _, m, rfl⟩)⟩
    by_cases c : Q.hasN (hd ((Q.R om).pt i f))
    · exact ⟨(j, _, j), by simp only [s, c, if_true]; exact ji, ⟨⟨st, cov⟩, by simp [c]⟩, by simp [c, c1 c]⟩
    · obtain ⟨k, e1, a1, a2, a3⟩ := c2 c
      refine ⟨(j, _, ⟨k, by omega⟩), by simp only [s, c, if_false]; exact a2, ⟨⟨st, cov⟩, by simp [c, e1]⟩, ?_⟩
      simp only [c, if_false]
      exact ⟨⟨a1, (cl k a1 a2).1⟩, a3⟩
  have sn : ∀ t, s t ≤ Q.n := fun t => by
    simp only [s]; split_ifs
    · exact t.1.2.le
    · exact t.2.2.2
  have per : ∀ om, (Q.R om).M Q.n (fun f => ¬ (Q.R om).Fr hd (X om) f) ≤
      ∑ t, (Q.R om).M (s t) (fun f => (Q.R om).FrB hd (X om) (s t) f ∧ H t om f) := by
    intro om
    have t0 := LRun.tele (mX om) (Nat.zero_le Q.n) (fun _ => True) (fun _ _ _ _ => trivial)
    have t1 := (Q.R om).M_split Q.n (fun _ => True) ((Q.R om).FrB hd (X om) Q.n)
    have t2 : (Q.R om).M 0 (fun f => (Q.R om).FrB hd (X om) 0 f ∧ True) = 1 := by
      rw [← (Q.R om).total 0]; congr 1; funext f; simp [LRun.FrB]
    have e0 : (Q.R om).Fr hd (X om) = (Q.R om).FrB hd (X om) Q.n := by
      funext f; unfold LRun.Fr LRun.FrB; rw [Q.R_n]
    rw [(Q.R om).total] at t1
    simp only [true_and, and_true] at t0 t1 t2
    rw [e0]
    calc _ = ∑ i ∈ Ico 0 Q.n, (Q.R om).M i (fun f => (Q.R om).FrB hd (X om) i f ∧
          ¬ (Q.R om).FrAt hd (X om) i f) := by linarith
      _ ≤ ∑ i ∈ Ico 0 Q.n, ∑ t ∈ univ.filter (fun t => s t ≤ i), (Q.R om).M i (fun f =>
          ((Q.R om).FrB hd (X om) i f ∧ H t om f) ∧ ¬ (Q.R om).FrAt hd (X om) i f) := by
        refine sum_le_sum fun i hi => le_trans ((Q.R om).M_mono fun f a => ?_) ((Q.R om).M_exists _ _ _)
        obtain ⟨t, a1, a2⟩ := red om f i (mem_Ico.1 hi).2 a.2
        exact ⟨t, mem_filter.2 ⟨mem_univ _, a1⟩, ⟨a.1, a2⟩, a.2⟩
      _ ≤ _ := by
        rw [sum_comm' (t' := univ) (s' := fun t => Ico (s t) Q.n) (by intro i t; simp [and_comm])]
        refine sum_le_sum fun t _ => ?_
        rw [← LRun.tele (mX om) (sn t) (H t om) (Hm t om)]
        exact le_add_of_nonneg_right ((Q.R om).M_nonneg _ _)
  have item : ∀ t, ∑ om, (Q.R om).M (s t) (fun f => (Q.R om).FrB hd (X om) (s t) f ∧ H t om f) ≤
      η * ∑ om, (Q.R om).M t.1 (Cc t.1 t.2 om) := by
    rintro ⟨j, x, k⟩
    by_cases c : Q.hasN x
    · simp only [s, H, c, if_true]
      refine le_trans (sum_le_sum fun om _ => ?_) (nonce_le j (fun om => (Q.R om).M j (Cc j (x, k) om))
        (fun om => (Q.R om).M_nonneg _ _) ?_ (fun v => Q.nn v = Q.sv x) η (hN _))
      · split_ifs with c'
        · exact (Q.R om).M_mono fun f a => a.2.1
        · simp [c', PRun.M]
      · intro om v
        have e2 : Cc j (x, k) (Function.update om j v) = Cc j (x, k) om := by
          funext f; simp only [Cc, c, if_true, Q.late_start]
          congr 2
          exact propext ⟨(LRun.state_congr (fun i hi => by rw [Q.late_Q om j v i hi])
            (fun i hi => by rw [Q.late_prog om j v i hi])
            fun i hi _ => by rw [lX _ _ i (Q.late_Q om j v i hi.le)]).1 x,
            (LRun.state_congr (fun i hi => by rw [Q.late_Q om j v i hi])
            (fun i hi => by rw [Q.late_prog om j v i hi])
            fun i hi _ => by rw [lX _ _ i (Q.late_Q om j v i hi.le)]).1 x⟩
        unfold PRun.M
        rw [e2]; congr 1
        refine sum_congr rfl fun f _ => prod_congr rfl fun i hi => ?_
        unfold PRun.fac
        rw [Q.late_prog om j v i (mem_range.1 hi), LRun.S_eq, LRun.S_eq, Q.late_Q om j v i (mem_range.1 hi).le]
    · simp only [s, H, c, if_false]
      rw [mul_sum]
      refine sum_le_sum fun om _ => ?_
      by_cases jk : j.1 ≤ k.1
      swap
      · simp only [jk, false_and, and_false, PRun.M, filter_false, sum_empty, zero_div]
        exact mul_nonneg h0 ((Q.R om).M_nonneg _ _)
      refine le_trans ((Q.R om).M_mono fun f a => ⟨⟨a.1, a.2.1, a.2.2.1.2⟩, by
        rw [((Q.R om).pt_eq k f a.2.2.1.2).1]; exact a.2.2.2⟩) (((Q.R om).masterPU k
        (fun f => (Q.R om).FrB hd (X om) (k+1) f ∧ Cc j (x, k) om f ∧ ((Q.R om).prog k f).isSome)
        ((Q.R om).Uq hd k) (fun f y => h ((Q.R om).pt k f) y = Q.sv x) η ?_ (fun _ _ => le_sup_left)
        (fun f a => ⟨a.2.2, (a.1 k (by omega)).missU a.2.2⟩)
        fun f a => by convert hν om k f _ (Q.sv x) a.2.2 ((Q.R om).pt_eq k f a.2.2).1).trans
        (mul_le_mul_of_nonneg_left ?_ h0))
      · intro f g a b
        have b0 : Agree ((Q.R om).S k f) f g := b.mono le_sup_left
        exact ⟨⟨LRun.FrB_meas (mX om) b a.1, Cm _ _ _ f g a.2.1 (b.mono (LRun.Uq_mono f jk)),
          by rw [(Q.R om).prog_meas k f g b0]; exact a.2.2⟩, LRun.Uq_meas b0,
          by simp only [(Q.R om).pt_meas k f g b0]⟩
      · refine le_trans ?_
          ((LRun.tele (mX om) jk (Cc j (x, k) om) (Cm j (x, k) om)).le.trans ((Q.R om).M_mono fun f a => a.2))
        refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => (Q.R om).M_nonneg _ _))
        exact (Q.R om).M_mono fun f a => ⟨fun i hi => a.1 i (by omega), a.2.1⟩
  have cnt : ∀ om, ∑ t : Fin Q.n × W × Fin Q.n, (Q.R om).M t.1 (Cc t.1 t.2 om) ≤ (Q.nS * (Q.T * (1 + ux)) : ℕ) := by
    intro om
    rw [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum (g := fun j => (Q.T * (1 + ux) : ℕ) * (Q.R om).M Q.n (Q.start om j)) fun j _ => ?_) ?_
    · rw [(Q.R om).mart j.2.le _ (Q.start_meas om j)]
      refine (Q.R om).sumM_le' j _ (fun i => Cc j i om) _ (fun _ _ a => a.1.1) fun f => ?_
      have := LRun.cov_card (R := Q.R om) (hd := hd) (X := X om) (by rw [Q.R_T]; exact hB) ux hB' (hX om) f
        (i := j) (by rw [Q.R_n]; exact j.2.le)
      rw [Q.R_T] at this
      refine le_trans (card_le_card_of_injOn Prod.fst
        (fun i hi => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (of_filter (mem_coe.1 hi)).1.2⟩)) ?_) this
      rintro ⟨x, k⟩ a ⟨x', k'⟩ b (rfl : x = x')
      obtain rfl : k = k' := Fin.ext ((of_filter (mem_coe.1 a)).2.trans (of_filter (mem_coe.1 b)).2.symm)
      rfl
    · rw [← mul_sum, Nat.cast_mul Q.nS, mul_comm]
      have := (Q.R om).sumM_le' Q.n Q.nS (Q.start om) (fun _ => True) (fun _ _ _ => trivial) (Q.start_card om)
      rw [(Q.R om).total, mul_one] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
  unfold Pr
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (sum_le_sum fun om _ => per om).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun t _ => item t).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun om _ => cnt om).trans (le_of_eq ?_)) h0
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
end SimRunNonce

namespace PCDBlocks
variable [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N)
/-- nothing is refused, there is no collision, and at every time t every accepted claim whose last cell is open unfolds from the points determined at t -/
def Good (R : LRun Y Z.Lc) (f : Φ →ₗ[F] Y) : Prop :=
  (∀ i < R.n, (R.prog i f).isSome → R.pφ i f ∉ R.S i f) ∧ Z.M.NoColl (Z.fin R f) ∧
  ∀ ixs t x z ω cs, Z.Closed ixs → t ≤ R.n → R.Open Z.hd t f (Z.hd ω) → Z.Accept (Z.fin R f) x z ω cs →
    Z.Indexed (Z.fin R f) ixs (Z.key x) → Z.O.tru f z →
    Z.Unf (Z.db (R.S t f) f) (Z.fin R f) f ixs (R.ProgdBy t f) (x, z, ω, cs)

theorem cell_pcd_extraction_off [Fintype Non] [Nonempty Non] (Q : SimRunNonce Y Non Z.Lc Z.hd Z.hh) {η : ℝ}
    (hB : Q.T ≤ Z.Lc.B) (hB1 : Z.O.u + 1 ≤ Z.Lc.B') (hB2 : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η)
    (hδ : 0 ≤ Z.O.δ) (hN : ∀ s, P (fun v => Q.nn v = s) ≤ η) (hν : ∀ om, (Q.R om).NuFresh Z.Lc.e Z.hh η)
    (so : ∀ om, Z.SimOK (Q.R om)) :
    Q.Pr (fun om f => ¬ Z.Off (Q.R om) f) ≤
      Q.T * Z.O.ε + (Q.T.choose 2 + Q.T * Z.O.u' + Q.nS * Q.T * (Z.O.u + 2)) * η + Q.T * Z.O.δ := by
  have p := Q.P_le (Z.O.u + 1) hB hB1 η h0 hN hν (fun om => Z.Jp (Q.R om)) (fun om j f a => by
    have : ((Z.prs (Q.R om) j f a).elim ∅ Z.O.J).card ≤ Z.O.u := by
      cases Z.prs (Q.R om) j f a with
      | none => simp
      | some p => exact Z.O.J_card p
    unfold Jp JpK; split_ifs
    · exact (card_insert_le _ _).trans (by omega)
    · omega) (fun om j f g b => by
      funext a; simp only [Jp, Z.prs_meas _ b, (LRun.Ss_meas (b.mono le_sup_left)).1]) (fun om om' i e => by
      funext f a; simp only [Jp, prs, LRun.Ss, LRun.Open, LRun.loc, LRun.S_eq, e])
  have pos : (0:ℝ) < Fintype.card (Fin Q.n → Non) := by exact_mod_cast Fintype.card_pos
  have : Q.Pr (fun om f => ¬ Z.Off (Q.R om) f) ≤ Z.κ Q.T η +
      Q.Pr (fun om f => ¬ (Q.R om).Fr Z.hd (Z.Jp (Q.R om)) f) := by
    unfold SimRunNonce.Pr
    rw [add_div' _ _ _ pos.ne']
    refine div_le_div_of_nonneg_right ?_ pos.le
    rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun om _ => ?_
    rw [(Q.R om).M_split _ _ (fun f => (Q.R om).Fr Z.hd (Z.Jp (Q.R om)) f)]
    refine add_le_add ?_ ((Q.R om).M_mono fun f a => a.2)
    have := Z.off_le (Q.R om) (by rw [Q.R_T]; exact hB) hB2 h0 hη hδ (hν om) (so om)
    rw [Q.R_n, Q.R_T] at this
    exact le_trans ((Q.R om).M_mono fun f a => a.symm) this
  unfold κ at this
  push_cast at p
  linarith
lemma Off.good {R : LRun Y Z.Lc} {f} (o : Z.Off R f) : Z.Good R f :=
  ⟨fun i hi s m => (o.fr i hi).missU s (Submodule.mem_sup_left m), o.nc,
    fun _ t x z ω cs cl ht ha ac ix tr => o.unfold cl ht t le_rfl x z ω cs ha ac ix tr⟩

/-- **Compiler with cells.** With δ = η the bound is T ε + T ((T+1)/2 + u' + N (u+2)) η. -/
theorem cell_pcd_extraction [Fintype Non] [Nonempty Non] (Q : SimRunNonce Y Non Z.Lc Z.hd Z.hh) {η : ℝ}
    (hB : Q.T ≤ Z.Lc.B) (hB1 : Z.O.u + 1 ≤ Z.Lc.B') (hB2 : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η)
    (hδ : 0 ≤ Z.O.δ) (hN : ∀ s, P (fun v => Q.nn v = s) ≤ η) (hν : ∀ om, (Q.R om).NuFresh Z.Lc.e Z.hh η)
    (so : ∀ om, Z.SimOK (Q.R om)) :
    Q.Pr (fun om f => ¬ Z.Good (Q.R om) f) ≤
      Q.T * Z.O.ε + (Q.T.choose 2 + Q.T * Z.O.u' + Q.nS * Q.T * (Z.O.u + 2)) * η + Q.T * Z.O.δ :=
  (Q.Pr_mono fun _ _ n o => n o.good).trans (Z.cell_pcd_extraction_off Q hB hB1 hB2 h0 hη hδ hN hν so)
end PCDBlocks
end LowDegreeOracle
#print axioms LowDegreeOracle.SimRunNonce.P_le
#print axioms LowDegreeOracle.PCDBlocks.cell_pcd_extraction
