import GyreHelped.Proof.Blame.SimTop
import GyreHelped.Proof.Blame.SimMid
import GyreHelped.Proof.Layer.TopOuter
/-! # Public blame, simulation: the two games

The game with the true parties and the wrapped game with the reduction `toWrapped`, each as a mean over the matrix, the key,
the adversary's first stage, and the run. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open LowerBounds.Exact (fixedHash)
open Layer (weight shamir lawW_bind lawW_sample lawW_pure lawW_map lawW_serve law_accepts accP law_via_serve_plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Unfold
variable {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r)

/-- A forgery, read at the output and the state. -/
def ForgedAt (Γ : Setting N) (out : Bytes × Sig) (st : State N r) : Prop :=
  law (accepts (fixedHash Γ.H) 55 (PK.of Γ.a Γ.t) out.1 out.2) = PMF.pure True ∧
    ¬ ∃ B ∈ st, ∃ β : Binding, β.msg = out.1 ∧ B.Bound Γ β

/-- **The game** as a mean over its draws and its run. -/
theorem law_play_forged : law (play T F Final.Forged) True =
    mean (law (W H expandA).matrix) fun a => mean Stock.key fun s =>
      mean (law (F.first (a, image a.2 s))) fun f => if T ≤ f.1.card then 0 else
        mean (unif (Fin (T - 1) → Vec 5 Fq)) fun coef =>
          mean (law (runTrue H expandA ⟨H, a, image a.2 s, T, f.1⟩ (shamir (modq s.1) coef)
            (F.rest f.2 fun j => if j ∈ f.1 then some (shamir (modq s.1) coef j) else none)))
            fun v => ind (ForgedAt ⟨H, a, image a.2 s, T, f.1⟩ v.1 v.2.1) := by
  rw [← mean_ind_true]
  simp only [play, lawW_bind, lawW_sample, mean_bind]
  congr 1; funext a; congr 1; funext s; congr 1; funext f
  split
  · rw [lawW_pure, mean_pure]; exact ind_neg not_false
  · simp only [lawW_bind, lawW_sample, mean_bind]
    congr 1; funext coef
    unfold runTrue
    congr 1; funext v
    rw [lawW_pure, mean_pure]
    rfl

/-- **The wrapped game with the reduction** as a mean over its draws and its run. -/
theorem law_wrapped_true : law (prep.game H expandA (toWrapped T F)) True =
    mean (law (W H expandA).matrix) fun a => mean Stock.key fun s =>
      mean (law (F.first (a, image a.2 s))) fun f => if T ≤ f.1.card then
          ind (accP H expandA (PK.of a (image a.2 s)) [] ⟨[], 0, fun _ => false⟩ ∧
            ([] : Bytes) ∉ (Wrapped.Prep.State.empty (P := prep)).log.map Prod.fst ∧
            (Wrapped.Prep.State.empty (P := prep)).stopped = false)
        else mean (unif (Fin N → Vec 5 Fq)) fun held =>
          mean (law (redRun H expandA a s ⟨H, a, image a.2 s, T, f.1⟩ held
            (F.rest f.2 fun j => if j ∈ f.1 then some (held j) else none)))
            fun v => ind (accP H expandA (PK.of a (image a.2 s)) v.1.1.1 v.1.1.2 ∧
              v.1.1.1 ∉ v.2.log.map Prod.fst ∧ v.2.stopped = false) := by
  rw [← mean_ind_true]
  simp only [Wrapped.Prep.game, lawW_bind, lawW_sample, mean_bind]
  congr 1; funext a; congr 1; funext s
  simp only [Wrapped.Prep.play, toWrapped, serve_seq, lawW_bind, mean_bind]
  erw [law_via_serve_plain, mean_map]
  congr 1; funext f
  obtain ⟨C, x⟩ := f
  dsimp only
  split
  · simp only [serve_pure, lawW_pure, mean_pure, lawW_bind, mean_bind]
    erw [law_accepts, mean_pure]
  · simp only [serve_seq, serve_sample, lawW_bind, lawW_map, lawW_sample, mean_bind, mean_map, serve_map]
    congr 1; funext held
    unfold redRun
    congr 1; funext v
    erw [law_accepts, mean_pure, lawW_pure, mean_pure]
end Unfold


section Same
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem kappa1_same {z w : State N r × (Hidden × Opened)} (hw : w ∈ (kappa1 Γ sh z).support) :
    w.2 = z.2 ∧ List.Forall₂ (SameB Γ.C) z.1 w.1 := by
  unfold kappa1 at hw
  rw [PMF.support_map] at hw
  obtain ⟨st, hst, rfl⟩ := hw
  refine ⟨rfl, forall₂_zipIdx ?_⟩
  exact mapM_forall₂ (R := fun (p : Batch N r × ℕ) B' => SameB Γ.C p.1 B') (fun p B' h => kBat_same Γ sh B' h) _ st hst

theorem forall₂_exists {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b : α}
    (hb : b ∈ l) : ∃ b' ∈ l', R b b' := by
  induction h with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨b', hb', h'⟩ := ih hb; exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem forall₂_exists' {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b' : β}
    (hb : b' ∈ l') : ∃ b ∈ l, R b b' := by
  induction h with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨b, hb', h'⟩ := ih hb; exact ⟨b, List.mem_cons_of_mem _ hb', h'⟩

theorem forgedAt_same {st st' : State N r} (h : List.Forall₂ (SameB Γ.C) st st') (out : Bytes × Sig) :
    ForgedAt Γ out st' ↔ ForgedAt Γ out st := by
  unfold ForgedAt Batch.Bound
  refine and_congr_right fun _ => not_congr ⟨fun ⟨B', hB', β, hm, hβ⟩ => ?_, fun ⟨B, hB, β, hm, hβ⟩ => ?_⟩
  · obtain ⟨B, hB, hs⟩ := forall₂_exists' h hB'
    exact ⟨B, hB, β, hm, fun j hj => by rw [← hs.2.2.2.2.2.1]; exact hβ j (by rw [hs.1]; exact hj)⟩
  · obtain ⟨B', hB', hs⟩ := forall₂_exists h hB
    exact ⟨B', hB', β, hm, fun j hj => by rw [hs.2.2.2.2.2.1]; exact hβ j (by rw [← hs.1]; exact hj)⟩

theorem badO_same {st st' : State N r} (h : List.Forall₂ (SameB Γ.C) st st') : BadO Γ st' ↔ BadO Γ st := by
  constructor
  · rintro ⟨b, a, B', t', i, row, c, M, tag, hf, hi, hc, ht⟩
    obtain ⟨hb', ha'⟩ := find_some hf
    rcases forall₂_get h b with ⟨h1, h2⟩ | ⟨B, B'', h1, h2, hs⟩
    · rw [hb'] at h2; cases h2
    · rw [hb'] at h2; cases h2
      obtain ⟨t, ha, hst⟩ := hs.get' ha'
      refine ⟨b, a, B, t, i, row, c, M, tag, by rw [find_at h1, ha]; rfl, by rw [← hs.1]; exact hi,
        by rw [← hs.2.2.2.2.2.2.2.1]; exact hc, by rw [ht, sumTag_same hs hst]⟩
  · rintro ⟨b, a, B, t, i, row, c, M, tag, hf, hi, hc, ht⟩
    obtain ⟨hb, ha⟩ := find_some hf
    rcases forall₂_get h b with ⟨h1, h2⟩ | ⟨B'', B', h1, h2, hs⟩
    · rw [hb] at h1; cases h1
    · rw [hb] at h1; cases h1
      obtain ⟨t', ha', hst⟩ := hs.get ha
      refine ⟨b, a, B', t', i, row, c, M, tag, by rw [find_at h2, ha']; rfl, by rw [hs.1]; exact hi,
        by rw [hs.2.2.2.2.2.2.2.1]; exact hc, by rw [ht, sumTag_same hs hst]⟩
end Same

section Inner
variable (H : Bytes → Out) (expandA : Rho → Mat)

theorem runH_eq_hRun (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {α : Type}
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    runH H expandA Γ sh s₁ p = hRun H expandA Γ sh s₁ p := rfl

theorem accP_of_verifies {pk : PK} {m : Bytes} {σ : Sig}
    (h : law (accepts (fixedHash H) 55 pk m σ) = PMF.pure True) : accP H expandA pk m σ := by
  have e := law_accepts H expandA pk m σ
  have e' : law (accepts (W H expandA).hash 55 pk m σ) = PMF.pure True := h
  rw [e'] at e
  have := congrArg (fun p : PMF Prop => p True) e
  simp only [PMF.pure_apply, if_pos rfl] at this
  by_contra hn
  rw [if_neg fun h' : True = accP H expandA pk m σ => hn (h' ▸ trivial)] at this
  exact one_ne_zero this

/-- **For fixed draws, the true game is at most the reduction's**, up to the bad chance. -/
theorem inner_sim (hN : N < q) (T : ℕ) (a : Rho × Mat) (s : Pair) (C : Finset (Fin N)) (hC : C.card < T) {nb : ℕ}
    (rest : (Fin N → Option (Vec 5 Fq)) → Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
    (hb : ∀ v, (rest v).Calls (Sum.elim (fun _ => false) Ask.isBatch) nb)
    (hall : ∀ coef : Fin (T - 1) → Vec 5 Fq, ∀ (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)), InvH ⟨H, a, image a.2 s, T, C⟩ (shamir (modq s.1) coef) (modq s.1) z →
      StepOK1 H expandA ⟨H, a, image a.2 s, T, C⟩ (shamir (modq s.1) coef) (modq s.1) x z)
    (hbad : ∀ (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)
      (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)), Γ.C.card < Γ.T →
      p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb →
      mean (law (runH H expandA Γ sh s₁ p)) (fun v => ind (BadO Γ v.2.1)) ≤ nb * (Γ.T * ((q : ℝ≥0∞) ^ r)⁻¹)) :
    mean (unif (Fin (T - 1) → Vec 5 Fq)) (fun coef =>
      mean (law (runTrue H expandA ⟨H, a, image a.2 s, T, C⟩ (shamir (modq s.1) coef)
        (rest fun j => if j ∈ C then some (shamir (modq s.1) coef j) else none)))
        fun v => ind (ForgedAt ⟨H, a, image a.2 s, T, C⟩ v.1 v.2.1)) ≤
    mean (unif (Fin N → Vec 5 Fq)) (fun held =>
      mean (law (redRun H expandA a s ⟨H, a, image a.2 s, T, C⟩ held (rest fun j => if j ∈ C then some (held j) else none)))
        fun v => ind (accP H expandA (PK.of a (image a.2 s)) v.1.1.1 v.1.1.2 ∧ v.1.1.1 ∉ v.2.log.map Prod.fst ∧
          v.2.stopped = false)) + nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹) := by
  set Γ : Setting N := ⟨H, a, image a.2 s, T, C⟩
  have hT : Γ.C.card < Γ.T := hC
  calc _ ≤ mean (unif (Fin (T - 1) → Vec 5 Fq)) (fun coef =>
        mean (law (hRun H expandA Γ (shamir (modq s.1) coef) (modq s.1)
          (rest fun j => if j ∈ C then some (shamir (modq s.1) coef j) else none))) (fun v => ind (ForgedAt Γ v.1 v.2.1)) +
          nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹)) := by
        refine mean_mono _ fun coef _ => ?_
        set sh := shamir (modq s.1) coef
        set p := rest fun j => if j ∈ C then some (sh j) else none
        refine (true_le_open H expandA Γ sh (modq s.1) p fun out st => ForgedAt Γ out st).trans ?_
        rw [mean_open_eq_h H expandA Γ sh (modq s.1) hT (hall coef) p (fun v => ind (ForgedAt Γ v.1 v.2.1))
          (fun z w hw a' => by
            obtain ⟨-, hs⟩ := kappa1_same Γ sh hw
            exact ind_congr (forgedAt_same Γ hs a')),
          mean_open_eq_h H expandA Γ sh (modq s.1) hT (hall coef) p (fun v => ind (BadO Γ v.2.1))
          (fun z w hw _ => by
            obtain ⟨-, hs⟩ := kappa1_same Γ sh hw
            exact ind_congr (badO_same Γ hs))]
        exact add_le_add le_rfl (hbad Γ sh (modq s.1) p hT (hb _))
    _ = mean (unif (Fin (T - 1) → Vec 5 Fq)) (fun coef =>
        mean (law (hRun H expandA Γ (shamir (modq s.1) coef) (modq s.1)
          (rest fun j => if j ∈ C then some (shamir (modq s.1) coef j) else none))) (fun v => ind (ForgedAt Γ v.1 v.2.1))) +
          nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹) := mean_add_const _ _ _
    _ = mean (unif (Fin N → Vec 5 Fq)) (fun held =>
        mean (law (redRun H expandA a s Γ held (rest fun j => if j ∈ C then some (held j) else none)))
          fun v => ind (ForgedAt Γ v.1.1 v.1.2.1)) + nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹) := by
        rw [mean_hRun_eq_redRun H expandA a s T C hN hC rest fun out st => ind (ForgedAt Γ out st)]
    _ ≤ _ := by
        refine add_le_add (mean_mono _ fun held _ => mean_mono _ fun v hv => ind_mono fun hF => ?_) le_rfl
        refine ⟨accP_of_verifies H expandA hF.1, fun hm => hF.2 ?_, redRun_going H expandA a s Γ held _ v hv⟩
        obtain ⟨B, hB, β, hβ, hbd⟩ := redRun_logged H expandA a s (T := T) (C := C) held _ v hv v.1.1.1 hm
        exact ⟨B, hB, β, hβ, hbd⟩
end Inner

section Top

/-- The three steps that send, for every setting whose shares are shares of `s₁`. -/
def SendOK : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r : ℕ) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)
  (s₁ : Vec 5 Fq), N < q → Γ.C.card < Γ.T → (∀ S : Finset (Fin N), S.card = Γ.T → ∑ j ∈ S, weight S j • sh j = s₁) →
  (∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a j B, z.1[b]? = some B →
    BatchOK1 H expandA Γ sh s₁ (.inr (.first b a j)) z b B) ∧
  (∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a i s₁' B, z.1[b]? = some B →
    BatchOK1 H expandA Γ sh s₁ (.inr (.second b a i s₁')) z b B) ∧
  (∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a i s₂ s₃ B, z.1[b]? = some B →
    BatchOK1 H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) z b B)

/-- The bad chance of `hEngine`'s run: a test passes a false sum or a row not yet opened. -/
def BadHOK : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r nb : ℕ) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)
  (s₁ : Vec 5 Fq) (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)), N < q →
  Γ.C.card < Γ.T → p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb →
  mean (law (runH H expandA Γ sh s₁ p)) (fun v => ind (BadO Γ v.2.1)) ≤ nb * (Γ.T * ((q : ℝ≥0∞) ^ r)⁻¹)

/-- **Simulation**, from the three sending steps and the bad chance. -/
theorem simulation_of (hsend : SendOK) (hbad : BadHOK) : Simulation := by
  intro H expandA N r T nb n F hF hN
  have key : law (play T F Final.Forged) True ≤ law (prep.game H expandA (toWrapped T F)) True +
      nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹) := by
    rw [law_play_forged, law_wrapped_true]
    refine (mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun f _ => ?_).trans_eq
      (show _ = _ + (nb * (T * ((q : ℝ≥0∞) ^ r)⁻¹)) by
        rw [← mean_add_const]; congr 1; funext a; rw [← mean_add_const]; congr 1; funext s; rw [← mean_add_const])
    split
    · exact zero_le
    · rename_i hT
      have hC : f.1.card < T := by omega
      refine inner_sim H expandA hN T a s f.1 hC (F.rest f.2) (fun v => (hF f.2 v).1) (fun coef x z hz => ?_)
        (fun Γ sh s₁ p hT' hp => hbad H expandA N r nb Γ sh s₁ p hN hT' hp)
      have hsh : ∀ S : Finset (Fin N), S.card = T → ∑ j ∈ S, weight S j • shamir (modq s.1) coef j = modq s.1 :=
        fun S hS => Layer.lagrange hN (by omega) (modq s.1) coef
      obtain ⟨h1, h2, h3⟩ := hsend H expandA N r ⟨H, a, image a.2 s, T, f.1⟩ (shamir (modq s.1) coef) (modq s.1) hN hC hsh
      exact stepOK1_all H expandA _ _ _ hN hC h1 h2 h3 x z hz
  have hq : (q : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ (by norm_num [q])
  have hc : (nb : ℝ≥0∞) * (T * ((q : ℝ≥0∞) ^ r)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 hq))
  have e := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, hc⟩) key
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hc] at e
  simp only [World.Pr, Env.Pr]
  refine e.trans_eq ?_
  congr 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring
end Top
end GyreHelped.Blame
