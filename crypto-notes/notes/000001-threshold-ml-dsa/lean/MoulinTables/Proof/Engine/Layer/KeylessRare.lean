import MoulinTables.Proof.Engine.Layer.Columns

/-! # A run that reads no secret rarely meets one -/
noncomputable section
namespace MoulinTables.Layer.Scheme
open Finset Function Classical Common
open scoped ENNReal
variable {B : Scheme} {α : Type}

/-- The cells that honest code reads under the secret. -/
def Hidden (ω : B.Secret) (z : B.A) : Prop :=
  (∃ l, z = B.cell (ω.1 (B.ix l)) l) ∨ ∃ j y, ω.2 j = some y ∧ (z = B.seed y.1 j ∨ z = B.stream y.2)
/-- Two draws have one short seed. -/
def Clash (ω : B.Secret) : Prop := ∃ j j' y y', j ≠ j' ∧ ω.2 j = some y ∧ ω.2 j' = some y' ∧ y.2 = y'.2
def Bad (s : B.St) : Prop := (∃ z, Hidden s.2.2 z ∧ s.1 z ≠ none) ∨ Clash s.2.2
/-- One over the number of elements. -/
abbrev one (β : Type) [Fintype β] : ℝ≥0∞ := (Fintype.card β : ℝ≥0∞)⁻¹
theorem mean_hit {β : Type} [Fintype β] [Nonempty β] (b : β) : (mean (unif β) fun a => ind (a = b)) = one β := (mean_ind_eq _ b).trans (unif_apply b)
/-- The distribution of the secret after `n` draws. -/
structure Spread (ξ : PMF B.Secret) (n : ℕ) : Prop where
  key : ∀ i k, (mean ξ fun ω => ind (ω.1 i = k)) ≤ one B.K
  fresh : ∀ j x, (mean ξ fun ω => ind (∃ s, ω.2 j = some (x, s)) + ind (ω.2 j = none) * one B.Fresh) ≤ one B.Fresh
  short : ∀ s, (mean ξ fun ω => ind (∃ j x, ω.2 j = some (x, s))) ≤ n * one B.Short
  clash : (mean ξ fun ω => ind (Clash ω)) ≤ n * n * one B.Short
theorem note_same (ω : B.Secret) (j x) : (ω.note j x).2 j = some ((ω.2 j).getD x) := update_self ..
theorem note_other (ω : B.Secret) {j j'} (h : j' ≠ j) (x) : (ω.note j x).2 j' = ω.2 j' := update_of_ne h ..
theorem note_cases {ω : B.Secret} {j x j' y} (h : (ω.note j x).2 j' = some y) : ω.2 j' = some y ∨ j' = j ∧ y = x := by
  by_cases e : j' = j
  · subst e; rw [note_same] at h
    rcases g : ω.2 j' with _ | v <;> simp_all
  · exact .inl ((note_other ω e x).symm.trans h)
theorem mean_snd (s : B.Short) : (mean (unif (B.Fresh × B.Short)) fun x => ind (x.2 = s)) = one B.Short := by
  rw [mean_unif_prod]; simp only [mean_hit, mean_const]
theorem Spread.note {ξ : PMF B.Secret} {n} (h : Spread ξ n) (j) : Spread (ξ.bind fun ω => (unif (B.Fresh × B.Short)).map (ω.note j)) (n + 1) := by
  refine ⟨fun i k => ?_, fun j' x => ?_, fun s => ?_, ?_⟩ <;> simp only [mean_bind, mean_map]
  · exact (mean_mono _ fun ω _ => (mean_const ..).le).trans (h.key i k)
  · refine (mean_mono _ fun ω _ => ?_).trans (h.fresh j' x)
    by_cases e : j' = j
    · subst e
      simp only [note_same]
      rcases g : ω.2 j' with _ | v
      · have : (mean (unif (B.Fresh × B.Short)) fun y => ind (y.1 = x)) = one B.Fresh := by
          rw [mean_unif_prod]; simp only [mean_const, mean_hit]
        rw [ind_pos rfl, one_mul]
        refine le_trans (mean_mono _ fun y _ => ?_) (this.le.trans le_add_self)
        rw [ind_neg (Option.some_ne_none _), zero_mul, add_zero]
        exact ind_mono fun ⟨s, e⟩ => congrArg Prod.fst (Option.some.inj e)
      · exact le_of_eq_of_le (by rfl) (mean_const (unif (B.Fresh × B.Short)) _).le
    · simp only [note_other ω e]; exact (mean_const ..).le
  · refine le_trans (mean_mono _ fun ω _ => (mean_mono _ fun y _ => (ind_mono (p' := (∃ j x, ω.2 j = some (x, s)) ∨ y.2 = s) ?_).trans (ind_or_le _ _)).trans
      (by rw [mean_add, mean_const, mean_snd])) ?_
    · rintro ⟨j', x, e⟩
      exact (note_cases e).imp (fun e => ⟨j', x, e⟩) fun e => (congrArg Prod.snd e.2).symm
    · rw [mean_add_const, Nat.cast_succ, add_mul, one_mul]; gcongr; exact h.short s
  · refine le_trans (mean_mono _ fun ω _ => (mean_mono _ fun y _ => (ind_mono (p' := Clash ω ∨ ∃ j x, ω.2 j = some (x, y.2)) ?_).trans (ind_or_le _ _)).trans
      (by rw [mean_add, mean_const])) ?_
    · rintro ⟨j₁, j₂, y₁, y₂, ne, e₁, e₂, e⟩
      rcases note_cases e₁ with a | ⟨a, rfl⟩ <;> rcases note_cases e₂ with b | ⟨b, rfl⟩
      exacts [.inl ⟨j₁, j₂, y₁, y₂, ne, a, b, e⟩, .inr ⟨j₁, y₁.1, e ▸ a⟩, .inr ⟨j₂, y₂.1, e.symm ▸ b⟩, absurd (a.trans b.symm) ne]
    · rw [mean_add, mean_comm ξ]
      refine (add_le_add h.clash (mean_le _ fun y _ => h.short y.2)).trans ?_
      rw [← add_mul]; gcongr; norm_cast; nlinarith
theorem Spread.hidden {δ} (ok : B.Ok δ) {ξ : PMF B.Secret} {n} (h : Spread ξ n) (z : B.A) :
    (mean ξ fun ω => ind (Hidden ω z)) ≤ one B.K + one B.Fresh + n * one B.Short := by
  have a : (mean ξ fun ω => ind (∃ l, z = B.cell (ω.1 (B.ix l)) l)) ≤ one B.K := by
    by_cases e : ∃ k l, z = B.cell k l
    · obtain ⟨k, l, rfl⟩ := e
      refine (mean_mono _ fun ω _ => ind_mono ?_).trans (h.key (B.ix l) k)
      rintro ⟨l', e⟩
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj (Sum.inl_injective (ok.apart (a₁ := .inl (k, l)) (a₂ := .inl (_, l')) e))
      exact e₁.symm
    · exact mean_le _ fun ω _ => (ind_neg fun ⟨l, a⟩ => e ⟨_, l, a⟩).trans_le zero_le
  have b : (mean ξ fun ω => ind (∃ j y, ω.2 j = some y ∧ z = B.seed y.1 j)) ≤ one B.Fresh := by
    by_cases e : ∃ x j, z = B.seed x j
    · obtain ⟨x, j, rfl⟩ := e
      refine (mean_mono _ fun ω _ => (ind_mono ?_).trans le_self_add).trans (h.fresh j x)
      rintro ⟨j', y, g, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective (Sum.inr_injective (ok.apart (a₁ := .inr (.inl (x, j))) (a₂ := .inr (.inl (_, j'))) e)))
      exact ⟨y.2, g⟩
    · exact mean_le _ fun ω _ => (ind_neg fun ⟨j, y, _, a⟩ => e ⟨_, j, a⟩).trans_le zero_le
  have c : (mean ξ fun ω => ind (∃ j y, ω.2 j = some y ∧ z = B.stream y.2)) ≤ n * one B.Short := by
    by_cases e : ∃ s, z = B.stream s
    · obtain ⟨s, rfl⟩ := e
      refine (mean_mono _ fun ω _ => ind_mono ?_).trans (h.short s)
      rintro ⟨j, y, g, e⟩
      obtain rfl := Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (ok.apart (a₁ := .inr (.inr (.inl s))) (a₂ := .inr (.inr (.inl _))) e)))
      exact ⟨j, y.1, g⟩
    · exact mean_le _ fun ω _ => (ind_neg fun ⟨j, y, _, a⟩ => e ⟨_, a⟩).trans_le zero_le
  refine le_trans (mean_mono _ fun ω _ => ind_mono ?_) ((mean_ind_or_le ..).trans (add_le_add ((mean_ind_or_le ..).trans (add_le_add a b)) c))
  rintro (e | ⟨j, y, g, e | e⟩)
  exacts [.inl (.inl e), .inl (.inr ⟨j, y, g, e⟩), .inr ⟨j, y, g, e⟩]
theorem Hidden.cell {ω : B.Secret} {z} (h : Hidden ω z) : B.onCell (.inl z) = true := by
  rcases h with ⟨l, rfl⟩ | ⟨j, y, -, rfl | rfl⟩
  exacts [decide_eq_true (.inl ⟨(_, l), rfl⟩), decide_eq_true (.inr (.inl ⟨(_, j), rfl⟩)), decide_eq_true (.inr (.inr ⟨_, rfl⟩))]

theorem rare {δ} (ok : B.Ok δ) (q d : ℕ) (D : B.Code α) {q' d' n : ℕ} (hq : D.Calls B.onCell q') (hd : D.Calls B.draws d') {T : Tab B.V} (M : B.Rows)
    {ξ : PMF B.Secret} (h : Spread ξ n) (S : Finset B.A) (hS : ∀ z, B.onCell (.inl z) = true → T z ≠ none → z ∈ S) (cq : #S + q' ≤ q) (cd : n + d' ≤ d) :
    (mean ξ fun ω => mean (lawWith B.mid D (T, M, ω)) fun r => ind (Bad r.2)) ≤
      q * (one B.K + one B.Fresh + d * one B.Short) + d * d * one B.Short := by
  induction D generalizing q' d' n T M ξ S with
  | ret a =>
    simp only [mean_ret]
    refine (mean_ind_or_le ..).trans (add_le_add ?_ (h.clash.trans (by gcongr <;> omega)))
    refine (mean_ind_mono _ (E' := fun ω => ∃ z ∈ S, Hidden ω z) fun ω _ ⟨z, a, b⟩ => ⟨z, hS z a.cell b, a⟩).trans ((mean_ind_exists_le ..).trans ?_)
    refine (sum_le_card_nsmul _ _ _ fun z _ => h.hidden ok z).trans ?_
    rw [nsmul_eq_mul]; gcongr <;> omega
  | draw l k ih =>
    simp only [mean_draw]; rw [mean_comm]
    exact mean_le _ fun b _ => ih b (hq b) (hd b) M h S hS cq cd
  | ask x k ih =>
    simp only [mean_ask]
    rcases x with z | l | ⟨j, u⟩ <;> simp only [mid, mean_map, mean_bind]
    · rw [mean_comm]
      refine mean_le _ fun r hr => ih r.1 (hq.2 _) (hd.2 _) M h (if B.onCell (.inl z) then insert z S else S) (fun y a b => ?_) ?_ (by simpa [draws] using cd)
      · rw [(mem_ro _ hr).1] at b
        by_cases e : y = z
        · subst e; rw [if_pos a]; exact mem_insert_self ..
        · rw [update_of_ne e] at b
          split_ifs; exacts [mem_insert_of_mem (hS y a b), hS y a b]
      · have := hq.1
        have := card_insert_le z S
        split_ifs with e <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_eq_true] at * <;> omega
    · rw [mean_comm]
      exact mean_le _ fun r _ => ih r.1 (hq.2 _) (hd.2 _) r.2 h S hS (by simpa [onCell] using cq) (by simpa [draws] using cd)
    · have one : 1 ≤ d' := hd.1
      refine le_trans (le_of_eq ?_) (mean_le (entry j.1 (.inr j.2) M) fun r _ => mean_le (B.noise u) fun y _ =>
        ih (y, r.1) (hq.2 _) (hd.2 _) r.2 (h.note j) S hS (by simpa [onCell] using cq) (show n + 1 + (d' - 1) ≤ d by omega))
      simp only [mean_bind, mean_map]
      symm
      refine (congrArg _ (funext fun r => mean_comm ..)).trans ((mean_comm ..).trans (congrArg _ (funext fun ω => ?_)))
      exact (congrArg _ (funext fun r => mean_comm ..)).trans (mean_comm ..)

end MoulinTables.Layer.Scheme
