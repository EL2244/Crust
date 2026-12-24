import MoulinTables.Proof.Engine.Layer.KeylessRare

/-! # The real host and the host in the middle agree until a secret is met -/
noncomputable section
namespace MoulinTables.Layer.Scheme
open Finset Function Classical Common
open scoped ENNReal
variable {B : Scheme} {α : Type}

theorem near_le {β γ : Type} {p : PMF β} {f : β → γ} {p' : PMF γ} {ε : ℝ} (h : statDist (p.map f) p' ≤ ε) {G : β → ℝ≥0∞} {H : γ → ℝ≥0∞}
    (h1 : ∀ b, G b ≤ 1) (hG : ∀ b, G b ≤ H (f b)) : mean p G ≤ mean p' H + .ofReal ε :=
  calc mean p G ≤ mean (p.map f) fun c => min 1 (H c) := by rw [mean_map]; exact mean_mono _ fun b _ => le_min (h1 b) (hG b)
    _ ≤ _ := (mean_le_add_excess _ p' fun c => min_le_left _ _).trans
      (add_le_add (mean_mono _ fun c _ => min_le_right _ _) (excess_le_ofReal h))
theorem note_keeps {ω : B.Secret} {j y} (h : ω.2 j = some y) (j' x) : (ω.note j' x).2 j = some y := by
  by_cases e : j = j'
  · subst e; rw [note_same, h]; rfl
  · rw [note_other ω e, h]
theorem Hidden.note {ω : B.Secret} {z} (h : Hidden ω z) (j x) : Hidden (ω.note j x) z :=
  h.imp id fun ⟨j', y, a, b⟩ => ⟨j', y, note_keeps a j x, b⟩
theorem bad_stays (c) (s : B.St) (b : Bad s) : ∀ r ∈ (B.mid c s).support, Bad r.2 := by
  intro r hr
  rcases c with z | l | ⟨j, u⟩ <;> simp only [mid, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
  · obtain ⟨a, ha, rfl⟩ := hr
    refine b.imp (fun ⟨y, h, e⟩ => ⟨y, h, ?_⟩) id
    show a.2 y ≠ none
    rw [(mem_ro _ ha).1]
    by_cases d : y = z
    · subst d; simp
    · rwa [update_of_ne d]
  · obtain ⟨a, -, rfl⟩ := hr; exact b
  · obtain ⟨x, -, a, -, y, -, rfl⟩ := hr
    exact b.imp (fun ⟨z, h, e⟩ => ⟨z, h.note j x, e⟩) fun ⟨j₁, j₂, y₁, y₂, n, e₁, e₂, e⟩ => ⟨j₁, j₂, y₁, y₂, n, note_keeps e₁ j x, note_keeps e₂ j x, e⟩
theorem bad_end (φ : α → ℝ≥0∞) (D : B.Code α) {s : B.St} (b : Bad s) : 1 ≤ mean (lawWith B.mid D s) fun r => φ r.1 + ind (Bad r.2) :=
  le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) bad_stays D b r hr)).symm.le.trans le_add_self
theorem set_same (M : B.Rows) (t c v) : M.set t c v t c = some v := by simp only [Rows.set, update_self]
theorem set_other (M : B.Rows) {t c t' c'} (v) (h : (⟨t', c'⟩ : Σ t, B.Co t ⊕ B.Cj t) ≠ ⟨t, c⟩) : M.set t c v t' c' = M t' c' := by
  by_cases e : t' = t
  · subst e
    rw [Rows.set, update_self, update_of_ne fun d => h (by rw [d])]
  · rw [Rows.set, update_of_ne e]

section Apart
variable {δ : ℝ} (ok : B.Ok δ)
include ok
theorem cell_inj {k k' l l'} (e : B.cell k l = B.cell k' l') : l = l' := (Prod.mk.inj (Sum.inl_injective (ok.apart (a₁ := .inl (k, l)) (a₂ := .inl (k', l')) e))).2
theorem seed_inj {x x' j j'} (e : B.seed x j = B.seed x' j') : j = j' :=
  (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective (ok.apart (a₁ := .inr (.inl (x, j))) (a₂ := .inr (.inl (x', j'))) e)))).2
theorem stream_inj {s s'} (e : B.stream s = B.stream s') : s = s' :=
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (ok.apart (a₁ := .inr (.inr (.inl s))) (a₂ := .inr (.inr (.inl s'))) e)))
theorem cell_seed (k l x j) : B.cell k l ≠ B.seed x j := fun e => nomatch ok.apart (a₁ := .inl (k, l)) (a₂ := .inr (.inl (x, j))) e
theorem cell_stream (k l s) : B.cell k l ≠ B.stream s := fun e => nomatch ok.apart (a₁ := .inl (k, l)) (a₂ := .inr (.inr (.inl s))) e
theorem seed_stream (x j s) : B.seed x j ≠ B.stream s := fun e => nomatch ok.apart (a₁ := .inr (.inl (x, j))) (a₂ := .inr (.inr (.inl s))) e
end Apart

/-- The real table is that of the middle with the hidden cells added, and the indices outside `U` were not drawn. -/
structure Fits (T T' : Tab B.V) (M : B.Rows) (κ : B.I → B.K) (X : (Σ t, B.Cj t) → Option (B.Fresh × B.Short)) (U : Set (Σ t, B.Cj t)) : Prop where
  open' : ∀ z, ¬ Hidden (κ, X) z → T z = T' z
  own : ∀ l, (T (B.cell (κ (B.ix l)) l)).map (B.read _ l) = M l.1 (.inl l.2)
  new : ∀ j, j ∉ U → X j = none ∧ M j.1 (.inr j.2) = none
section Keeps
variable {δ : ℝ} {T T' : Tab B.V} {M : B.Rows} {κ X U} (f : Fits T T' M κ X U)
include f
theorem Fits.call {z} (hz : ¬ Hidden (κ, X) z) (v) : Fits (update T z (some v)) (update T' z (some v)) M κ X U := by
  refine ⟨fun y hy => ?_, fun l => ?_, f.new⟩
  · by_cases d : y = z
    · subst d; simp
    · simpa only [update_of_ne d] using f.open' y hy
  · rw [update_of_ne fun d => hz (.inl ⟨l, d.symm⟩)]; exact f.own l
theorem Fits.label (ok : B.Ok δ) (l v) : Fits (update T (B.cell (κ (B.ix l)) l) (some v)) T' (M.set l.1 (.inl l.2) (B.read _ l v)) κ X U := by
  refine ⟨fun y hy => ?_, fun l' => ?_, fun j hj => ?_⟩
  · rw [update_of_ne fun d : y = B.cell (κ (B.ix l)) l => hy (.inl ⟨l, d⟩)]; exact f.open' y hy
  · by_cases d : l' = l
    · subst d; simp [set_same]
    · rw [update_of_ne fun e => d (cell_inj ok e)]
      refine (f.own l').trans (set_other M _ fun e => d ?_).symm
      obtain ⟨t, c⟩ := l; obtain ⟨t', c'⟩ := l'
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      cases e; rfl
  · refine ⟨(f.new j hj).1, (set_other M _ fun e => ?_).trans (f.new j hj).2⟩
    obtain ⟨t, c⟩ := l; obtain ⟨t', c'⟩ := j
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    cases e
theorem Fits.drawn (ok : B.Ok δ) {j} (hj : j ∉ U) (x s v w p) : Fits (update (update T (B.seed x j) (some v)) (B.stream s) (some w)) T'
    (M.set j.1 (.inr j.2) p) κ (Secret.note (κ, X) j (x, s)).2 (insert j U) := by
  have now : (Secret.note (κ, X) j (x, s)).2 j = some (x, s) := by rw [note_same, show (κ, X).2 j = none from (f.new j hj).1]; rfl
  refine ⟨fun y hy => ?_, fun l => ?_, fun j' hj' => ?_⟩
  · rw [update_of_ne fun d : y = B.stream s => hy (.inr ⟨j, _, now, .inr d⟩), update_of_ne fun d : y = B.seed x j => hy (.inr ⟨j, _, now, .inl d⟩)]
    exact f.open' y fun h => hy (h.note j (x, s))
  · rw [update_of_ne (cell_stream ok _ _ _), update_of_ne (cell_seed ok _ _ _ _)]
    refine (f.own l).trans (set_other M _ fun e => ?_).symm
    obtain ⟨t, c⟩ := l; obtain ⟨t', c'⟩ := j
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    cases e
  · have a : j' ≠ j := fun e => hj' (e ▸ Set.mem_insert ..)
    have b := f.new j' fun e => hj' (Set.mem_insert_of_mem _ e)
    refine ⟨(note_other (κ, X) a _).trans b.1, (set_other M _ fun e => a ?_).trans b.2⟩
    obtain ⟨t, c⟩ := j; obtain ⟨t', c'⟩ := j'
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    cases e; rfl
end Keeps

theorem near {δ} (ok : B.Ok δ) {φ : α → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1) (κ : B.I → B.K) (D : B.Code α) {n : ℕ} (hn : D.Spent B.price n) {U} (hU : Once D U)
    {T T' : Tab B.V} {M : B.Rows} {X} (f : Fits T T' M κ X U) :
    (mean (lawWith (fun x T => lawWith (ro B.ν) (B.real κ x) T) D T) fun r => φ r.1) ≤
      (mean (lawWith B.mid D (T', M, κ, X)) fun r => φ r.1 + ind (Bad r.2)) + n * .ofReal δ := by
  have le1 (D : B.Code α) (T) : (mean (lawWith (fun x T => lawWith (ro B.ν) (B.real κ x) T) D T) fun r => φ r.1) ≤ 1 := mean_le_one _ fun r => h1 _
  induction D generalizing n U T T' M X with
  | ret a => simp only [mean_ret]; exact le_self_add.trans le_self_add
  | draw l k ih =>
    simp only [mean_draw]; rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) (hU b) f
  | ask x k ih =>
    rcases x with z | l | ⟨j, u⟩
    · by_cases hz : Hidden (κ, X) z
      · refine (le1 ..).trans (le_trans ?_ le_self_add)
        simp only [mean_ask, mid, mean_map]
        exact le_mean _ fun r hr => bad_end φ _ (.inl ⟨z, hz, by show r.2 z ≠ none; rw [(mem_ro _ hr).1]; simp⟩)
      simp only [mean_ask, mid, real, lawWith_call, mean_map]
      have e : T z = T' z := f.open' z hz
      rcases h : T' z with _ | v
      · rw [ro_none _ h, ro_none _ (e.trans h), mean_map, mean_map, ← mean_add_const]
        exact mean_mono _ fun v _ => ih v (hn.2 v) (hU v) (f.call hz v)
      · rw [ro_some _ h, ro_some _ (e.trans h), mean_pure, mean_pure]
        exact ih v (hn.2 v) (hU v) f
    · simp only [mean_ask, mid, real, mean_lawWith_map, lawWith_call, mean_map]
      have w : B.weight l ≤ n := hn.1
      have split : (n : ℝ≥0∞) * .ofReal δ = (n - B.weight l : ℕ) * .ofReal δ + .ofReal (B.weight l * δ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel w]
      rcases h : T (B.cell (κ (B.ix l)) l) with _ | v
      · rw [ro_none _ h, entry_none ((f.own l).symm.trans (congrArg _ h)), mean_map, mean_map, split, ← add_assoc, ← mean_add_const]
        exact near_le (ok.reads _ l) (fun v => le1 ..) fun v => ih _ (hn.2 _) (hU _) (f.label ok l v)
      · rw [ro_some _ h, entry_some ((f.own l).symm.trans (congrArg _ h)), mean_pure, mean_pure]
        exact (ih _ (hn.2 _) (hU _) f).trans (by gcongr; exact_mod_cast Nat.sub_le ..)
    · have two : 2 ≤ n := hn.1
      have new := f.new j hU.1
      have other (j' y) (g : (κ, X).2 j' = some y) : j ≠ j' := fun d => Option.some_ne_none y (g.symm.trans (d ▸ new.1))
      have now (y) : (Secret.note (κ, X) j y).2 j = some y := by rw [note_same, show (κ, X).2 j = none from new.1]; rfl
      let C (x : B.Fresh) (r : B.Short × B.Spare) (y : B.Out) : ℝ≥0∞ :=
        mean (lawWith B.mid (k (y, r.2)) (T', M.set j.1 (.inr j.2) r.2, Secret.note (κ, X) j (x, r.1))) fun r => φ r.1 + ind (Bad r.2)
      have right : (mean (lawWith B.mid (.ask (.inr (.inr (j, u))) k) (T', M, κ, X)) fun r => φ r.1 + ind (Bad r.2)) =
          mean (unif B.Fresh) fun x => mean (unif (B.Short × B.Spare)) fun r => mean (B.noise u) (C x r) := by
        simp only [mean_ask, mid, mean_bind, entry_none new.2, mean_map, mean_unif_prod]; rfl
      have split : (n : ℝ≥0∞) * .ofReal δ = (n - 2 : ℕ) * .ofReal δ + .ofReal δ + .ofReal δ := by
        rw [add_assoc, ← two_mul, ← add_mul]; congr 1; exact_mod_cast (Nat.sub_add_cancel two).symm
      rw [right, ← mean_add_const]
      simp only [mean_ask, real, mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_map, lawWith_call]
      refine mean_mono _ fun x _ => ?_
      by_cases a : T' (B.seed x j) = none
      swap
      · refine (mean_le_one _ fun _ => mean_le_one _ fun _ => le1 ..).trans (le_trans ?_ le_self_add)
        exact le_mean _ fun r _ => le_mean _ fun y _ => bad_end φ _ (.inl ⟨_, .inr ⟨j, _, now _, .inl rfl⟩, a⟩)
      have free : T (B.seed x j) = none := (f.open' _ (by
        rintro (⟨l, e⟩ | ⟨j', y, g, e | e⟩)
        exacts [cell_seed ok _ _ _ _ e.symm, other _ _ g (seed_inj ok e), seed_stream ok _ _ _ e])).trans a
      rw [ro_none _ free, mean_map, split, ← add_assoc, add_assoc _ _ (ENNReal.ofReal δ), ← add_assoc, ← add_assoc, add_assoc (mean _ _), ← mean_add_const]
      refine near_le (ok.firsts x j) (fun v => mean_le_one _ fun _ => le1 ..) fun v => ?_
      have big (b : ∀ y, 1 ≤ C x (B.first x j v) y) (e g : ℝ≥0∞) (hg : g ≤ 1) : g ≤ mean (B.noise u) (C x (B.first x j v)) + e :=
        hg.trans ((le_mean _ fun y _ => b y).trans le_self_add)
      by_cases b : Hidden (κ, X) (B.stream (B.first x j v).1)
      · refine big (fun y => bad_end φ _ (.inr ?_)) _ _ (mean_le_one _ fun _ => le1 ..)
        obtain ⟨l, e⟩ | ⟨j', y', g, e | e⟩ := b
        · exact absurd e.symm (cell_stream ok _ _ _)
        · exact absurd e.symm (seed_stream ok _ _ _)
        · exact ⟨j, j', _, y', other _ _ g, now _, note_keeps g j _, stream_inj ok e⟩
      by_cases c : T' (B.stream (B.first x j v).1) = none
      swap
      · exact big (fun y => bad_end φ _ (.inl ⟨_, .inr ⟨j, _, now _, .inr rfl⟩, c⟩)) _ _ (mean_le_one _ fun _ => le1 ..)
      rw [ro_none _ ((update_of_ne (seed_stream ok _ _ _).symm _ _).trans ((f.open' _ b).trans c)), mean_map, ← add_assoc, ← mean_add_const]
      exact near_le (ok.outs _ u) (fun w => le1 ..) fun w => ih _ (hn.2 _) (hU.2 _) (f.drawn ok hU.1 x _ v w _)

end MoulinTables.Layer.Scheme
