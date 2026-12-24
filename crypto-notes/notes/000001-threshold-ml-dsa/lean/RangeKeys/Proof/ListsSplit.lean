import RangeKeys.Proof.ListsEuf
/-! # A win is a forged vouch, or a win under a key that a party outside the filled places vouched for -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α : Type}

def hashIn (g : (z : Full.Point G X) → z.Ans) : (x : Bytes) → Out := fun x => g (.h x)
theorem fixed_onH (g : (z : Full.Point G X) → z.Ans) (p : P α) : fixed g (onH p) = fixed (V := fun _ => Out) (hashIn g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
section
variable (H : Bytes → Out) (a : Rho × Mat) (pub : Fin Y.n → G.Γ.PK) (f : Forgery Y)
/-- The verdicts on the vouches of a card. -/
def verdicts (n : Fin G.D) : PMF Prop := fixed (V := fun _ => Out) H ((f.L.1 (f.who n)).elim (pure True) fun j =>
  G.Γ.verify (pub j) (Y.str f.L f.pk) (f.vouches n))
def Passed (card : Fin G.D → Prop) : Prop := f.L.Sound ∧ (∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧
  ∀ b ∈ f.sigs.map (Valid H f.pk f.msg), b
theorem mean_passes (φ) : mean (fixed (V := fun _ => Out) H (passes a pub f)) φ =
    mean (each G.D (verdicts H pub f)) fun card => φ (Passed H a f card) := by
  rw [passes, mean_fixed_bind, fixed_each']
  refine congrArg _ (funext fun card => ?_)
  rw [mean_fixed_bind, fixed_mapM (φ := Valid H f.pk f.msg) _ (fun _ => rfl), mean_pure]; exact mean_pure _ _
end
/-- The card holds a vouch of identity `j` on a string that `j` may not sign. -/
def Unvouched (f : Forgery Y) (s : State Y) (j : Fin Y.n) : Prop :=
  f.L.1 (f.who (f.slot j)) = some j ∧ ¬ s.MaySign j (Y.str f.L f.pk)
theorem some_unfilled (h : Y.Fit E w) (L : Listing Y) (who : Fin G.D ↪ Party G) : ∃ n, ¬ L.Filled (who n) := by
  by_contra hn
  push Not at hn
  have : univ.map who ⊆ ({i | L.Filled i} : Finset (Party G)) := fun j hj => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hj; exact mem_filter.2 ⟨mem_univ _, hn i⟩
  have h1 := card_le_card this
  rw [card_filled h, card_map, card_univ, Fintype.card_fin] at h1
  exact absurd h1 (by simp [Setting.D])
theorem split_win (h : Y.Fit E w) {a : Rho × Mat} {f : Forgery Y} {s : State Y} (hs : Sure a s) (hL : f.L.Sound) :
    (∃ j ∈ (univ : Finset (Fin Y.n)), Unvouched f s j) ∨
      ∃ i, ¬ f.L.Filled i ∧ (i, Y.str f.L f.pk) ∈ (s.steps f.L).1.vouched := by
  obtain ⟨n, hn⟩ := some_unfilled h f.L f.who
  by_cases v : (f.who n, Y.str f.L f.pk) ∈ (s.steps f.L).1.vouched
  · exact .inr ⟨_, hn, v⟩
  obtain ⟨j, hj⟩ : ∃ j, f.L.1 (f.who n) = some j :=
    Option.ne_none_iff_exists'.1 fun c => hn (turn_bad h hL _ (mem_filter.2 ⟨mem_univ _, c⟩))
  have ex : ∃ i, f.L.1 (f.who i) = some j := ⟨n, hj⟩
  refine .inl ⟨j, mem_univ _, by rw [Forgery.slot, dif_pos ex]; exact ex.choose_spec, ?_⟩
  rintro (⟨L, i, e, c⟩ | c)
  · obtain ⟨κ, t, terms, -, e'⟩ := (hs L).vouched _ c
    obtain rfl := (h.names _ _ _ _ e').1
    exact v (hL.2 _ _ _ e hj ▸ c)
  · exact c _ _ hL rfl

/-- The identity keys, the adversary's output and the last state. -/
def middle (a : Rho × Mat) (𝒜 : Adversary Y X) : Full.Code G X (Ring Y × Forgery Y × State Y) := do
  let k ← each Y.n fun _ => onH G.Γ.keygen
  (k, ·) <$> ((𝒜 (a, fun i => (k i).1)).serve (host a) .empty).via (below fun i => (k i).2)
theorem middle_sure (a : Rho × Mat) (𝒜 : Adversary Y X) : Leaves (fun r => Sure a r.2.2) (middle a 𝒜) :=
  leaves_any _ fun _ => RangeKeys.leaves_bind (leaves_via (leaves_serve_inv (I := Sure a)
    (fun x _ h => leaves_mono (host_sure a x h) fun _ => And.left) _ (sure_empty a)) _) fun _ => id
variable (g : (z : Full.Point G X) → z.Ans) (𝒜 : Adversary Y X)
/-- The mean of `φ` over the matrix, the run and the verdicts on the vouches. -/
def overRun (φ : Rho × Mat → Forgery Y → State Y → (Fin G.D → Prop) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (fixed g (middle a 𝒜)) fun r =>
    mean (each G.D (verdicts (hashIn g) (fun i => (r.1 i).1) r.2.1)) (φ a r.2.1 r.2.2)
theorem over_game : mean (fixed g (game 𝒜)) ind = overRun g 𝒜 fun a f s card =>
    ind (Passed (hashIn g) a f card ∧ #(s.held a f) < f.sigs.length) := by
  simp only [game, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_onH, mean_passes,
    Hop.fixed_pure, mean_pure]
theorem over_kept : mean (fixed g (Kept <$> run 𝒜)) ind = overRun g 𝒜 fun a f s card =>
    ind (Kept (a, f, Passed (hashIn g) a f card, s)) := by
  simp only [run, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_onH, mean_passes,
    Hop.fixed_pure, mean_pure]
theorem over_euf (j : Fin Y.n) :
    (overRun g 𝒜 fun _ f s card => ind (card (f.slot j) ∧ Unvouched f s j)) ≤ mean (fixed g (eufGame 𝒜 j)) ind := by
  simp only [eufGame, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_each']
  rw [mean_comm (fixed g (onH G.Γ.keygen))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ j]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun i => (update k j k₀ i).1) = update (fun i => (k i).1) j k₀.1 := funext fun i => by
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  rw [← logged_fst j k k₀ _ [], mean_fixed_map, pub]
  refine mean_mono _ fun r hr => ?_
  have al := (fixed_leaves g (logged_run j k₀.2 k a _) r hr).2
  rw [mean_coord _ (r.1.1.slot j) fun v => ind (v ∧ Unvouched r.1.1 r.1.2 j), fixed_onH]
  by_cases u : Unvouched r.1.1 r.1.2 j
  · rw [verdicts, u.1, Option.elim_some, update_self]
    exact mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, fun c => u.2 (al _ c)⟩
  · exact (mean_le _ fun v _ => (ind_neg fun h => u h.2).le).trans zero_le
theorem splits : Splits := by
  intro G Y X E w h 𝒜
  have key := averaged_sum Full.Point.law univ (game 𝒜) (eufGame 𝒜) (Kept <$> run 𝒜) (pure false) fun g => by
    rw [over_game, over_kept]
    refine le_trans ?_ (le_add_right (add_le_add (sum_le_sum fun j _ => over_euf g 𝒜 j) le_rfl))
    simp only [overRun, ← mean_sum, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => mean_mono _ fun card _ => ?_
    have hs := fixed_leaves g (middle_sure a 𝒜) r hr
    refine (ind_mono fun x => ?_).trans ((ind_or_le ..).trans (add_le_add (ind_exists_mem_le ..) le_rfl))
    rcases split_win h hs x.1.1 with ⟨j, hj, u⟩ | v
    · exact .inl ⟨j, hj, x.1.2.1 _, u⟩
    · exact .inr ⟨x.1, v, x.2⟩
  have ne {α : Type} (p : PMF α) (x) : p x ≠ ⊤ := PMF.apply_ne_top _ _
  have s : ∑ j, lazy Full.Point.law (eufGame 𝒜 j) (fun _ => none) True ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ne _ _
  have z : lazy (Full.Point.law (G := G) (X := X)) (pure false) (fun _ => none) true = 0 := by simp [lazy_pure]
  rw [z, add_zero] at key
  have := toReal_le_add s (ne _ _) key
  rw [ENNReal.toReal_sum fun _ _ => ne _ _] at this
  refine this.trans (le_of_eq ?_)
  rw [forged, kept]
  congr 1
  exact sum_congr rfl fun j _ => (euf_eq 𝒜 j).symm
end RangeKeys.Lists
