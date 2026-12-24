import Freshet.Dealing.Proof.ShowingLeaves
/-! # The showing of leaves: steps that give the same reply

The reduction's notes are *good* when, at each link between honest parties whose salt it has drawn, its table of the hash
holds the given leaf at the true point. From good notes, each read of a salt or of a leaf by the game's host gives the
reply that the reduction gives (`Same`), also in loops. A call of the hash by the adversary does so too, but for the
chance `2^-256` that it holds a salt that the reduction has not drawn (`sim_leaf`). -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β υ : Type}

/-- What the reduction noted of the corrupt parties' shares. -/
abbrev Held (G : Setting) := Fin G.U → Party G → Option (G.C → Lot G → Share G)
/-- At each shown link between honest parties the hash gives the leaf that was given. -/
def Planted (sh : Place G → Share G) (n : Notes G) : Prop :=
  ∀ p r, Hon p → n.salt p = some r → ∃ v, n.given p = some v ∧ n.leaf (p, r, sh p) = some v
/-- The notes hold the corrupt shares `H`, and the hash is set at each shown link. -/
def Good (sh : Place G → Share G) (H : Held G) (n : Notes G) : Prop := n.held = H ∧ Planted sh n
variable {sh : Place G → Share G} {T : BTab G} {hb : (x : Dealing.Move G) → υ → PMF (x.Reply × υ)} {u : υ} {H : Held G}
  {n : Notes G}

theorem card_salt : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- **A call of the hash of leaves.** It tests one salt. -/
theorem sim_leaf (g : Good sh H n) (p : Place G) (r : Salt) (x : Share G) :
    Sim sh T hb u (if Hon p then (2 ^ 256)⁻¹ else 0) n (read (.leaf p r x)) (leafAt (p, r, x) n) fun v r' =>
      r'.1 = v ∧ Good sh H r'.2 := fun k B hB => by
  have hit : across n.salt (fun σ => ind (Hon p ∧ n.salt p = none ∧ σ p = r)) ≤ if Hon p then (2 ^ 256)⁻¹ else 0 := by
    by_cases h : Hon p ∧ n.salt p = none
    · rw [if_pos h.1, ← card_salt, ← across_hit h.2 r]
      exact across_mono fun σ _ => ind_mono fun c => c.2.2
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← across_const n.salt 0]
      exact across_congr fun σ _ => ind_neg fun c => h ⟨c.1, c.2.1⟩
  have key : ∀ (f : (Place G → Salt) → ℝ≥0∞) (c : ℝ≥0∞), across n.salt f ≤ c →
      (∀ σ, Takes n.salt σ → ¬ (Hon p ∧ n.salt p = none ∧ σ p = r) →
        val Point.law (read (.leaf p r x) >>= k) (lift sh T σ n.given n.leaf) ≤ f σ) →
      Phi sh T n (read (.leaf p r x) >>= k) ≤ c + if Hon p then (2 ^ 256)⁻¹ else 0 := fun f c hc hf => by
    refine le_trans (across_mono fun σ t => ?_) ((across_add n.salt f _).le.trans (add_le_add hc hit))
    by_cases b : Hon p ∧ n.salt p = none ∧ σ p = r
    · rw [ind_pos b]; exact (val_le_one _ _ _).trans le_add_self
    · exact (hf σ t b).trans le_self_add
  -- at a true point whose salt is not hidden, the reduction's table holds the given leaf
  have shown : ∀ σ, Takes n.salt σ → ¬ (Hon p ∧ n.salt p = none ∧ σ p = r) → Genuine sh σ (p, r, x) →
      ∃ v, n.given p = some v ∧ n.leaf (p, r, x) = some v := fun σ t b c => by
    rcases h : n.salt p with _ | r₀
    · exact absurd ⟨c.1, h, c.2.1.symm⟩ b
    · obtain ⟨hp, e1, e2⟩ := c
      simp only at e1 e2
      rw [e2, e1, t p r₀ h]; exact g.2 p r₀ hp h
  rw [leafAt]
  rcases h : n.leaf (p, r, x) with _ | v
  · simp only []
    rw [mean_lawWith_sample_seq]
    refine key (fun σ => mean (unif Dig) fun v =>
      val Point.law (k v) (lift sh T σ n.given (update n.leaf (p, r, x) (some v)))) _ ?_ fun σ t b => ?_
    · rw [across_mean]
      refine mean_mono _ fun v _ => ?_
      rw [mean_lawWith_pure]
      refine hB v (v, { n with leaf := update n.leaf (p, r, x) (some v) }) ⟨rfl, g.1, fun p' r' hp hs => ?_⟩
      obtain ⟨w, e1, e2⟩ := g.2 p' r' hp hs
      refine ⟨w, e1, ?_⟩
      show update n.leaf (p, r, x) (some v) (p', r', sh p') = some w
      rw [update_of_ne, e2]
      intro e; rw [e, h] at e2; cases e2
    · have c : ¬ Genuine sh σ (p, r, x) := fun c => by
        obtain ⟨v, -, e⟩ := shown σ t b c
        rw [h] at e; cases e
      rw [read, val_none Point.law (z := .leaf p r x) (T := lift sh T σ n.given n.leaf) ((if_neg c).trans h)]
      refine mean_mono _ fun v _ => le_of_eq ?_
      rw [lift, tab_leaf, planted_other c]; rfl
  · simp only []
    rw [mean_lawWith_pure]
    refine key (fun σ => val Point.law (k v) (lift sh T σ n.given n.leaf)) _ (hB v (v, n) ⟨rfl, g⟩) fun σ t b => ?_
    refine (val_some Point.law (z := .leaf p r x) (T := lift sh T σ n.given n.leaf) ?_ k).le
    show planted sh σ n.given n.leaf (p, r, x) = some v
    rw [planted]
    split
    · rename_i c
      obtain ⟨w, e1, e2⟩ := shown σ t b c
      rw [h] at e2; exact e1.trans e2.symm
    · exact h

variable (sh T hb u H)
/-- From good notes the game's step and the reduction's give the same reply, and the notes stay good. -/
def Same (P : Code G α) (P' : Lower G α) : Prop :=
  ∀ n, Good sh H n → Sim sh T hb u 0 n P (P'.run n) fun a r => r.1 = a ∧ Good sh H r.2
variable {sh T hb u H}
theorem Same.pure (a : α) : Same sh T hb u H (Pure.pure a) (Pure.pure a) := fun _ g => Sim.pure (fun _ => le_rfl) ⟨rfl, g⟩
theorem Same.bind {P : Code G α} {P' : Lower G α} {K : α → Code G β} {K' : α → Lower G β} (h : Same sh T hb u H P P')
    (h' : ∀ a, Same sh T hb u H (K a) (K' a)) : Same sh T hb u H (P >>= K) (P' >>= K') := fun n g => by
  rw [st_bind]
  exact (h n g).bind fun a r hr => by rw [hr.1]; exact h' a r.2 hr.2
theorem Same.map {P : Code G α} {P' : Lower G α} (f : α → β) (h : Same sh T hb u H P P') :
    Same sh T hb u H (f <$> P) (f <$> P') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Same.each {m : ℕ} {f : Fin m → Code G α} {f' : Fin m → Lower G α} (h : ∀ i, Same sh T hb u H (f i) (f' i)) :
    Same sh T hb u H (each m f) (each m f') := by
  induction m with
  | zero => exact .pure _
  | succ m ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
/-- The salt of a link with a corrupt end. -/
theorem same_salt {p : Place G} (hp : ¬ Hon p) : Same sh T hb u H (read (.salt p)) (saltAt p) := fun n g =>
  (sim_salt p).mono fun r r' h => ⟨h.1, by
    rw [h.2.1]
    refine ⟨g.1, fun p' r₀ hp' hs => g.2 p' r₀ hp' ?_⟩
    rwa [show ({ n with salt := update n.salt p (some r) } : Notes G).salt p' = n.salt p' from
      update_of_ne (fun e : p' = p => hp (e ▸ hp')) _ _] at hs⟩
/-- The hash of leaves at a link with a corrupt end. -/
theorem same_leaf {p : Place G} (hp : ¬ Hon p) (r : Salt) (x : Share G) :
    Same sh T hb u H (read (.leaf p r x)) (leafAt (p, r, x)) := fun n g => by
  have := sim_leaf (T := T) (hb := hb) (u := u) g p r x
  rwa [if_neg hp] at this
/-- The leaf of a link between honest parties is the one that the reduction gives. -/
theorem same_given {p : Place G} (hp : Hon p) :
    Same sh T hb u H (read (.salt p) >>= fun r => read (.leaf p r (sh p))) (givenAt p) := fun n g k B hB => by
  refine sim_early (sh := sh) (T := T) hp (fun _ => (read (.salt p) >>= fun r => read (.leaf p r (sh p))) >>= k) B
    fun _ r' h => le_trans (le_of_eq ?_) (hB r'.1 r' ⟨rfl, ?_⟩)
  · refine across_congr fun σ _ => ?_
    rw [LawfulMonad.bind_assoc, read, val_some Point.law (z := .salt p) (T := lift sh T σ r'.2.given r'.2.leaf) rfl]
    refine val_some Point.law (z := .leaf p (σ p) (sh p)) (T := lift sh T σ r'.2.given r'.2.leaf)
      ((planted_at hp).trans ?_) k
    rw [h.1]; exact update_self ..
  · rw [h.1]
    refine ⟨g.1, fun p' r₀ hp' hs => ?_⟩
    obtain ⟨v, e1, e2⟩ := g.2 p' r₀ hp' hs
    refine ⟨v, ?_, e2⟩
    show update n.given p (some r'.1) p' = some v
    by_cases e : p' = p
    · subst e; rw [update_self, h.2 v e1]
    · rw [update_of_ne e, e1]
/-- The share that the reduction computes for a shown spare. -/
def shownShare (H : Held G) (p : Place G) (x : Pair) : Share G :=
  Views.shareOf (St := G.views) (modq x.1) (fun c => ((H p.1 p.2.1).map fun h => h c p.2.2.2).getD 0) p.2.2.1
theorem showOne_run (p : Place G) (x : Pair) (n : Notes G) : (showOne p x).run n = saltAt p n >>= fun r =>
    givenAt p r.2 >>= fun v => pure ((r.1, shownShare n.held p x),
      { v.2 with leaf := update v.2.leaf (p, r.1, shownShare n.held p x) (some v.1) }) := rfl
/-- **A shown spare.** The reduction draws the salt now, and sets the hash to give the leaf. -/
theorem same_show {p : Place G} (hp : Hon p) {x : Pair} (hx : shownShare H p x = sh p) :
    Same sh T hb u H ((fun r => (r, sh p)) <$> read (.salt p)) (showOne p x) := fun n g => by
  rw [showOne_run, g.1, hx, ← bind_pure_comp]
  refine (sim_salt p).bind fun r r' h => ?_
  rw [← pure_bind () fun _ => (pure (r, sh p) : Code G _)]
  refine (sim_early hp).bind fun _ v hv => ?_
  obtain ⟨r₁, n₁⟩ := r'
  obtain ⟨v, n₂⟩ := v
  dsimp only at h hv ⊢
  obtain ⟨rfl, rfl, -⟩ := h
  obtain ⟨rfl, -⟩ := hv
  refine Sim.pure (fun q => (across_congr fun σ t => ?_).le) ⟨rfl, g.1, fun p' r₀ hp' hs => ?_⟩
  · have : σ p = r₁ := t p r₁ (update_self ..)
    subst this
    simp only [lift]
    rw [planted_over hp]
  · simp only at hs ⊢
    by_cases e : p' = p
    · subst e
      rw [update_self] at hs; cases hs
      exact ⟨v, update_self .., update_self ..⟩
    · rw [update_of_ne e] at hs
      obtain ⟨w, e1, e2⟩ := g.2 p' r₀ hp' hs
      exact ⟨w, (update_of_ne e _ _).trans e1, (update_of_ne (fun c => e (congrArg Prod.fst c)) _ _).trans e2⟩
end Freshet.Dealing.Showing
