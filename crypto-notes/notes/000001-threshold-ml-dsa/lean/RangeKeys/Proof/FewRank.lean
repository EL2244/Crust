import RangeKeys.Proof.FewRankWithin
/-! # A guess among the names costs no more than a guess among the ranks -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β σ : Type} (E : Fin G.f ↪ Party G) (𝒜 : RangeKeys.Adversary G)

/-- The reduction's run after the matrix is drawn, for a way `M` to meet needs. -/
def runWith (M : Pairs G → (x : Need G ⊕ Party G × Bytes) → σ → RangeKeys.Lower G (RangeKeys.Below G x × σ)) (s0 : σ) (a : Rho × Mat) :
    RangeKeys.Lower G (Keys G × (RangeKeys.Forgery G × RangeKeys.State G) × σ) := do
  let k ← each G.N fun _ => G.Γ.keygen.via RangeKeys.lowH
  ((fun j => (k j).1), ·) <$> ((𝒜 (a, fun j => (k j).1)).serve (RangeKeys.host a) .empty).serve (M k) s0
/-- The way of `toRank`. -/
def meetRank (j : ℕ) (a : Rho × Mat) (k : Pairs G) : (x : Need G ⊕ Party G × Bytes) → List (Fin G.U) × Shown G →
    RangeKeys.Lower G (RangeKeys.Below G x × List (Fin G.U) × Shown G)
  | .inl y, K => (fun r => (r.1, ranked K.1 y, r.2)) <$> simulated E a.2 (ranked K.1 y)[j]? y K.2
  | .inr y, K => (·, K) <$> (G.Γ.sign (k y.1).2 y.2).via RangeKeys.lowH
theorem simRun_eq (τ : Option (Fin G.U)) (a : Rho × Mat) :
    simRun E τ 𝒜 a = runWith 𝒜 (fun k => meetAll RangeKeys.lowH (fun A x u => simulated E A τ x u) a.2 k) (fun _ => none) a := rfl
theorem toRank_run (j : ℕ) (a : Rho × Mat) : toRank E 𝒜 j a =
    aside Own.law ((fun r => (r.2.1.1.msg, r.2.1.1.sigs)) <$> runWith 𝒜 (meetRank E j a) ([], fun _ => none) a) := by
  simp only [toRank, runWith, _root_.map_bind, Functor.map_map, bind_pure_comp]
  congr 1; refine congrArg _ (funext fun k => ?_); congr 2; funext x K; cases x <;> rfl
def rankRun (j : ℕ) : OnCells G Prop := do
  let a ← sample (unif (Rho × Mat)); let r ← (runWith 𝒜 (meetRank E j a) ([], fun _ => none) a).serve (signing a) (start G)
  RangeKeys.onH (winsWith G.signer call a (r.1.2.1.1.msg, r.1.2.1.1.sigs) r.2.t r.2.sessions)
theorem rank_eq (j : ℕ) : ShortLived.chance G.signer (toRank E 𝒜 j) =
    (mean (lazy (Cell.law G) (rankRun E 𝒜 j) fun _ => none) ind).toReal := by
  have m := moved _ _ _ _ _ (fun _ : Bytes => unif Out) Own.law (rankRun E 𝒜 j) (fun _ => none) fun _ => none
  have e : lateGame G.signer (toRank E 𝒜 j) = Prod.fst <$> (rankRun E 𝒜 j).serve (keeps Own.law) fun _ => none := by
    simp only [lateGame, rankRun, serve_seq (keeps Own.law) (sample _), serve_sample, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    refine Eq.trans ?_ (signing_keeps a (runWith 𝒜 (meetRank E j a) ([], fun _ => none) a) (fun r st =>
      winsWith G.signer call a (r.2.1.1.msg, r.2.1.1.sigs) st.t st.sessions) (start G) fun _ => none).symm
    rw [toRank_run, aside]
    show Prog.serve (late a) _ (start G) >>= _ = _
    simp only [serve_map, Functor.map_map, bind_map_left]
  rw [chance_late, Pr, law_eq_lazy, e, m, mean_ind_true]
  congr 3 <;> (funext z; rcases z with z | z <;> rfl)

/-! ## Sums under random oracles, from sums under fixed ones -/
theorem mean_sample_bind {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {ι : Type} (q : PMF ι) (f : ι → Prog Z V Prop) (φ) :
    mean (lazy ν (sample q >>= f) fun _ => none) φ = mean q fun i => mean (lazy ν (f i) fun _ => none) φ := by
  show mean (lazy ν (.draw q f) _) φ = _
  rw [lazy_draw, mean_bind]
theorem fixed_sample_bind {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {ι : Type} (q : PMF ι) (f : ι → Prog Z V Prop) (φ) :
    mean (fixed g (sample q >>= f)) φ = mean q fun i => mean (fixed g (f i)) φ := by
  show mean (q.bind fun b => fixed g (f b)) φ = _
  rw [mean_bind]
theorem sum_unif {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → ℝ≥0∞) : (Fintype.card ι : ℝ≥0∞) * mean (unif ι) F = ∑ i, F i := by
  rw [mean_unif, ENNReal.mul_div_cancel' (by simp) (by simp)]
theorem lazy_sum_le {ι ι' : Type} [Fintype ι] [Fintype ι'] (p : ι → OnCells G Prop) (p' : ι' → OnCells G Prop)
    (h : ∀ g : Cells G, ∑ i, mean (fixed g (p i)) ind ≤ ∑ j, mean (fixed g (p' j)) ind) :
    ∑ i, mean (lazy (Cell.law G) (p i) fun _ => none) ind ≤ ∑ j, mean (lazy (Cell.law G) (p' j) fun _ => none) ind := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let q' (o : Option ι') : OnCells G Prop := o.elim (pure False) p'
  have zl : mean (lazy (Cell.law G) (pure False : OnCells G Prop) fun _ => none) ind = 0 := by simp [lazy_pure, ind]
  have zf (g : Cells G) : mean (fixed g (pure False : OnCells G Prop)) ind = 0 := by simp [Hop.fixed_pure, ind]
  have a := averaged _ _ _ _ (Cell.law G) (sample (unif ι) >>= p) (sample (unif (Option ι')) >>= q')
    (fun b => (Fintype.card ι : ℝ≥0∞) * ind b) (fun b => (Fintype.card (Option ι') : ℝ≥0∞) * ind b) fun g => by
      show mean _ _ ≤ mean _ _
      rw [mean_mul, mean_mul, fixed_sample_bind, fixed_sample_bind, sum_unif, sum_unif, Fintype.sum_option]
      simpa [q', zf] using h g
  change mean _ _ ≤ mean _ _ at a
  rw [mean_mul, mean_mul, mean_sample_bind, mean_sample_bind, sum_unif, sum_unif, Fintype.sum_option] at a
  simpa [q', zl] using a

/-! ## At fixed cells -/
variable (g : Cells G) {u : ℕ}
theorem nest_fixed {Q Q' γ τ' : Type} {R : Q → Type} {R' : Q' → Type} {Z : Type} {V : Z → Type} (g : (z : Z) → V z)
    (M : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (y : Q') → τ' → Prog Z V (R' y × τ')) (P : Prog Q R γ) (s0 : σ) (st : τ') :
    fixed g ((P.serve M s0).serve h st) = (lawWith (fun x s => fixed g (Law.nest M h x s)) P (s0, st)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [serve_serve_pair, Hop.fixed_map, fixed_serve']; rfl
theorem mean_run (a : Rho × Mat) (M : Pairs G → (x : Need G ⊕ Party G × Bytes) → σ → RangeKeys.Lower G (RangeKeys.Below G x × σ))
    (s0 : σ) (st : Signs G) (F : (Keys G × (RangeKeys.Forgery G × RangeKeys.State G) × σ) × Signs G → ℝ≥0∞) :
    mean (fixed g ((runWith 𝒜 M s0 a).serve (signing a) st)) F =
      mean (fixed g ((each G.N fun _ => G.Γ.keygen.via RangeKeys.lowH).serve (signing a) st)) fun ks =>
        mean (lawWith (fun x s => fixed g (Law.nest (M ks.1) (signing a) x s))
          ((𝒜 (a, fun j => (ks.1 j).1)).serve (RangeKeys.host a) .empty) (s0, ks.2))
          fun r => F (((fun j => (ks.1 j).1), r.1, r.2.1), r.2.2) := by
  simp only [runWith, serve_seq, serve_map, Hop.fixed_bind, Hop.fixed_map, mean_bind, mean_map]
  refine congrArg _ (funext fun ks => ?_)
  rw [nest_fixed, mean_map]
theorem keys_keep (a : Rho × Mat) (st : Signs G) :
    Leaves (fun r => r.2 = st) ((each G.N fun _ => G.Γ.keygen.via RangeKeys.lowH).serve (signing a) st) :=
  keeps_signer a (only_each fun _ => only_via (only_true _) fun _ _ => only_call fun m e => by cases e; rfl) st
def hostAt (a : Rho × Mat) (k : Pairs G) (τ : Option (Fin G.U)) (x : Need G ⊕ Party G × Bytes) (s : Shown G × Signs G) :=
  fixed g (Law.nest (meetAll RangeKeys.lowH (fun A y u => simulated E A τ y u) a.2 k) (signing a) x s)
def winAt (a : Rho × Mat) (r : RangeKeys.Forgery G × RangeKeys.State G) (st : Signs G) : ℝ≥0∞ :=
  mean (fixed g (RangeKeys.onH (winsWith G.signer call a (r.1.msg, r.1.sigs) st.t st.sessions))) ind
theorem hostAt_off (a k τ) (x : Need G ⊕ Party G × Bytes) (s) (h : ∀ κ, touchQ x = some κ → τ ≠ some κ) :
    hostAt E g a k τ x s = hostAt E g a k none x s := by
  rcases x with y | y
  · show fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulated E a.2 τ y s.1).serve (signing a) s.2) =
      fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulated E a.2 none y s.1).serve (signing a) s.2)
    rw [sim_off E a.2 τ y h]
  · rfl
theorem winAt_zero (a r) {st : Signs G} (h : st.t = none) : winAt g a r st = 0 := by
  simp [winAt, h, winsWith, RangeKeys.onH, Hop.fixed_pure, ind]
theorem rankAt_eq (a k j) (x : Need G ⊕ Party G × Bytes) (s : List (Fin G.U) × Shown G × Signs G) :
    fixed g (Law.nest (meetRank E j a k) (signing a) x ((s.1, s.2.1), s.2.2)) =
      (rankHost touchQ (hostAt E g a k) j x s).map fun r => (r.1, (r.2.1, r.2.2.1), r.2.2.2) := by
  rcases x with y | y
  · simp only [rankHost, hostAt, Law.nest, meetRank, meetAll, serve_map, Hop.fixed_map, PMF.map_comp, grow_ranked]
    rfl
  · simp only [rankHost, hostAt, Law.nest, meetRank, meetAll, serve_map, Hop.fixed_map, PMF.map_comp, grow_sign]
    rfl
theorem fixedLeaves {Z γ : Type} {V : Z → Type} (g : (z : Z) → V z) {P : γ → Prop} {p : Prog Z V γ} (h : Leaves P p) :
    ∀ x ∈ (fixed g p).support, P x := by
  induction p with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
theorem hostAt_keep (a k) (x : Need G ⊕ Party G × Bytes) (s : Shown G × Signs G) :
    ∀ r ∈ (hostAt E g a k none x s).support, r.2.2 = s.2 := by
  have ok : Only hashOnly (meetAll RangeKeys.lowH (fun A y u => simulated E A none y u) a.2 k x s.1) := by
    rcases x with y | y
    · exact (plain_none E a.2 y).run s.1
    · exact only_map _ (only_via (only_true _) fun _ _ => only_call fun m e => by cases e; rfl)
  exact fixedLeaves g (RangeKeys.leaves_bind (keeps_signer a ok s.2) fun r hr => hr)
theorem sum_at (hN : ∀ i, Names asked (𝒜 i) u) :
    ∑ τ, mean (fixed g (rightRun E τ 𝒜)) ind ≤ ∑ j : Fin u, mean (fixed g (rankRun E 𝒜 j)) ind := by
  have l1 (τ) : mean (fixed g (rightRun E τ 𝒜)) ind = mean (unif (Rho × Mat)) fun a =>
      mean (fixed g ((each G.N fun _ => G.Γ.keygen.via RangeKeys.lowH).serve (signing a) (start G))) fun ks =>
        val (H := hostAt E g a ks.1) (fun r s => winAt g a r s.2) (some τ)
          ((𝒜 (a, fun j => (ks.1 j).1)).serve (RangeKeys.host a) .empty) (fun _ => none, ks.2) := by
    rw [rightRun, fixed_sample_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [Hop.fixed_bind, mean_bind, simRun_eq, mean_run]; rfl
  have l2 (j : ℕ) : mean (fixed g (rankRun E 𝒜 j)) ind = mean (unif (Rho × Mat)) fun a =>
      mean (fixed g ((each G.N fun _ => G.Γ.keygen.via RangeKeys.lowH).serve (signing a) (start G))) fun ks =>
        valRank (touch := touchQ) (H := hostAt E g a ks.1) (fun r s => winAt g a r s.2) j
          ((𝒜 (a, fun j => (ks.1 j).1)).serve (RangeKeys.host a) .empty) ([], fun _ => none, ks.2) := by
    rw [rankRun, fixed_sample_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [Hop.fixed_bind, mean_bind, mean_run]
    refine congrArg _ (funext fun ks => ?_)
    have e := lawWith_shape (fun s : List (Fin G.U) × Shown G × Signs G => ((s.1, s.2.1), s.2.2))
      (h := rankHost touchQ (hostAt E g a ks.1) j)
      (h' := fun x s => fixed g (Law.nest (meetRank E j a ks.1) (signing a) x s)) (fun x s => rankAt_eq E g a ks.1 j x s)
      ((𝒜 (a, fun j => (ks.1 j).1)).serve (RangeKeys.host a) .empty) ([], fun _ => none, ks.2)
    rw [show (([], fun _ => none), ks.2) = (fun s : List (Fin G.U) × Shown G × Signs G => ((s.1, s.2.1), s.2.2))
      ([], fun _ => none, ks.2) from rfl, e, mean_map]
    rfl
  rw [Fintype.sum_congr _ _ l1, ← mean_sum]
  rw [show ∑ j : Fin u, mean (fixed g (rankRun E 𝒜 j)) ind = ∑ j ∈ range u, mean (fixed g (rankRun E 𝒜 j)) ind from
    (sum_range fun j => mean (fixed g (rankRun E 𝒜 j)) ind).symm, sum_congr rfl fun j _ => l2 j, ← mean_sum]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_sum, ← mean_sum]
  refine mean_mono _ fun ks hks => ?_
  have st : ks.2 = start G := fixedLeaves g (keys_keep a (start G)) ks hks
  exact sum_le_ranks (touch := touchQ) (H := hostAt E g a ks.1) (fun r s => winAt g a r s.2)
    (fun τ x s h => hostAt_off E g a ks.1 τ x s h) (fun s => s.2.t = none)
    (fun x s z r hr => (hostAt_keep E g a ks.1 x s r hr).symm ▸ z) (fun r s z => winAt_zero g a r z) u _ _
    (by rw [st]; rfl) (within_names a u _ (hN _) _)
omit g in
theorem _root_.RangeKeys.Lists.ranks : Ranks := fun G E w _ 𝒜 u hN => by
  have ne (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ind_ne_top p id
  simp only [RangeKeys.right_eq, rank_eq]
  rw [← ENNReal.toReal_sum fun τ _ => ne _, ← ENNReal.toReal_sum fun j _ => ne _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => ne _) ?_
  rw [sum_range fun j => mean (lazy (Cell.law G) (rankRun E 𝒜 j) fun _ => none) ind]
  exact lazy_sum_le (p := fun τ => rightRun E τ 𝒜) (p' := fun j : Fin u => rankRun E 𝒜 j) fun g => sum_at E 𝒜 g hN
end RangeKeys.Lists
