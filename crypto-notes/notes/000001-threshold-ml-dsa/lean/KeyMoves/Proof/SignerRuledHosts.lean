import KeyMoves.Proof.SignerRuledUse

/-! # Vaults side by side under a fixed hash, and the chance that a coin is guessed -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables MoulinTables.Ruled
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew} {α β : Type} {Q : ℕ} {g : Bytes → Out} {key : Key} {N : Counts} {τ : ι → Type}

variable (g) in
/-- Hosts of the vaults' calls side by side, beside the function `g`. -/
def side (h : (i : ι) → (x : Ask (s i).p) → τ i → PMF (x.Reply × τ i)) : (x : Bytes ⊕ VaultCalls s) → ((i : ι) → τ i) → PMF (Rep s x × ((i : ι) → τ i))
  | .inl x, z => .pure (g x, z)
  | .inr x, z => (h x.1 x.2 (z x.1)).map fun r => (r.1, update z x.1 r.2)
variable {h : (i : ι) → (x : Ask (s i).p) → τ i → PMF (x.Reply × τ i)}
theorem lawWith_emb {i : ι} (c : Code (s i).p α) (z : (i : ι) → τ i) :
    lawWith (side g h) (c.via (emb s i)) z = (lawWith (withHash g (h i)) c (z i)).map fun r => (r.1, update z i r.2) := by
  induction c generalizing z with
  | ret a => simp only [Prog.via, lawWith, PMF.pure_map, update_eq_self]
  | draw p k ih => simp only [Prog.via, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    rcases x with x | x
    · show (PMF.pure (g x, z)).bind _ = ((PMF.pure (g x, z i)).bind _).map _
      rw [PMF.pure_bind, PMF.pure_bind]; exact ih _ z
    · show (PMF.map _ _).bind _ = ((h i x (z i)).bind _).map _
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun r => (ih r.1 _).trans ?_)
      simp only [update_self, update_idem]
/-- A property of each book with its host holds at the end. -/
theorem around_inv {Inv : (i : ι) → Book (s i).p → τ i → Prop} (step : ∀ i Q x B t, Inv i B t →
      ∀ r ∈ (lawWith (withHash g (h i)) (Book.step (s i).C (s i).C' Q x B) t).support, Inv i r.1.2 r.2) (A : KeyMoves.Forger s α) {z : (i : ι) → τ i}
    (start : ∀ i, Inv i {} (z i)) : ∀ r ∈ (lawWith (side g h) (aroundAll s Q A) z).support, ∀ i, Inv i (r.1.2.1 i) (r.2 i) := by
  refine lawWith_serve_inv (k := books s Q) (Inv := fun (B : Books s) (z : (i : ι) → τ i) => ∀ i, Inv i (B.1 i) (z i)) ?_ A start
  rintro (x | ⟨i, x⟩) B t inv r hr
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [Common.lawWith_call] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact inv
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_emb] at hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  intro j
  by_cases n : j = i
  · subst n; simpa only [update_self] using step _ _ _ _ _ (inv j) w hw
  · simpa only [update_of_ne n] using inv j

variable (h) in
/-- The code as vault `i` sees it. -/
def alone (i : ι) : CodeAll s α → ((i : ι) → τ i) → Code (s i).p α
  | .ret a, _ => .ret a
  | .draw p k, z => .draw p fun b => alone i (k b) z
  | .ask (.inl x) k, z => .ask (.inl x) fun r => alone i (k r) z
  | .ask (.inr ⟨j, x⟩) k, z => if e : j = i then by subst e; exact .ask (.inr x) fun r => alone j (k r) z else
      .draw (h j x (z j)) fun r => alone i (k r.1) (update z j r.2)
theorem mean_alone (φ : α → ℝ≥0∞) (i : ι) (c : CodeAll s α) (z : (i : ι) → τ i) (t : τ i) :
    mean (lawWith (side g h) c (update z i t)) (φ ·.1) = mean (lawWith (withHash g (h i)) (alone h i c z) t) (φ ·.1) := by
  induction c generalizing z t with
  | ret a => simp only [alone, lawWith, mean_pure]
  | draw p k ih => simp only [alone, lawWith, mean_bind, ih]
  | ask x k ih =>
    rcases x with x | ⟨j, x⟩
    · simp only [alone, lawWith, mean_bind, side, withHash, mean_pure, ih]
    by_cases e : j = i
    · subst e
      simp only [alone, dite_true, lawWith, mean_bind, side, withHash, mean_map, update_self, update_idem, ih]
    · simp only [alone, dif_neg e, lawWith, mean_bind, side, mean_map, update_of_ne e, update_comm (Ne.symm e), ih]
/-- The shifts of a list may be looked up early. -/
theorem side_early (φ : α → ℝ≥0∞) (c : CodeAll s α) (V : (i : ι) → Vault (s i).p) (i κ l) (xs : List Position) :
    mean (lawWith (side g fun _ => Vault.answer key) c V) (φ ·.1) = mean (fill g key.pub (V i).shifts κ l xs 0) fun o =>
      mean (lawWith (side g fun _ => Vault.answer key) c (update V i { V i with shifts := laidOn (V i).shifts κ l 0 o })) (φ ·.1) := by
  simp only [mean_alone]
  rw [← vault_early, ← mean_alone (h := fun _ => Vault.answer key), update_eq_self]

theorem hit_stays {p : Profile} (x : Ask p) (u : St p × (Name → Toss)) (e : u.1.hit) : ∀ r ∈ (eager g key N x u).support, r.2.1.hit := by
  intro r hr
  by_cases go : u.1.Goes N x
  · by_cases pl : Plain x
    · rw [eager_plain pl go] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨-, -, -, b, -⟩ := other_mem pl hy
      rwa [b]
    · cases x
      case coin => rw [eager_coin go] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact e
      case complete =>
        rw [eager_complete go] at hr
        obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        exact .inl e
      all_goals exact (pl trivial).elim
  · rw [eager_no go] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact e
theorem hit_sure (c : CodeAll s α) (u : (i : ι) → St (s i).p × (Name → Toss)) (e : ∃ i, (u i).1.hit) :
    mean (lawWith (side g fun _ => eager g key N) c u) (fun r => ind (∃ i, (r.2 i).1.hit)) = 1 := by
  refine (mean_congr _ fun r hr => ind_pos (lawWith_inv (Inv := fun u => ∃ i, (u i).1.hit) ?_ c e r hr)).trans (mean_const ..)
  rintro (x | ⟨j, x⟩) u ⟨i, e⟩ r hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, e⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨i, ?_⟩
  by_cases n : i = j
  · subst n; simpa only [update_self] using hit_stays x _ e y hy
  · simpa only [update_of_ne n] using e

theorem worth_side (c : CodeAll s α) : ∃ D : Calls (U := fun i => Ask (s i).p) (fun _ x => x.Reply) Prop,
    ∀ {τ : ι → Type} (h : (i : ι) → (x : Ask (s i).p) → τ i → PMF (x.Reply × τ i)) (ok : ((i : ι) → τ i) → Prop) z,
      worth (joint h) ok D z = mean (lawWith (side g h) c z) fun r => ind (ok r.2) := by
  refine ⟨(fun _ => True) <$> c.via fun | .inl x => pure (g x) | .inr y => call y, fun h ok z => ?_⟩
  rw [worth, mean_lawWith_map, lawWith_via]
  simp only [true_and]
  congr 2
  funext x t
  rcases x with x | x
  exacts [rfl, Common.lawWith_call ..]
theorem lazy_le {p : Profile} (D : Prog (Ask p) Ask.Reply Prop) :
    worth (lazy' g key N) (¬ ·.hit) D {} ≤ worth (eager g key N) (¬ ·.1.hit) D ({}, 0) := by
  have start : Tidy ({} : St p) := ⟨fun _ e => (e rfl).elim, fun _ _ e => (e rfl).elim⟩
  have e := MoulinCores.lawWith_late (pr := id) (post := post) Tidy tidy_lazy (one_cell (g := g) (key := key) (N := N)) (D.via vault) {} (.pure 0) start
    fun a => by rw [post, if_neg fun e => e.1]; exact MoulinCores.redraw_pure a 0
  have v {σ : Type} (h : (x : Ask p) → σ → PMF (x.Reply × σ)) : (fun x t => lawWith (withHash g h) (vault x) t) = h := by
    funext x t; exact Common.lawWith_call ..
  rw [PMF.pure_bind, lawWith_via, lawWith_via, v, v] at e
  have := congrArg (mean · fun r : Prop × St p => ind (r.1 ∧ ¬ r.2.hit)) e
  simp only [mean_map, id] at this
  exact this.ge
/-- **A coin is guessed with a chance of at most `2^-512` for each call of any vault.** -/
theorem hit_all {c : CodeAll s α} {n : ℕ} (hc : Law.Calls (!Sum.isLeft ·) c n) :
    mean (lawWith (side g fun _ => eager g key N) c fun _ => ({}, 0)) (fun r => ind (∃ i, (r.2 i).1.hit)) ≤ n * (1 / 2 ^ 512) := by
  obtain ⟨D, e⟩ := worth_side (g := g) c
  have a := joint_le (fun i => lazy_le (p := (s i).p) (g := g) (key := key) (N := N)) D
  rw [e, e] at a
  have b : mean (lawWith (side g fun _ => eager g key N) c fun _ => ({}, 0)) (fun r => ind (∃ i, (r.2 i).1.hit)) ≤
      mean (lawWith (side g fun _ => lazy' g key N) c fun _ => {}) fun r => ind (∃ i, (r.2 i).hit) := by
    have u := mean_ind_add_not (lawWith (side g fun _ => eager g key N) c fun _ => ({}, 0)) fun r => ∃ i, (r.2 i).1.hit
    rw [← mean_ind_add_not (lawWith (side g fun _ => lazy' g key N) c fun _ => {}) fun r => ∃ i, (r.2 i).hit] at u
    simp only [not_exists] at u
    exact (ENNReal.add_le_add_iff_right (mean_ind_ne_top _ _)).1 (u.le.trans (add_le_add_right a _))
  refine b.trans (le_trans (mean_mono _ fun r _ => ?_) ((mean_lawWith_le_calls (h := side g fun _ => lazy' g key N) (Ψ := fun u => ∑' i, risk (u i))
    (δ := 1 / 2 ^ 512) (Inv := fun _ u => ∀ i, Tidy (u i)) ?_ ?_ hc hc fun _ => ⟨fun _ e => (e rfl).elim, fun _ _ e => (e rfl).elim⟩).trans_eq
      (by simp [risk, pending, ind])))
  · by_cases w : ∃ i, (r.2 i).hit
    · obtain ⟨i, w⟩ := w
      exact (ind_le_one _).trans (((ind_pos w).ge.trans le_self_add).trans (ENNReal.le_tsum (f := fun i => risk (r.2 i)) i))
    · rw [ind_neg w]; exact zero_le
  · rintro (x | ⟨j, x⟩) u _ _ t r hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact t
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    intro i
    by_cases n : i = j
    · subst n; simpa only [update_self] using tidy_lazy (g := g) (.inr x) _ (t i) y hy
    · simpa only [update_of_ne n] using t i
  · rintro (x | ⟨j, x⟩) u _ _ t
    · exact (mean_pure ..).le.trans le_self_add
    have split (v : St (s j).p) : ∑' i, risk (update u j v i) = risk v + ∑' i, if i = j then 0 else risk (u i) := by
      rw [ENNReal.tsum_eq_add_tsum_ite j, update_self]
      refine congrArg _ (tsum_congr fun i => ?_)
      split_ifs with n
      exacts [rfl, by rw [update_of_ne n]]
    have now := split (u j)
    rw [update_eq_self] at now
    simp only [side, mean_map, split, now, mean_add_const]
    rw [add_right_comm]
    exact add_le_add_left (risk_step (g := g) (.inr x) _ (t j)) _

end ManyBooks
