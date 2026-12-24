import SeedEngine.Proof.Game.ChainLuckTable
/-! The answers of coins and trees drawn ahead, and the potential of a run on the tape. -/
noncomputable section
namespace SeedEngine.Proof.Game.ChainLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable (G) in
/-- The calls whose answers are drawn ahead. -/
abbrev Cell := {z : G.Hash // Near z}

instance : Finite (Cell G) := Finite.of_surjective
  (fun d : (G.Dg × Bool × G.K.Λ) ⊕ (G.Dg × G.H × Fin (parts G.deep + 1) × G.Dg × G.K.Λ × G.K.Λ) => match d with
    | .inl a => (⟨.coin a.1 a.2.1 a.2.2, trivial⟩ : Cell G)
    | .inr a => ⟨.link a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2, Nat.le_of_lt_succ a.2.2.1.2⟩) (by
  rintro ⟨z, h⟩
  cases z with
  | name => exact h.elim
  | chain => exact h.elim
  | coin r b o => exact ⟨.inl (r, b, o), rfl⟩
  | link g j i k b => exact ⟨.inr (g, j, ⟨i, Nat.lt_succ_of_le h⟩, k, b), rfl⟩)

instance : Fintype (Cell G) := Fintype.ofFinite _

@[reducible] def ansFin : (z : G.Hash) → Fintype (Hash.Ans G z)
  | .name _ => inferInstanceAs (Fintype G.Dg)
  | .chain .. => inferInstanceAs (Fintype (G.Dg × G.Coins × G.Tail))
  | .coin .. => inferInstanceAs (Fintype (G.Expansion × G.Tail))
  | .link .. => inferInstanceAs (Fintype (G.Dg × G.K.Λ))

theorem ansSome : (z : G.Hash) → Nonempty (Hash.Ans G z)
  | .name _ => inferInstanceAs (Nonempty G.Dg)
  | .chain .. => inferInstanceAs (Nonempty (G.Dg × G.Coins × G.Tail))
  | .coin .. => inferInstanceAs (Nonempty (G.Expansion × G.Tail))
  | .link .. => inferInstanceAs (Nonempty (G.Dg × G.K.Λ))

instance (d : Cell G) : Fintype (Hash.Ans G d.1) := ansFin d.1
instance (d : Cell G) : Nonempty (Hash.Ans G d.1) := ansSome d.1

theorem law_eq (d : Cell G) : Hash.law G d.1 = unif (Hash.Ans G d.1) := by
  obtain ⟨z, h⟩ := d
  cases z <;> rfl

variable (G) in
/-- The answers that are drawn ahead. -/
abbrev Ahead := (d : Cell G) → Hash.Ans G d.1

theorem mean_ahead (d : Cell G) (g : Ahead G → ℝ≥0∞) :
    mean (unif (Ahead G)) g = mean (Hash.law G d.1) fun a => mean (unif (Ahead G)) fun O => g (update O d a) := by
  let e : Equiv.Perm (Hash.Ans G d.1 × Ahead G) :=
    ⟨fun z => (z.2 d, update z.2 d z.1), fun z => (z.2 d, update z.2 d z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  rw [law_eq]
  exact h.symm

/-- The table with the answers that are drawn ahead. -/
def fill (T : Tb G) (O : Ahead G) : Tb G := fun z =>
  if h : Near z then some ((T z).getD (O ⟨z, h⟩)) else if Spine z then T z else none

variable {T : Tb G} {O : Ahead G} {z : G.Hash} {a : Hash.Ans G z}

theorem fill_spine (h : Spine z) : fill T O z = T z := by rw [fill, dif_neg (not_near h), if_pos h]

theorem fill_update_spine (h : Spine z) : fill (update T z (some a)) O = update (fill T O) z (some a) := by
  funext z'
  by_cases e : z' = z
  · subst e; rw [fill_spine h, update_self, update_self]
  · rw [update_of_ne e, fill, fill, update_of_ne e]

theorem fill_update_near (h : Near z) (h0 : T z = none) : fill (update T z (some a)) O = fill T (update O ⟨z, h⟩ a) := by
  funext z'
  by_cases e : z' = z
  · subst e; simp [fill, h, h0]
  · rw [fill, fill, update_of_ne e]
    split_ifs with k
    · rw [update_of_ne fun c => e (congrArg Subtype.val c)]
    all_goals rfl

theorem fill_update_far (h : ¬ Near z) (h' : ¬ Spine z) : fill (update T z (some a)) O = fill T O := by
  funext z'
  by_cases e : z' = z
  · subst e; simp [fill, h, h']
  · rw [fill, fill, update_of_ne e]

theorem back_fill : Back X T (fill T O) fun _ => True :=
  ⟨fun z a h k => by simp [fill, h, k], fun z a _ h k _ _ => ⟨(fill_spine h).trans k, fun _ _ => trivial⟩⟩

theorem Clean.fill (h : Clean T) : Clean (fill T O) := fun z z' a a' g k k' e e' =>
  h z z' a a' g k k' ((fill_spine k).symm.trans e) ((fill_spine k').symm.trans e')

theorem Clean.old (h0 : T z = none) (h : Clean (update T z (some a))) : Clean T := fun z₁ z₂ a₁ a₂ g k₁ k₂ e₁ e₂ =>
  h z₁ z₂ a₁ a₂ g k₁ k₂ (by rwa [update_of_ne fun e : z₁ = z => by subst e; simp [h0] at e₁])
    (by rwa [update_of_ne fun e : z₂ = z => by subst e; simp [h0] at e₂])

theorem Clean.new (h0 : T z = none) (h : Clean T) (n : ¬ Clash X T z a) : Clean (update T z (some a)) := by
  intro z₁ z₂ a₁ a₂ g k₁ k₂ e₁ e₂ g₁ g₂
  by_cases c₁ : z₁ = z <;> by_cases c₂ : z₂ = z
  · rw [c₁, c₂]
  · subst c₁
    rw [update_self] at e₁; rw [update_of_ne c₂] at e₂
    cases e₁
    exact absurd ⟨h0, g, g₁, .inl ⟨_, _, e₂, g₂⟩⟩ n
  · subst c₂
    rw [update_self] at e₂; rw [update_of_ne c₁] at e₁
    cases e₂
    exact absurd ⟨h0, g, g₂, .inl ⟨_, _, e₁, g₁⟩⟩ n
  · rw [update_of_ne c₁] at e₁; rw [update_of_ne c₂] at e₂
    exact h _ _ _ _ g k₁ k₂ e₁ e₂ g₁ g₂

/-- The state after a call of the hash. -/
def after (X : G.Profile) (s : Tape G) (z : G.Hash) (a : Hash.Ans G z) (T : Tb G) : Tape G :=
  { s.tick z with tab := T, bad := s.bad ∨ Clash X s.tab z a }

theorem tape_hash (s : Tape G) (z : G.Hash) :
    tape X (.hash z) s = (ro (Hash.law G) z s.tab).map fun r => (r.1, after X s z r.1 r.2) := rfl

theorem tape_clean (c : Low G) (s : Tape G) (h : ¬ s.bad → Clean s.tab) :
    ∀ r ∈ (tape X c s).support, ¬ r.2.bad → Clean r.2.tab := by
  intro r hr
  cases c with
  | hash z =>
    rw [tape_hash, PMF.mem_support_map_iff] at hr
    obtain ⟨o, ho, rfl⟩ := hr
    intro n
    have n : ¬ (s.bad ∨ Clash X s.tab z o.1) := n
    show Clean o.2
    rcases k : s.tab z with _ | v
    · rw [(mem_ro _ ho).1]
      exact (h fun b => n (.inl b)).new k fun b => n (.inr b)
    · rw [ro_some _ k, PMF.mem_support_pure_iff] at ho
      subst ho
      exact h fun b => n (.inl b)
  | salt =>
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact fun n => h fun b => n (.inl b)
  | mark t =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split_ifs <;> exact h
  | seen z =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact h

/-- One for a call of the chain. -/
def counted : Low G → ℕ
  | .hash (.chain ..) => 1
  | _ => 0

theorem tape_chains (c : Low G) (s : Tape G) : ∀ r ∈ (tape X c s).support, r.2.chains = s.chains + counted c := by
  intro r hr
  cases c with
  | hash z =>
    rw [tape_hash, PMF.mem_support_map_iff] at hr
    obtain ⟨o, -, rfl⟩ := hr
    cases z <;> rfl
  | salt =>
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl
  | mark t =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split_ifs <;> rfl
  | seen z =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rfl

variable {E : G.Program → G.World → G.Seen → Prop} {ε : ℝ≥0∞}

/-- With the answers `O` ahead, the table holds a view with the property, and no clash has come. -/
def Won (X : G.Profile) (E : G.Program → G.World → G.Seen → Prop) (s : Tape G) (O : Ahead G) : Prop :=
  ¬ s.bad ∧ Clean s.tab ∧ ∃ t, s.marked = some t ∧ Free X (fill s.tab O) t s.early s.las E

theorem won_after {s : Tape G} : Won X E (after X s z a T) O ↔
    ¬ (s.bad ∨ Clash X s.tab z a) ∧ Clean T ∧ ∃ t, s.marked = some t ∧ Free X (fill T O) t s.early s.las E := by
  cases z <;> rfl

theorem spine_step (hX : X.Ok M) (h0 : ∀ P W, ¬ E P W []) (hr : Rounds X M E ε) (s : Tape G) (hz : Spine z)
    (k : s.tab z = none) (O : Ahead G) :
    mean (Hash.law G z) (fun a => ind (Won X E (after X s z a (update s.tab z (some a))) O)) ≤
      ind (Won X E s O) + counted (.hash z) * ε := by
  by_cases w : Won X E s O
  · rw [ind_pos w]; exact (mean_ind_le_one _ _).trans le_self_add
  by_cases pre : ¬ s.bad ∧ Clean s.tab ∧ ∃ t, s.marked = some t
  swap
  · refine mean_le _ fun a _ => (ind_neg fun c => pre ?_).le.trans zero_le
    obtain ⟨c1, c2, t, c3, -⟩ := won_after.1 c
    exact ⟨fun b => c1 (.inl b), c2.old k, t, c3⟩
  obtain ⟨p1, p2, t, p3⟩ := pre
  have nf : ¬ Free X (fill s.tab O) t s.early s.las E := fun f => w ⟨p1, p2, t, p3, f⟩
  refine le_trans (mean_ind_mono _ (E' := fun a => Hit X (fill s.tab O) t s.early s.las E z a) fun a _ c => ?_) (le_trans ?_ le_add_self)
  · obtain ⟨c1, -, t', c3, c4⟩ := won_after.1 c
    obtain rfl : t = t' := Option.some.inj (p3.symm.trans c3)
    obtain ⟨g, hg⟩ : ∃ g, gives z a = some g := by
      cases z with
      | name => exact ⟨_, rfl⟩
      | chain => exact ⟨_, rfl⟩
      | coin => exact hz.elim
      | link => exact hz.elim
    rw [fill_update_spine hz] at c4
    refine (free_update hX h0 hz hg (fun z' a' h' e => ?_) (fun m => ?_) c4).resolve_left nf
    · rw [fill_spine h'] at e
      exact ⟨fun m => c1 (.inr ⟨k, g, hg, .inl ⟨_, _, e, m⟩⟩),
        fun m => c1 (.inr ⟨k, g, hg, .inr ⟨z', .inl (by simp [e]), m⟩⟩)⟩
    · exact c1 (.inr ⟨k, g, hg, .inr ⟨z, .inr rfl, m⟩⟩)
  · cases z with
    | chain r g e => simpa [counted] using mean_hit hX hr p2.fill nf r g e
    | name => exact mean_le _ fun a _ => (ind_neg id).le.trans zero_le
    | coin => exact hz.elim
    | link => exact hz.elim

/-- The chance of a win over the answers ahead rises at calls of the chain only. -/
theorem tape_step (hX : X.Ok M) (h0 : ∀ P W, ¬ E P W []) (hr : Rounds X M E ε) (c : Low G) (s : Tape G) :
    mean (tape X c s) (fun r => mean (unif (Ahead G)) fun O => ind (Won X E r.2 O)) ≤
      mean (unif (Ahead G)) (fun O => ind (Won X E s O)) + counted c * ε := by
  cases c with
  | hash z =>
    rw [tape_hash, mean_map]
    rcases k : s.tab z with _ | v
    · rw [ro_none _ k, mean_map]
      dsimp only
      by_cases hz : Spine z
      · rw [mean_comm, ← mean_add_const]
        exact mean_mono _ fun O _ => spine_step hX h0 hr s hz k O
      refine le_trans ?_ le_self_add
      by_cases hn : Near z
      · rw [mean_ahead ⟨z, hn⟩ fun O => ind (Won X E s O)]
        refine mean_mono _ fun a _ => mean_ind_mono _ fun O _ c => ?_
        obtain ⟨c1, c2, t, c3, c4⟩ := won_after.1 c
        exact ⟨fun b => c1 (.inl b), c2.old k, t, c3, fill_update_near hn k ▸ c4⟩
      · refine mean_le _ fun a _ => mean_ind_mono _ fun O _ c => ?_
        obtain ⟨c1, c2, t, c3, c4⟩ := won_after.1 c
        exact ⟨fun b => c1 (.inl b), c2.old k, t, c3, fill_update_far hn hz ▸ c4⟩
    · rw [ro_some _ k, mean_pure]
      refine le_trans (mean_ind_mono _ fun O _ c => ?_) le_self_add
      obtain ⟨c1, c2⟩ := won_after.1 c
      exact ⟨fun b => c1 (.inl b), c2⟩
  | salt =>
    refine le_trans (mean_le _ fun r hr => ?_) le_self_add
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine mean_ind_mono _ fun O _ ⟨c1, c2, t, c3, x, y, rid, car, v, h1, h2, h3, h4⟩ =>
      ⟨fun b => c1 (.inl b), c2, t, c3, x, y, rid, car, v, h1, h2, h3, ?_⟩
    have := (carries_parse h2).2
    rw [fill_spine (by trivial)] at this
    simpa only [if_neg (show s.tab (.name x) ≠ none from this.trans_ne (Option.some_ne_none _))] using h4
  | mark t =>
    refine le_trans (mean_le _ fun r hr => ?_) le_self_add
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split_ifs
    · exact le_rfl
    · refine mean_ind_mono _ fun O _ ⟨_, _, _, _, x, y, rid, car, v, h1, h2, _⟩ => absurd ?_ h1
      have := (carries_parse h2).2
      rw [fill_spine (by trivial)] at this
      exact fun e => by simp [show s.tab (.name x) = none from e] at this
  | seen z =>
    refine le_trans (mean_le _ fun r hr => ?_) le_self_add
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact le_rfl

/-- A potential that rises by at most `ε` at each counted call stays below `ε` times the mean count. -/
theorem run_le {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {n : σ → ℕ} {δ : Q → ℕ}
    (he : ε ≠ ⊤) (hn : ∀ x s, ∀ r ∈ (h x s).support, n r.2 = n s + δ x)
    (hh : ∀ x s, mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + δ x * ε) (p : Prog Q R α) (s : σ) :
    mean (lawWith h p s) (fun r => Ψ r.2) + n s * ε ≤ Ψ s + mean (lawWith h p s) fun r => n r.2 * ε := by
  induction p generalizing s with
  | ret a => simp [lawWith]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const, add_comm (Ψ s), ← mean_add_const]
    exact mean_mono _ fun b _ => (ih b s).trans (add_comm _ _).le
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (ENNReal.add_le_add_iff_right (a := δ x * ε) (ENNReal.mul_ne_top (by simp) he)).1 ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add, ← mean_add_const]
    refine (mean_mono _ fun r hr => hn x s r hr ▸ ih r.1 r.2).trans ?_
    rw [mean_add, add_right_comm]
    gcongr
    exact hh x s

/-- From rounds to calls of the chain on the tape. -/
theorem chain_le (hX : X.Ok M) (h0 : ∀ P W, ¬ E P W []) (hr : Rounds X M E ε) (he : ε ≠ ⊤)
    {E' : G.Program → G.World → G.Seen → Prop} (le : ∀ P W v, P.Shape X → v.length = P.last → E' P W v → E P W v)
    {α : Type} (p : Prog (Low G) Low.Ans α) :
    mean (lawWith (tape X) p Tape.first) (fun r => ind (¬ r.2.bad ∧ r.2.Has X E')) ≤
      mean (lawWith (tape X) p Tape.first) fun r => r.2.chains * ε := by
  have run := run_le (h := tape X) (Ψ := fun s => mean (unif (Ahead G)) fun O => ind (Won X E s O)) (n := Tape.chains)
    he tape_chains (tape_step hX h0 hr) p Tape.first
  rw [(mean_ind_eq_zero _ _).2 (fun O _ (c : Won X E Tape.first O) => by obtain ⟨-, -, t, c, -⟩ := c; cases c), zero_add] at run
  refine le_trans (mean_mono _ fun r hr => ?_) (le_self_add.trans run)
  have clean := lawWith_inv (Inv := fun s : Tape G => ¬ s.bad → Clean s.tab) tape_clean p
    (fun _ _ _ _ _ _ _ _ k => absurd k (by simp [Tape.first])) r hr
  refine le_mean _ fun O _ => ind_mono fun ⟨n, t, x, y, rid, car, v, h1, h2, h3, h4, h5, h6⟩ => ?_
  have hP := (hX.good _ _ (carries_parse h3).1).1.shape
  exact ⟨n, clean n, t, h1, x, y, rid, car, v, h2, back_fill.carries hX h3 trivial, (back_fill.leads hP h4 trivial).1,
    le _ _ _ hP (by simpa [View.seen, View.len] using h5) h6⟩

end SeedEngine.Proof.Game.ChainLuck
