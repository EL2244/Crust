import GyreHelped.Engine.Proof.Bare.Mid
/-! # Draws made ahead are draws made when needed

The bare layer's game draws the honest keys and the values of `n` hand-offs before the forger starts. Each is read once: the
keys at the first ask `keys`, and the `k`-th values at the `k`-th hand-off that is taken. So for a forger that makes at most `n`
hand-offs, the run has the law of the run that draws each when it is read (`inlineParties`). The proof is an induction over
the forger's program: at the step that reads a draw, the rest of the run no longer depends on it (`ahead_congr`), so it may be
drawn there. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot Share packE packMask NonceRec W lawW_pure lawW_bind lawW_sample leaves_bind'
  mem_law_leaves)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Steps
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C P : Finset (Fin N))

/-- The honest holders of the bare layer on draws made ahead, one ask at a time, as laws. -/
def aheadHost (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Draw) (x : (W H expandA).Q ⊕ Ask ν L N)
    (st : State ν L N) : PMF (Two (W H expandA).R Ask.Reply x × State ν L N) :=
  law (parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s (PK.of a (image a.2 s)) C P K₀ hs x st)
/-- The state after the ask `keys`, with the honest keys `K₀`. -/
def keyed (named K₀ : Fin N → Fin L.ℓ → L.F) (st : State ν L N) : State ν L N :=
  { st with K := some fun i => if i ∈ C then named i else K₀ i }
/-- The state after a hand-off that is taken with the values `dr`. -/
def took (K : Fin N → Fin L.ℓ → L.F) (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N)
    (coord : Share L N) (st : State ν L N) (dr : Draw) : State ν L N :=
  let x := scaled a.2 dr.1 (image a.2 dr.2.2) dr.2.1
  let E := packE (digits d (rounded d x dr.2.1))
  let total : Share L N := (dr.1, x, E, packMask (modq dr.2.2.1), fun i => dot L (K i) (L.pack (E, dr.1, x)))
  let r : NonceRec L N := ⟨d, S, handShares S C total named coord, fun _ => none, fun _ => none, fun _ => none⟩
  { st with count := st.count + 1, nonces := update st.nonces name (some r) }

section Ahead
variable (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Draw) {st : State ν L N}
  {K : Fin N → Fin L.ℓ → L.F} (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)

theorem ahead_keys_some (named' : Fin N → Fin L.ℓ → L.F) (h : st.K = some K) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.keys named')) st = PMF.pure ((), st) := by
  unfold aheadHost; rw [parties]; simp only [h]; exact lawW_pure _
theorem ahead_keys_none (named' : Fin N → Fin L.ℓ → L.F) (h : st.K = none) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.keys named')) st = PMF.pure ((), keyed L C named' K₀ st) := by
  unfold aheadHost; rw [parties]; simp only [h]; exact lawW_pure _
theorem ahead_hand_early (h : st.K = none) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  unfold aheadHost; rw [parties]; simp only [h]; exact lawW_pure _
theorem ahead_hand_refused (h : st.K = some K) (g : S.card ≠ T ∨ st.nonces name ≠ none) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  unfold aheadHost; rw [parties]; simp only [h]; rw [if_pos g]; exact lawW_pure _
theorem ahead_hand_full (h : st.K = some K) (g : ¬ (S.card ≠ T ∨ st.nonces name ≠ none)) (hc : ¬ st.count < n) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  unfold aheadHost; rw [parties]; simp only [h]; rw [if_neg g, dif_neg hc]; exact lawW_pure _
theorem ahead_hand_take (h : st.K = some K) (g : ¬ (S.card ≠ T ∨ st.nonces name ≠ none)) (hc : st.count < n) :
    aheadHost H expandA L T a s C P K₀ hs (.inr (.handoff name d S named coord)) st =
      PMF.pure (true, took L a C K name d S named coord st (hs ⟨st.count, hc⟩)) := by
  unfold aheadHost; rw [parties]; simp only [h]; rw [if_neg g, dif_pos hc]
  exact (lawW_pure _).trans (by simp only [took, h])
end Ahead

section Inline
variable {st : State ν L N} {K : Fin N → Fin L.ℓ → L.F} (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N))
  (named : Fin N → Share L N) (coord : Share L N)

theorem inline_keys_some (named' : Fin N → Fin L.ℓ → L.F) (h : st.K = some K) :
    bareHost H expandA L T a s C P (.inr (.keys named')) st = PMF.pure ((), st) := by
  unfold bareHost; rw [inlineParties]; simp only [h]; exact lawW_pure _
theorem inline_keys_none (named' : Fin N → Fin L.ℓ → L.F) (h : st.K = none) :
    bareHost H expandA L T a s C P (.inr (.keys named')) st =
      (unif (Fin N → Fin L.ℓ → L.F)).map fun K₀ => ((), keyed L C named' K₀ st) := by
  unfold bareHost; rw [inlineParties]; simp only [h]
  refine ext_mean fun φ => ?_
  simp only [lawW_bind, lawW_sample, lawW_pure, mean_bind, mean_map, mean_pure]
  rfl
theorem inline_hand_early (h : st.K = none) :
    bareHost H expandA L T a s C P (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  unfold bareHost; rw [inlineParties]; simp only [h]; exact lawW_pure _
theorem inline_hand_refused (h : st.K = some K) (g : S.card ≠ T ∨ st.nonces name ≠ none) :
    bareHost H expandA L T a s C P (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  unfold bareHost; rw [inlineParties]; simp only [h]; rw [if_pos g]; exact lawW_pure _
theorem inline_hand_take (h : st.K = some K) (g : ¬ (S.card ≠ T ∨ st.nonces name ≠ none)) :
    bareHost H expandA L T a s C P (.inr (.handoff name d S named coord)) st =
      drawLaw.map fun dr => (true, took L a C K name d S named coord st dr) := by
  unfold bareHost; rw [inlineParties]; simp only [h]; rw [if_neg g]
  refine ext_mean fun φ => ?_
  simp only [lawW_bind, lawW_sample, lawW_pure, mean_bind, mean_bind', mean_map, mean_pure, mean_pure', drawLaw, took, h]
end Inline

/-- The asks that read no draw made ahead: the rounds and the calls of `G`. -/
def Plain {L : LockField} {N : ℕ} : Ask ν L N → Prop
  | .keys _ => False
  | .handoff .. => False
  | _ => True

/-- On the rounds and the calls of `G` the two hosts are one. -/
theorem ahead_plain (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Draw) {y : Ask ν L N} (hy : Plain y)
    (st : State ν L N) :
    aheadHost H expandA L T a s C P K₀ hs (.inr y) st = bareHost H expandA L T a s C P (.inr y) st := by
  cases y with
  | keys _ => exact hy.elim
  | handoff _ _ _ _ _ => exact hy.elim
  | _ => rfl

/-- The rounds and the calls of `G` keep the keys and the count of hand-offs. -/
theorem plain_keeps (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Draw) {y : Ask ν L N} (hy : Plain y)
    (st : State ν L N) :
    ∀ r ∈ (aheadHost H expandA L T a s C P K₀ hs (.inr y) st).support, r.2.K = st.K ∧ r.2.count = st.count := by
  refine mem_law_leaves (P := fun r : Two (W H expandA).R Ask.Reply (.inr y) × State ν L N =>
    r.2.K = st.K ∧ r.2.count = st.count) ?_
  cases y with
  | keys _ => exact hy.elim
  | handoff _ _ _ _ _ => exact hy.elim
  | round1 name j msg =>
    rw [parties]
    split
    · split
      · exact leaves_bind' _ fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | round2 name j e =>
    rw [parties]
    split
    · split
      · split
        · exact leaves_bind' _ fun _ => leaves_bind' _ fun _ => ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | round3 name j psi psi' =>
    rw [parties]
    split
    · split
      · split
        · refine leaves_bind' _ fun _ => ?_
          dsimp only
          split
          · exact leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_bind' _ fun _ => ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | oracle d j g =>
    rw [parties]
    exact leaves_bind' _ fun _ => ⟨rfl, rfl⟩
end Steps

section Run
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C P : Finset (Fin N)) {α : Type}

/-- Named keys stay named, and the count of hand-offs does not fall. -/
theorem ahead_grows (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Draw) (x : (W H expandA).Q ⊕ Ask ν L N)
    (st : State ν L N) : ∀ r ∈ (aheadHost H expandA L T a s C P K₀ hs x st).support,
      (st.K ≠ none → r.2.K ≠ none) ∧ st.count ≤ r.2.count := by
  rcases x with y | y
  · exact y.elim
  by_cases hy : Plain y
  · intro r hr
    obtain ⟨e1, e2⟩ := plain_keeps H expandA L T a s C P K₀ hs hy st r hr
    exact ⟨fun h => e1 ▸ h, e2.ge⟩
  cases y with
  | keys named' =>
    cases h : st.K with
    | some K =>
      rw [ahead_keys_some H expandA L T a s C P K₀ hs named' h]
      intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨fun _ => by simp [h], le_rfl⟩
    | none =>
      rw [ahead_keys_none H expandA L T a s C P K₀ hs named' h]
      intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨fun e => absurd rfl e, le_rfl⟩
  | handoff name d S named coord =>
    cases h : st.K with
    | none =>
      rw [ahead_hand_early H expandA L T a s C P K₀ hs name d S named coord h]
      intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨fun e => absurd rfl e, le_rfl⟩
    | some K =>
      by_cases g : S.card ≠ T ∨ st.nonces name ≠ none
      · rw [ahead_hand_refused H expandA L T a s C P K₀ hs name d S named coord h g]
        intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp [h], le_rfl⟩
      by_cases hc : st.count < n
      · rw [ahead_hand_take H expandA L T a s C P K₀ hs name d S named coord h g hc]
        intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp [took, h], Nat.le_succ _⟩
      · rw [ahead_hand_full H expandA L T a s C P K₀ hs name d S named coord h g hc]
        intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp [h], le_rfl⟩
  | _ => exact absurd trivial hy

/-- **A draw that was read no longer matters.** Once the keys are named the run does not read `K₀`, and it reads the
hand-offs' values only from the count on. -/
theorem ahead_congr {n : ℕ} {K₀ K₀' : Fin N → Fin L.ℓ → L.F} {hs hs' : Fin n → Draw}
    (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α) {st : State ν L N}
    (hK : st.K ≠ none ∨ K₀ = K₀') (hh : ∀ i : Fin n, st.count ≤ i.val → hs i = hs' i) :
    lawWith (aheadHost H expandA L T a s C P K₀ hs) p st = lawWith (aheadHost H expandA L T a s C P K₀' hs') p st := by
  refine lawWith_congr (Inv := fun st : State ν L N =>
    (st.K ≠ none ∨ K₀ = K₀') ∧ ∀ i : Fin n, st.count ≤ i.val → hs i = hs' i) ?_ ?_ p ⟨hK, hh⟩
  · rintro (y | y) st ⟨hK, hh⟩
    · exact y.elim
    by_cases hy : Plain y
    · rw [ahead_plain H expandA L T a s C P K₀ hs hy, ahead_plain H expandA L T a s C P K₀' hs' hy]
    cases y with
    | keys named' =>
      cases h : st.K with
      | some K =>
        rw [ahead_keys_some H expandA L T a s C P K₀ hs named' h, ahead_keys_some H expandA L T a s C P K₀' hs' named' h]
      | none =>
        rw [ahead_keys_none H expandA L T a s C P K₀ hs named' h, ahead_keys_none H expandA L T a s C P K₀' hs' named' h]
        rcases hK with hK | hK
        · exact absurd h hK
        · rw [hK]
    | handoff name d S named coord =>
      cases h : st.K with
      | none =>
        rw [ahead_hand_early H expandA L T a s C P K₀ hs name d S named coord h,
          ahead_hand_early H expandA L T a s C P K₀' hs' name d S named coord h]
      | some K =>
        by_cases g : S.card ≠ T ∨ st.nonces name ≠ none
        · rw [ahead_hand_refused H expandA L T a s C P K₀ hs name d S named coord h g,
            ahead_hand_refused H expandA L T a s C P K₀' hs' name d S named coord h g]
        by_cases hc : st.count < n
        · rw [ahead_hand_take H expandA L T a s C P K₀ hs name d S named coord h g hc,
            ahead_hand_take H expandA L T a s C P K₀' hs' name d S named coord h g hc, hh ⟨st.count, hc⟩ le_rfl]
        · rw [ahead_hand_full H expandA L T a s C P K₀ hs name d S named coord h g hc,
            ahead_hand_full H expandA L T a s C P K₀' hs' name d S named coord h g hc]
    | _ => exact absurd trivial hy
  · rintro x st ⟨hK, hh⟩ r hr
    obtain ⟨g1, g2⟩ := ahead_grows H expandA L T a s C P K₀ hs x st r hr
    exact ⟨hK.imp_left g1, fun i hi => hh i (g2.trans hi)⟩

/-- A mean moves out past two others. -/
theorem mean_out {β γ δ : Type} (p : PMF β) (p' : PMF γ) (p'' : PMF δ) (g : β → γ → δ → ℝ≥0∞) :
    mean p (fun b => mean p' fun c => mean p'' fun d => g b c d) =
      mean p'' fun d => mean p fun b => mean p' fun c => g b c d := by
  rw [mean_comm p'' p]; exact congrArg _ (funext fun b => mean_comm _ _ _)

/-- **Draws made ahead are draws made when needed**, from any state whose count leaves room for the forger's hand-offs. -/
theorem ahead_inline_from {n : ℕ} (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α)
    (F : α × State ν L N → ℝ≥0∞) {m : ℕ} (hp : p.Calls (Sum.elim (fun _ => false) Ask.isHandoff) m) (st : State ν L N)
    (hm : st.count + m ≤ n) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => mean (draws n) fun hs =>
      mean (lawWith (aheadHost H expandA L T a s C P K₀ hs) p st) F) =
    mean (lawWith (bareHost H expandA L T a s C P) p st) F := by
  induction p generalizing m st with
  | ret b => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_out]
    exact congrArg _ (funext fun b => ih b (hp b) st hm)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have hk := hp.2
    rcases x with y | y
    · exact y.elim
    by_cases hy : Plain y
    · simp only [ahead_plain H expandA L T a s C P _ _ hy]
      rw [mean_out]
      refine mean_congr _ fun r hr => ?_
      rw [← ahead_plain H expandA L T a s C P 0 (fun i : Fin 0 => i.elim0) hy] at hr
      have e := (plain_keeps H expandA L T a s C P 0 (fun i : Fin 0 => i.elim0) hy st r hr).2
      exact ih r.1 (hk r.1) r.2 (by omega)
    cases y with
    | keys named' =>
      cases h : st.K with
      | some K =>
        simp only [ahead_keys_some H expandA L T a s C P _ _ named' h, inline_keys_some H expandA L T a s C P named' h,
          mean_pure]
        exact ih () (hk ()) st (by omega)
      | none =>
        simp only [ahead_keys_none H expandA L T a s C P _ _ named' h, inline_keys_none H expandA L T a s C P named' h,
          mean_pure, mean_map]
        refine congrArg _ (funext fun K₀ => ?_)
        rw [← ih () (hk ()) (keyed L C named' K₀ st) (by show st.count + _ ≤ n; omega)]
        refine (mean_const (unif (Fin N → Fin L.ℓ → L.F)) _).symm.trans (congrArg _ (funext fun K₀' => ?_))
        refine congrArg _ (funext fun hs => ?_)
        rw [ahead_congr H expandA L T a s C P (K₀ := K₀) (K₀' := K₀') (hs := hs) (hs' := hs) (k ())
          (st := keyed L C named' K₀ st) (Or.inl (by simp [keyed])) fun _ _ => rfl]
    | handoff name d S named coord =>
      have h1 : 1 ≤ m := hp.1
      have hk' : ∀ r, (k r).Calls (Sum.elim (fun _ => false) Ask.isHandoff) (m - 1) := hk
      cases h : st.K with
      | none =>
        simp only [ahead_hand_early H expandA L T a s C P _ _ name d S named coord h,
          inline_hand_early H expandA L T a s C P name d S named coord h, mean_pure]
        exact ih false (hk' false) st (by omega)
      | some K =>
        by_cases g : S.card ≠ T ∨ st.nonces name ≠ none
        · simp only [ahead_hand_refused H expandA L T a s C P _ _ name d S named coord h g,
            inline_hand_refused H expandA L T a s C P name d S named coord h g, mean_pure]
          exact ih false (hk' false) st (by omega)
        have hc : st.count < n := by omega
        simp only [ahead_hand_take H expandA L T a s C P _ _ name d S named coord h g hc,
          inline_hand_take H expandA L T a s C P name d S named coord h g, mean_pure, mean_map]
        have step (K₀ : Fin N → Fin L.ℓ → L.F) : mean (draws n) (fun hs =>
            mean (lawWith (aheadHost H expandA L T a s C P K₀ hs) (k true)
              (took L a C K name d S named coord st (hs ⟨st.count, hc⟩))) F) =
            mean drawLaw fun dr => mean (draws n) fun hs =>
              mean (lawWith (aheadHost H expandA L T a s C P K₀ hs) (k true) (took L a C K name d S named coord st dr)) F := by
          unfold draws
          rw [mean_each_update _ ⟨st.count, hc⟩]
          refine congrArg _ (funext fun dr => congrArg _ (funext fun hs => ?_))
          rw [update_self]
          rw [ahead_congr H expandA L T a s C P (K₀ := K₀) (K₀' := K₀) (hs' := hs) (k true)
            (st := took L a C K name d S named coord st dr) (Or.inr rfl) fun i hi => update_of_ne (fun e => by
              have : st.count + 1 ≤ i.val := hi
              rw [e] at this
              exact absurd this (Nat.not_succ_le_self _)) _ _]
        simp only [step]
        rw [mean_comm]
        refine congrArg _ (funext fun dr => ?_)
        exact ih true (hk' true) (took L a C K name d S named coord st dr) (by show st.count + 1 + _ ≤ n; omega)
    | _ => exact absurd trivial hy

/-- **Draws made ahead are draws made when needed.** For a forger's program that makes at most `n` hand-offs, the run of
the bare layer's game, with the honest keys and the values of `n` hand-offs drawn at the start, has the law of the run that
draws them when they are read. -/
theorem ahead_inline {n : ℕ} (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isHandoff) n) (F : α × State ν L N → ℝ≥0∞) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => mean (draws n) fun hs =>
      mean (lawWith (fun x st => law (parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s (PK.of a (image a.2 s))
        C P K₀ hs x st)) p State.empty) F) =
    mean (lawWith (bareHost H expandA L T a s C P) p State.empty) F :=
  ahead_inline_from H expandA L T a s C P p F hp State.empty (by show 0 + n ≤ n; omega)
end Run
end GyreHelped.Engine.Bare
