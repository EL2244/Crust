import Nunatak.Engine.Proof.Hosts.KeepDone
import Nunatak.Engine.Proof.Slips.CoinShift
/-! # The seeds of the hook with random seeds

The hook with random seeds keeps each seed that it drew, leaves signing's state alone when it reads seeds, and returns, for a
request, the seed of each piece at the request's name and at its old names as its state then holds it (`seedsZ_view`). A
seed that is held stays as it is, so the view of the seeds (`RandState.view`) at a held name does not change (`view_grow`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Nunatak.Engine.Coin

section Seeds
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

theorem view_of_seedAt {st : RandState F M} {p : Party} {sd : Sid} {v : Seed F M}
    (h : seedAt c Fpr keys st p sd = some v) : st.view c Fpr keys p sd = v := by
  unfold seedAt at h; unfold RandState.view
  split_ifs at h ⊢ with hp
  · rw [h]; rfl
  · cases h; rfl

/-- A held seed of a hidden party. -/
theorem held_of_seedAt {st : RandState F M} {p : Party} {sd : Sid} {v : Seed F M}
    (h : seedAt c Fpr keys st p sd = some v) (hp : hiddenKey c p) : (st.seeds (p, sd)).isSome := by
  unfold seedAt at h; rw [if_pos hp] at h; rw [h]; rfl

/-- The view at a name whose hidden seeds are held does not change as the hook draws more seeds. -/
theorem view_grow {st st' : RandState F M} (h : Grow st st') {p : Party} {sd : Sid}
    (hh : hiddenKey c p → (st.seeds (p, sd)).isSome) : st'.view c Fpr keys p sd = st.view c Fpr keys p sd := by
  unfold RandState.view
  split_ifs with hp
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (hh hp)
    rw [e, h _ _ e]
  · rfl

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem noteAt_proto (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (st : RandState F M) :
    (noteAt p o sd v st).proto = st.proto := by
  unfold noteAt; split
  · split <;> rfl
  · rfl

/-- A read of one seed leaves signing's state alone. -/
theorem src_proto (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => r.2.proto = st.proto) ((hk c W a s piece Fpr keys).src p o sd st) := by
  rw [src_eq]
  split_ifs
  · refine leaves_map _ ?_
    unfold drawAt
    cases st.seeds (p, sd)
    · exact leaves_bind_all _ fun v => leaves_pure (noteAt_proto _ _ _ _ _)
    · exact leaves_pure (noteAt_proto _ _ _ _ _)
  · exact leaves_pure rfl
/-- The read of the seeds of one party for a request: its state keeps every seed it held and signing's state, and holds the
seed that it returns at the request's name and at each old name. -/
theorem fetch_view (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => Grow st r.2 ∧ r.2.proto = st.proto ∧
        (∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → seedAt c Fpr keys r.2 p s' = some (r.1 s')) ∧
        ∀ s', s' ∉ rq.plan.old.map (·.1) → r.1 s' = r.1 sd)
      ((hk c W a s piece Fpr keys).fetch p rq sd st) := by
  unfold Hook.fetch
  refine leaves_bind_of (leaves_and (src_leaves c W a s piece Fpr keys p _ sd st) (src_proto c Fpr keys W a s piece p _ sd st))
    fun q hq => ?_
  obtain ⟨v, t⟩ := q
  obtain ⟨⟨g, e⟩, hp⟩ := hq
  have key : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M) × RandState F M),
      (∀ y ∈ acc.1, seedAt c Fpr keys acc.2 p y.1 = some y.2) →
      Leaves (fun r => Grow acc.2 r.2 ∧ r.2.proto = acc.2.proto ∧ (∀ y ∈ r.1, seedAt c Fpr keys r.2 p y.1 = some y.2) ∧
          (∀ x ∈ l, ∃ y ∈ r.1, y.1 = x.1) ∧ (∀ y ∈ acc.1, y ∈ r.1) ∧ ∀ y ∈ r.1, y ∈ acc.1 ∨ y.1 ∈ l.map (·.1))
        (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
          let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => exact fun acc h => ⟨Grow.refl _, rfl, h, fun x hx => by simp at hx, fun y hy => hy, fun y hy => .inl hy⟩
    | cons x l ih =>
      intro acc hacc
      rw [List.foldlM_cons]
      have step : Leaves (fun b : List (Sid × Seed F M) × RandState F M =>
          Grow acc.2 b.2 ∧ b.2.proto = acc.2.proto ∧ (∀ y ∈ b.1, seedAt c Fpr keys b.2 p y.1 = some y.2) ∧
            (∀ y ∈ acc.1, y ∈ b.1) ∧ (∃ y ∈ b.1, y.1 = x.1) ∧ ∀ y ∈ b.1, y ∈ acc.1 ∨ y.1 = x.1)
          (do let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2; pure (acc.1 ++ [(x.1, v)], s)) := by
        refine leaves_bind_of (leaves_and (src_leaves c W a s piece Fpr keys p none x.1 acc.2)
          (src_proto c Fpr keys W a s piece p none x.1 acc.2)) fun q hq => ?_
        obtain ⟨w, u⟩ := q
        obtain ⟨⟨g', e'⟩, hp'⟩ := hq
        refine leaves_pure ⟨g', hp', fun y hy => ?_, fun y hy => List.mem_append_left _ hy, ⟨(x.1, w), by simp, rfl⟩,
          fun y hy => ?_⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact g'.seedAt c Fpr keys (hacc y hy)
          · simp only [List.mem_singleton] at hy; subst hy; exact e'
        · rcases List.mem_append.1 hy with hy | hy
          · exact .inl hy
          · simp only [List.mem_singleton] at hy; subst hy; exact .inr rfl
      refine leaves_bind_of step fun b hb => ?_
      refine leaves_mono (ih b hb.2.2.1) fun r hr => ⟨hb.1.trans hr.1, hr.2.1.trans hb.2.1, hr.2.2.1, fun x' hx' => ?_,
        fun y hy => hr.2.2.2.2.1 y (hb.2.2.2.1 y hy), fun y hy => ?_⟩
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · obtain ⟨y, hy, ey⟩ := hb.2.2.2.2.1
          exact ⟨y, hr.2.2.2.2.1 y hy, ey⟩
        · exact hr.2.2.2.1 x' hx'
      · rcases hr.2.2.2.2.2 y hy with hy | hy
        · rcases hb.2.2.2.2.2 y hy with hy | hy
          · exact .inl hy
          · exact .inr (by simp [hy])
        · exact .inr (by simp only [List.map_cons, List.mem_cons]; exact .inr hy)
  refine leaves_bind_of (key rq.plan.old ([], t) fun y hy => by simp at hy) fun q hq => ?_
  obtain ⟨olds, u⟩ := q
  obtain ⟨gu, pu, su, au, -, ou⟩ := hq
  refine leaves_pure ⟨g.trans gu, pu.trans hp, fun s' hs' => ?_, fun s' hs' => ?_⟩
  swap
  · dsimp only
    rw [if_pos (rfl : sd = sd)]
    by_cases hsd : s' = sd
    · rw [if_pos hsd]
    · rw [if_neg hsd]
      have : olds.find? (fun y => decide (y.1 = s')) = none := by
        rw [List.find?_eq_none]; intro y hy e
        rcases ou y hy with hy' | hy'
        · simp at hy'
        · simp only [decide_eq_true_eq] at e; rw [e] at hy'; exact hs' hy'
      rw [this]; rfl
  dsimp only
  split_ifs with hsd
  · subst hsd; exact gu.seedAt c Fpr keys e
  · have hs'' : s' ∈ rq.plan.old.map (·.1) := hs'.resolve_left hsd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs''
    obtain ⟨y, hy, ey⟩ := au x hx
    have hne : olds.find? (fun y => decide (y.1 = x.1)) ≠ none := by
      rw [Ne, List.find?_eq_none]; intro h'; exact h' y hy (by simp [ey])
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hne
    have hp' := List.find?_some hy'
    simp only [decide_eq_true_eq] at hp'
    rw [hy']
    simp only [Option.map_some, Option.getD_some]
    rw [← hp']; exact su y' (List.mem_of_find?_eq_some hy')
/-- **The read of a request's seeds**: the state keeps every seed it held and signing's state, and holds the seed of each
piece that it returns at the request's name and at each old name. -/
theorem seedsZ_view (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun q => Grow st q.2.2 ∧ q.2.2.proto = st.proto ∧ (∀ K s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
        seedAt c Fpr keys q.2.2 (rq.plan.roles (lacking K)) s' = some (q.1 K s')) ∧
        ∀ K s', s' ∉ rq.plan.old.map (·.1) → q.1 K s' = q.1 K sd)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc]
  refine leaves_bind_of (fetch_view c Fpr keys W a s piece _ rq sd st) fun q₀ h₀ => ?_
  obtain ⟨f₀, s₀⟩ := q₀; obtain ⟨g₀, p₀, e₀, o₀⟩ := h₀
  simp only [bind_assoc]
  refine leaves_bind_of (fetch_view c Fpr keys W a s piece _ rq sd s₀) fun q₁ h₁ => ?_
  obtain ⟨f₁, s₁⟩ := q₁; obtain ⟨g₁, p₁, e₁, o₁⟩ := h₁
  simp only [bind_assoc]
  refine leaves_bind_of (fetch_view c Fpr keys W a s piece _ rq sd s₁) fun q₂ h₂ => ?_
  obtain ⟨f₂, s₂⟩ := q₂; obtain ⟨g₂, p₂, e₂, o₂⟩ := h₂
  refine leaves_pure ⟨g₀.trans (g₁.trans g₂), p₂.trans (p₁.trans p₀), fun K s' hs' => ?_, fun K s' hs' => ?_⟩
  · fin_cases K
    · exact (g₁.trans g₂).seedAt c Fpr keys (e₀ s' hs')
    · exact g₂.seedAt c Fpr keys (e₁ s' hs')
    · exact e₂ s' hs'
  · fin_cases K
    · exact o₀ s' hs'
    · exact o₁ s' hs'
    · exact o₂ s' hs'

/-- **The seeds that the engine reads are the view's**, in the form `SeedView.at`, at the state after the read. -/
theorem seedsZ_at (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun q => Grow st q.2.2 ∧ q.2.2.proto = st.proto ∧ q.1 = (q.2.2.view c Fpr keys).at rq sd ∧
        (∀ K, ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → seedAt c Fpr keys q.2.2 (rq.plan.roles (lacking K)) s' =
          some (q.1 K s')))
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  refine leaves_mono (seedsZ_view c Fpr keys W a s piece rq sd z st) fun q hq => ⟨hq.1, hq.2.1, ?_, hq.2.2.1⟩
  obtain ⟨-, -, e, o⟩ := hq
  funext K s'
  unfold SeedView.at
  split_ifs with h
  · exact (view_of_seedAt c Fpr keys (e K s' (.inr h.1))).symm
  · have : q.1 K s' = q.1 K sd := by
      by_cases hs : s' ∈ rq.plan.old.map (·.1)
      · have : s' = sd := by by_contra hne; exact h ⟨hs, hne⟩
        rw [this]
      · exact o K s' hs
    rw [this]; exact (view_of_seedAt c Fpr keys (e K sd (.inl rfl))).symm

/-- A run of a program of the engine's oracles under the hook with random seeds leaves its state as it is. -/
theorem run_random {α : Type} (p : Ask F M α) (st : RandState F M) :
    Leaves (fun q => q.2 = st) ((hk c W a s piece Fpr keys).run p st) := by
  unfold Hook.run
  exact leaves_serve (B := fun t => t = st) _ (fun x t ht => leaves_map _ (leaves_true (fun _ => ht) _)) p st rfl
end Seeds
end Nunatak.Engine
