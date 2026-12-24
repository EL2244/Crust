import Nunatak.Engine.Proof.Labels.Twins
/-! # The opened game under two hosts for its seeds

Two hosts answer the calls of the opened game: those of the world alike, and those for seeds with pairs. Then the first run is
won only if the second is, or both end alike, up to 195 draws of a pair for each ask that reads seeds. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Tools
variable {Q Q' Z τ τ₁ τ₂ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem under_keeps_inl (g : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (y : Q) (T : (z : Z) → Option (V z)) (t : τ) :
    under g (keeps ν) (.inl y) (T, t) = (g y t).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_keeps_some (g : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) {z : Z} {T : (z : Z) → Option (V z)} {v : V z}
    (h : T z = some v) (t : τ) : under g (keeps ν) (.inr z) (T, t) = .pure (v, T, t) := by
  simp only [under, keeps, h, lawWith_pure, PMF.pure_map]
theorem under_keeps_none (g : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) {z : Z} {T : (z : Z) → Option (V z)}
    (h : T z = none) (t : τ) : under g (keeps ν) (.inr z) (T, t) = (ν z).map fun v => (v, update T z (some v), t) := by
  simp only [under, keeps, h]
  rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
variable {G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)} {G₂ : (x : Q) → τ₂ → PMF (R x × τ₂)} {t₁ : τ₁} {t₂ : τ₂}
theorem Cp.call {x : Q} {Rel : R x × τ₁ → R x × τ₂ → Prop} {ε : ℝ≥0∞} (h : Coupled Rel 1 ε (G₁ x t₁) (G₂ x t₂)) :
    Cp G₁ G₂ Rel ε (call x) t₁ (call x) t₂ := by unfold Cp; rwa [lawWith_call, lawWith_call]
theorem Cp.via {k : (x : Q') → Prog Q R (R' x)} {Rel : α × τ₁ → β × τ₂ → Prop} {ε : ℝ≥0∞} {p₁ : Prog Q' R' α} {p₂ : Prog Q' R' β}
    (h : Cp (fun x t => lawWith G₁ (k x) t) (fun x t => lawWith G₂ (k x) t) Rel ε p₁ t₁ p₂ t₂) :
    Cp G₁ G₂ Rel ε (p₁.via k) t₁ (p₂.via k) t₂ := by unfold Cp; rwa [lawWith_via, lawWith_via]
/-- A program whose calls get equal answers and keep a relation of states gives equal results and keeps it. -/
theorem Cp.alike {B : τ₁ → τ₂ → Prop} {k : (x : Q') → Prog Q R (R' x)}
    (h : ∀ y t₁ t₂, B t₁ t₂ → Cp G₁ G₂ (fun r r' => r.1 = r'.1 ∧ B r.2 r'.2) 0 (k y) t₁ (k y) t₂) (p : Prog Q' R' α) (b : B t₁ t₂) :
    Cp G₁ G₂ (fun r r' => r.1 = r'.1 ∧ B r.2 r'.2) 0 (p.via k) t₁ (p.via k) t₂ := by
  induction p generalizing t₁ t₂ with
  | ret a => exact Cp.ret ⟨rfl, b⟩
  | draw d f ih => exact Cp.draw d fun c => ih c b
  | ask x f ih =>
    refine Cp.seq0 (h x _ _ b) fun a _ a' _ r => ?_
    obtain rfl : a = a' := r.1
    exact ih a r.2
end Tools

variable {F : Field₂} {M : EtaMac} {W : World} {υ₁ υ₂ : Type}
/-- Two hosts of the world and the seeds, on states that hold the same pairs. -/
structure Hosts (K₁ : (x : W.Q ⊕ Party × Sid) → υ₁ → PMF (Two W.R (fun _ => Seed F M) x × υ₁))
    (K₂ : (x : W.Q ⊕ Party × Sid) → υ₂ → PMF (Two W.R (fun _ => Seed F M) x × υ₂)) (H : υ₁ → υ₂ → Pairs F M → Prop) (δ : ℝ≥0∞) :
    Prop where
  world : ∀ y u₁ u₂ T, H u₁ u₂ T → Coupled (fun r r' => r.1 = r'.1 ∧ H r.2 r'.2 T) 1 0 (K₁ (.inl y) u₁) (K₂ (.inl y) u₂)
  seed : ∀ x K rq u₁ u₂ T, (K = 1 → rq.plan.Ok) → H u₁ u₂ T →
    Coupled (fun r r' => ∃ T', H r.2 r'.2 T' ∧ Next T T' x K rq r.1 r'.1) 1 δ (K₁ (.inr x) u₁) (K₂ (.inr x) u₂)

/-- The tables of the engine's oracles are equal, and the states below hold the same pairs. -/
def Base (H : υ₁ → υ₂ → Pairs F M → Prop) (T : Pairs F M) (t₁ : ((x : Call F M) → Option (Call.Reply F M x)) × υ₁)
    (t₂ : ((x : Call F M) → Option (Call.Reply F M x)) × υ₂) : Prop := t₁.1 = t₂.1 ∧ H t₁.2 t₂.2 T
namespace Hosts
variable {K₁ : (x : W.Q ⊕ Party × Sid) → υ₁ → PMF (Two W.R (fun _ => Seed F M) x × υ₁)}
  {K₂ : (x : W.Q ⊕ Party × Sid) → υ₂ → PMF (Two W.R (fun _ => Seed F M) x × υ₂)} {H : υ₁ → υ₂ → Pairs F M → Prop} {δ : ℝ≥0∞}
  (hs : Hosts K₁ K₂ H δ)
include hs
theorem world' (T : Pairs F M) (y : W.Q) (t₁ t₂) (b : Base H T t₁ t₂) :
    Cp (under K₁ (keeps (ν F M))) (under K₂ (keeps (ν F M))) (fun r r' => r.1 = r'.1 ∧ Base H T r.2 r'.2) 0
      (call (Sum.inl (Sum.inl y))) t₁ (call (Sum.inl (Sum.inl y))) t₂ := by
  obtain ⟨a, t₁⟩ := t₁
  obtain ⟨a', t₂⟩ := t₂
  obtain rfl : a = a' := b.1
  refine Cp.call ?_
  rw [under_keeps_inl, under_keeps_inl]
  exact Coupled.map ((hs.world y _ _ _ b.2).mono (fun _ _ r => ⟨r.1, rfl, r.2⟩) le_rfl le_rfl)
omit hs in
theorem oracle (T : Pairs F M) (y : Call F M) (t₁ t₂) (b : Base H T t₁ t₂) :
    Cp (under K₁ (keeps (ν F M))) (under K₂ (keeps (ν F M))) (fun r r' => r.1 = r'.1 ∧ Base H T r.2 r'.2) 0
      (call (Sum.inr y)) t₁ (call (Sum.inr y)) t₂ := by
  obtain ⟨a, t₁⟩ := t₁
  obtain ⟨a', t₂⟩ := t₂
  obtain rfl : a = a' := b.1
  refine Cp.call ?_
  rcases h : a y with _ | v
  · rw [under_keeps_none _ _ h, under_keeps_none _ _ h]
    exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, by rw [r], b.2⟩) le_rfl le_rfl)
  · rw [under_keeps_some _ _ h, under_keeps_some _ _ h]
    exact Coupled.pure ⟨rfl, rfl, b.2⟩
theorem low (T : Pairs F M) (y : W.Q ⊕ Call F M) (t₁ t₂) (b : Base H T t₁ t₂) :
    Cp (fun x t => lawWith (under K₁ (keeps (ν F M))) (reorder W x) t) (fun x t => lawWith (under K₂ (keeps (ν F M))) (reorder W x) t)
      (fun r r' => r.1 = r'.1 ∧ Base H T r.2 r'.2) 0 (call (Sum.inl y)) t₁ (call (Sum.inl y)) t₂ := by
  unfold Cp
  rw [lawWith_call, lawWith_call]
  rcases y with y | y
  · have := hs.world' T y t₁ t₂ b
    unfold Cp at this
    exact this
  · have := oracle T y t₁ t₂ b (K₁ := K₁) (K₂ := K₂)
    unfold Cp at this
    exact this
theorem twins [EarlyRule] (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (a s piece key) :
    Twins (Hook.opened W c a s piece Fpr key) (fun x t => lawWith (under K₁ (keeps (ν F M))) (reorder W x) t)
      (fun x t => lawWith (under K₂ (keeps (ν F M))) (reorder W x) t) (fun s₁ t₁ s₂ t₂ T => s₁ = s₂ ∧ Base H T t₁ t₂) δ where
  ora := by
    intro y s₁ t₁ s₂ t₂ T h
    dsimp only [Hook.opened]
    exact Cp.map ((hs.low T y t₁ t₂ h.2).mono (fun _ _ r => ⟨r.1, h.1, r.2⟩) le_rfl)
  keys := fun _ _ _ _ _ _ => rfl
  src := by
    rintro p o sd K rq s₁ ⟨a₁, t₁⟩ s₂ ⟨a₂, t₂⟩ T ok - ⟨e, e', b⟩
    dsimp only [Hook.opened]
    refine Cp.ite (fun _ => Cp.map (Cp.call (x := Sum.inr (p, sd)) ?_)) fun _ => Cp.ret ⟨T, ⟨e, e', b⟩, .inl ⟨rfl, rfl⟩⟩
    simp only [reorder, lawWith_call, under_keeps_inl]
    exact Coupled.map ((hs.seed (p, sd) K rq _ _ T ok b).mono (fun _ _ ⟨T', h1, h2⟩ => ⟨T', ⟨e, e', h1⟩, h2⟩) le_rfl le_rfl)
  sign := by
    rintro x s₁ t₁ s₂ t₂ T ⟨rfl, b⟩
    dsimp only [Hook.opened]
    exact Cp.mono (Cp.alike (B := Base H T) (fun y t₁ t₂ b => hs.low T (.inl y) t₁ t₂ b) _ b)
      (fun _ _ r => ⟨congrArg Prod.fst r.1, congrArg Prod.snd r.1, r.2⟩) le_rfl
  settle := by
    rintro seed seed' rq sd z s₁ t₁ s₂ t₂ T ag ⟨rfl, b⟩
    dsimp only [Hook.opened]
    rw [ag.records]
    exact Cp.ret ⟨rfl, rfl, b⟩
theorem game [EarlyRule] (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (strong : Bool) {B : Forger F M W} {N : ℕ}
    (hB : Reads B N) {u₁ : υ₁} {u₂ : υ₂} (h0 : H u₁ u₂ fun _ => none) :
    Coupled (fun r r' => r'.1 ∨ (r.1 = r'.1 ∧ ∃ T, H r.2 r'.2 T)) 1 (N * (195 * δ))
      (lawWith K₁ (openProg W c Fpr strong B) u₁) (lawWith K₂ (openProg W c Fpr strong B) u₂) := by
  unfold openProg aside
  dsimp only
  rw [lawWith_map, lawWith_map, lawWith_serve, lawWith_serve]
  refine Coupled.map (Coupled.map ?_)
  refine Cp.seq0 (G₁ := under K₁ (keeps (ν F M))) (G₂ := under K₂ (keeps (ν F M)))
    (Cp.alike (B := Base H fun _ => none) (hs.world' _) _ ⟨rfl, h0⟩) ?_
  rintro a t₁ a' t₂ ⟨e, b⟩
  obtain rfl : a = a' := e
  refine Cp.draw _ fun s => Cp.seq0 (Cp.alike (B := Base H fun _ => none) (hs.world' _) _ b) ?_
  rintro ⟨named, keys, x⟩ t₁ y t₂ ⟨e, b⟩
  obtain rfl : (named, keys, x) = y := e
  have f0 : Fine (RState.init F M) fun _ => none :=
    ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ h => absurd h (by simp)⟩, fun _ h => absurd h List.not_mem_nil⟩
  refine Cp.seq1 (Cp.via ((hs.twins c Fpr _ _ _ _).serve _ c _ (hB x) f0 ⟨rfl, b⟩)) ?_
  rintro ⟨o, z, st⟩ t₁ ⟨o', z', st'⟩ t₂ (d | ⟨e, e', T, ⟨e'', b⟩, -⟩)
  · exact Cp.of_leaves (P := fun r => r) (leaves_all fun _ => Or.inr d) fun _ _ => .inl
  obtain rfl : o = o' := e
  obtain rfl : z = z' := e'
  obtain rfl : st = st' := e''
  refine Cp.seq0 (Cp.alike (B := Base H T) (hs.world' _) _ b) ?_
  rintro k t₁ k' t₂ ⟨e, b⟩
  obtain rfl : k = k' := e
  exact Cp.ret (.inr ⟨rfl, T, b.2⟩)
end Hosts
end Nunatak.Engine.Labels
