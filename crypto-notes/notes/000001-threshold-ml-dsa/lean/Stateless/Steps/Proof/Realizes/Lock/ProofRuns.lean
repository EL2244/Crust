import Stateless.Steps.Proof.Realizes.Lock.Base
import Stateless.Steps.Proof.Realizes.BadChain
/-! # Two runs in step: the programs of the proofs on the tables

The chain of coins, the prover, the second verifier and the two simulated proofs read the main table and the cells alone. After a
run the table holds the chain. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64 simLevelVals)
open Nunatak.Engine.Check.Field (level pair₁ pair₂)

variable {P : Setup} {held : Held P} {Cl : Table P → B64 → Inst P → Prop} {u : Tabs P} {k₁ k₂ : KeyName} {salt : B32} {V₀ VP : B64}
  {T₁ T₂ T₁' T₂' : Side}
/-- An invariant of a loop over `Fin n`, by the count of steps. -/
theorem mem_foldlM_fin {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : β → Fin n → Prog Q R β}
    {I : ℕ → β → σ → Prop} (step : ∀ (i : Fin n) b s, I i b s → ∀ r ∈ (lawWith h (f b i) s).support, I (i + 1) r.1 r.2) {b : β} {s : σ}
    (h₀ : I 0 b s) : ∀ r ∈ (lawWith h ((List.finRange n).foldlM f b) s).support, I n r.1 r.2 := by
  induction n with
  | zero => intro r m; rwa [mem_lawWith_pure.1 m]
  | succ n ih =>
    intro r m
    rw [List.finRange_succ_last, List.foldlM_append, List.foldlM_map, mem_lawWith_seq] at m
    obtain ⟨x, hx, m⟩ := m
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at m
    exact step (Fin.last n) _ _ (ih (f := fun b i => f b i.castSucc) (fun i => step i.castSucc) x hx) r m
theorem mem_each_all {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R β} {φ : β → Prop}
    (k : ∀ i s, ∀ r ∈ (lawWith h (f i) s).support, φ r.1) {s : σ} {r : (Fin n → β) × σ} (m : r ∈ (lawWith h (each n f) s).support) :
    ∀ i, φ (r.1 i) := by
  induction n generalizing s with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨y, hy, m⟩ := mem_lawWith_seq.1 m
    rw [mem_lawWith_pure.1 m]
    exact Fin.cases (k 0 _ x hx) (ih (fun i => k i.succ) hy)
theorem mem_pt {x : Pt P} {r : Pt.Reply P x × Tabs P} (m : r ∈ (lawWith (base Cl) (pt x) u).support) : r.2.T x = some r.1 :=
  step_holds (mem_base_pt (by rwa [pt, lawWith_call] at m)).1

/-! ## The chain of coins -/
theorem tabled_weightsAt (VP h : B64) : Tabled (weightsAt (open' held) VP h) := (Tabled.pub _).bind fun _ => .pure _
theorem mem_weightsAt {h : B64} {r : (ℕ → P.F.E) × Tabs P} (m : r ∈ (lawWith (base Cl) (weightsAt (open' held) VP h) u).support) :
    ∃ w, r.2.T (.pub (.weights VP h)) = some w ∧ r.1 = weightSeq w := by
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
  rw [mem_lawWith_pure.1 m]
  exact ⟨x.1, mem_pt hx, rfl⟩
theorem tabled_chain (salt : B32) (VP : B64) (lv) : Tabled (chain (open' held) salt VP lv) :=
  (Tabled.pub _).bind fun _ => (tabled_weightsAt ..).bind fun _ =>
    (Tabled.foldlM (fun _ _ => (Tabled.pub _).bind fun _ => (Tabled.pub _).bind fun _ => .pure _) _ _).bind fun _ => .pure _
/-- After a run the table holds the chain, and each level is a value of `lv`. -/
theorem mem_chain {lv} {r : (Levels P × Coins P × (ℕ → P.F.E)) × Tabs P}
    (m : r ∈ (lawWith (base Cl) (chain (open' held) salt VP lv) u).support) : ∃ hs w, Chain r.2.T salt VP hs w r.1.1 r.1.2.1.2 5 ∧
      r.1.2.1.1 = hs 0 ∧ r.1.2.2 = weightSeq w ∧ ∀ i, ∃ q, r.1.1 i = lv r.1.2.2 q i := by
  obtain ⟨x₀, h₀, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨x₁, h₁, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨x₂, h₂, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨w, hw, e⟩ := mem_weightsAt h₁
  refine (fun (k : ∃ hs, Chain x₂.2.T salt VP hs w x₂.1.2.2 x₂.1.2.1 5 ∧ hs 0 = x₀.1 ∧ hs 5 = x₂.1.1 ∧
      ∀ i : Fin 5, (i : ℕ) < 5 → ∃ q, x₂.1.2.2 i = lv x₁.1 q i) => ?_) (mem_foldlM_fin
    (I := fun j (z : B64 × (Fin 5 → P.F.E) × Levels P) (v : Tabs P) => ∃ hs, Chain v.T salt VP hs w z.2.2 z.2.1 j ∧
    hs 0 = x₀.1 ∧ hs j = z.1 ∧ ∀ i : Fin 5, (i : ℕ) < j → ∃ q, z.2.2 i = lv x₁.1 q i) (fun i z v ⟨hs, c, e₀, e₁, l⟩ r m => ?_)
    ⟨fun _ => x₀.1, ⟨(run_later h₁).1 _ _ (mem_pt h₀), hw, fun _ => nofun⟩, rfl, rfl, fun _ => nofun⟩ x₂ h₂)
  · obtain ⟨hs, c, e₀, -, l⟩ := k
    rw [mem_lawWith_pure.1 m]
    exact ⟨hs, w, c, e₀.symm, e, fun i => l i i.2⟩
  obtain ⟨y₀, k₀, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨y₁, k₁, m⟩ := mem_lawWith_seq.1 m
  rw [mem_lawWith_pure.1 m]
  have c := c.of_extends (Nunatak.Engine.Tools.extends_trans (run_later k₀).1 (run_later k₁).1)
  have u₀ : update hs (i + 1) y₀.1 0 = hs 0 := update_of_ne (by omega) ..
  refine ⟨update hs (i + 1) y₀.1, ⟨u₀ ▸ c.1, u₀ ▸ c.2.1, fun j hj => ?_⟩, u₀.trans e₀, update_self .., fun j hj => ?_⟩
  · by_cases e : j = i
    · subst e
      dsimp only
      rw [update_self, update_self, update_self, update_of_ne (show (j : ℕ) ≠ j + 1 by omega), e₁]
      exact ⟨(run_later k₁).1 _ _ (mem_pt k₀), y₁.1, mem_pt k₁, rfl⟩
    · have : (j : ℕ) ≠ i := fun k => e (Fin.ext k)
      dsimp only
      rw [update_of_ne e, update_of_ne e, update_of_ne (show (j : ℕ) ≠ i + 1 by omega), update_of_ne (show (j : ℕ) + 1 ≠ i + 1 by omega)]
      exact c.2.2 j (by omega)
  · by_cases e : j = i
    · subst e; exact ⟨z.2.1, update_self ..⟩
    · have : (j : ℕ) ≠ i := fun k => e (Fin.ext k)
      simp only [update_of_ne e]
      exact l j (by omega)
theorem Chain.no_node {T : Table P} {hs w ms pts} (c : Chain T salt VP hs w ms pts 5) (j x) : pts j ≠ P.F.nd x :=
  have ⟨z, _, e⟩ := (c.2.2 j j.2).2
  e ▸ z.2 x

/-! ## The prover and the second verifier on keys that `J` holds -/
/-- The levels are 0 past their counts, and no point is a node. -/
def Formed (T₁ : Side) (ms : Levels P) (c : Coins P) : Prop :=
  (∀ (j : Fin 5) (p : Fin 128), Nunatak.Engine.Check.count T₁.1.sum j ≤ p → ms j p = 0) ∧ ∀ j x, c.2 j ≠ P.F.nd x
theorem level_past {pr : List ℕ} {u v l₁ l₂ w st pv pts} {j : Fin 5} {p : Fin 128} (h : Nunatak.Engine.Check.count pr.sum j ≤ p) :
    level P.F pr u v l₁ l₂ w st pv pts j p = 0 := if_neg (not_lt.2 h)
theorem tabled_prove (k₁ k₂ : KeyName) (salt : B32) (VP : B64) (T₁ T₂ : Side) : Tabled (prove (open' held) k₁ k₂ salt VP T₁ T₂) :=
  (tabled_chain ..).bind fun _ => .pure _
theorem mem_prove {r : (Levels P × Coins P) × Tabs P} (m : r ∈ (lawWith (base Cl) (prove (open' held) k₁ k₂ salt VP T₁ T₂) u).support) :
    Formed T₁ r.1.1 r.1.2 := by
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith (base Cl) (chain (open' held) salt VP _ >>= _) u).support from m)
  obtain ⟨hs, w, c, -, -, l⟩ := mem_chain hx
  rw [mem_lawWith_pure.1 m]
  exact ⟨fun j p h => have ⟨_, e⟩ := l j; (congrFun e p).trans (level_past h), c.no_node⟩
theorem tabled_verifyTwo (k₂ : KeyName) (salt : B32) (VP : B64) (ms : Levels P) (T : Side) :
    Tabled (verifyTwo (open' held) k₂ salt VP ms T) := (Tabled.pure _).bind fun _ => (tabled_chain ..).bind fun _ => .pure _
theorem mem_verifyTwo {ms : Levels P} {r : (Nunatak.Engine.FinalPair P.F × Coins P) × Tabs P}
    (m : r ∈ (lawWith (base Cl) (verifyTwo (open' held) k₂ salt VP ms T₂) u).support) : ∃ hs w, Chain r.2.T salt VP hs w ms r.1.2.2 5 ∧
      r.1.2.1 = hs 0 ∧ r.1.1 = pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 (weightSeq w) ms (held (.proofTwo k₂ VP)) r.1.2.2 := by
  obtain ⟨y, hy, m⟩ := mem_lawWith_seq.1 m
  obtain rfl := mem_lawWith_pure.1 hy
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨hs, w, c, e₀, e, l⟩ := mem_chain hx
  rw [mem_lawWith_pure.1 m]
  rw [show x.1.1 = ms from funext fun i => (l i).choose_spec] at c
  exact ⟨hs, w, c, e₀, by rw [← e]⟩

/-! ## The simulated proofs -/
/-- The keys, the first view and the tables of a kept proof, with its form. -/
def Proof.On (ρ : Proof P) (k₁ k₂ : KeyName) (V₀ : B64) (T₁ T₂ : Side) : Prop :=
  ρ.k₁ = k₁ ∧ ρ.k₂ = k₂ ∧ ρ.V₀ = V₀ ∧ ρ.T₁ = T₁ ∧ ρ.T₂ = T₂ ∧ Formed T₁ ρ.ms ρ.c
theorem tabled_simTwo (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : Tabled (simTwo held k₁ k₂ V₀ VP T₁ T₂) :=
  (Tabled.pt _).bind fun _ => (tabled_chain ..).bind fun _ => .pure _
theorem mem_simTwo {r : Proof P × Tabs P} (m : r ∈ (lawWith (base Cl) (simTwo held k₁ k₂ V₀ VP T₁ T₂) u).support) :
    r.1.On k₁ k₂ V₀ T₁ T₂ := by
  obtain ⟨x₀, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨hs, w, c, -⟩ := mem_chain hx
  rw [mem_lawWith_pure.1 m]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun j p h => if_neg (not_lt.2 h), c.no_node⟩
/-- Toward the second verifier, the simulated proof reads the shape of the first table alone. -/
theorem simTwo_first (e : T₁'.1 = T₁.1) :
    simTwo held k₁ k₂ V₀ VP T₁' T₂ = (fun ρ => { ρ with T₁ := T₁' }) <$> simTwo held k₁ k₂ V₀ VP T₁ T₂ := by
  simp only [simTwo, map_bind, map_pure, e]
/-- The draws of a proof under a hidden salt: the coins, the weights and the first value of the second verifier's pair. -/
def coinsOne (held : Held P) (k₂ : KeyName) (V₀ VP : B64) : OnBase P (Coins P × (ℕ → P.F.E) × P.F.E) := do
  let _ ← cell (.salt (k₂, V₀))
  let h₀ ← pt (.hs VP 0)
  let w ← weightsAt (open' held) VP h₀
  let pts ← each 5 fun i => do
    let h ← pt (.hs VP i.succ)
    Subtype.val <$> pub (.point h)
  let vh ← pt (.vh VP)
  pure ((h₀, pts), w, vh)
/-- The proof on these draws. -/
def proofOne (held : Held P) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) (d : Coins P × (ℕ → P.F.E) × P.F.E) : Proof P :=
  let st := held (.proofOne k₁ VP)
  let a := pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 d.2.1 st d.1.2
  ⟨k₁, k₂, V₀, T₁, T₂, level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 d.2.1 st (padFor T₂ d.1.2 d.2.2) d.1.2, d.1, (d.2.2, a.1 * d.2.2 - a.2)⟩
theorem simOne_eq : simOne held k₁ k₂ V₀ VP T₁ T₂ = proofOne held k₁ k₂ V₀ VP T₁ T₂ <$> coinsOne held k₂ V₀ VP := by
  simp only [simOne, coinsOne, map_bind, map_pure, proofOne]
theorem tabled_coinsOne (k₂ : KeyName) (V₀ VP : B64) : Tabled (coinsOne held k₂ V₀ VP) :=
  (Tabled.cell _).bind fun _ => (Tabled.pt _).bind fun _ => (tabled_weightsAt ..).bind fun _ =>
    (Tabled.each fun _ => (Tabled.pt _).bind fun _ => (Tabled.pub _).map _).bind fun _ => (Tabled.pt _).bind fun _ => .pure _
theorem mem_coinsOne {r : (Coins P × (ℕ → P.F.E) × P.F.E) × Tabs P}
    (m : r ∈ (lawWith (base Cl) (coinsOne held k₂ V₀ VP) u).support) (T₁ T₂ : Side) :
    (proofOne held k₁ k₂ V₀ VP T₁ T₂ r.1).On k₁ k₂ V₀ T₁ T₂ := by
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  rw [mem_lawWith_pure.1 m]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => if_neg (not_lt.2 h), mem_each_all (φ := fun v => ∀ x, v ≠ P.F.nd x) (fun _ _ r m => ?_) hx⟩
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 m
  exact z.1.2
end Stateless.Steps.Ops
