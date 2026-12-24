import Block.Active.Proof.Played.Base
/-! # The tables of the tosses, kept part by part, along one path -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played

section
variable {Λ : Parts.Shape} {β : Type}
abbrev byP (Λ : Parts.Shape) : Host (Parts.Call.Ans Λ) (Parts.Known Λ) := fun c t r t' => (r, t') ∈ (Parts.byParts c t).support
theorem tables_serve {Q σ : Type} {R : Q → Type} {h : Host R σ} {p : Prog (Parts.Call Λ) (Parts.Call.Ans Λ) β} {K a K'}
    (r : Walk (byP Λ) p K a K') (s : σ) : Walk h (p.serve (fun c t => sample (Parts.byParts c t)) K) s (a, K') s := by
  induction r with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb ih
  | ask y t hy _ ih => exact .draw (y, t) hy ih
theorem whole_can {x : Λ.X} {v} {K : Parts.Known Λ} (hv : v ∈ (Λ.μ x).support) (h : ∀ i b, K x i = some b → b = (Λ.σ x).e v i) :
    byP Λ (.whole x) K v (update K x fun i => some ((Λ.σ x).e v i)) := by
  have e : (fun i => (K x i).getD ((Λ.σ x).e v i)) = (Λ.σ x).e v := funext fun i => by
    rcases e : K x i with _ | b
    exacts [rfl, h i b e]
  refine (PMF.mem_support_map_iff ..).2 ⟨v, hv, ?_⟩
  dsimp only
  rw [e, Equiv.symm_apply_apply]
  exact congrArg (fun f => (v, update K x f)) (funext fun i => congrArg some (congrFun e i))
end

variable {G : Setup} {Γ : Suite G} {β : Type}
abbrev Tab (Γ : Suite G) := Tosses.State Γ.plan × Parts.Known Γ.tables
/-- Each commitment is 0 on the piece 0, `P` holds of each value of a toss, and all matrices of seeds are 0. -/
structure Flat (u : Tab Γ) (P : Name G × Echo → Coins G × Coin → Prop) : Prop where
  base : Witness.Flat u.1 fun _ _ => True
  toss : ∀ s m, (∀ i, u.2 (.inl (s, m)) i = none) ∨ ∃ v, P s v ∧ ∀ i, u.2 (.inl (s, m)) i = some ((entries G).e v i)
  crs : ∀ m i b, u.2 (.inr m) i = some b → b = elements.e 0 i
variable {u : Tab Γ} {P P' : Name G × Echo → Coins G × Coin → Prop}
theorem Flat.mono (h : Flat u P) (le : ∀ s v, P s v → P' s v) : Flat u P' :=
  ⟨h.base, fun s m => (h.toss s m).imp_right fun ⟨v, a, b⟩ => ⟨v, le s v a, b⟩, h.crs⟩
/-- A call of the tosses can give `a` and leave the tables `u'`. -/
def Tz (x : Tosses.Call Γ.plan) (u : Tab Γ) (a : x.Ans) (u' : Tab Γ) : Prop :=
  Walk (byP Γ.tables) (Tosses.steps (entries G) elements true x u.1) u.2 (a, u'.1) u'.2
theorem Flat.hash (h : Flat u P) (s j r) : ∃ u', Tz (.G (.commit s j r)) u (0, 0) u' ∧ Flat u' P := by
  obtain ⟨z, m, f, -⟩ := h.base.hash s j r
  exact ⟨(z, u.2), .sample m _, f, h.toss, h.crs⟩
theorem Flat.commit (h : Flat u P) (s j) : ∃ u', Tz (.commit s j) u (0, Γ.enc 0) u' ∧ Flat u' P := by
  obtain ⟨z, m, f⟩ := h.base.commit s j
  exact ⟨(z, u.2), .sample m _, f, h.toss, h.crs⟩
theorem Flat.reveal (h : Flat u P) (s j k) : ∃ r, Tz (.reveal s j k) u r u := by
  unfold Tz
  rcases e : u.1.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [Tosses.steps, e]
  exacts [⟨_, .ret _ _⟩, (by cases h.base.vowed _ _ e), ⟨_, .ret _ _⟩]
theorem Flat.value (h : Flat u P) (s m v) (hv : ∀ v', P s v' → v' = v) (pv : P s v) :
    ∃ K, byP Γ.tables (.whole (.inl (s, m))) u.2 v K ∧ Flat (u.1, K) P := by
  refine ⟨_, whole_can (Λ := Γ.tables) (x := .inl (s, m)) (PMF.mem_support_uniformOfFintype v) fun i b e => ?_, h.base, fun s' m' => ?_,
    fun m' i b e => h.crs m' i b (by dsimp only at e; rwa [update_of_ne Sum.inr_ne_inl] at e)⟩
  · rcases h.toss s m with n | ⟨v', p, k⟩
    · cases (n i).symm.trans e
    · exact hv v' p ▸ (Option.some.inj ((k i).symm.trans e)).symm
  · by_cases c : (s', m') = (s, m)
    · cases c; exact .inr ⟨v, pv, fun i => by dsimp only; rw [update_self]⟩
    · dsimp only; rw [update_of_ne fun e => c (Sum.inl.inj e)]; exact h.toss s' m'
attribute [local irreducible] matrix Common.each in
theorem Flat.seed (h : Flat u P) (m) : ∃ K, byP Γ.tables (.whole (.inr m)) u.2 (0 : Matrices) K ∧ Flat (u.1, K) P := by
  refine ⟨_, whole_can (Λ := Γ.tables) (x := .inr m) Witness.matrices_zero (h.crs m), h.base, fun s' m' => ?_, fun m' i b e => ?_⟩
  · dsimp only; rw [update_of_ne Sum.inl_ne_inr]; exact h.toss s' m'
  · by_cases c : m' = m
    · subst c; dsimp only at e; rw [update_self] at e; exact (Option.some.inj e).symm
    · exact h.crs m' i b (by dsimp only at e; rwa [update_of_ne fun e => c (Sum.inr.inj e)] at e)
theorem Flat.tossed (h : Flat u P) (s m v) (hv : ∀ v', P s v' → v' = v) (pv : P s v) : ∃ u', Tz (.G (.toss s m)) u v u' ∧ Flat u' P := by
  obtain ⟨K, a, f⟩ := h.value s m v hv pv
  exact ⟨(u.1, K), .ask v K a (.ret _ _), f⟩
theorem Flat.read (h : Flat u P) (s k o) (hl : ∀ j ∈ Γ.plan.who s, (Γ.plan.list s k j).1 = 0) (v) (hv : ∀ v', P s v' → v' = v) (pv : P s v) :
    ∃ y u', Tz (.read s k o) u (some (v, y)) u' ∧ (Γ.plan.seeded s → y = 0) ∧ Flat u' P := by
  obtain ⟨m, z, h1, h2⟩ := Witness.Flat.total (s := s) (k := k) (o := o) ((Γ.plan.who s).sort (· ≤ ·)) 0 h.base fun j m => hl j ((mem_sort _).1 m)
  obtain ⟨K, a, f⟩ := Flat.value (u := (z, u.2)) ⟨h2, h.toss, h.crs⟩ s m v hv pv
  by_cases q : Γ.plan.seeded s
  · obtain ⟨K', a', f'⟩ := f.seed m
    refine ⟨0, (z, K'), .draw _ h1 ?_, fun _ => rfl, f'⟩
    simp only [Prog.bind, h2.done, Tosses.reading, if_pos q]
    exact .ask v K a (.ask (0 : Matrices) K' a' (.ret _ _))
  · refine ⟨default, (z, K), .draw _ h1 ?_, fun c => absurd c q, f⟩
    simp only [Prog.bind, h2.done, Tosses.reading, if_neg q]
    exact .ask v K a (.ret _ _)
end MoulinBlock.EngineWire.Played
