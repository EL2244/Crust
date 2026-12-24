import Ogive.Proof.Three.RealCalm
/-! # The relation between the parties' states, the clerk and the books of the plain vault -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type}

/-! ## The public part of a state -/
def turn : Phase Γ → Clerk.Turn
  | .listed => .listed | .scored _ _ _ done st => .scored done (st.places.map (·.1)) | .released _ called => .released called
def stripL (l : Listed (After Γ)) : Listed Clerk.Turn := ⟨l.pid, l.mu, l.places, turn l.more.phase⟩
def strip (k : Keeper Γ) : Clerk.Desk Γ := ⟨k.seen, k.pools, k.blocks, k.free, fun d => (k.lists d).map stripL⟩
def stripS (σ : State Γ) : Clerk.State Γ := ⟨σ.dealt, σ.key.isSome, σ.making, σ.attempts, fun i => strip (σ.keepers i)⟩
section
variable (k : Keeper Γ) (pid d : Hash)
theorem strip_keep (P) : strip (k.keep pid P) = (strip k).keep pid P := by
  by_cases h : pid ∈ k.seen <;> simp only [strip, Keeper.keep, h, if_true, if_false]
theorem strip_setPool (P) : strip (k.setPool pid P) = (strip k).setPool pid P := by simp only [strip, Keeper.setPool]
theorem strip_setBlock (x b) : strip (k.setBlock x b) = (strip k).setBlock x b := by simp only [strip, Keeper.setBlock]
theorem strip_release (l) : strip (k.release l) = (strip k).release l := rfl
theorem strip_drop : strip (k.drop pid) = (strip k).drop pid := by
  simp only [strip, Keeper.drop, Keeper.mk.injEq, true_and]
  funext d; cases k.lists d; rfl
  simp only [Option.map_some, Option.filter_some, stripL]; split_ifs <;> rfl
theorem strip_setList (l) : strip (k.setList d l) = (strip k).setList d (l.map stripL) := by
  simp only [strip, Keeper.setList, Keeper.mk.injEq, true_and]
  funext d'; by_cases e : d' = d
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne e, upd_ne e]
end
theorem strip_at (σ : State Γ) (i) (k : Keeper Γ) (log) : stripS { σ with keepers := update σ.keepers i k, log := log } =
    { stripS σ with keepers := update (stripS σ).keepers i (strip k) } := by
  simp only [stripS, Clerk.State.mk.injEq, true_and]
  funext j; by_cases e : j = i
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne e, upd_ne e]

/-! ## The books -/
variable (g : Table Γ) (a : Rho × Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (i : Γ.Party)
/-- The pool as the books hold it. -/
def bare (P : Pool Γ) (J : ℕ) : Pool Γ := ⟨P.S, P.p, P.toss, J, 0, 0, 0, P.more.named⟩
/-- The last step of a list. -/
def Step (d : Hash) (pb : Hash) : Phase Γ → Prop
  | .listed => pb = d ∧ e.lbs (i, d) = none ∧ β.sealed (i, d) = none
  | .scored coin d₂ d' done st => (∃ y, (β.stages (i, d)).getLast? = some y ∧ y.pb = pb ∧ y.coin = coin ∧ y.d₂ = d₂ ∧ y.done = done ∧ y.st = st) ∧
      (∃ z, (e.digs (i, d)).getLast? = some z ∧ z.d = d') ∧ e.lbs (i, d) = none ∧ β.sealed (i, d) = none
  | .released sealed _ => ∃ c, e.lbs (i, d) = some c ∧ (∀ l P, β.at i d = some (l, P) → sealed = eval (ora g) (sealOf P.S P.p c.2.2)) ∧
      (β.sealed (i, d) = none ∨ β.sealed (i, d) = some sealed)
structure Kept (k : Keeper Γ) : Prop where
  pools : ∀ pid P, k.pools pid = some P → P.S P.p = i ∧ ∃ J, β.seat i pid = some (bare P J)
  committed : ∀ pid b K, k.blocks (pid, b) = some (.committed K) → β.sent (i, pid, b) = some (K, ownCell (ora g) i pid b K)
  opened : ∀ pid b K cm sum ct, k.blocks (pid, b) = some (.opened K cm sum ct) → β.opens (i, pid, b) = some ⟨K, cm, sum, ct⟩
  lists : ∀ d l, k.lists d = some l → (∃ r, β.lists (i, d) = some ⟨l.pid, l.mu, l.places, r⟩) ∧ Step g β e i d l.more.pb l.more.phase
structure Rel (σ : State Γ) : Prop where
  fine : e.Fine
  key : (σ.key = none ∧ β.key = none ∧ σ.dealt = false) ∨
    ∃ r, β.key = some (r, vector a.2 (allOf r x₀)) ∧ σ.key = some (allOf r x₀) ∧ Checked (allOf r x₀) ∧ σ.dealt = true
  making : ∀ pid, β.pools pid = (σ.making pid).bind fun m => m.tossed.map fun y => ⟨m.S, 0, y.1, m.J, 0, 0, 0, y.2⟩
  keyed : ∀ pid, (σ.making pid).isSome → σ.key.isSome
  log : ∀ i d r, ⟨i, d, r⟩ ∈ σ.log ↔ ∃ l, β.lists (i, d) = some l ∧ l.more = r
  same : ∀ i i' d l l', β.lists (i, d) = some l → β.lists (i', d) = some l' → l = l'
  seated : ∀ y l, β.lists y = some l → (β.pools l.pid).isSome
  empty : ∀ y, β.lists y = none → e.lbs y = none ∧ β.sealed y = none
  kept : ∀ i, Kept g β e i (σ.keepers i)
/-- No key came of Deal. -/
def Dead (σ : State Γ) : Prop := σ.dealt = true ∧ σ.key = none
/-- The results of a move on both sides. -/
def Good (L : α × State Γ) (R : (α × Clerk.State Γ) × Books Γ × Extra Γ) : Prop :=
  Dead L.2 ∨ R.2.2.odd ∨ L.1 = R.1.1 ∧ R.1.2 = stripS L.2 ∧ Rel g a x₀ R.2.1 R.2.2 L.2
variable {g a x₀ β e i} {β' : Books Γ} {e' : Extra Γ} {σ : State Γ} {k k' : Keeper Γ}
theorem Kept.congr (h : Kept g β e i k) (pools : β'.pools = β.pools) (sent : ∀ y, β'.sent (i, y) = β.sent (i, y)) (opens : ∀ y, β'.opens (i, y) = β.opens (i, y))
    (lists : ∀ d, β'.lists (i, d) = β.lists (i, d)) (stages : ∀ d, β'.stages (i, d) = β.stages (i, d)) (sealed : ∀ d, β'.sealed (i, d) = β.sealed (i, d))
    (digs : ∀ d, e'.digs (i, d) = e.digs (i, d)) (lbs : ∀ d, e'.lbs (i, d) = e.lbs (i, d)) : Kept g β' e' i k := by
  have seat (pid) : β'.seat i pid = β.seat i pid := by simp only [Books.seat, pools]
  refine ⟨fun pid P x => seat pid ▸ h.pools pid P x, fun _ _ _ x => sent _ ▸ h.committed _ _ _ x, fun _ _ _ _ _ _ x => opens _ ▸ h.opened _ _ _ _ _ _ x,
    fun d l x => ⟨lists d ▸ (h.lists d l x).1, ?_⟩⟩
  have := (h.lists d l x).2
  cases p : l.more.phase <;> simp only [p, Step, stages, sealed, digs, lbs, Books.at, lists, seat] at this ⊢ <;> exact this
theorem Rel.update (h : Rel g a x₀ β e σ) (fine : e'.Fine) (key : β'.key = β.key) (pools : β'.pools = β.pools) (lists : β'.lists = β.lists)
    (empty : ∀ y, β.lists y = none → e'.lbs y = none ∧ β'.sealed y = none) (others : ∀ j, j ≠ i → Kept g β' e' j (σ.keepers j)) (own : Kept g β' e' i k') :
    Rel g a x₀ β' e' { σ with keepers := update σ.keepers i k' } := by
  refine ⟨fine, key ▸ h.key, pools ▸ h.making, h.keyed, lists ▸ h.log, lists ▸ h.same, lists ▸ pools ▸ h.seated, lists ▸ empty, fun j => ?_⟩
  by_cases x : j = i
  · subst x; dsimp only; rw [upd_self]; exact own
  · dsimp only; rw [upd_ne x]; exact others j x
/-- A step that leaves the books as they are. -/
theorem Rel.quiet (h : Rel g a x₀ β e σ) (own : Kept g β e i k') : Rel g a x₀ β e { σ with keepers := Function.update σ.keepers i k' } :=
  h.update h.fine rfl rfl rfl h.empty (fun j _ => h.kept j) own
theorem Kept.setBlock_none (h : Kept g β e i k) (x) : Kept g β e i (k.setBlock x none) := by
  refine ⟨h.pools, fun pid b K y => h.committed pid b K ?_, fun pid b K cm sum ct y => h.opened pid b K cm sum ct ?_, h.lists⟩ <;>
  · simp only [Keeper.setBlock] at y
    by_cases c : (pid, b) = x
    · rw [c, upd_self] at y; cases y
    · rwa [upd_ne c] at y
theorem Kept.setList_none (h : Kept g β e i k) (d) : Kept g β e i (k.setList d none) := by
  refine ⟨h.pools, h.committed, h.opened, fun d' l y => h.lists d' l ?_⟩
  simp only [Keeper.setList] at y
  by_cases c : d' = d
  · rw [c, upd_self] at y; cases y
  · rwa [upd_ne c] at y
theorem Kept.release (h : Kept g β e i k) (l) : Kept g β e i (k.release l) := ⟨h.pools, h.committed, h.opened, h.lists⟩
theorem Kept.setPool (h : Kept g β e i k) {pid P P'} (hP : k.pools pid = some P) (s : P'.S = P.S ∧ P'.p = P.p ∧ P'.toss = P.toss ∧ P'.more.named = P.more.named) :
    Kept g β e i (k.setPool pid P') := by
  refine ⟨fun pid' Q y => ?_, h.committed, h.opened, h.lists⟩
  simp only [Keeper.setPool] at y
  by_cases c : pid' = pid
  · rw [c, upd_self] at y; cases y
    obtain ⟨x, J, z⟩ := h.pools pid P hP
    exact ⟨by rw [s.1, s.2.1, x], J, by rw [c, z, bare, bare, s.1, s.2.1, s.2.2.1, s.2.2.2]⟩
  · rw [upd_ne c] at y; exact h.pools pid' Q y
theorem Kept.drop (h : Kept g β e i k) (pid) : Kept g β e i (k.drop pid) := by
  refine ⟨fun pid' Q y => ?_, fun pid' b K y => h.committed pid' b K ?_, fun pid' b K cm sum ct y => h.opened pid' b K cm sum ct ?_, fun d l y => h.lists d l ?_⟩
  · simp only [Keeper.drop] at y
    by_cases c : pid' = pid
    · rw [c, upd_self] at y; cases y
    · rw [upd_ne c] at y; exact h.pools pid' Q y
  · simp only [Keeper.drop] at y; split_ifs at y; exact y
  · simp only [Keeper.drop] at y; split_ifs at y; exact y
  · exact (Option.filter_eq_some_iff.1 y).1
/-- A kept pool has a key behind it. -/
theorem Rel.has_key (h : Rel g a x₀ β e σ) {pid P} (hP : (σ.keepers i).pools pid = some P) :
    ∃ r, β.key = some (r, vector a.2 (allOf r x₀)) ∧ σ.key = some (allOf r x₀) := by
  obtain ⟨-, J, s⟩ := (h.kept i).pools pid P hP
  rcases h.key with ⟨n, -⟩ | ⟨r, x, y, -⟩
  · have := h.keyed pid (by
      cases m : σ.making pid with
      | none => simp [Books.seat, h.making pid, m] at s
      | some => rfl)
    simp [n] at this
  · exact ⟨r, x, y⟩
theorem good_at {L : α × Keeper Γ} {R : (α × Clerk.Desk Γ) × Books Γ × Extra Γ} {log}
    (h : R.2.2.odd ∨ L.1 = R.1.1 ∧ R.1.2 = strip L.2 ∧ Rel g a x₀ R.2.1 R.2.2 { σ with keepers := Function.update σ.keepers i L.2, log := log }) :
    Good g a x₀ (L.1, { σ with keepers := Function.update σ.keepers i L.2, log := log })
      ((R.1.1, { stripS σ with keepers := Function.update (stripS σ).keepers i R.1.2 }), R.2) :=
  h.elim (.inr ∘ .inl) fun h => .inr (.inr ⟨h.1, by rw [h.2.1, strip_at], h.2.2⟩)
end Ogive.Three.Proof.RealStep
