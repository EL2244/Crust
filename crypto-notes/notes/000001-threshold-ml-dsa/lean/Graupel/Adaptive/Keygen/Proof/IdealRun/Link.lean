import Graupel.Adaptive.Keygen.Proof.IdealRun.Plant
import Graupel.Keygen.Whole.Proof.IdealRun.Keys
/-! # The game with one party: the relation between the run on stand-ins and the ideal game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Bridge
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true leaves_map)
open Graupel.Keygen.Whole (Held Names Point View Reply Made Others Public Ideal handed Fine keysAt chosenKeys chosenKit)
open Graupel.Release (Entry)
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E}

/-! ## One step of h -/
section
variable (T N h) (C : Finset Party) (s : Solo) (r : Reply)
theorem step_last (e : s.round = 31) : s.step T N h C r = pure (none, s) := if_pos e
theorem step_waits (e : s.round = 21) : s.step T N h C r = pure (none, s) := by
  unfold Solo.step
  rw [if_neg (by omega), e]
  cases r <;> rfl
theorem step_keeps : Leaves (fun z => z.2.held = s.held ∧ z.2.lift = s.lift ∧ z.2.changed = s.changed) (s.step T N h C r) := by
  unfold Solo.step
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  cases s.view.take s.round r
  · exact ⟨rfl, rfl, rfl⟩
  · refine leaves_map _ fun v => ?_
    split_ifs
    · cases r <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
/-- A step reads lift at the fallen parties alone. -/
theorem step_lift {y : Party → Point} (hy : ∀ j ∈ C, y j = s.lift j) :
    ({ s with lift := y } : Solo).step T N h C r = (fun z => (z.1, { z.2 with lift := y })) <$> s.step T N h C r := by
  have note : ({ s with lift := y } : Solo).note T N h C r = { s.note T N h C r with lift := y } := by
    cases r <;> try rfl
    simp only [Solo.note]
    congr 2
    funext j
    split_ifs with c
    exacts [by rw [hy j c], rfl]
  have lift : (s.note T N h C r).lift = s.lift := by cases r <;> rfl
  have send (u : Solo) (e : u.lift = s.lift) (ι v) : (({ u with lift := y } : Solo).send T N h C ι v).1 = (u.send T N h C ι v).1 := by
    simp only [Solo.send]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    congr 1
    funext c
    exact ite_congr rfl (fun m => by simp only [Solo.point, e, hy c m.1]) fun _ => rfl
  by_cases e : s.round = 31
  · rw [step_last T N h C s r e, step_last T N h C { s with lift := y } r e]; rfl
  unfold Solo.step
  rw [if_neg e, if_neg e, note]
  show Option.elim (s.view.take s.round r) _ _ = _
  cases s.view.take s.round r
  · rfl
  refine Eq.trans (congrArg (· <$> _) (funext fun v => ?_)) (Functor.map_map ..).symm
  show (if s.Passes T v s.round then _ else _) = _
  split_ifs
  · exact Prod.ext (congrArg some (send _ lift ..)) rfl
  · rfl
end

/-! ## Falls -/
/-- The values y at the parties of C, and 0 elsewhere. -/
def mask (C : Finset Party) (y : Party → Point) (j : Party) : Point := if j ∈ C then y j else 0
theorem mask_insert (C : Finset Party) (y : Party → Point) (i : Party) : update (mask C y) i (y i) = mask (insert i C) y := by
  funext j
  by_cases e : j = i
  · subst e; rw [update_self, mask, if_pos (mem_insert_self ..)]
  · simp only [update_of_ne e, mask, mem_insert, e, false_or]
theorem mem_fallen {g : Config (scheme F T N)} {i : Party} : i ∈ fallen T N F g ↔ g.log.Corrupt i := by simp [fallen]
theorem fallen_add (g : Config (scheme F T N)) (i : Party) :
    fallen T N F { g with log := g.log.add (.corrupt i) } = insert i (fallen T N F g) := by
  ext j
  simp [mem_fallen, Log.Corrupt, Log.add]
theorem fallen_put (g : Config (scheme F T N)) (i run x o) :
    fallen T N F (Keygen.Whole.Bridge.put i run x g o) = fallen T N F g := by
  cases o
  · rfl
  · ext j
    simp [mem_fallen, Log.Corrupt, Log.add, Keygen.Whole.Bridge.put]

/-! ## The relation -/
variable (T N h F) (P : Public) (κ : Made) (I : Ideal) (R : Others) (t₀ : Table) (d₀ : Digest) (x : Party → RQ)
  (K : Party × Party → Key)
/-- The sum of all shares. -/
abbrev total : Held := (chosenKit P κ I R).lead.whole P.coin R
/-- The state of h as the reduction keeps it. -/
def mirror (n : Option Names) (C : Finset Party) (s : Solo) : Solo :=
  { s with held := n.elim 0 fun σ => handed N (others N h) σ (total P κ I R) h, lift := mask C s.lift }
/-- The state of signing in the ideal game before the change. -/
def waiting (g : Config (scheme F T N)) : Config (scheme F T N) := { dealt T N F t₀ d₀ x K with log := ⟨t₀, g.log.events⟩ }
/-- The two states of signing, before and after the change, where a is what the change added. -/
def Games (s : Solo) (g : Config (scheme F T N)) (l : List Entry) (a : Party → RQ) (u : After.Play F T N) : Prop :=
  s.changed = false ∧ l = [] ∧ a = 0 ∧ g.state = blank T N ∧ u = ⟨true, false, chosenKeys P κ I, waiting T N F t₀ d₀ x K g, []⟩ ∨
  s.changed = true ∧ Fine P κ I.tuple R s.view ∧ ∃ g', u = ⟨true, true, keysAt P κ I.tuple R s.view, g', l⟩ ∧ g'.log = g.log ∧
    ∀ j ∉ fallen T N F g, g'.state j = g.state j ∧ (g.state j : State E × List (State E)).1.secrets.share - a j = x j
/-- The state of the reduction. -/
def bench (n : Option Names) (s : Solo) (g : Config (scheme F T N)) (a : Party → RQ) : Bench :=
  ⟨chosenKit P κ I R, n.isSome, mirror N h P κ I R n (fallen T N F g) s, fallen T N F g, a⟩
def Tie (u : Stage T N F × Answers) (b : (Bench × After.Play F T N) × Answers) : Prop :=
  u.2 = sow P b.2 ∧ u.1.2.1.lift = unlisted P ∘ x ∧ ∃ a, b.1.1 = bench T N h F P κ I R u.1.1 u.1.2.1 u.1.2.2.1 a ∧
    Games T N F P κ I R t₀ d₀ x K u.1.2.1 u.1.2.2.1 u.1.2.2.2 a b.1.2
/-- The change came on a view that is not fine. -/
def Spoilt (s : Solo) : Prop := s.changed = true ∧ ¬ Fine P κ I.tuple R s.view

variable {T N h F P κ I R t₀ d₀ x K}
theorem element_coefficients (z : RQ) : coefficientElement (coefficients z) = z := by
  have back {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ZQ V] [Module ZQ W] (f : V →ₗ[ZQ] W) (b : Bijective f) (z : W) :
      f ((LinearEquiv.ofBijective f b).symm z) = z := (LinearEquiv.ofBijective f b).apply_symm_apply z
  unfold coefficients
  exact back _ _ z
theorem share_point (y : Point) (z : RQ) : coefficientElement (y + unlisted P z).1 = coefficientElement y.1 + z := by
  have e : (y + unlisted P z).1 = (y.1 + coefficients z : Vec 60 ZQ) := rfl
  rw [e, map_add, element_coefficients]
/-- The change on a fine view gives each honest party the state that the game with one party gives it. -/
theorem games_first (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) {s s' s'' : Solo} {g : Config (scheme F T N)}
    (hf : Fine P κ I.tuple R s.view) (hl : s.lift = unlisted P ∘ x) (hv : s'.view = s.view) (hg : s'.given = s.given)
    (hv' : s''.view = s.view) (hc' : s''.changed = true) (d : Rest) : let c := change (chosenKit P κ I R) s' d
    Games T N F P κ I R t₀ d₀ x K s'' (s.seated T N F K d g) [] c.shares
      ⟨true, true, c.moved (chosenKeys P κ I), After.changed F T N c (chosenKeys P κ I) (waiting T N F t₀ d₀ x K g), []⟩ := by
  intro c
  have table : c.table (chosenKeys P κ I).table = s.view.table := by
    rw [← Keygen.Whole.Bridge.change_table T N ∅ ((chosenKit P κ I R).lead.start N ∅ R) hf, ← hv]; rfl
  have moved : c.moved (chosenKeys P κ I) = keysAt P κ I.tuple R s.view := by
    rw [← Keygen.Whole.Bridge.change_moved T N ∅ ((chosenKit P κ I R).lead.start N ∅ R) hc hI hf, ← hv]; rfl
  have share (j) : coefficientElement (s.point j).1 + d.shares j = x j + c.shares j := by
    rw [Solo.point, hl, comp_apply, share_point, show c.shares j = coefficientElement (s'.given j).1 + d.shares j from rfl, hg]
    abel
  refine .inr ⟨hc', hv' ▸ hf, After.changed F T N c (chosenKeys P κ I) (waiting T N F t₀ d₀ x K g), by rw [moved, hv'],
    congrArg (Log.mk (S := scheme F T N) · g.log.events) table, fun j hj => ⟨?_, ?_⟩⟩
  · have no : ¬ g.log.Corrupt j := fun e => hj (mem_fallen.2 e)
    show ((⟨⟨j, T, N, c.table _, d.handle, x j + c.shares j, fun k => if g.log.Corrupt j ↔ g.log.Corrupt k then K _ else d.keys _⟩,
      _, _⟩, []) : State E × List (State E)) = (⟨⟨j, T, N, s.view.table, d.handle, _, _⟩, _, _⟩, [])
    rw [table, share]
    congr 3
    funext k
    by_cases e : g.log.Corrupt k <;> simp [mem_fallen, no, e]
  · show coefficientElement (s.point j).1 + d.shares j - c.shares j = x j
    rw [share, add_sub_cancel_right]
end Graupel.Adaptive.Keygen.Bridge
