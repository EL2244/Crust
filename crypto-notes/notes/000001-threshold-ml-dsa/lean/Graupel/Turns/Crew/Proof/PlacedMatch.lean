import Graupel.Turns.Crew.Proof.Keeps
import Graupel.Turns.Crew.Proof.PlacedCells
/-! # Graupel by turns: names and places match -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Hop Paths
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}

/-- The step that reads a value: before signing, an opener, W2, W3, or the gate. -/
def stage : PrfInput → ℕ
  | .pad _ _ .w _ | .coins _ _ .coinOpener _ | .coins _ _ .wideNoise _ | .coins _ _ .narrowNoise _ => 0
  | .coins _ _ .wOpener _ => 1
  | .pad _ _ .value _ | .coins _ _ .valueNoise _ => 2
  | .gate .. => 4
  | _ => 3
variable (F C) (handle : Digest) (state : Party → State E) (u : Late) (γ : Ghost E) (str : Party → Digest → Seed)
/-- Both forms of the second view of an open session, for a pair within its crew. -/
def Second (k : Party × Party) (v v' : Digest) : Prop := ∃ e ∈ γ.opened, u.Open C handle (e.session F) ∧
  (∃ j ∈ e.crew, k = (min e.party j, max e.party j)) ∧ ∃ o, v = F.hash (.openers (F.hash e.high) o) ∧
    v' = F.hash (.openers (F.hash e.low) o) ∧ .openers (F.hash e.high) o ∈ γ.hashed ∧ .openers (F.hash e.low) o ∈ γ.hashed
/-- Where an entry of the log comes from. -/
inductive From : Entry → Prop
  | early (c v) : stage c.2 = 0 → From (c, v, v, 0, 0, 0)
  | opener (i rid a) : (state i).batch rid ≠ none →
      From (((i, i), .coins i 0 .wOpener ⟨rid, a, 0⟩), 0, 0, (i, i), str i rid, 0)
  | second (c v v') : stage c.2 = 2 → Second F C handle u γ c.1 v v' → From (c, v, v', 0, 0, 0)
  | third (c v v' w) : stage c.2 = 3 → Second F C handle u γ c.1 v v' → .values v w ∈ γ.hashed → .values v' w ∈ γ.hashed →
      From (c, F.hash (.values v w), F.hash (.values v' w), 0, 0, 0)
variable {F C handle state u γ str} {state' : Party → State E} {u' : Late} {γ' : Ghost E} {str'}
theorem Second.mono {k v v'} (h : Second F C handle u γ k v v') (g : Grows u γ u' γ') : Second F C handle u' γ' k v v' :=
  let ⟨e, a, b, c, o, d, f, m, n⟩ := h; ⟨e, g.opened a, b.mono g.sent, c, o, d, f, g.hashed m, g.hashed n⟩
theorem From.mono {n} (h : From F C handle state u γ str n) (g : Grows u γ u' γ')
    (k : ∀ i rid, (state i).batch rid ≠ none → (state' i).batch rid ≠ none ∧ str' i rid = str i rid) :
    From F C handle state' u' γ' str' n := by
  cases h with
  | early c v a => exact .early c v a
  | opener i rid a b => exact (k i rid b).2 ▸ .opener i rid a (k i rid b).1
  | second c v v' a b => exact .second c v v' a (b.mono g)
  | third c v v' w a b m n => exact .third c v v' w a (b.mono g) (g.hashed m) (g.hashed n)
variable (one : OneSet) (z : Sound F Z C handle state u γ) (ap : Apart F.toPrimitives γ.hashed)
include one z ap
theorem Second.match {k v₁ v₁' v₂ v₂'} (h : Second F C handle u γ k v₁ v₁') (h' : Second F C handle u γ k v₂ v₂') :
    v₁ = v₂ ↔ v₁' = v₂' := by
  obtain ⟨e, he, op, ⟨j, hj, pair⟩, o, rfl, rfl, m, n⟩ := h
  obtain ⟨e', he', -, ⟨j', -, pair'⟩, o', rfl, rfl, m', n'⟩ := h'
  obtain ⟨high, low⟩ := one E F Z C handle state u γ z ap e he e' he'
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, rfl⟩ := HashInput.openers.inj (ap _ m _ m' q)
    obtain ⟨b, -, c, -, d⟩ := high a
    simp only [Record.low, b, c, d]
  · obtain ⟨a, rfl⟩ := HashInput.openers.inj (ap _ n _ n' q)
    obtain ⟨b, -, c, d, f⟩ := low a
    have mem : e'.party ∈ e.crew := by
      obtain ⟨lo, hi⟩ := Prod.mk.inj (pair.symm.trans pair')
      have : e'.party = e.party ∨ e'.party = j := by
        simp only [Fin.ext_iff, Fin.coe_min, Fin.coe_max] at lo hi ⊢; omega
      rcases this with t | t <;> rw [t]
      exacts [(z.records e he).2.1, hj]
    simp only [Record.high, b, c, d, f op mem]
theorem matched {log : List Entry} (h : ∀ n ∈ log, From F C handle state u γ str n) : Rename.Matched log := by
  intro a ha b hb tag
  cases h a ha with
  | early c v s =>
    cases h b hb with
    | early => simp
    | opener => cases tag; cases s
    | second _ _ _ s' | third _ _ _ _ s' => cases tag; cases s.symm.trans s'
  | opener i rid x =>
    cases h b hb with
    | opener => cases tag; simp
    | early _ _ s' | second _ _ _ s' | third _ _ _ _ s' => cases tag; cases s'
  | second c v v' s p =>
    cases h b hb with
    | second _ _ _ _ p' => cases tag; simpa using p.match one z ap p'
    | opener => cases tag; cases s
    | early _ _ s' | third _ _ _ _ s' => cases tag; cases s.symm.trans s'
  | third c v v' w s p m n =>
    cases h b hb with
    | third _ _ _ _ _ p' m' n' =>
      cases tag
      simp only [Prod.mk.injEq, and_true]
      refine ⟨fun q => ?_, fun q => ?_⟩
      · obtain ⟨a, rfl⟩ := HashInput.values.inj (ap _ m _ m' q)
        rw [(p.match one z ap p').1 a]
      · obtain ⟨a, rfl⟩ := HashInput.values.inj (ap _ n _ n' q)
        rw [(p.match one z ap p').2 a]
    | opener => cases tag; cases s
    | early _ _ s' | second _ _ _ s' => cases tag; cases s.symm.trans s'
omit one ap

/-! ## The entries that a step adds -/
/-- A read that the box can follow: no gate value, and an opener at its own view. -/
def Plainly (v : Digest) (x : Graupel.Input) : PrfInput → Prop
  | .gate .. => False
  | .coins _ _ k y => isOpener k → lowView F v x y.view = y.view
  | _ => True
variable {i : Party} {r : ℕ}
theorem Sound.entries (hi : i ∉ C) {x y l ρ} (h : After F (γ.under i r) γ.hashed (state i) r (u.guarded C (state i) r x) y l ρ)
    (under) : let x' := u.guarded C (state i) r x
    (∀ e ∈ ρ, e.2.2 = l ∧ Plainly (F := F) (γ.under i r) x' e.2.1) ∧ ∃ str', (∀ j rid, (state j).batch rid ≠ none →
      (update state i y.2 j).batch rid ≠ none ∧ str' j rid = str j rid) ∧ ∀ e ∈ ρ,
      From F C handle (update state i y.2) u { γ with hashed := l, under := under } str'
        (entry ((min i e.1, max i e.1), e.2.1) (lowView F (γ.under i r) x' (viewIn e.2.1))) := by
  intro x'
  have id := (z.secrets i hi).1
  have stays {s' : State E} (k : ∀ rid, (state i).batch rid ≠ none → s'.batch rid ≠ none) (j rid) (a : (state j).batch rid ≠ none) :
      (update state i s' j).batch rid ≠ none := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact k rid a
    · rwa [update_of_ne c]
  have store {s : State E} {rid₀ b} (same : s.batch = (state i).batch) (rid) (a : (state i).batch rid ≠ none) :
      (s.store rid₀ b).batch rid ≠ none := by
    by_cases c : rid = rid₀
    · subst c; exact fun e => nomatch (update_self ..).symm.trans e
    · exact fun e => a ((congrFun same rid).symm.trans ((update_of_ne c ..).symm.trans e))
  cases h with
  | same | stop | listed => exact ⟨nofun, str, fun j rid a => ⟨stays (by exact fun _ h => h) j rid a, rfl⟩, nofun⟩
  | drop | ready => exact ⟨nofun, str, fun j rid a => ⟨stays (by exact store (by rfl)) j rid a, rfl⟩, nofun⟩
  | start t string tid o c ρ ex _ all =>
    refine ⟨fun e m => ⟨(all e m).2, ?_⟩, str, fun j rid a => ⟨stays (by exact fun _ h => h) j rid a, rfl⟩, fun e m => ?_⟩ <;>
      obtain ⟨j, _ | _ | _, l⟩ := e <;> have := (all _ m).1
    exacts [trivial, this, by obtain ⟨-, -, rfl, -⟩ := this; nofun, this.2.2.2.1.elim, this.elim, by
      obtain ⟨-, -, rfl, -⟩ := this
      rw [show x' = _ from ex]; exact .early _ _ rfl]
  | bound t string tid own L o rid y kept ρ run ex new all =>
    refine ⟨fun e m => ⟨(all e m).2, ?_⟩, update str i (update (str i) rid string),
      fun j rid' a => ⟨stays (by exact store (by rfl)) j rid' a, ?_⟩, fun e m => ?_⟩
    · obtain ⟨j, _ | _ | _, l⟩ := e
      exacts [trivial, (all _ m).1, fun _ => by rw [show x' = _ from ex]; rfl]
    · by_cases c : j = i
      · subst c; rw [update_self, update_of_ne (by rintro rfl; exact a new)]
      · rw [update_of_ne c]
    · rw [show x' = _ from ex]
      obtain ⟨j, _ | _ | ⟨i', s, k, ⟨w, a, h⟩⟩, l⟩ := e <;> have := (all _ m).1
      · obtain ⟨-, -, -, rfl, -⟩ := this; exact .early _ _ rfl
      · exact this.elim
      · obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl | rfl | rfl⟩, rfl⟩ := this
        · exact .early _ _ rfl
        · exact .early _ _ rfl
        · have := From.opener (F := F) (C := C) (handle := handle) (u := u) (γ := { γ with under := under })
            (state := update state i (((state i).put r (.bound w)).store w (.committed t kept)))
            (str := update str i (update (str i) w s)) i w a (by rw [update_self]; exact fun e => nomatch (update_self ..).symm.trans e)
          simp only [update_self] at this
          simp only [id, min_self, max_self]
          exact this
  | told t rid view μ b kept o y live ρ run ex fit all =>
    obtain ⟨d, runs, rfl, low, op⟩ := z.opens hi run ex fit
    have two (j) (hj : j ∈ t.signers) : Second F C handle u { γ with
        hashed := .openers (F.hash d.high) o :: .openers (γ.under i r) o :: γ.hashed, under := under } (min i j, max i j)
        (F.hash (.openers (F.hash d.high) o)) (F.hash (.openers (γ.under i r) o)) :=
      ⟨d, runs.1, op, ⟨j, runs.2.2.2.1 ▸ hj, by rw [runs.2.1]⟩, o, rfl, by rw [low], .head _, .tail _ (low ▸ .head _)⟩
    have own : i ∈ t.signers := runs.2.2.2.1 ▸ runs.2.1 ▸ (z.records d runs.1).2.1
    refine ⟨fun e m => ⟨(all e m).2, ?_⟩, str, fun j rid a => ⟨stays (by exact fun _ h => h) j rid a, rfl⟩, fun e m => ?_⟩ <;>
      obtain ⟨j, ⟨lo, hi', k, ⟨w, a, h⟩⟩ | _ | ⟨i', s, k, ⟨w, a, h⟩⟩, l⟩ := e <;> have := (all _ m).1
    exacts [trivial, this, by obtain ⟨-, -, rfl, -⟩ := this; nofun,
      by obtain ⟨hj, -, -, rfl, rfl⟩ := this; rw [show x' = _ from ex]; exact .second _ _ _ rfl (two j hj),
      this.elim, by obtain ⟨rfl, -, rfl, rfl⟩ := this; rw [show x' = _ from ex, id]; exact .second _ _ _ rfl (two i own)]
  | closed t rid view live w' y ρ run ex all =>
    have fit := z.runs i hi r
    rw [run] at fit
    obtain ⟨d, runs, op, o, rfl, low, m₁, m₂⟩ := fit
    have two (j) (hj : j ∈ t.signers) : Second F C handle u { γ with
        hashed := .values (F.hash (.openers (F.hash d.high) o)) w' :: .values (γ.under i r) w' :: γ.hashed, under := under }
        (min i j, max i j) (F.hash (.openers (F.hash d.high) o)) (γ.under i r) :=
      ⟨d, runs.1, op, ⟨j, runs.2.2.2.1 ▸ hj, by rw [runs.2.1]⟩, o, rfl, low, .tail _ (.tail _ m₁), .tail _ (.tail _ m₂)⟩
    have own : i ∈ t.signers := runs.2.2.2.1 ▸ runs.2.1 ▸ (z.records d runs.1).2.1
    refine ⟨fun e m => ⟨(all e m).2, ?_⟩, str, fun j rid a => ⟨stays (by exact fun _ h => h) j rid a, rfl⟩, fun e m => ?_⟩ <;>
      obtain ⟨j, ⟨lo, hi', k, ⟨w, a, h⟩⟩ | _ | ⟨i', s, k, ⟨w, a, h⟩⟩, l⟩ := e <;> have := (all _ m).1
    · trivial
    · exact this
    · obtain ⟨-, -, rfl | rfl | rfl, -⟩ := this <;> nofun
    · rw [show x' = _ from ex]
      obtain ⟨hj, -, -, rfl | rfl, rfl⟩ := this <;> exact .third _ _ _ _ rfl (two j hj) (.head _) (.tail _ (.head _))
    · exact this.elim
    · rw [show x' = _ from ex]
      obtain ⟨rfl, -, rfl | rfl | rfl, rfl⟩ := this <;> rw [id] <;> exact .third _ _ _ _ rfl (two i own) (.head _) (.tail _ (.head _))
end Graupel.Turns.Crew
