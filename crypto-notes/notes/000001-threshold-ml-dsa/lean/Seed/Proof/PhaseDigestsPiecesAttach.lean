import Seed.Proof.PhaseDigestsPieces
/-! # What a round reads of parts and slices, and the stages of catching up -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
variable {τ : Types} {q : Plan F τ} {H : Tables F τ} {e : Env F τ} {m : Member F τ}

/-! ## Late posts -/
theorem late_shape (y : Inbox F τ) (u s) :
    ∃ a b, late q m y u s = { m with seen := a, twice := b } ∧ ∀ t ≠ s, a t = m.seen t := by
  unfold late
  split_ifs
  · exact ⟨_, _, rfl, fun t a => Function.update_of_ne a _ _⟩
  · exact ⟨_, _, rfl, fun _ _ => rfl⟩
variable (q m) in
/-- The late posts of two steps under one context. -/
def lates (all : Bool) (y : Inbox F τ) (u : Ctx τ) (s t : Step) : Member F τ := match all with
  | true => note q (late q m y u s) y u t | false => late q (late q m y u s) y u t
theorem lates_shape (all : Bool) (y : Inbox F τ) (u s s') :
    ∃ a b, lates q m all y u s s' = { m with seen := a, twice := b } ∧ ∀ t, t ≠ s → t ≠ s' → a t = m.seen t := by
  obtain ⟨a, b, e1, e2⟩ := late_shape (q := q) (m := m) y u s
  obtain ⟨a', b', e3, e4⟩ : ∃ a b, lates q m all y u s s' = { late q m y u s with seen := a, twice := b } ∧
      ∀ t ≠ s', a t = (late q m y u s).seen t := by
    cases all
    · exact late_shape y u s'
    · exact ⟨_, _, rfl, fun t a => Function.update_of_ne a _ _⟩
  exact ⟨a', b', by rw [e3, e1], fun t h1 h2 => by rw [e4 t h2, e1]; exact e2 t h1⟩
variable (q m) in
def joined (y : Inbox F τ) : Member F τ :=
  { m with joins := m.joins <|> some (joinsIn q m (under y (.name (nameOf q m))).1) }
theorem catchUp_eq (y : Inbox F τ) : catchUp q m y =
    let n := lates q m true y (.name (nameOf q m)) .join .decide
    if n.joins = none ∧ (q.timely ∨ ∃ j ∈ active q n, joinsIn q n (under y (.name (nameOf q n))).1 j = none) then n else
    let n := lates q (joined q n y) false y (.run (runOf q (joined q n y))) .deal .state
    lates q n true y (.counted (recorded q n)) .spread .gather := rfl
theorem catchUp_name (y : Inbox F τ) : nameOf q (catchUp q m y) = nameOf q m := by
  have k : ∀ (m : Member F τ) l u s t, nameOf q (lates q m l y u s t) = nameOf q m := fun m l u s t => by
    obtain ⟨a, b, e, -⟩ := lates_shape (q := q) (m := m) l y u s t
    rw [e]; rfl
  rw [catchUp_eq]
  dsimp only
  split_ifs
  · exact k ..
  · rw [k, k]; exact k ..

/-! ## Parts and slices that do not have the named digest -/
variable (q e) in
/-- The posts differ only in parts and slices that fail their test on both sides. -/
structure Alike (v v' : Step → F → Option (Got F τ)) : Prop where
  rest : ∀ s, s ≠ .deal → s ≠ .spread → v' s = v s
  deal : ∀ i, v' .deal i = v .deal i ∨ ∃ d p p' u, v .deal i = some (.deal d, p, u) ∧
    v' .deal i = some (.deal d, p', u) ∧ q.part p ≠ d.1 e.me ∧ q.part p' ≠ d.1 e.me
  spread : ∀ i, v' .spread i = v .spread i ∨ ∃ d p u u', v .spread i = some (.spread d, p, u) ∧
    v' .spread i = some (.spread d, p, u') ∧ q.slice u ≠ d e.me ∧ q.slice u' ≠ d e.me
variable {v v' : Step → F → Option (Got F τ)} (a : Alike q e v v') (hq : ∀ d, q.junky d → q.slice none = d)
include a
theorem Alike.body (s i) : (v' s i).map (·.1) = (v s i).map (·.1) := by
  by_cases b : s = .deal
  · subst b
    rcases a.deal i with t | ⟨d, p, p', u, t, t', -⟩
    · rw [t]
    · rw [t, t']; rfl
  by_cases b' : s = .spread
  · subst b'
    rcases a.spread i with t | ⟨d, p, u, u', t, t', -⟩
    · rw [t]
    · rw [t, t']; rfl
  rw [a.rest s b b']
theorem Alike.receive (n) : receive q H e n v' = receive q H e n v := funext fun i => by
  unfold Phase.receive
  rcases a.deal i with t | ⟨d, p, p', u, t, t', r⟩
  · rw [t]
  · rw [t, t']
    simp only [if_neg r.1, if_neg r.2]
include hq
theorem Alike.lacking (n s) : Lacking q e n v' s ↔ Lacking q e n v s :=
  exists_congr fun i => and_congr_right fun _ => by
    by_cases b : s = .deal
    · subst b
      rcases a.deal i with t | ⟨d, p, p', u, t, t', r⟩
      · rw [t]
      · rw [t, t']; exact iff_of_true r.2 r.1
    by_cases b' : s = .spread
    · subst b'
      rcases a.spread i with t | ⟨d, p, u, u', t, t', r⟩
      · rw [t]
      · rw [t, t']; exact iff_of_true (mt (came_iff hq).1 r.2) (mt (came_iff hq).1 r.1)
    rw [a.rest s b b']
theorem Alike.gather (n) : gather q e n v' = gather q e n v := by
  have e1 : headsIn q n v' = headsIn q n v := funext fun i => by
    unfold headsIn
    rcases a.spread i with t | ⟨d, p, u, u', t, t', -⟩
    · rw [t]
    · rw [t, t']
  have e2 : AllCame q e n v' ∨ AllCame q e n v → ∀ i ∈ active q n, v' .spread i = v .spread i :=
    fun b i hi => (a.spread i).resolve_right fun ⟨d, p, u, u', t, t', r⟩ => b.elim
      (fun b => let ⟨_, _, _, b, b'⟩ := b i hi; by rw [t'] at b; cases b; exact r.2 ((came_iff hq).1 b'))
      fun b => let ⟨_, _, _, b, b'⟩ := b i hi; by rw [t] at b; cases b; exact r.1 ((came_iff hq).1 b')
  have e3 : AllCame q e n v' ↔ AllCame q e n v :=
    ⟨fun b i hi => e2 (.inl b) i hi ▸ b i hi, fun b i hi => (e2 (.inr b) i hi).symm ▸ b i hi⟩
  refine congrArg (fun t => post q n .gather (.gather t)) ?_
  by_cases b : AllCame q e n v
  · rw [if_pos (by exact e3.2 b), if_pos (by exact b)]
    exact congrArg some (Prod.ext (congrArg (q.read _) e1) (results_congr fun i hi => by rw [e2 (.inr b) i hi]))
  · rw [if_neg (by exact mt e3.1 b), if_neg (by exact b)]
end Seed.Phase.Real
