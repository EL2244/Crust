import Ogive.Proof.Adaptive.PairsLink
/-! # Two pairs: moves that the adaptive game and the static game answer alike -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {u : Γ.Party}

def tossTo (u : Γ.Party) (y : Tossed slots Γ) : Tossed slots (Γ.beside u) := ⟨y.S, y.p, y.J, y.r⟩
structure Link (σ : State slots Γ) (τ : Pairs.State slots (Γ.beside u)) : Prop where
  fits : ∀ v ∈ σ.bad, v = u
  dealt : τ.dealt = σ.dealt
  key : τ.key = σ.key
  seated : ∀ y, some y ∈ σ.runs → Seated _ y.S
  keepers : ∀ i, (i = u → σ.bad = some u) → Alike (Γ := Γ.beside i) u (σ.keepers i) (τ.keepers i)
  empty : σ.bad = none → τ.keepers u = .empty
/-- What a move for another party than u, or after the corruption of u, leaves as it was, and the Lists that it adds. -/
structure Stays (σ σ' : State slots Γ) (τ τ' : Pairs.State slots (Γ.beside u)) : Prop where
  bad : σ'.bad = σ.bad
  dealt : σ'.dealt = σ.dealt
  key : σ'.key = σ.key
  keeper : σ.bad = none → σ'.keepers u = σ.keepers u
  log : ∃ l, σ'.log = l ++ σ.log ∧ τ'.log = l.map (Entry.recast u) ++ τ.log

variable {g : Table (.pairs slots) (Γ.beside u)} {σ : State slots Γ} {τ : Pairs.State slots (Γ.beside u)} (h : Link σ τ)
  (a : Rho × Mat) (x : Fin 2 → Option Pair) (x' : Option Pair)
theorem answer_asks {m : Move slots Γ} (hm : Asks m) {i : Γ.Party} (hi : party m = i) (σ : State slots Γ) : answer a x (.move m) σ =
    (fun r => (m.back i r.1, { σ with
      keepers := update σ.keepers i r.2.1, log := r.2.2.1.map (Entry.recast (Γ := Γ.beside i) Γ.u) ++ σ.log, attempts := r.2.2.2 })) <$>
      byParty i (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) σ.attempts (σ.keepers i) (m.recast i)) := by
  subst hi
  cases m <;> first | exact False.elim hm | rfl
theorem noDraw_alone {m : Move slots Γ} (hm : Asks m) (key c k) : NoDraw (alone a key c k m) := noDraw_map _ (nd_answer a none hm _)
theorem answer_over {i pid b K cm sum link} (c : ¬ #(σ.attempts ∪ block pid b K) ≤ Γ.Qa) :
    answer a x (.move (.open i pid b K cm sum link)) σ = pure (none, σ) := by
  rw [answer_asks a x (m := .open i pid b K cm sum link) trivial (i := i) rfl]
  simp only [alone, Move.recast, Pairs.answer, if_neg c]
  exact congrArg (fun k => (pure (none, { σ with keepers := k }) : Code slots Γ _)) (update_eq_self i σ.keepers)
theorem Link.bad (h : Link σ τ) : σ.bad = none ∨ σ.bad = some u := by
  cases e : σ.bad with
  | none => exact .inl rfl
  | some v => exact .inr (congrArg some (h.fits v e))
theorem Stays.refl : Stays σ σ τ τ := ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩
include h
theorem link_keeper {i : Γ.Party} (hi : i = u → σ.bad = some u) {k k'} (e : Alike (Γ := Γ.beside i) u k k') (l : List (Entry (.pairs slots) Γ))
    {runs : List (Option (Tossed slots Γ))} (hr : ∀ y, some y ∈ runs → Seated _ y.S) (runs' c c') :
    let σ' := { σ with keepers := update σ.keepers i k, log := l ++ σ.log, attempts := c, runs := runs }
    let τ' := { τ with keepers := update τ.keepers i k', log := l.map (Entry.recast u) ++ τ.log, attempts := c', runs := runs' }
    Link σ' τ' ∧ Stays σ σ' τ τ' := by
  have ne (b : σ.bad = none) : u ≠ i := fun c => by rw [hi c.symm] at b; cases b
  refine ⟨⟨h.fits, h.dealt, h.key, hr, fun j hj => ?_, fun b => ?_⟩, rfl, rfl, rfl, fun b => update_of_ne (ne b) .., l, rfl, rfl⟩
  · by_cases c : j = i
    · subst c; simpa only [update_self] using e
    · simpa only [update_of_ne c] using h.keepers j hj
  · exact (update_of_ne (ne b) ..).trans (h.empty b)
theorem link_runs {runs : List (Option (Tossed slots Γ))} (hr : ∀ y, some y ∈ runs → Seated _ y.S) (runs') :
    Link { σ with runs := runs } { τ with runs := runs' } ∧ Stays σ { σ with runs := runs } τ { τ with runs := runs' } :=
  ⟨⟨h.fits, h.dealt, h.key, hr, h.keepers, h.empty⟩, rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩
theorem seated_set (n : ℕ) : ∀ y, some y ∈ σ.runs.set n none → Seated _ y.S := fun y hy =>
  (List.mem_or_eq_of_mem_set hy).elim (h.seated y) nofun
theorem both_request {m : Move slots Γ} (hm : Asks m) {i : Γ.Party} (hp : party m = i) (hi : i = u → σ.bad = some u) (cap : Capped m σ.attempts)
    (cap' : Capped m τ.attempts) :
    Both (fun r r' => r.1 = m.back u r'.1 ∧ Link r.2 r'.2 ∧ Stays σ r.2 τ r'.2 ∧ r.2.runs = σ.runs ∧ r'.2.runs = τ.runs ∧
        r.2.attempts = added m r.1 σ.attempts ∧ r'.2.attempts = added m r.1 τ.attempts)
      (fixed (pull u g) (answer a x (.move m) σ)) (fixed g (Pairs.answer a x' (m.recast u) τ)) := by
  rw [answer_asks a x hm hp]
  refine Both.evals (noDraw_map _ (noDraw_byParty _ (noDraw_alone a (hm.recast _) _ _ _))) (nd_answer _ _ (hm.recast u) _) ?_
  obtain ⟨e, e₀, k', e', e''⟩ := tw_request g a x' hm hp h.key (h.keepers _ hi) cap cap'
  rw [eval_map, eval_party, e'']
  generalize eval (sight g i) (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) σ.attempts (σ.keepers i) (m.recast i)) = r at e e₀ e' ⊢
  have := link_keeper h hi e' (r.2.2.1.map (Entry.recast (Γ := Γ.beside i) Γ.u)) h.seated τ.runs r.2.2.2 (added m (m.back i r.1) τ.attempts)
  rw [List.map_map] at this
  exact ⟨e, this.1, this.2, rfl, rfl, e₀, rfl⟩
theorem both_keep (n : ℕ) (r) {y} (e : σ.runs[n]?.join = some y) (e' : τ.runs[n]?.join = some (tossTo u y)) (ne : owner y ≠ u) :
    Both (fun s s' => Link s.2 s'.2 ∧ Stays σ s.2 τ s'.2 ∧ s.2.runs = σ.runs.set n none ∧ s'.2.runs = τ.runs.set n none ∧
        s.2.attempts = σ.attempts ∧ s'.2.attempts = τ.attempts)
      (fixed (pull u g) (answer a x (.move (.keep n r)) σ)) (fixed g (Pairs.answer (Γ := Γ.beside u) a x' (.keep n r) τ)) := by
  have nb : owner y ∉ σ.bad := fun b => ne (h.fits _ b)
  have mem : some y ∈ σ.runs := List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
  simp only [answer, Pairs.answer, Pairs.keep, e, e', Option.filter_some, decide_eq_true_eq, nb, not_false_eq_true, and_true]
  by_cases c : r y.p = y.r
  · rw [if_pos c, if_pos (show r (tossTo u y).p = (tossTo u y).r from c)]
    simp only [Option.elim_some, Pairs.State.at]
    refine Both.evals (noDraw_map _ (noDraw_H _)) (noDraw_map _ (noDraw_map _ (noDraw_H _))) ?_
    rw [eval_map, eval_map, eval_map]
    have := link_keeper h (fun c => (ne c).elim) ((h.keepers (owner y) fun c => (ne c).elim).keep (pid := g (.inr (.inl (.pool y.S y.J r))))
      (P := kept (owner y) y (g (.inr (.inl (.pool y.S y.J r))))) (P' := ⟨y.S, y.p, g (.inr (.inl (.pool y.S y.J r))), y.J, 0, ⟨none⟩⟩)
      ⟨rfl, rfl, h.seated y mem, rfl⟩) [] (seated_set h n) (τ.runs.set n none) σ.attempts τ.attempts
    exact ⟨this.1, this.2, rfl, rfl, rfl, rfl⟩
  · rw [if_neg c, if_neg (show ¬ r (tossTo u y).p = (tossTo u y).r from c)]
    have := link_runs h (seated_set h n) (τ.runs.set n none)
    exact Both.pure ⟨this.1, this.2, rfl, rfl, rfl, rfl⟩
theorem both_toss {i j : Γ.Party} {S : Seats slots Γ} (J) (hp : ∃ p, S p = i) (hp' : ∃ p, S p = j) (e : Seated _ S → (i ∉ σ.bad ↔ j ≠ u)) :
    Both (fun s s' => s.1 = s'.1 ∧ Link s.2 s'.2 ∧ Stays σ s.2 τ s'.2 ∧ s.2.attempts = σ.attempts ∧ s'.2.attempts = τ.attempts ∧
        s.2.runs = σ.runs ++ (s.1.map fun r => some ⟨S, hp.choose, J, r⟩).toList ∧ s'.2.runs = τ.runs ++ (s.1.map fun r => some ⟨S, hp'.choose, J, r⟩).toList ∧
        (s.1.isSome → i ∉ σ.bad))
      (fixed (pull u g) (answer a x (.move (.toss i S J)) σ)) (fixed g (Pairs.answer (Γ := Γ.beside u) a x' (.toss j S J) τ)) := by
  simp only [answer, Pairs.answer, Pairs.toss]
  by_cases c : σ.key.isSome ∧ i ∉ σ.bad ∧ Seated _ S ∧ 1 ≤ J ∧ J ≤ 4096 ∧ ∃ p, S p = i
  · rw [dif_pos c, dif_pos ⟨h.key ▸ c.1, (e c.2.2.1).1 c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hp'⟩]
    refine Both.draw _ fun r => Both.pure ?_
    have := link_runs h (runs := σ.runs ++ [some ⟨S, hp.choose, J, r⟩]) (fun y hy => (List.mem_append.1 hy).elim (h.seated y) fun m => by
      cases List.mem_singleton.1 m; exact c.2.2.1) (τ.runs ++ [some ⟨S, hp'.choose, J, r⟩])
    exact ⟨rfl, this.1, this.2, rfl, rfl, rfl, rfl, fun _ => c.2.1⟩
  · rw [dif_neg c, dif_neg fun m => c ⟨h.key ▸ m.1, (e m.2.2.1).2 m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, hp⟩]
    exact Both.pure ⟨rfl, h, .refl, rfl, rfl, (List.append_nil _).symm, (List.append_nil _).symm, nofun⟩
end Ogive.Pairs.Adaptive
