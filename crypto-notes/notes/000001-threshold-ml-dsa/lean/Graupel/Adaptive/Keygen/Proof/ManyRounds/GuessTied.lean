import Graupel.Adaptive.Keygen.Proof.ManyRounds.GuessGame
/-! # Many key generations on real messages: the lists of sessions in both games -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Guessing
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links.Many (nameOf)
open Net (Seat)
open Rounds (Joint Nonces)
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {Q g : ℕ} {h : Seat N}

/-! ## Lists -/
section
variable {σ α β : Type} [DecidableEq σ]
theorem lookup_map (f : α → β) (l : List (σ × α)) (s : σ) : (l.map fun z => (z.1, f z.2)).lookup s = (l.lookup s).map f := by
  convert Keygen.Links.Many.lookup_map f l s
theorem lookup_mem {l : List (σ × α)} {s : σ} {a : α} (e : l.lookup s = some a) : (s, a) ∈ l :=
  Keygen.Links.Many.lookup_mem (by convert e)
theorem lookup_none {l : List (σ × α)} {s : σ} (e : l.lookup s = none) : s ∉ l.map (·.1) :=
  Keygen.Links.Many.lookup_none (by convert e)
end
section
variable {σ : Type} (l : List (Nonces N × σ)) (n : Nonces N) (f : σ → σ)
def changed : List (Nonces N × σ) := l.map fun z => if z.1 = n then (n, f z.2) else z
variable (Q) in
def grown (a : σ) : List (Nonces N × σ) := if l.lookup n = none ∧ l.length < Q then l ++ [(n, a)] else l
theorem placed_eq (a : σ) : placed Q l n a f = changed (grown Q l n a) n f := rfl
theorem names_changed : (changed l n f).map (·.1) = l.map (·.1) := by
  rw [changed, List.map_map]; exact List.map_congr_left fun z _ => by dsimp only [comp]; split_ifs with e; exacts [e.symm, rfl]
theorem lookup_changed : (changed l n f).lookup n = (l.lookup n).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    by_cases e : a = n
    · subst e; simp [changed]
    · have : (n == a) = false := by simpa using Ne.symm e
      simpa only [changed, List.map_cons, if_neg e, List.lookup_cons, this] using ih
end

variable (Q g h) in
/-- The game with one session holds session number g in y, and the layer holds the others. -/
structure Tied (L : List Party) (l : List (Nonces N × Stage T J F)) (l' : List (Nonces N × Option (Stage T J F))) (b : Bool) (y : Stage T J F)
    (t : Big J.late) (s : Kept J) (t' : Big J.late) : Prop where
  list : l = l'.map fun z => (z.1, z.2.getD (false, y.2))
  which : ∀ z ∈ l', z.2 = none ↔ (l'.map (·.1))[g]? = some z.1
  early : (l'.map (·.1))[g]? = none → y.2 = (fresh T J F L).2
  flag : b = false ↔ (y.2.1 h.party).round = 21
  fell : fallen T N F y.2.2.2.1 = L.toFinset
  safe : h.party ∉ L
  seats : ∀ z ∈ l, Seated (Λ := J.late) z.1 z.2
  size : l'.length ≤ Q
  tabs : Tabs (Λ := J.late) L.toFinset (l'.map (·.1))[g]? (l'.map (·.1)) t s t'
variable {L : List Party} {l : List (Nonces N × Stage T J F)} {l' : List (Nonces N × Option (Stage T J F))} {b b₂ : Bool} {y y₂ : Stage T J F}
  {t t₂ t' t₂' : Big J.late} {s s₂ : Kept J} (e : Tied Q g h L l l' b y t s t') {n : Nonces N}
theorem seated_fresh : Seated (Λ := J.late) n (fresh T J F L) := fun _ =>
  ⟨fun l : 23 ≤ 21 => absurd l (by decide), fun l : 24 ≤ 21 => absurd l (by decide)⟩
theorem seated_seated {v : Stage T J F} (k : Seated (Λ := J.late) n v) (j x) : Seated (Λ := J.late) n (seated L j x v) := by
  unfold seated; split_ifs
  swap; · exact k
  intro i
  rcases eq_or_ne i j with rfl | q
  · simp only [update_self]; exact ⟨fun l : 23 ≤ 22 => absurd l (by decide), fun l : 24 ≤ 22 => absurd l (by decide)⟩
  · simp only [update_of_ne q]; exact k i
include e
theorem Tied.look : l.lookup n = (l'.lookup n).map (·.getD (false, y.2)) := e.list ▸ lookup_map (·.getD (false, y.2)) l' n
theorem Tied.target : l'.lookup n = some none ↔ (l'.map (·.1))[g]? = some n := by
  refine ⟨fun k => (e.which _ (lookup_mem k)).1 rfl, fun k => ?_⟩
  rcases q : l'.lookup n with _ | z
  · exact absurd (List.mem_of_getElem? k) (lookup_none q)
  · exact congrArg some ((e.which _ (lookup_mem q)).2 k)
/-- A new session begins on both sides. -/
theorem Tied.grow : Tied Q g h L (grown Q l n (fresh T J F L)) (grown Q l' n (if l'.length = g then none else some (fresh T J F L))) b y t s t' := by
  have same : (l.lookup n = none ∧ l.length < Q) ↔ (l'.lookup n = none ∧ l'.length < Q) := by
    rw [e.look, Option.map_eq_none_iff, e.list, List.length_map]
  unfold grown
  by_cases c : l'.lookup n = none ∧ l'.length < Q
  swap; · rw [if_neg c, if_neg (mt same.1 c)]; exact e
  rw [if_pos c, if_pos (same.2 c)]
  have new := lookup_none c.1
  have seats : ∀ z ∈ l ++ [(n, fresh T J F L)], Seated (Λ := J.late) z.1 z.2 :=
    List.forall_mem_append.2 ⟨e.seats, List.forall_mem_singleton.2 seated_fresh⟩
  have size (z) : (l' ++ [z]).length ≤ Q := by rw [List.length_append]; exact c.2
  have more {z} (m : z ∈ l'.map (·.1)) (x) : z ∈ (l' ++ [x]).map Prod.fst := by rw [List.map_append]; exact List.mem_append_left _ m
  split_ifs with k
  · have o : (l'.map (·.1))[g]? = none := by simp [k]
    have o' : ((l' ++ [(n, (none : Option (Stage T J F)))]).map Prod.fst)[g]? = some n := by simp [← k]
    have tabs := o ▸ e.tabs
    refine ⟨?_, ?_, fun q => (by cases o'.symm.trans q), e.flag, e.fell, e.safe, seats, size _, ?_⟩
    · rw [List.map_append, ← e.list, e.early o]; rfl
    · rw [o']
      refine List.forall_mem_append.2 ⟨fun z u => iff_of_false (by simpa [o] using (e.which z u).1) fun v => ?_, by simp⟩
      exact new (Option.some.inj v ▸ List.mem_map_of_mem u)
    · rw [o']
      exact ⟨tabs.pub, fun z x u => have := tabs.own z x u; ⟨this.1, more this.2.1 _, fun q => new (Option.some.inj q ▸ this.2.1)⟩, tabs.game,
        fun z u => (tabs.seen z u).imp_right nofun⟩
  · have o (z) : ((l' ++ [(n, z)]).map Prod.fst)[g]? = (l'.map (·.1))[g]? := by
      rw [List.map_append]; rcases Nat.lt_or_gt_of_ne k with u | u
      · rw [List.getElem?_eq_none (by simpa using u), List.getElem?_eq_none (by simpa using u.le)]
      · exact List.getElem?_append_left (by simpa using u)
    refine ⟨by rw [List.map_append, ← e.list]; rfl, ?_, fun q => e.early (o _ ▸ q), e.flag, e.fell, e.safe, seats, size _, ?_⟩ <;> rw [o]
    · exact List.forall_mem_append.2 ⟨e.which, List.forall_mem_singleton.2 (iff_of_false nofun fun v => new (List.mem_of_getElem? v))⟩
    · exact { e.tabs with own := fun z x u => have := e.tabs.own z x u; ⟨this.1, more this.2.1 _, this.2.2⟩ }
theorem Tied.seats_changed {f : Stage T J F → Stage T J F} (k : ∀ v, (n, v) ∈ l → Seated (Λ := J.late) n (f v)) :
    ∀ z ∈ changed l n f, Seated (Λ := J.late) z.1 z.2 := by
  simp only [changed, List.forall_mem_map]; intro z m; split_ifs with q
  exacts [k z.2 (q ▸ m), e.seats z m]
/-- Another session moves on both sides. -/
theorem Tied.other (o : (l'.map (·.1))[g]? ≠ some n) {f f'} (same : ∀ v, f' (some v) = some (f v)) (k : ∀ v, (n, v) ∈ l → Seated (Λ := J.late) n (f v))
    (tabs : Tabs (Λ := J.late) L.toFinset (l'.map (·.1))[g]? (l'.map (·.1)) t₂ s₂ t₂') :
    Tied Q g h L (changed l n f) (changed l' n f') b y t₂ s₂ t₂' := by
  have held {z} (m : z ∈ l') (q : z.1 = n) : ∃ v, z.2 = some v := Option.ne_none_iff_exists'.1 fun u => o (q ▸ (e.which z m).1 u)
  refine ⟨?_, ?_, by rw [names_changed]; exact e.early, e.flag, e.fell, e.safe, e.seats_changed k, by simpa [changed] using e.size,
    by rwa [names_changed]⟩
  · rw [e.list, changed, changed, List.map_map, List.map_map]
    refine List.map_congr_left fun z m => ?_
    dsimp only [comp]; split_ifs with q
    · obtain ⟨v, u⟩ := held m q; rw [u, same]; rfl
    · rfl
  · rw [names_changed]; simp only [changed, List.forall_mem_map]; intro z m; split_ifs with q
    · obtain ⟨v, u⟩ := held m q; rw [u, same]; exact iff_of_false nofun o
    · exact e.which z m
theorem Tied.unchanged (o : (l'.map (·.1))[g]? = some n) (f) : changed l' n (Option.map f) = l' := by
  refine (List.map_congr_left fun z m => ?_).trans (List.map_id _)
  split_ifs with q
  · obtain ⟨a, z⟩ := z; cases q; cases (e.which _ m).2 o; rfl
  · rfl
/-- Session number g moves on both sides. -/
theorem Tied.own (o : (l'.map (·.1))[g]? = some n) {f} (same : f (false, y.2) = (false, y₂.2)) (k : Seated (Λ := J.late) n y₂)
    (flag : b₂ = false ↔ (y₂.2.1 h.party).round = 21) (fell : fallen T N F y₂.2.2.2.1 = L.toFinset)
    (tabs : Tabs (Λ := J.late) L.toFinset (l'.map (·.1))[g]? (l'.map (·.1)) t₂ s₂ t₂') : Tied Q g h L (changed l n f) l' b₂ y₂ t₂ s₂ t₂' := by
  have list : changed l n f = l'.map fun z => (z.1, z.2.getD (false, y₂.2)) := by
    rw [e.list, changed, List.map_map]
    refine List.map_congr_left fun ⟨a, z⟩ m => ?_
    have := e.which _ m; rw [o] at this
    dsimp only [comp] at this ⊢; split_ifs with q
    · cases q; cases this.2 rfl; exact congrArg _ same
    · cases z; exacts [absurd (Option.some.inj (this.1 rfl)).symm q, rfl]
  refine ⟨list, e.which, fun q => (by cases o.symm.trans q), flag, fell, e.safe, e.seats_changed fun v m => ?_, e.size, tabs⟩
  rw [e.list] at m
  obtain ⟨z, u, q⟩ := List.mem_map.1 m
  cases q
  rw [(e.which z u).2 o]
  exact same ▸ k
theorem Tied.seated (o : (l'.map (·.1))[g]? = some n) : Seated (Λ := J.late) n y :=
  e.seats (n, false, y.2) (lookup_mem (e.look.trans (congrArg (Option.map _) (e.target.2 o))))
end Graupel.Adaptive.Keygen.ManyRounds.Guessing
