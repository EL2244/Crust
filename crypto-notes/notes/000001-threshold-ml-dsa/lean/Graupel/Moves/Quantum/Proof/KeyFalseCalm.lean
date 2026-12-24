import Graupel.Moves.Quantum.Proof.KeyTwin
/-! # A ledger in which no mark ends the comparison -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {L : Line} {kem : Kem} {i : ℕ} {l t : List (Mark L kem.CT)} {e : Mark L kem.CT} {h h' : Label L kem.CT} {k k' : Key}
  {x x' y : PrfIn kem.CT} {I I' : Option Digest → Prop}

theorem Spoilt.mono (a : Spoilt i t) (s : t <:+ l) : Spoilt i l := let ⟨e, u, j, p⟩ := a; ⟨e, u, j.trans s, p⟩
/-- The marks but the reads on both capsules. -/
def unpaired (l : List (Mark L kem.CT)) : List (Mark L kem.CT) := l.filter fun e => ¬ Steady.Mark.Paired e
theorem mem_unpaired : e ∈ unpaired l ↔ e ∈ l ∧ ¬ Steady.Mark.Paired e := by simp [unpaired]
theorem clash_unpaired (c : Clash (unpaired t) e) : Clash t e := by
  have up {e} (m : e ∈ unpaired t) : e ∈ t := (mem_unpaired.1 m).1
  refine c.imp id fun ⟨h, k, x, u, c⟩ => ⟨h, k, x, u, ?_⟩
  rcases c with ⟨a, h', n, k', x', z, e', m, b⟩ | ⟨a, h₁, n₁, h₂, n₂, n, ⟨k₁, e₁, m₁, b₁⟩, k₂, e₂, m₂, b₂⟩ | ⟨k', n, x', e', m, b⟩ |
    ⟨rid, lo, hi, pad, z, a, h', k', lo', hi', pad', p, q, n, e', m, b⟩ | ⟨a, e', m, b⟩ | ⟨s, a, b, k', c, d, z, m⟩ | ⟨s, a, b, z, m⟩ | ⟨rid, z, m⟩
  · exact .inl ⟨a, h', n, k', x', z, e', up m, b⟩
  · exact .inr (.inl ⟨a, h₁, n₁, h₂, n₂, n, ⟨k₁, e₁, up m₁, b₁⟩, k₂, e₂, up m₂, b₂⟩)
  · exact .inr (.inr (.inl ⟨k', n, x', e', up m, b⟩))
  · exact .inr (.inr (.inr (.inl ⟨rid, lo, hi, pad, z, a, h', k', lo', hi', pad', p, q, n, e', up m, b⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨a, e', up m, b⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, a, b, k', c, d, z, up m⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, a, b, z, fun j => m (mem_unpaired.2 ⟨j, id⟩)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rid, z, fun j => m (mem_unpaired.2 ⟨j, id⟩)⟩))))))
theorem bad_unpaired {b} (n : ¬ Steady.Mark.Paired e) (o : Off (unpaired t) e) : Steady.Bad t e b := by
  have up {e} (m : e ∈ unpaired t) : e ∈ t := (mem_unpaired.1 m).1
  refine ⟨fun z => n z.2, ?_⟩
  by_cases c : Clash t e
  · exact .inl c
  rcases o with (⟨⟨k, x, h, x', z, u, s, e', m, b⟩ | ⟨h, k, x, x', a, u, m⟩, -⟩ | ⟨c, a, b, k, k', x, u, m, z⟩ | ⟨c, k, a, b, k', a', b', z, m⟩ |
    ⟨h, x, z, m⟩ | ⟨u, z, m⟩ | ⟨-, h, h', k, x, a, z, e', m, b⟩ | z) | o
  · exact .inr (.inr ⟨.inl ⟨k, x, h, x', z, u, s.imp (mt fun j => mem_unpaired.2 ⟨j, id⟩) (mt fun j => mem_unpaired.2 ⟨j, id⟩), e', up m, b⟩, n⟩)
  · exact .inr (.inr ⟨.inr ⟨h, k, x, x', a, u, up m⟩, n⟩)
  · exact .inr (.inl (.inl ⟨c, a, b, k, k', x, u, up m, z⟩))
  · exact .inr (.inl (.inr (.inl ⟨c, k, a, b, k', a', b', z, m.imp up up⟩)))
  · exact .inr (.inl (.inr (.inr (.inl ⟨h, x, z, fun j => m (mem_unpaired.2 ⟨j, id⟩)⟩))))
  · exact .inr (.inl (.inr (.inr (.inr (.inl ⟨u, z, up m⟩)))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨c, h, h', k, x, a, z, e', up m, b⟩))))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inr z))))))
  · exact absurd (clash_unpaired o) c
theorem calm_unpaired (c : ¬ Spoilt i l) : Calm (unpaired l) := by
  induction l with
  | nil => exact ever_nil
  | cons e l ih =>
    have ih := ih fun z => c (z.mono (List.suffix_cons ..))
    by_cases n : Steady.Mark.Paired e
    · rwa [unpaired, List.filter_cons_of_neg (by simpa using n)]
    · rw [unpaired, List.filter_cons_of_pos (by simpa using n)]
      exact fun z => (ever_cons.1 z).elim (fun o => c (ever_cons.2 (.inl (bad_unpaired n o)))) ih
theorem paired_single (p : Paired x) : Single x := by cases x <;> first | exact p.elim | trivial
theorem Claimed.unpaired (a : Claimed l h k x) (n : ¬ Paired x) : Claimed (unpaired l) h k x := by
  obtain ⟨e, m, a⟩ := a
  refine ⟨e, mem_unpaired.2 ⟨m, fun p => ?_⟩, a⟩
  unfold Mark.Claims at a
  split at a
  · rw [a.2.2] at p; cases x <;> first | exact p | exact n trivial
  · exact p
  · exact a
theorem owns_unpaired (a : Owns l k x h) (n : ¬ Paired x) : Owns (unpaired l) k x h :=
  let ⟨y, t, a⟩ := a; ⟨y, t, Claimed.unpaired a fun p => n ((paired_single p).eq t.symm ▸ p)⟩
theorem owns_mono (a : Owns t k x h) (s : t ⊆ l) : Owns l k x h := let ⟨y, u, e, m, a⟩ := a; ⟨y, u, e, s m, a⟩
/-- The name and the input of a read fit. -/
theorem owns_shape (f : Fine l) (a : Owns l k x h) : Sealed h ↔ Paired x := by
  obtain ⟨y, u, e, m, a⟩ := a
  obtain ⟨p, t, z⟩ := List.append_of_mem m
  refine ((f e t ⟨p, z.symm⟩).shape h k y (.inl a)).1.trans ⟨fun p => ?_, fun p => ?_⟩
  exacts [(paired_single p).eq u.symm ▸ p, (paired_single p).eq u ▸ p]
theorem place_paired (p : Paired x) : (place I h x).1 = cell h x := by
  cases x <;> first | exact p.elim | (rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rfl)
variable (c : ¬ Spoilt i l)
include c
theorem one_owner (a : Owns l k x h) (b : Owns l k x h') (n : ¬ Paired x) : h = h' :=
  Option.some.inj (Goes.unique (r := some h) (r' := some h') (calm_unpaired c) (owns_unpaired a n) (owns_unpaired b n))
/-- Two names are not read at one place. -/
theorem one_place (a : Owns l k x h) (b : Owns l k' x' h') (z : (place I h x).1 = (place I h' x').1) :
    h = h' ∧ x = x' ∧ (¬ Paired x → k = k') := by
  by_cases p : Paired x
  · obtain ⟨u, v⟩ := spot_cell (k := 0) (r := some h') (z.symm.trans (place_paired p))
    exact ⟨(Option.some.inj u).symm, v.symm, fun n => absurd p n⟩
  by_cases p' : Paired x'
  · obtain ⟨-, v⟩ := spot_cell (k := 0) (r := some h) (z.trans (place_paired p'))
    exact absurd (v ▸ p') p
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Goes.inj (r := some h) (r' := some h') (I := I) (calm_unpaired c) (owns_unpaired a p) (owns_unpaired b p') z)
  exact ⟨one_owner c a b p, rfl, fun _ => rfl⟩
theorem kept_of {s a b} (m : Claimed l (.hk s) k (.coinKey a b)) : .kept s k a b ∈ l :=
  (mem_unpaired.1 ((calm_unpaired c).kept (Claimed.unpaired m id))).1
theorem one_kept {s a b a' b'} (m : .kept s k a b ∈ l) (m' : .kept s k' a' b' ∈ l) : Mark.kept s k a b = (.kept s k' a' b' : Mark L kem.CT) :=
  (calm_unpaired c).one_kept (mem_unpaired.2 ⟨m, id⟩) (mem_unpaired.2 ⟨m', id⟩)
/-- The place of a name stays if the marks of runs stay. -/
theorem place_stays (f : Fine l) (a : Owns l k x h) (same : ∀ o : Option Digest, (∀ d, o = some d → .joined d ∈ l) → I' o = I o) :
    place I' h x = place I h x := by
  by_cases p : Paired x
  · have := (owns_shape f a).2 p
    exact place_congr (fun _ _ e => by subst e; exact this.elim) (fun _ _ _ _ e => by subst e; exact this.elim) fun _ _ _ _ e => by subst e; exact p.elim
  obtain ⟨y, t, g⟩ := owns_unpaired a p
  have j {d} (r) : .joined d ∈ l := (mem_unpaired.1 ((calm_unpaired c).joined (rid := d) g r)).1
  refine place_congr (fun s o e => same _ fun d u => j (.inl ⟨s, u ▸ e⟩))
    (fun p o a b e => same _ fun d u => j (.inr (.inl ⟨p, a, b, u ▸ e⟩))) fun d lo hi pad e => same _ fun _ u => ?_
  cases u; subst e
  exact j (.inr (.inr ⟨lo, hi, pad, Single.eq (by trivial) t⟩))
end Graupel.Reshare.Moves.Named
