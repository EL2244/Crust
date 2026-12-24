import Graupel.Moves.Proof.RareSane
import Graupel.Moves.Quantum.Proof.WalkBase
/-! # What a ledger shows with no secret of a capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common
open Graupel.Reshare.Moves.Rare (Sealed Paired)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-- An event without the reads on capsules and without the secret of a capsule for an honest machine. -/
def dim : Event L CT → Option (Event L CT)
  | .used _ _ (.pair ..) _ | .asked _ (.pair ..) => none
  | .wrapped c _ a b true => some (.wrapped c 0 a b true)
  | e => some e
def veil : Mark L CT → Option (Mark L CT) | .event e => (dim e).map .event | e => some e
def view (l : List (Mark L CT)) : List (Mark L CT) := l.filterMap veil
/-- The names of capsules go with the inputs on capsules, and no other name does. -/
def Formed (l : List (Mark L CT)) : Prop := ∀ e ∈ l, ∀ h k x, e.Uses h k x → (Sealed h ↔ Paired x)
variable {l l' : List (Mark L CT)} {e e' : Mark L CT} {h : Label L CT} {k : Key} {x y : PrfIn CT}
theorem veil_cases (e : Mark L CT) : Mark.Paired e ∧ veil e = none ∨ (∃ c k a b, e = .event (.wrapped c k a b true)) ∨
    ¬ Mark.Paired e ∧ veil e = some e ∧ ∀ e', veil e' = some e → e' = e := by
  have o {e : Mark L CT} (n : ∀ c k a b, e ≠ .event (.wrapped c k a b true)) (e') (z : veil e' = some e) : e' = e := by
    rcases e' with ⟨⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | ⟨_, _, _, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ <;> cases z <;> first | rfl | exact absurd rfl (n _ _ _ _)
  rcases e with ⟨⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | ⟨_, _, _, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ <;> first | exact .inl ⟨trivial, rfl⟩ | exact .inr (.inl ⟨_, _, _, _, rfl⟩) | exact .inr (.inr ⟨id, rfl, o nofun⟩)
theorem paired_tag (t : tagOf y = tagOf x) (n : ¬ Paired x) : ¬ Paired y := fun p => by
  cases y <;> first | exact p | skip
  exact n (Moves.Single.eq (by trivial) t.symm ▸ trivial)
section
variable (v : view l = view l')
include v
theorem mem_veil (m : e ∈ l) (z : veil e = some e') : ∃ a ∈ l', veil a = some e' :=
  List.mem_filterMap.1 (show e' ∈ view l' from v ▸ List.mem_filterMap.2 ⟨e, m, z⟩)
theorem mem_view (m : e ∈ l) (n : ¬ Mark.Paired e) (w : ∀ c k a b, e ≠ .event (.wrapped c k a b true)) : e ∈ l' := by
  rcases veil_cases e with z | ⟨_, _, _, _, z⟩ | z
  exacts [absurd z.1 n, absurd z (w _ _ _ _), let ⟨a, i, u⟩ := mem_veil v m z.2.1; z.2.2 a u ▸ i]
theorem wrapped_view {c a b} (m : .event (.wrapped c k a b true) ∈ l) : ∃ k', .event (.wrapped c k' a b true) ∈ l' := by
  obtain ⟨u, i, z⟩ := mem_veil v m rfl
  rcases veil_cases u with y | ⟨_, _, _, _, rfl⟩ | y
  · cases y.2.symm.trans z
  · cases z; exact ⟨_, i⟩
  · cases y.2.1.symm.trans z; exact ⟨_, i⟩
theorem uses_view (m : e ∈ l) (u : e.Uses h k x) (n : ¬ Paired x) : e ∈ l' := by
  refine mem_view v m (fun p => n ?_) fun _ _ _ _ z => by subst z; exact u.elim id nofun
  rcases e with ⟨⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ <;> first | exact p.elim | exact (Rare.uses_used u).2.2 ▸ trivial | exact (u.elim id nofun).elim
end
theorem uses_plain (u : e.Uses h k x) (n : ¬ Mark.Paired e) : ¬ Paired x := fun p => by
  rcases u with u | rfl
  · unfold Mark.Claims at u
    split at u
    · obtain ⟨-, -, z⟩ := u; cases x <;> first | exact p | (subst z; exact n trivial)
    · obtain ⟨rfl, rfl, rfl⟩ := u; exact p
    · exact u
  · cases x <;> first | exact p | exact n trivial
theorem clash_view (v : view l = view l') (f : Formed (e :: l)) (n : ¬ Mark.Paired e) (c : Clash l e) : Clash l' e := by
  refine c.imp_right fun ⟨h, k, x, u, c⟩ => ⟨h, k, x, u, ?_⟩
  have p := uses_plain u n
  have cl {h k e'} (m : e' ∈ l) (z : e'.Claims h k x) : e' ∈ l' := uses_view v m (.inl z) p
  rcases c with ⟨a, h', ne, k', x', t, e', m, z⟩ | ⟨a, h₁, n₁, h₂, n₂, n₃, ⟨k₁, e₁, m₁, z₁⟩, k₂, e₂, m₂, z₂⟩ | ⟨k', ne, x', e', m, z⟩ |
    ⟨rid, lo, hi, pad, a, b, h', k', lo', hi', pad', c, d, ne, e', m, z⟩ | ⟨a, e', m, z⟩ | ⟨s, a, b, k', c, d, z, m⟩ | ⟨s, a, b, z, m⟩ | ⟨rid, z, m⟩
  · exact .inl ⟨a, h', ne, k', x', t, e', uses_view v m z (paired_tag t p), z⟩
  · exact .inr (.inl ⟨a, h₁, n₁, h₂, n₂, n₃, ⟨k₁, e₁, cl m₁ z₁, z₁⟩, k₂, e₂, cl m₂ z₂, z₂⟩)
  · exact .inr (.inr (.inl ⟨k', ne, x', e', uses_view v m z fun q =>
      p ((f e List.mem_cons_self _ _ _ u).1 ((f e' (List.mem_cons_of_mem _ m) _ _ _ z).2 q)), z⟩))
  · exact .inr (.inr (.inr (.inl ⟨rid, lo, hi, pad, a, b, h', k', lo', hi', pad', c, d, ne, e', uses_view v m (.inl z) id, z⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨a, e', uses_view v m z p, z⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, a, b, k', c, d, z, mem_view v m id nofun⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, a, b, z, fun i => m (mem_view v.symm i id nofun)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rid, z, fun i => m (mem_view v.symm i id nofun)⟩))))))
theorem bad_same (v : view l = view l') (f : Formed (e :: l)) (f' : Formed (e :: l')) (o : Bad l e true) : Bad l' e true := by
  have n : ¬ Mark.Paired e := fun p => o.1 ⟨rfl, p⟩
  refine ⟨o.1, o.2.imp (clash_view v f n) (.imp ?_ fun ⟨g, _⟩ => ⟨?_, n⟩)⟩
  · rintro (⟨c, a, b, k, k', x, u, -⟩ | ⟨c, k, a, b, k', a', b', z, m | m⟩ | ⟨h, x, z, m⟩ | ⟨u, z, m⟩ | ⟨c, h, h', k, x, u, ne, e', m, z⟩ | z)
    · exact absurd ((f e List.mem_cons_self _ _ _ u).1 trivial) (uses_plain u n)
    · exact let ⟨k'', i⟩ := wrapped_view v m; .inr (.inl ⟨c, k, a, b, k'', a', b', z, .inl i⟩)
    · exact .inr (.inl ⟨c, k, a, b, k', a', b', z, .inr (mem_view v m id nofun)⟩)
    · exact .inr (.inr (.inl ⟨h, x, z, fun i => m (mem_view v.symm i id nofun)⟩))
    · exact .inr (.inr (.inr (.inl ⟨u, z, mem_view v m id nofun⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨fun q => c (clash_view v.symm f' n q), h, h', k, x, u, ne, e',
        uses_view v m (.inl z) (uses_plain (.inl u) n), z⟩))))
    · exact .inr (.inr (.inr (.inr (.inr z))))
  · rcases g with ⟨k, x, h, x', rfl, t, s, e', m, z⟩ | ⟨h, k, x, x', u, t, m⟩
    · have p : ¬ Paired x := fun p => by cases x <;> first | exact p | exact n trivial
      exact .inl ⟨k, x, h, x', rfl, t, s.imp (mt fun i => mem_view v.symm i id nofun) (mt fun i => mem_view v.symm i id nofun), e',
        uses_view v m (.inl z) (paired_tag t p), z⟩
    · have p := paired_tag t (uses_plain (.inl u) n)
      exact .inr ⟨h, k, x, x', u, t, mem_view v m (fun q => by cases x' <;> first | exact q | exact p trivial) nofun⟩
theorem bad_wrapped {c k k' a b} (o : Bad l (.event (.wrapped c k a b true)) true) : Bad l (.event (.wrapped c k' a b true)) true := by
  have u {h k₁ x} : ¬ (Mark.event (.wrapped c k a b true) : Mark L CT).Uses h k₁ x := fun z => z.elim id nofun
  refine ⟨fun z => z.2, .inr (.inl (.inr (.inl ?_)))⟩
  obtain ⟨-, (z | ⟨_, _, _, z, -⟩) | (⟨_, _, _, _, _, _, z, -⟩ | ⟨_, _, _, _, k₂, a', b', z, m⟩ | ⟨_, _, z, -⟩ | ⟨_, z, -⟩ |
    ⟨-, _, _, _, _, z, -⟩ | z) | ⟨⟨_, _, _, _, z, -⟩ | ⟨_, _, _, _, z, -⟩, -⟩⟩ := o <;>
    first | exact (u z).elim | exact z.elim | (cases z; exact ⟨_, _, _, _, k₂, a', b', rfl, m⟩) | cases z
theorem Formed.tail (f : Formed (e :: l)) : Formed l := fun a m => f a (List.mem_cons_of_mem _ m)
theorem Formed.append (f : Formed l) (f' : Formed l') : Formed (l ++ l') := fun a m => (List.mem_append.1 m).elim (f a) (f' a)
theorem view_view (l : List (Mark L CT)) : view (view l) = view l := by
  rw [view, view, List.filterMap_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  rcases veil_cases e with z | ⟨_, _, _, _, rfl⟩ | z
  exacts [by rw [z.2]; rfl, rfl, by rw [z.2.1]; exact z.2.1]
theorem Formed.view (f : Formed l) : Formed (view l) := fun a m h k x u => by
  obtain ⟨e, i, z⟩ := List.mem_filterMap.1 m
  rcases veil_cases e with y | ⟨_, _, _, _, rfl⟩ | y
  · cases y.2.symm.trans z
  · cases z; exact (u.elim id nofun).elim
  · cases y.2.1.symm.trans z; exact f _ i h k x u
/-- One more mark is dropped and ends nothing, or it stays and ends a comparison on both sides or on none. -/
theorem view_cons (f : Formed (e :: l)) : view (e :: l) = view l ∧ ¬ Bad l e true ∨
    ∃ e', view (e :: l) = e' :: view l ∧ (Bad l e true ↔ Bad (view l) e' true) := by
  have g {e} (f : Formed (e :: l)) : Formed (e :: Walk.view l) := fun a m =>
    (List.mem_cons.1 m).elim (fun z => z ▸ f e List.mem_cons_self) (f.tail.view a)
  have same {e} (f : Formed (e :: l)) : Bad l e true ↔ Bad (view l) e true :=
    ⟨bad_same (view_view l).symm f (g f), bad_same (view_view l) (g f) f⟩
  rcases veil_cases e with z | ⟨_, _, _, _, rfl⟩ | z
  · exact .inl ⟨List.filterMap_cons_none z.2, fun o => o.1 ⟨rfl, z.1⟩⟩
  · exact .inr ⟨_, rfl, (same f).trans ⟨bad_wrapped, bad_wrapped⟩⟩
  · exact .inr ⟨e, List.filterMap_cons_some z.2.1, same f⟩
theorem calm_view (f : Formed l) : Calm true (view l) ↔ Calm true l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have := ih f.tail
    unfold Calm at this ⊢
    rcases view_cons f with ⟨z, o⟩ | ⟨e', z, o⟩ <;> rw [z, ever_cons]
    exacts [by rw [this, or_iff_right o], by rw [ever_cons, not_or, not_or, this, o]]
variable {F : Prims E L kem.CT} {l l' : List (Mark L kem.CT)} {b : Bool}
theorem single_view : Single F (view l) ↔ Single F l :=
  ⟨fun a => single_mono a fun _ m => mem_view (view_view l).symm m id nofun, fun a => single_mono a fun _ m => mem_view (view_view l) m id nofun⟩
theorem gained_view (f : Formed l) : Gained F true (view l) ↔ Gained F true l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have := ih f.tail
    have s := single_view (F := F) (l := e :: l)
    unfold Gained at this ⊢
    rcases view_cons f with ⟨z, o⟩ | ⟨e', z, o⟩ <;> rw [z] at s ⊢ <;> rw [ever_cons]
    exacts [by rw [this, or_iff_right fun w => o w.1], by rw [ever_cons, this, o, s]]
theorem lost_cons {e β} : Lost F β (e :: l) ↔ Calm β (e :: l) ∧ ¬ Single F (e :: l) ∨ Lost F β l :=
  ⟨fun ⟨t, s, p⟩ => (List.suffix_cons_iff.1 s).imp (fun (z : t = e :: l) => z ▸ p) fun s => ⟨t, s, p⟩,
    fun o => o.elim (fun p => ⟨_, List.suffix_refl _, p⟩) (·.mono (List.suffix_cons ..))⟩
theorem lost_view (f : Formed l) : Lost F true (view l) ↔ Lost F true l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [lost_cons, ← calm_view f, ← single_view, ← ih f.tail]
    rcases view_cons f with ⟨z, -⟩ | ⟨e', z, -⟩ <;> rw [z]
    exacts [⟨.inr, fun o => o.elim (fun p => ⟨_, List.suffix_refl _, p⟩) id⟩, lost_cons]
section
variable (v : view l = view l') (f : Formed l) (f' : Formed l')
include v f f'
theorem calm_iff : Calm true l ↔ Calm true l' := by rw [← calm_view f, v, calm_view f']
theorem gained_iff : Gained F true l ↔ Gained F true l' := by rw [← gained_view f, v, gained_view f']
theorem lost_iff : Lost F true l ↔ Lost F true l' := by rw [← lost_view f, v, lost_view f']
theorem won_iff : Won F true b l ↔ Won F true b l' :=
  or_congr (and_congr_right fun _ => by rw [← single_view, v, single_view]) (gained_iff v f f')
end
theorem won_seen (w : Won F true b l) (β) : Won F β b l := w.imp_right fun ⟨e, t, s, o, p⟩ => ⟨e, t, s, bad_seen o β, p⟩
theorem Lost.blind {β} (a : Lost F β l) : Lost F true l := let ⟨t, s, c, p⟩ := a; ⟨t, s, c.blind, p⟩
end Graupel.Reshare.Moves.Steady.Walk
