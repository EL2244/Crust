import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsKeepingRel
/-! # Values written by the box are values of private cells -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G} {d : Picks G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Spots G → Prop}
  {l : Label} {v : Dig} {i j : Party G} {s t : Mid G} {w : Pt G → Option Stream} {S : Finset (Party G)} {κ : Ring G}

theorem Down.after {p : High G α} {q : Low G β} {Q P} (h : Down p T (pure ()) T' Q) (u : ∀ a T T', Q a T () T' → Down (pure a) T q T' P) :
    Down p T q T' P := fun U U' x => h U (fun _ => q >>= U') fun a T _ T' y => u a T T' y U U' x
theorem Inv.baseCover (h : Inv O d T₀ T T') {y} (n : w (.cover l y v i) = none) (o : O (.inl (.inl (.base (.cover l y v i))))) :
    Down (spotUp w (.cover l y v i)) T (look (.base (.cover l y v i))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact (h.read (z := .inr (.cover l y v i)) (z' := .inl (.inl (.base (.cover l y v i)))) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.cover ..))
    (h.putCover o)).after fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
theorem Inv.baseHash (h : Inv O d T₀ T T') {y} (n : w (.hash v j i y) = none) (o : O (.inl (.inl (.base (.markHash v j i y))))) :
    Down (head <$> spotUp w (.hash v j i y)) T (look (.base (.markHash v j i y))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact Sim.left (h.read (z := .inr (.hash v j i y)) (z' := .inl (.inl (.base (.markHash v j i y)))) head head_law (h.hash ..) (h.putHash o))
    fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
/-- The entry that a search by hash and party finds. -/
theorem Kept.found (k : Kept t) {y} (e : t.formed.lookup (l, v, i) = some y) : t.formed.find? (fun z => z.1.2 = (v, i)) = some ((l, v, i), y) := by
  cases e' : t.formed.find? (fun z => z.1.2 = (v, i)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e' _ (lookup_mem e))
  | some z =>
    obtain ⟨⟨l', v', i'⟩, y'⟩ := z
    have := List.find?_some e'
    obtain ⟨rfl, rfl⟩ : v' = v ∧ i' = i := Prod.mk.inj (of_decide_eq_true this)
    obtain ⟨a, b, c⟩ := (k.fine _ (lookup_mem e)).1 _ (List.mem_of_find?_eq_some e') rfl
    cases a; exact congrArg (fun y => some (_, y)) (Prod.ext b (c rfl))

theorem spy_point (k : Kept t) (h : Inv (Ok t) d T₀ T T') (r : Wrote W t w T') (x : Point G) :
    Down (lifted d w (seen t.toChest x)) T (glance W true t x) T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  by_cases c : sealed x
  swap
  · rw [glance_plain _ _ (eq_false_of_ne_true c)]
    refine (Inv.both (L := fun _ => True) (.any (only_mono (one_seen _ (eq_false_of_ne_true c)).only.1 fun z => Or.imp_right ?_) fun _ => trivial) h).mono
      fun _ _ _ _ u => ⟨u.1, u.2.2⟩
    rintro ⟨o, l, a, b, v, rfl, u⟩
    exact ⟨o, l, a, b, v, rfl, .inr ((u k.tidy).imp mem_gone.2 mem_gone.2)⟩
  cases x with
  | cover l y v i =>
    rw [show lifted d w (seen t.toChest (.cover l y v i)) = spotUp w (.cover l y v i) from bind_pure (spotUp w _)]
    simp only [glance, true_or, if_true]
    rcases e : t.held.lookup (l, v, i) with _ | z
    · exact h.baseCover (r.bare _ _ _ _ e) trivial
    obtain ⟨S, e'⟩ := Option.isSome_iff_exists.1 (k.held l v i (by rw [e]; rfl))
    obtain ⟨u, q, c⟩ := r.cover _ _ _ _ _ e e'
    rw [e']
    refine q.sum ?_
    split_ifs with g
    · unfold spotUp; rw [c, if_pos g]; exact .pure ⟨rfl, h⟩
    · exact h.baseCover ((c y).trans (if_neg g)) trivial
  | markHash v j i y =>
    rw [show lifted d w (seen t.toChest (.markHash v j i y)) = head <$> spotUp w (.hash v j i y) from bind_pure (head <$> spotUp w _)]
    simp only [glance, true_or, and_true]
    by_cases f : (v, j, i) ∈ t.fresh
    · obtain ⟨l, S, a, P, e, -, e₁, e₂, c⟩ := r.hash _ _ _ f
      rw [k.found e]; dsimp only
      rw [if_pos f]
      refine Gives.right e₁ ?_
      split_ifs with u
      · unfold spotUp; rw [c, if_pos u]; exact Sim.knownR e₂ (.pure ⟨rfl, h⟩)
      · exact h.baseHash ((c y).trans (if_neg u)) trivial
    · have := h.baseHash (w := w) (r.stale v j i y f) trivial
      split
      · rwa [if_neg f]
      · exact this
  | _ => cases c

/-- The hashes of the expected tags. -/
theorem hashes (k : Kept t) (g : t.formed.lookup (l, v, i) = some (S, κ)) (r : Wrote W t w T₀) {js u} (q : Known W t.toChest T₀ l v i κ js u) :
    ∀ T T', Inv (Ok t) d T₀ T T' → Down ((js.zip u).mapM fun y => head <$> spotUp w (.hash v y.1 i y.2)) T (js.mapM fun j =>
      if (v, j, i) ∈ t.fresh then look (.markHash v j i) else tagOf W t.toChest i κ l j false v >>= fun y => look (.base (.markHash v j i y))) T'
      fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  induction q with
  | nil => exact fun T T' h => .pure ⟨rfl, h⟩
  | @cons j a js u q _ ih =>
    intro T T' h
    rw [List.zip_cons_cons, List.mapM_cons, List.mapM_cons]
    refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e, h⟩ =>
      (ih T T' h).bind fun _ T _ T' ⟨e', h⟩ => .pure ⟨by rw [e, e'], h⟩
    split_ifs with f
    · obtain ⟨l', S', a', P, g', -, e₁, e₂, c⟩ := r.hash _ _ _ f
      obtain ⟨rfl, -, x⟩ := k.same g g'
      rw [show S'.2 = κ from x rfl] at e₁
      unfold spotUp
      rw [c, if_pos (q.unique e₁)]
      exact Sim.knownR (h.ext _ _ e₂) (.pure ⟨rfl, h⟩)
    · exact (q.ext h.ext).right (h.baseHash (r.stale _ _ _ _ f) trivial)
theorem tail (k : Kept t) (e : t.formed.lookup (l, v, i) = some (S, κ)) (r : Wrote W t w T₀) {u} (q : Known W t.toChest T₀ l v i κ (others S i) u)
    (h : Inv (Ok t) d T₀ T T') (give : List Mark) (last : Bool) (m : Bytes) (x : α) :
    Down ((if last then ((others S i).zip u).mapM fun y => head <$> spotUp w (.hash v y.1 i y.2) else pure []) >>= fun hashes =>
      spotUp w (.cover l (total u) v i) >>= fun pad => pure (((give, hashes, under pad m) : Closed), x)) T (softTail W give i κ l v S last m t) T'
      fun a T a' T' => a.1 = a'.1 ∧ a.2 = x ∧ a'.2 = t ∧ Inv (Ok t) d T₀ T T' := by
  refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₁, h⟩ =>
    Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₂, h⟩ => .pure ⟨by rw [e₁, e₂], rfl, rfl, h⟩
  · cases last
    · exact .pure ⟨rfl, h⟩
    · exact hashes k e r q _ _ h
  · rcases c : t.held.lookup (l, v, i) with _ | z
    · exact (q.ext h.ext).sum (h.baseCover (r.bare _ _ _ _ c) trivial)
    · obtain ⟨u', q', c'⟩ := r.cover _ _ _ _ _ c e
      unfold spotUp; rw [c', if_pos (by rw [q.unique q'])]; exact .pure ⟨rfl, h⟩
end MoulinMajority.Adaptive.Sealed.Keys.Seal
