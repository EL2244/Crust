import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsKeepingRel
/-! # Values written by the box are values of private cells -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (put_same puts puts_off puts_at fill_all)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {d : Picks G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Cell G ⊕ Ora → Prop}
  {l : Label} {v : Dig} {i j : Party G} {s t : Mid G} {w : Pt G → Option Stream} {S : Finset (Party G)}

theorem Down.after {p : High G α} {q : Low G β} {Q P} (h : Down p T (pure ()) T' Q) (u : ∀ a T T', Q a T () T' → Down (pure a) T q T' P) :
    Down p T q T' P := fun W W' x => h W (fun _ => q >>= W') fun a T _ T' y => u a T T' y W W' x
theorem Inv.baseCover (h : Inv O d T₀ T T') {y} (n : w (.cover l y v i) = none) (o : O (.inl (.base (.cover l y v i)))) :
    Down (spotUp w (.cover l y v i)) T (look (.base (.cover l y v i))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact (h.read (z := .inr (.cover l y v i)) (z' := .inl (.base (.cover l y v i))) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.cover ..))
    (h.putCover o)).after fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
theorem Inv.baseHash (h : Inv O d T₀ T T') {y} (n : w (.hash v j i y) = none) (o : O (.inl (.base (.markHash v j i y)))) :
    Down (head <$> spotUp w (.hash v j i y)) T (look (.base (.markHash v j i y))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact Sim.left (h.read (z := .inr (.hash v j i y)) (z' := .inl (.base (.markHash v j i y))) head head_law (h.hash ..) (h.putHash o))
    fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
theorem Kept.gave (k : Kept t) {l'} (h : t.Gave l v i) (h' : t.Gave l' v j) : l' = l := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 h; obtain ⟨S', e'⟩ := Option.isSome_iff_exists.1 h'
  exact (k.same e e').1

theorem peek_point (k : Kept t) (h : Inv (Ok t) d T₀ T T') (r : Wrote t w T') (x : Point G) :
    Down (askUp { t with held := [] } d w x) T (t.vault.ask look (glance true t) x) T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  have flat' {c : Cell G} (p : Plain (.inl c)) : Down (lifted (look c)) T (look c) T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' :=
    (h.read (z := .inl (.inl c)) (z' := .inl c) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.plain _ p)) (h.putPlain p)).after
      fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
  unfold askUp
  refine ask_rel (High G) (Low G) t (fun _ p p' => Down p T p' T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') x (fun c p => ?_) (fun l a b v o => ?_) ?_
  · rw [cellUp_plain p]; exact flat' p
  · exact (h.mark (s := { t with held := [] }) (.inr o)).after fun _ T T' x =>
      Sim.knownR (ν' := belowLaw G) (T' := T') (z := .inl (.mark l a b v)) x.2 (.pure ⟨rfl, x.1⟩)
  cases x with
  | cover l y v i =>
    simp only [restUp, glance, true_or, if_true]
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
    simp only [restUp, glance, true_or, and_true]
    by_cases f : (v, j, i) ∈ t.fresh
    · obtain ⟨l, a, P, g, e₁, e₂, c⟩ := r.hash _ _ _ f
      obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 g
      split
      swap
      · rename_i e'; exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e' _ (lookup_mem e))
      rename_i z e'
      obtain ⟨⟨l', v', i'⟩, S'⟩ := z
      have := List.find?_some e'
      obtain ⟨rfl, rfl⟩ : v' = v ∧ i' = i := Prod.mk.inj (of_decide_eq_true this)
      obtain rfl := k.gave g (lookup_of_mem (List.mem_of_find?_eq_some e'))
      rw [if_pos f]
      refine Has.known e₁ ?_
      split_ifs with u
      · unfold spotUp; rw [c, if_pos u]; exact Sim.knownR e₂ (.pure ⟨rfl, h⟩)
      · exact h.baseHash ((c y).trans (if_neg u)) trivial
    · have := h.baseHash (w := w) (r.stale v j i y f) trivial
      split
      · rwa [if_neg f]
      · exact this
  | _ => exact flat' (c := .base _) trivial

/-- The hashes of the expected tags. -/
theorem hashes (k : Kept t) (g : t.Gave l v i) (r : Wrote t w T₀) {js u} (q : Known T₀ l v i js u) : ∀ T T', Inv (Ok t) d T₀ T T' →
    Down ((js.zip u).mapM fun y => head <$> spotUp w (.hash v y.1 i y.2)) T (js.mapM fun j =>
      if (v, j, i) ∈ t.fresh then look (.markHash v j i) else do look (.base (.markHash v j i (← t.mark l j i v)))) T'
      fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  induction q with
  | nil => exact fun T T' h => .pure ⟨rfl, h⟩
  | @cons j a js u q _ ih =>
    intro T T' h
    rw [List.zip_cons_cons, List.mapM_cons, List.mapM_cons]
    refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e, h⟩ =>
      (ih T T' h).bind fun _ T _ T' ⟨e', h⟩ => .pure ⟨by rw [e, e'], h⟩
    split_ifs with f
    · obtain ⟨l', a', P, g', e₁, e₂, c⟩ := r.hash _ _ _ f
      obtain rfl := k.gave g g'
      unfold spotUp
      rw [c, if_pos (q.unique e₁)]
      exact Sim.knownR (h.ext _ _ e₂) (.pure ⟨rfl, h⟩)
    · exact (q.ext h.ext).known (h.baseHash (r.stale _ _ _ _ f) trivial)
/-- The rest of a close, once the party has formed its message. -/
def softTail (give : List Mark) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) (s : Mid G) : Low G (Closed × Mid G) :=
  (if last then (others S i).mapM fun j =>
      if (v, j, i) ∈ s.fresh then look (.markHash v j i) else do look (.base (.markHash v j i (← s.mark l j i v))) else pure []) >>= fun hashes =>
  (s.held.lookup (l, v, i)).elim (do look (.base (.cover l (← sumAt s l v S i) v i))) (pure ·.2) >>= fun pad => pure ((give, hashes, under pad m), s)
theorem softClose_eq (last : Bool) (m : Bytes) : softClose t i l v S last m = ((others S i).mapM fun j => t.mark l i j v) >>= fun give =>
    (if t.Gave l v i then pure t else formedBy t l v S i <$> (if news t l v S i ≠ [] then
      (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>=
    softTail give i l v S last (List.replicate 48 0 ++ m) := by
  unfold softClose softTail
  refine congrArg _ (funext fun give => ?_)
  cases last <;> split_ifs <;> rfl
theorem tail (k : Kept t) (e : t.formed.lookup (l, v, i) = some S) (r : Wrote t w T₀) {u} (q : Known T₀ l v i (others S i) u)
    (h : Inv (Ok t) d T₀ T T') (give : List Mark) (last : Bool) (m : Bytes) (x : α) :
    Down ((if last then ((others S i).zip u).mapM fun y => head <$> spotUp w (.hash v y.1 i y.2) else pure []) >>= fun hashes =>
      spotUp w (.cover l (total u) v i) >>= fun pad => pure (((give, hashes, under pad m) : Closed), x)) T (softTail give i l v S last m t) T'
      fun a T a' T' => a.1 = a'.1 ∧ a.2 = x ∧ a'.2 = t ∧ Inv (Ok t) d T₀ T T' := by
  refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₁, h⟩ =>
    Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₂, h⟩ => .pure ⟨by rw [e₁, e₂], rfl, rfl, h⟩
  · cases last
    · exact .pure ⟨rfl, h⟩
    · exact hashes k (by unfold Mid.Gave; rw [e]; rfl) r q _ _ h
  · rcases c : t.held.lookup (l, v, i) with _ | z
    · exact (q.ext h.ext).sum (h.baseCover (r.bare _ _ _ _ c) trivial)
    · obtain ⟨u', q', c'⟩ := r.cover _ _ _ _ _ c e
      unfold spotUp; rw [c', if_pos (by rw [q.unique q'])]; exact .pure ⟨rfl, h⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
