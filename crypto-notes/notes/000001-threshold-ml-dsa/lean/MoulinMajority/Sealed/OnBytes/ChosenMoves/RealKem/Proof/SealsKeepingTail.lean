import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsKeepingRel
/-! # Values written by the box are values of private cells -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {d : Drawn G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Spots G → Prop}
  {K : Keys G} {l : Label} {v : Dig} {i j : Party G} {s t : Mid G} {w : Pt G → Option Stream} {S : Finset (Party G)} {κ : Ring G}

theorem Down.after {p : High G α} {q : Low G β} {Q P} (h : Down p T (pure ()) T' Q) (u : ∀ a T T', Q a T () T' → Down (pure a) T q T' P) :
    Down p T q T' P := fun W W' x => h W (fun _ => q >>= W') fun a T _ T' y => u a T T' y W W' x
theorem Inv.baseCover {i : ℕ} (h : Inv O d T₀ T T') {y} (n : w (.cover l y v i) = none) (o : O (.inl (.inl (.base (.cover l y v i))))) :
    Down (spotUp w (.cover l y v i)) T (look (.base (.cover l y v i))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact (h.read (z := .inr (.cover l y v i)) (z' := .inl (.inl (.base (.cover l y v i)))) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.cover ..))
    (h.putCover o)).after fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
theorem Inv.baseHash {j i : ℕ} (h : Inv O d T₀ T T') {y} (n : w (.hash v j i y) = none) (o : O (.inl (.inl (.base (.markHash v j i y))))) :
    Down (Seal.head <$> spotUp w (.hash v j i y)) T (look (.base (.markHash v j i y))) T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  unfold spotUp; rw [n]
  exact Sim.left (h.read (z := .inr (.hash v j i y)) (z' := .inl (.inl (.base (.markHash v j i y)))) Seal.head head_law (h.hash ..) (h.putHash o))
    fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
/-- The entry that a search by hash and party finds. -/
theorem Kept.found (k : Kept t) {y} (e : t.formed.lookup (l, v, i) = some y) : t.formed.find? (fun z => z.1.2 = (v, i)) = some ((l, v, i), y) := by
  cases e' : t.formed.find? (fun z => z.1.2 = (v, i)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e' _ (lookup_mem e))
  | some z =>
    obtain ⟨⟨l', v', i'⟩, y'⟩ := z
    have := List.find?_some e'
    obtain ⟨rfl, rfl⟩ : v' = v ∧ i' = i := Prod.mk.inj (of_decide_eq_true this)
    obtain ⟨a, b, c, -⟩ := (k.agree _ (lookup_mem e)).1 _ (List.mem_of_find?_eq_some e') rfl
    cases a; exact congrArg (fun y => some (_, y)) (Prod.ext b (c rfl))

theorem spy_point (k : Kept t) (h : Inv (Ok t) d T₀ T T') (r : Wrote t w T') (x : Spot G) :
    Down (askUp w x) T (spy true t (.point x)) T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  have flat' {x : Spot G} (p : Plain (.inl (.inl (.base x)))) : Down (lifted (look (.base x))) T (look (.base x)) T' fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' :=
    (h.read (z := .inl (.inl (.inl (.base x)))) (z' := .inl (.inl (.base x))) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.plain _ p)) (h.putPlain p)).after
      fun a T T' x => Sim.knownR x.2 (.pure ⟨rfl, x.1⟩)
  cases x with
  | cover l y v n =>
    rw [askUp, spy]
    have pick {i S} (e : t.formed.lookup (l, v, i) = some S) (u : number S.2.new i = n) : t.who v n = some i := u ▸ k.who_of e (k.inside e)
    rcases o : t.who v n with _ | i
    · exact h.baseCover (r.bare _ _ _ _ fun i S e u => by cases o.symm.trans (pick e u)) trivial
    simp only [Option.elim_some, spyCover, true_or, if_true]
    rcases e : t.held.lookup (l, v, i) with _ | z
    · exact h.baseCover (r.bare _ _ _ _ fun i' S e' u => by cases o.symm.trans (pick e' u); exact e) trivial
    obtain ⟨S, e'⟩ := Option.isSome_iff_exists.1 (k.held l v i (by rw [e]; rfl))
    obtain ⟨u, q, c⟩ := r.cover _ _ _ _ _ e e'
    obtain rfl := k.of_who e' o
    rw [e']
    refine q.sum ?_
    split_ifs with g
    · unfold spotUp; rw [c, if_pos g]; exact .pure ⟨rfl, h⟩
    · exact h.baseCover ((c y).trans (if_neg g)) trivial
  | markHash v m n y =>
    rw [askUp, spy]
    have pick {l j i S} (e : t.formed.lookup (l, v, i) = some S) (u : number S.2.new j = m) (u' : number S.2.new i = n) (f : (v, j, i) ∈ t.fresh) :
        ((t.who v m).bind fun j => (t.who v n).map (j, ·)) = some (j, i) := by
      obtain ⟨-, l₁, S₁, e₁, mj, -⟩ := k.fresh _ _ _ f
      rw [← u, ← u', k.who_of e (k.inside e), k.who_of e ((k.same e e₁).2.1 ▸ (Finset.mem_erase.1 (mem_others.1 mj)).2)]; rfl
    rcases o : ((t.who v m).bind fun j => (t.who v n).map (j, ·)) with _ | ⟨j, i⟩
    · exact h.baseHash (r.stale _ _ _ _ fun _ _ _ _ e u u' f => by cases o.symm.trans (pick e u u' f)) trivial
    simp only [Option.elim_some, spyHash, true_or, and_true]
    by_cases f : (v, j, i) ∈ t.fresh
    · obtain ⟨l, S, a, P, e, e₁, e₂, c⟩ := r.hash _ _ _ f
      obtain ⟨j', o₁, o₂⟩ := Option.bind_eq_some_iff.1 o
      obtain ⟨i', o₂, o₃⟩ := Option.map_eq_some_iff.1 o₂
      cases o₃
      obtain rfl := k.of_who e o₁
      obtain rfl := k.of_who e o₂
      rw [k.found e]; dsimp only
      rw [if_pos f]
      refine Has.known ((has_honest (k.fresh _ _ _ f).1).2 e₁) ?_
      split_ifs with u
      · unfold spotUp; rw [c, if_pos u]; exact Sim.knownR e₂ (.pure ⟨rfl, h⟩)
      · exact h.baseHash ((c y).trans (if_neg u)) trivial
    · have := h.baseHash (w := w) (r.stale v m n y fun _ _ _ _ e u u' f' => by cases o.symm.trans (pick e u u' f'); exact f f') trivial
      split
      · rwa [if_neg f]
      · exact this
  | _ => exact flat' trivial

/-- The hashes of the expected tags. -/
theorem hashes (k : Kept t) (g : t.formed.lookup (l, v, i) = some (S, κ)) (r : Wrote t w T₀) {js u} (q : Known t.keys T₀ l v i κ js u) :
    (∀ j ∈ js, j ∈ S) → ∀ T T', Inv (Ok t) d T₀ T T' → Down ((js.zip u).mapM fun y => Seal.head <$> spotUp w (.hash v (number κ.new y.1) (number κ.new i) y.2)) T (js.mapM fun j =>
      if (v, j, i) ∈ t.fresh then look (.markHash v j i) else do look (.base (.markHash v (number κ.new j) (number κ.new i) (← t.mark i κ l j false v)))) T'
      fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T' := by
  induction q with
  | nil => exact fun _ T T' h => .pure ⟨rfl, h⟩
  | @cons j a js u q _ ih =>
    intro ms T T' h
    rw [List.zip_cons_cons, List.mapM_cons, List.mapM_cons]
    refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e, h⟩ =>
      (ih (fun j m => ms j (.tail _ m)) T T' h).bind fun _ T _ T' ⟨e', h⟩ => .pure ⟨by rw [e, e'], h⟩
    split_ifs with f
    · obtain ⟨l', S', a', P, g', e₁, e₂, c⟩ := r.hash _ _ _ f
      obtain ⟨rfl, -, x⟩ := k.same g g'
      rw [show S'.2 = κ from x rfl] at e₁ c
      unfold spotUp
      rw [c, if_pos (q.unique ((has_honest (k.fresh _ _ _ f).1).2 e₁))]
      exact Sim.knownR (h.ext _ _ e₂) (.pure ⟨rfl, h⟩)
    · exact (q.ext h.ext).known (h.baseHash (r.stale' k g (k.inside g) (ms j (.head _)) f) trivial)
/-- The rest of a close, once the party has formed its message. -/
def softTail (give : List Mark) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) (s : Mid G) :
    Low G (Closed × Mid G) :=
  (if last then (others S i).mapM fun j =>
      if (v, j, i) ∈ s.fresh then look (.markHash v j i) else do look (.base (.markHash v (number κ.new j) (number κ.new i) (← s.mark i κ l j false v))) else pure []) >>= fun hashes =>
  (s.held.lookup (l, v, i)).elim (do look (.base (.cover l (← sumAt s l v S i κ) v (number κ.new i)))) (pure ·.2) >>= fun pad => pure ((give, hashes, under pad m), s)
theorem softClose_eq (last : Bool) (m : Bytes) : softClose t i κ l v S last m = ((others S i).mapM fun j => t.mark i κ l j true v) >>= fun give =>
    (if t.Gave l v i then pure t else formedBy t l v S i κ <$> (if news t l v S i κ ≠ [] then
      (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>=
    softTail give i κ l v S last (List.replicate 48 0 ++ m) := by
  unfold softClose softTail
  refine congrArg _ (funext fun give => ?_)
  cases last <;> split_ifs <;> first | rfl | contradiction
theorem tail (k : Kept t) (e : t.formed.lookup (l, v, i) = some (S, κ)) (r : Wrote t w T₀) {u} (q : Known t.keys T₀ l v i κ (others S i) u)
    (h : Inv (Ok t) d T₀ T T') (give : List Mark) (last : Bool) (m : Bytes) (x : α) :
    Down ((if last then ((others S i).zip u).mapM fun y => Seal.head <$> spotUp w (.hash v (number κ.new y.1) (number κ.new i) y.2) else pure []) >>= fun hashes =>
      spotUp w (.cover l (total u) v (number κ.new i)) >>= fun pad => pure (((give, hashes, under pad m) : Closed), x)) T (softTail give i κ l v S last m t) T'
      fun a T a' T' => a.1 = a'.1 ∧ a.2 = x ∧ a'.2 = t ∧ Inv (Ok t) d T₀ T T' := by
  refine Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₁, h⟩ =>
    Sim.bind (P := fun a T a' T' => a = a' ∧ Inv (Ok t) d T₀ T T') ?_ fun _ T _ T' ⟨e₂, h⟩ => .pure ⟨by rw [e₁, e₂], rfl, rfl, h⟩
  · cases last
    · exact .pure ⟨rfl, h⟩
    · exact hashes k e r q (fun j m => (Finset.mem_erase.1 (mem_others.1 m)).2) _ _ h
  · rcases c : t.held.lookup (l, v, i) with _ | z
    · exact (q.ext h.ext).sum (h.baseCover (r.bare' k e (k.inside e) c) trivial)
    · obtain ⟨u', q', c'⟩ := r.cover _ _ _ _ _ c e
      unfold spotUp; rw [c', if_pos (by rw [q.unique q'])]; exact .pure ⟨rfl, h⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider
