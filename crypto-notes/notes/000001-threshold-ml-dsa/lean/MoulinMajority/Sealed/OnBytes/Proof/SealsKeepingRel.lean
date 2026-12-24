import MoulinMajority.Sealed.OnBytes.Proof.SealsBox
import MoulinMajority.Sealed.OnBytes.Proof.SealsKeepingFill
/-! # The tables of the run under the box and of the run on private cells -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (pairOf put_same)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {d : Drawn G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Cell G ⊕ Ora → Prop}
  {K : Keys G} {l : Label} {v : Dig} {i j : Party G} {s t : Mid G}

abbrev Down {α β : Type} := @Sim α β _ _ _ _ (jointLaw G) (belowLaw G)
/-- The two tables hold the same values, the right one holds only cells that O allows, and it extends T₀. -/
structure Inv (O : Cell G ⊕ Ora → Prop) (d : Drawn G) (T₀ : Tab (Below G)) (T : Tab (Joint G)) (T' : Tab (Below G)) : Prop where
  plain : ∀ z, Plain z → T (.inl z) = T' z
  marks : ∀ l j i v, T' (.inl (.mark l j i v)) = (d (l, j, i, v)).or (T (.inl (.inl (.mark l j i v))))
  cover : ∀ l y v i, T (.inr (.cover l y v i)) = T' (.inl (.base (.cover l y v i)))
  hash : ∀ v j i y, (T (.inr (.hash v j i y))).map head = T' (.inl (.base (.markHash v j i y)))
  unread : ∀ z, ¬ Plain z → T' z ≠ none → O z
  ext : Ext T₀ T'
theorem Inv.mono (h : Inv O d T₀ T T') (u : ∀ z, O z → O' z) (e : Ext T₁ T₀) : Inv O' d T₁ T T' :=
  { h with unread := fun z p n => u z (h.unread z p n), ext := fun z v x => h.ext z v (e z v x) }
theorem Inv.here (h : Inv O d T₀ T T') : Inv O d T' T T' := { h with ext := fun _ _ x => x }
theorem ext_put {z : Cell G ⊕ Ora} {y} (h : Ext T₀ T') (u : ∀ w, T' z = some w → w = y) : Ext T₀ (put T' z y) := fun z' w x => by
  by_cases c : z' = z
  · subst c; rw [put_self, u w (h _ _ x)]
  · rw [put_ne _ _ c]; exact h _ _ x
theorem unread_put {z : Cell G ⊕ Ora} {y} (h : ∀ z, ¬ Plain z → T' z ≠ none → O z) (u : ¬ Plain z → O z) : ∀ z', ¬ Plain z' → put T' z y z' ≠ none → O z' :=
  fun z' p n => by
    by_cases c : z' = z
    · subst c; exact u p
    · rw [put_ne _ _ c] at n; exact h z' p n
/-- A read of one cell on the left, with its twin filled on the right. -/
theorem Inv.read {z : (Cell G ⊕ Ora) ⊕ Pt G} {z' : Cell G ⊕ Ora} (c : Joint G z → Below G z') (law : (jointLaw G z).map c = belowLaw G z')
    (h : Inv O d T₀ T T') (same : (T z).map c = T' z') (keep : ∀ y, Ext T₀ (put T' z' (c y)) → Inv O d T₀ (put T z y) (put T' z' (c y))) :
    Down (.ask z .ret) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ T' z' = some (c a) := fun W W' w => by
  show lazy (jointLaw G) (.ask z W) T true ≤ lazy (belowLaw G) (W' ()) T' true
  rcases e : T z with _ | y
  · rw [e] at same
    rw [lazy_new _ e, ← fill_true _ same.symm, ← law, avg_map]
    exact avg_le_avg fun y _ => w _ _ _ _ ⟨keep y (ext_put h.ext fun _ x => by cases same.trans x), put_self ..⟩
  · rw [e] at same
    rw [lazy_ask_some _ e]; exact w _ _ _ _ ⟨h, same.symm⟩
theorem Inv.putPlain (h : Inv O d T₀ T T') {z : Cell G ⊕ Ora} (p : Plain z) (y) (e : Ext T₀ (put T' z y)) : Inv O d T₀ (put T (.inl z) y) (put T' z y) := by
  refine ⟨fun z' p' => ?_, fun l j i v => ?_, fun l w v i => ?_, fun v j i w => ?_, unread_put h.unread fun n => (n p).elim, e⟩
  · by_cases c : z' = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (Sum.inl.inj u), put_ne _ _ c]; exact h.plain z' p'
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by rintro ⟨⟩; exact p)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p)]; exact h.hash ..
theorem Inv.putMark (h : Inv O d T₀ T T') (n : d (l, j, i, v) = none) (o : O (.inl (.mark l j i v))) (y) (e : Ext T₀ (put T' (.inl (.mark l j i v)) y)) :
    Inv O d T₀ (put T (.inl (.inl (.mark l j i v))) y) (put T' (.inl (.mark l j i v)) y) := by
  refine ⟨fun z' p' => ?_, fun l' j' i' v' => ?_, fun l w v i => ?_, fun v j i w => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by rintro ⟨⟩; exact p'), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · by_cases c : (l', j', i', v') = (l, j, i, v)
    · cases c; rw [put_self, put_self, n]; rfl
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
theorem Inv.putCover (h : Inv O d T₀ T T') {w} (o : O (.inl (.base (.cover l w v i)))) (y) (e : Ext T₀ (put T' (.inl (.base (.cover l w v i))) y)) :
    Inv O d T₀ (put T (.inr (.cover l w v i)) y) (put T' (.inl (.base (.cover l w v i))) y) := by
  refine ⟨fun z' p' => ?_, fun l' j' i' v' => ?_, fun l' w' v' i' => ?_, fun v j i w => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.marks ..
  · by_cases c : (l', w', v', i') = (l, w, v, i)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
theorem Inv.putHash (h : Inv O d T₀ T T') {w} (o : O (.inl (.base (.markHash v j i w)))) (y) (e : Ext T₀ (put T' (.inl (.base (.markHash v j i w))) (head y))) :
    Inv O d T₀ (put T (.inr (.hash v j i w)) y) (put T' (.inl (.base (.markHash v j i w))) (head y)) := by
  refine ⟨fun z' p' => ?_, fun l' j' i' v' => ?_, fun l' w' v' i' => ?_, fun v' j' i' w' => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · by_cases c : (v', j', i', w') = (v, j, i, w)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.hash ..

/-- The table holds the tag a from j to i. -/
def Has (K : Keys G) (T' : Tab (Below G)) (l : Label) (j i : Party G) (v : Dig) (a : Mark) : Prop :=
  if j ∈ G.corrupt ∨ i ∈ G.corrupt then T' (.inl (.base (.keyed (K.1 (pairOf j i)) (.mark l j i v)))) = some a else T' (.inl (.mark l j i v)) = some a
theorem Has.ext {a} (h : Has K T₀ l j i v a) (e : Ext T₀ T') : Has K T' l j i v a := by
  unfold Has at h ⊢; split_ifs at h ⊢ <;> exact e _ _ h
theorem Has.unique {a b} (h : Has K T' l j i v a) (h' : Has K T' l j i v b) : a = b := by
  unfold Has at h h'; split_ifs at h h' <;> exact Option.some.inj (h.symm.trans h')
theorem Has.known {a} (h : Has t.keys T' l j i v a) {p : High G α} {k : Mark → Low G β} {P} (u : Down p T (k a) T' P) : Down p T (t.mark l j i v >>= k) T' P := by
  unfold Has at h; unfold Mid.mark
  split_ifs at h ⊢ <;> exact Sim.knownR h u
theorem Inv.mark (h : Inv O d T₀ T T') (o : O (.inl (.mark l j i v))) :
    Down (markUp s d l j i v) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ Has s.keys T' l j i v a := by
  unfold markUp Has Mid.mark
  split_ifs
  · exact h.read (z := .inl (.inl (.base (.keyed _ (.mark l j i v))))) (z' := .inl (.base (.keyed (s.keys.1 (pairOf j i)) (.mark l j i v)))) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.plain _ trivial))
      fun y e => h.putPlain (z := .inl (.base (.keyed _ (.mark l j i v)))) trivial y e
  rcases e : d (l, j, i, v) with _ | a
  · exact h.read (z := .inl (.inl (.mark l j i v))) (z' := .inl (.mark l j i v)) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (by rw [h.marks, e]; rfl)) (h.putMark e o)
  · exact .pure ⟨h, by rw [h.marks, e]; rfl⟩
/-- A loop of the left program alone, each of whose values meets a condition that lasts. -/
theorem loop {A : Type} {f : A → High G α} (Q : A → Tab (Below G) → α → Prop) (mono : ∀ j T T' a, Q j T a → Ext T T' → Q j T' a) (js : List A)
    (step : ∀ j ∈ js, ∀ T₀ T T', Inv O d T₀ T T' → Down (f j) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ Q j T' a) :
    ∀ T T', Inv O d T₀ T T' → Down (js.mapM f) T (pure ()) T' fun u T _ T' => Inv O d T₀ T T' ∧ List.Forall₂ (Q · T') js u := by
  induction js generalizing T₀ with
  | nil => exact fun T T' h => .pure ⟨h, .nil⟩
  | cons j js ih =>
    intro T T' h
    rw [List.mapM_cons]
    refine (step j (.head _) _ _ _ h).left fun a T T₁ ⟨h, q⟩ => (ih (fun j m => step j (.tail _ m)) _ _ h.here).left fun u T T' ⟨h', q'⟩ => ?_
    exact .pure ⟨h'.mono (fun _ x => x) h.ext, .cons (mono _ _ _ _ q h'.ext) q'⟩
theorem known {A : Type} {f : A → Low G Mark} {a b : A → Party G} (e : ∀ j, f j = t.mark l (a j) (b j) v) {js : List A} {u}
    (h : List.Forall₂ (fun j => Has t.keys T' l (a j) (b j) v) js u) {p : High G α} {P} :
    ∀ {k : List Mark → Low G β}, Down p T (k u) T' P → Down p T (js.mapM f >>= k) T' P := by
  induction h with
  | nil => exact id
  | cons q _ ih =>
    intro k w
    rw [List.mapM_cons, then_assoc, e]
    refine q.known ?_
    rw [then_assoc]; exact ih w
abbrev Known (K : Keys G) (T' : Tab (Below G)) (l : Label) (v : Dig) (i : Party G) (js : List (Party G)) (u : List Mark) : Prop :=
  List.Forall₂ (fun j => Has K T' l j i v) js u
theorem Known.unique {js u u'} (h : Known K T' l v i js u) (h' : Known K T' l v i js u') : u = u' := by
  induction h generalizing u' with
  | nil => cases h'; rfl
  | cons q _ ih => cases h' with | cons q' h' => rw [q.unique q', ih h']
theorem Known.ext {js u} (h : Known K T₀ l v i js u) (e : Ext T₀ T') : Known K T' l v i js u := h.imp fun _ _ q => q.ext e
theorem Known.sum {S u} (h : Known t.keys T' l v i (others S i) u) {p : High G α} {k : Mark → Low G β} {P} (w : Down p T (k (total u)) T' P) :
    Down p T (sumAt t l v S i >>= k) T' P := by
  unfold sumAt; rw [bind_map_left]; exact known (a := id) (b := fun _ => i) (fun _ => rfl) h w
theorem Inv.due (h : Inv O d T₀ T T') (js : List (Party G)) (o : ∀ j ∈ js, O (.inl (.mark l j i v))) :
    Down (js.mapM fun j => markUp s d l j i v) T (pure ()) T' fun u T _ T' => Inv O d T₀ T T' ∧ Known s.keys T' l v i js u :=
  loop (fun j T a => Has s.keys T l j i v a) (fun _ _ _ _ q e => q.ext e) js (fun j m _ _ _ h => h.mark (o j m)) _ _ h

/-- The cells that may be filled. -/
def Ok (t : Mid G) : Cell G ⊕ Ora → Prop
  | .inl (.mark l j i v) => t.Gave l v j ∨ t.Gave l v i
  | .inl (.cover l v i) => t.Gave l v i
  | .inl (.markHash v j i) => (v, j, i) ∈ t.fresh
  | _ => True
/-- The values that the box wrote are those of the held streams and of the private hashes. -/
structure Wrote (t : Mid G) (w : Pt G → Option Stream) (T' : Tab (Below G)) : Prop where
  cover : ∀ l v i z S, t.held.lookup (l, v, i) = some z → t.formed.lookup (l, v, i) = some S →
    ∃ u, Known t.keys T' l v i (others S i) u ∧ ∀ y, w (.cover l y v i) = if y = total u then some z.2 else none
  bare : ∀ l v i y, t.held.lookup (l, v, i) = none → w (.cover l y v i) = none
  hash : ∀ v j i, (v, j, i) ∈ t.fresh → ∃ l a P, t.Gave l v i ∧ T' (.inl (.mark l j i v)) = some a ∧ T' (.inl (.markHash v j i)) = some (head P) ∧
    ∀ y, w (.hash v j i y) = if y = a then some P else none
  stale : ∀ v j i y, (v, j, i) ∉ t.fresh → w (.hash v j i y) = none
theorem Wrote.ext {w} (h : Wrote t w T₀) (e : Ext T₀ T') : Wrote t w T' :=
  ⟨fun l v i z S a b => (h.cover l v i z S a b).imp fun _ x => ⟨x.1.ext e, x.2⟩, h.bare,
    fun v j i m => let ⟨l, a, P, g, x, y, z⟩ := h.hash v j i m; ⟨l, a, P, g, e _ _ x, e _ _ y, z⟩, h.stale⟩
end MoulinMajority.Sealed.OnBytes.Seal
