import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsBox
/-! # The tables of the run under the box and of the run on private cells -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority.Sessions (put_same)
variable {G : Setup} {α β : Type} {W : Gear G} {d : Picks G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Spots G → Prop}
  {l : Label} {v : Dig} {i j : Party G} {s t : Mid G} {c : Chest G} {κ : Ring G} {out : Bool} {w : Pt G → Option Stream}

/-! ## The cells that take the values of points -/
def cellOf : Pt G → Spots G | .cover l _ v i => .inl (.inl (.cover l v i)) | .hash v j i _ => .inl (.inl (.markHash v j i))
def valOf (m : Bytes) : (x : Pt G) → Stream → Below G (cellOf x) | .cover .., P => shifted P m | .hash .., P => head P
theorem valOf_law (m : Bytes) (x : Pt G) : (unif Stream).map (valOf m x) = belowLaw G (cellOf x) := by
  cases x
  exacts [shifted_law m, head_law]
def fills (m : Bytes) (T : Tab (Below G)) : (l : List (Pt G)) → (Fin l.length → Stream) → Tab (Below G)
  | [], _ => T
  | x :: l, y => fills m (put T (cellOf x) (valOf m x (y 0))) l fun i => y i.succ
theorem fills_law (m : Bytes) (u : Low G Bool) : ∀ (l : List (Pt G)) (T : Tab (Below G)), (l.map cellOf).Nodup → (∀ x ∈ l, T (cellOf x) = none) →
    avg (unif (Fin l.length → Stream)) (fun y => lazy (belowLaw G) u (fills m T l y) true) = lazy (belowLaw G) u T true
  | [], T, _, _ => avg_const _ (lazy (belowLaw G) u T true)
  | x :: l, T, nd, h => by
    have nd' := List.nodup_cons.1 nd
    refine (avg_cons l.length fun a y => lazy (belowLaw G) u (fills m (put T (cellOf x) (valOf m x a)) l y) true).trans ?_
    rw [← fill_true u (h x (.head _)), ← valOf_law m x, avg_map]
    refine congrArg _ (funext fun a => fills_law m u l _ nd'.2 fun z mz => ?_)
    rw [put_ne _ _ fun e : cellOf z = cellOf x => nd'.1 (e ▸ List.mem_map_of_mem mz)]; exact h z (.tail _ mz)
theorem fills_spec (m : Bytes) : ∀ (l : List (Pt G)) (y) (U : Pt G → Option Stream) (T : Tab (Below G)), (l.map cellOf).Nodup →
    (∀ z ∉ l.map cellOf, fills m T l y z = T z) ∧ (∀ x ∉ l, Redraw.write U l y x = U x) ∧
      ∀ x ∈ l, ∃ P, Redraw.write U l y x = some P ∧ fills m T l y (cellOf x) = some (valOf m x P)
  | [], _, _, _, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | x :: l, y, U, T, nd => by
    have nd' := List.nodup_cons.1 nd
    obtain ⟨a, b, c⟩ := fills_spec m l (fun i => y i.succ) (update U x (some (y 0))) (put T (cellOf x) (valOf m x (y 0))) nd'.2
    refine ⟨fun z h => ?_, fun z h => ?_, fun z h => ?_⟩
    · exact (a z fun u => h (.tail _ u)).trans (put_ne _ _ fun e => h (e ▸ .head _))
    · exact (b z fun u => h (.tail _ u)).trans (update_of_ne (fun e : z = x => h (e ▸ .head _)) ..)
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨y 0, (b _ fun u => nd'.1 (List.mem_map_of_mem u)).trans (update_self ..), (a _ nd'.1).trans (put_self ..)⟩
      · exact c z h

/-! ## The relation -/
abbrev Down {α β : Type} := @Sim α β _ _ _ _ (jointLaw G) (belowLaw G)
/-- The two tables hold the same values, the right one holds only cells that O allows, and it extends T₀. -/
structure Inv (O : Spots G → Prop) (d : Picks G) (T₀ : Tab (Below G)) (T : Tab (Joint G)) (T' : Tab (Below G)) : Prop where
  plain : ∀ z, Plain z → T (.inl z) = T' z
  marks : ∀ o l j i v, T' (tagCell o l j i v) = (d (o, l, j, i, v)).or (T (.inl (tagCell o l j i v)))
  cover : ∀ l y v i, T (.inr (.cover l y v i)) = T' (.inl (.inl (.base (.cover l y v i))))
  hash : ∀ v j i y, (T (.inr (.hash v j i y))).map head = T' (.inl (.inl (.base (.markHash v j i y))))
  unread : ∀ z, ¬ Plain z → T' z ≠ none → O z
  ext : Ext T₀ T'
theorem Inv.mono (h : Inv O d T₀ T T') (u : ∀ z, O z → O' z) (e : Ext T₁ T₀) : Inv O' d T₁ T T' :=
  { h with unread := fun z p n => u z (h.unread z p n), ext := fun z v x => h.ext z v (e z v x) }
theorem Inv.here (h : Inv O d T₀ T T') : Inv O d T' T T' := { h with ext := fun _ _ x => x }
theorem ext_put {z : Spots G} {y} (h : Ext T₀ T') (u : ∀ w, T' z = some w → w = y) : Ext T₀ (put T' z y) := fun z' w x => by
  by_cases c : z' = z
  · subst c; rw [put_self, u w (h _ _ x)]
  · rw [put_ne _ _ c]; exact h _ _ x
theorem unread_put {z : Spots G} {y} (h : ∀ z, ¬ Plain z → T' z ≠ none → O z) (u : ¬ Plain z → O z) : ∀ z', ¬ Plain z' → put T' z y z' ≠ none → O z' :=
  fun z' p n => by
    by_cases c : z' = z
    · subst c; exact u p
    · rw [put_ne _ _ c] at n; exact h z' p n
/-- A read of one cell on the left, with its twin filled on the right. -/
theorem Inv.read {z : Spots G ⊕ Pt G} {z' : Spots G} (c : Joint G z → Below G z') (law : (jointLaw G z).map c = belowLaw G z')
    (h : Inv O d T₀ T T') (same : (T z).map c = T' z') (keep : ∀ y, Ext T₀ (put T' z' (c y)) → Inv O d T₀ (put T z y) (put T' z' (c y))) :
    Down (.ask z .ret) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ T' z' = some (c a) := fun U U' w => by
  show lazy (jointLaw G) (.ask z U) T true ≤ lazy (belowLaw G) (U' ()) T' true
  rcases e : T z with _ | y
  · rw [e] at same
    rw [lazy_new _ e, ← fill_true _ same.symm, ← law, avg_map]
    exact avg_le_avg fun y _ => w _ _ _ _ ⟨keep y (ext_put h.ext fun _ x => by cases same.trans x), put_self ..⟩
  · rw [e] at same
    rw [lazy_ask_some _ e]; exact w _ _ _ _ ⟨h, same.symm⟩
theorem Inv.putPlain (h : Inv O d T₀ T T') {z : Spots G} (p : Plain z) (y) (e : Ext T₀ (put T' z y)) : Inv O d T₀ (put T (.inl z) y) (put T' z y) := by
  refine ⟨fun z' p' => ?_, fun k l j i v => ?_, fun l w v i => ?_, fun v j i w => ?_, unread_put h.unread fun n => (n p).elim, e⟩
  · by_cases c : z' = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (Sum.inl.inj u), put_ne _ _ c]; exact h.plain z' p'
  · rw [put_ne _ _ (by rintro rfl; exact p), put_ne _ _ (by rintro ⟨⟩; exact p)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p)]; exact h.hash ..
theorem Inv.putMark {k} (h : Inv O d T₀ T T') (n : d (k, l, j, i, v) = none) (o : O (tagCell k l j i v)) (y) (e : Ext T₀ (put T' (tagCell k l j i v) y)) :
    Inv O d T₀ (put T (.inl (tagCell k l j i v)) y) (put T' (tagCell k l j i v) y) := by
  refine ⟨fun z' p' => ?_, fun k' l' j' i' v' => ?_, fun l w v i => ?_, fun v j i w => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by rintro ⟨⟩; exact p'), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · by_cases c : (k', l', j', i', v') = (k, l, j, i, v)
    · cases c; rw [put_self, put_self, n]; rfl
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
theorem Inv.putCover (h : Inv O d T₀ T T') {w} (o : O (.inl (.inl (.base (.cover l w v i))))) (y) (e : Ext T₀ (put T' (.inl (.inl (.base (.cover l w v i)))) y)) :
    Inv O d T₀ (put T (.inr (.cover l w v i)) y) (put T' (.inl (.inl (.base (.cover l w v i)))) y) := by
  refine ⟨fun z' p' => ?_, fun k l' j' i' v' => ?_, fun l' w' v' i' => ?_, fun v j i w => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.marks ..
  · by_cases c : (l', w', v', i') = (l, w, v, i)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.cover ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.hash ..
theorem Inv.putHash (h : Inv O d T₀ T T') {w} (o : O (.inl (.inl (.base (.markHash v j i w))))) (y)
    (e : Ext T₀ (put T' (.inl (.inl (.base (.markHash v j i w)))) (head y))) :
    Inv O d T₀ (put T (.inr (.hash v j i w)) y) (put T' (.inl (.inl (.base (.markHash v j i w)))) (head y)) := by
  refine ⟨fun z' p' => ?_, fun k l' j' i' v' => ?_, fun l' w' v' i' => ?_, fun v' j' i' w' => ?_, unread_put h.unread fun _ => o, e⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by rintro rfl; exact p')]; exact h.plain z' p'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.marks ..
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.cover ..
  · by_cases c : (v', j', i', w') = (v, j, i, w)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.hash ..
/-- A plain cell, or a tag that O allows. -/
def Free (O : Spots G → Prop) (z : Spots G) : Prop := Plain z ∨ ∃ o l a b v, z = tagCell o l a b v ∧ O z
theorem Inv.cell (h : Inv O d T₀ T T') {z} (f : Free O z) : Down (pickUp d w z) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ T' z = some a := by
  rcases f with p | ⟨o, l, j, i, v, rfl, u⟩
  · rw [pickUp_plain _ _ p]
    exact h.read (z := .inl z) (z' := z) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (h.plain _ p)) (h.putPlain p)
  · simp only [pickUp]
    rcases e : d (o, l, j, i, v) with _ | a
    · exact h.read (z := .inl (tagCell o l j i v)) (z' := tagCell o l j i v) (fun y => y) (PMF.map_id _)
        (Option.map_id'.trans (by rw [h.marks, e]; rfl)) (h.putMark e u)
    · exact .pure ⟨h, by rw [h.marks, e]; rfl⟩
theorem Inv.gives {p : Low G α} (u : Only (Free O) p) (n : NoDraw p) : ∀ {T₀ T T'}, Inv O d T₀ T T' →
    Down (lifted d w p) T (pure ()) T' fun a T _ T' => Inv O d T₀ T T' ∧ Gives T' a p := by
  induction p with
  | ret a => exact fun h => .pure ⟨h, rfl⟩
  | draw q k ih => exact n.elim
  | ask z k ih =>
    exact fun h => Sim.left (f := fun y => lifted d w (k y)) (h.cell u.1) fun y T T' x => (ih y (u.2 y) (n y) x.1.here).mono
      fun _ _ _ _ w => ⟨w.1.mono (fun _ o => o) x.1.ext, y, w.1.ext _ _ x.2, w.2⟩
theorem Inv.both {L : α → Prop} {p : Low G α} (u : Obeys (Free O) L p) : ∀ {T T'}, Inv O d T₀ T T' →
    Down (lifted d w p) T p T' fun a T a' T' => a = a' ∧ L a ∧ Inv O d T₀ T T' := by
  induction p with
  | ret a => exact fun h => .pure ⟨rfl, u, h⟩
  | draw q k ih => exact fun h => .draw q fun b _ => ih b (u b) h
  | ask z k ih => exact fun h => Sim.left (f := fun y => lifted d w (k y)) (h.cell u.1) fun y T T' x => Sim.knownR x.2 (ih y (u.2 y) x.1)

/-- The table holds the tag a between i and j. -/
abbrev Has (W : Gear G) (c : Chest G) (T' : Tab (Below G)) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) (a : Mark) : Prop :=
  Gives T' a (tagOf W c i κ l j out v)
theorem free_due (o : ∀ k, O (tagCell k l j i v)) : Only (Free O) (tagOf W c i κ l j false v) :=
  tag_only (fun _ => .inl) fun k => .inr ⟨_, _, _, _, _, rfl, o k⟩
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
theorem known {js : List (Party G)} {u} (h : List.Forall₂ (fun j => Has W c T' i κ l j out v) js u) {p : High G α} {P} :
    ∀ {k : List Mark → Low G β}, Down p T (k u) T' P → Down p T ((js.mapM fun j => tagOf W c i κ l j out v) >>= k) T' P := by
  induction h with
  | nil => exact id
  | cons q _ ih =>
    intro k w
    rw [List.mapM_cons, then_assoc]
    refine q.right ?_
    rw [then_assoc]; exact ih w
abbrev Known (W : Gear G) (c : Chest G) (T' : Tab (Below G)) (l : Label) (v : Dig) (i : Party G) (κ : Ring G) (js : List (Party G)) (u : List Mark) : Prop :=
  List.Forall₂ (fun j => Has W c T' i κ l j false v) js u
theorem Known.unique {js u u'} (h : Known W c T' l v i κ js u) (h' : Known W c T' l v i κ js u') : u = u' := by
  induction h generalizing u' with
  | nil => cases h'; rfl
  | cons q _ ih => cases h' with | cons q' h' => rw [q.unique q', ih h']
theorem Known.ext {js u} (h : Known W c T₀ l v i κ js u) (e : Ext T₀ T') : Known W c T' l v i κ js u := h.imp fun _ _ q => q.ext e
theorem Known.lasts {c' js u} (h : Known W c T' l v i κ js u) (k : Tidy c) (g : Grows c c') (e : ∀ j ∈ js, Entered c i j (κ j)) : Known W c' T' l v i κ js u := by
  induction h with
  | nil => exact .nil
  | cons q _ ih => exact .cons (by rw [Has, tag_lasts k g (e _ (.head _))]; exact q) (ih fun j m => e j (.tail _ m))
theorem Known.sum {S u} (h : Known W c T' l v i κ (others S i) u) {p : High G α} {k : Mark → Low G β} {P} (w : Down p T (k (total u)) T' P) :
    Down p T (sumAt W c l v S i κ >>= k) T' P := by
  unfold sumAt; rw [bind_map_left]; exact known h w
theorem Inv.due (h : Inv O d T₀ T T') (js : List (Party G)) (o : ∀ j ∈ js, ∀ k, O (tagCell k l j i v)) :
    Down (js.mapM fun j => lifted d w (tagOf W c i κ l j false v)) T (pure ()) T' fun u T _ T' => Inv O d T₀ T T' ∧ Known W c T' l v i κ js u :=
  loop (fun j T a => Has W c T i κ l j false v a) (fun _ _ _ _ q e => q.ext e) js (fun j m _ _ _ h => h.gives (free_due (o j m)) quiet_tag) _ _ h

/-- The cells that may be filled. -/
def Ok (t : Mid G) : Spots G → Prop
  | .inl (.inr (.mark o l j i v)) => (t.Met l v j i o ∨ t.Gave l v i) ∨ j ∈ gone t ∨ i ∈ gone t
  | .inl (.inl (.cover l v i)) => t.Gave l v i
  | .inl (.inl (.markHash v j i)) => (v, j, i) ∈ t.fresh
  | _ => True
/-- The values that the box wrote are those of the held streams and of the private hashes. -/
structure Wrote (W : Gear G) (t : Mid G) (w : Pt G → Option Stream) (T' : Tab (Below G)) : Prop where
  cover : ∀ l v i z S, t.held.lookup (l, v, i) = some z → t.formed.lookup (l, v, i) = some S →
    ∃ u, Known W t.toChest T' l v i S.2 (others S.1 i) u ∧ ∀ y, w (.cover l y v i) = if y = total u then some z.2 else none
  bare : ∀ l v i y, t.held.lookup (l, v, i) = none → w (.cover l y v i) = none
  hash : ∀ v j i, (v, j, i) ∈ t.fresh → ∃ l S a P, t.formed.lookup (l, v, i) = some S ∧ j ∈ others S.1 i ∧ Has W t.toChest T' i S.2 l j false v a ∧
    T' (.inl (.inl (.markHash v j i))) = some (head P) ∧ ∀ y, w (.hash v j i y) = if y = a then some P else none
  stale : ∀ v j i y, (v, j, i) ∉ t.fresh → w (.hash v j i y) = none
theorem Wrote.ext (h : Wrote W t w T₀) (e : Ext T₀ T') : Wrote W t w T' :=
  ⟨fun l v i z S a b => (h.cover l v i z S a b).imp fun _ x => ⟨x.1.ext e, x.2⟩, h.bare,
    fun v j i m => let ⟨l, S, a, P, g, n, x, y, z⟩ := h.hash v j i m; ⟨l, S, a, P, g, n, x.ext e, e _ _ y, z⟩, h.stale⟩
theorem Wrote.after (h : Wrote W s w T') (k : Kept s) (a : After s t) : Wrote W t w T' := by
  refine ⟨fun l v i z S e f => ?_, by rw [a.held]; exact h.bare, fun v j i m => ?_, by rw [a.fresh]; exact h.stale⟩
  · rw [a.held] at e; rw [a.formed] at f
    exact (h.cover l v i z S e f).imp fun _ x => ⟨x.1.lasts k.tidy a.grows (k.fine _ (lookup_mem f)).2, x.2⟩
  · obtain ⟨l, S, y, P, g, n, x, u⟩ := h.hash v j i (a.fresh ▸ m)
    exact ⟨l, S, y, P, a.formed ▸ g, n, by rw [Has, tag_lasts k.tidy a.grows ((k.fine _ (lookup_mem g)).2 j n)]; exact x, u⟩
end MoulinMajority.Adaptive.Sealed.Keys.Seal
