import Graupel.Keygen.Joins.Witness.ReleaseSpec
import Graupel.Keygen.Joins.Proof.Staged.Over
import Graupel.Keygen.Whole.Proof.Front
/-! # The order of the two counts -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold Whole
open Links (Tools)
variable {O O' β γ σ σ' τ τ' D α : Type} {RO : O → Type} {RO' : O' → Type}

/-- Both programs are images of one program, and their results meet I. -/
def Twin (I : β → γ → Prop) (a : Prog O RO β) (b : Prog O RO γ) : Prop :=
  ∃ (δ : Type) (p : Prog O RO δ) (f : δ → β) (f' : δ → γ), a = f <$> p ∧ b = f' <$> p ∧ ∀ r, I (f r) (f' r)
variable {I : β → γ → Prop} {a : Prog O RO β} {b : Prog O RO γ}
theorem Twin.of {δ : Type} (p : Prog O RO δ) {f : δ → β} {f' : δ → γ} (h : ∀ r, I (f r) (f' r)) : Twin I (f <$> p) (f' <$> p) :=
  ⟨_, p, f, f', rfl, rfl, h⟩
theorem Twin.pure {x y} (h : I x y) : Twin I (pure x : Prog O RO β) (pure y) := ⟨Unit, Pure.pure (), fun _ => x, fun _ => y, rfl, rfl, fun _ => h⟩
theorem Twin.map (h : Twin I a b) {J : τ → τ' → Prop} {u : β → τ} {v : γ → τ'} (e : ∀ x y, I x y → J (u x) (v y)) :
    Twin J (u <$> a) (v <$> b) := by
  obtain ⟨δ, p, f, f', rfl, rfl, h⟩ := h
  exact ⟨δ, p, _, _, Functor.map_map .., Functor.map_map .., fun r => e _ _ (h r)⟩
theorem Twin.via (h : Twin I a b) (u : (z : O) → Prog O' RO' (RO z)) : Twin I (a.via u) (b.via u) := by
  obtain ⟨δ, p, f, f', rfl, rfl, h⟩ := h
  exact ⟨δ, p.via u, f, f', via_map .., via_map .., h⟩
theorem Twin.serve (h : Twin I a b) (u : (z : O) → σ → Prog O' RO' (RO z × σ)) (s) :
    Twin (fun x y => I x.1 y.1 ∧ x.2 = y.2) (a.serve u s) (b.serve u s) := by
  obtain ⟨δ, p, f, f', rfl, rfl, h⟩ := h
  exact ⟨_, p.serve u s, _, _, serve_map .., serve_map .., fun r => ⟨h _, rfl⟩⟩
theorem Twin.bind (h : Twin I a b) {κ : β → Prog O RO Prop} {κ' : γ → Prog O RO Prop} (e : ∀ x y, I x y → (κ x).Below (κ' y)) :
    (a >>= κ).Below (b >>= κ') := by
  obtain ⟨δ, p, f, f', rfl, rfl, h⟩ := h
  rw [bind_map_left, bind_map_left]
  exact .right _ fun r => e _ _ (h r)
theorem Twin.below {a b : Prog O RO Prop} (h : Twin (· → ·) a b) : a.Below b := by
  rw [← bind_pure a, ← bind_pure b]
  exact h.bind fun x y e => .pure e
theorem along_of {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Prog O RO (R x × σ)} {h' : (x : Q) → σ' → Prog O RO (R x × σ')} {J : σ → σ' → Prop}
    (e : ∀ x s s', J s s' → Twin (fun r r' => r.1 = r'.1 ∧ J r.2 r'.2) (h x s) (h' x s')) : Along h h' J := fun x s s' _ _ j u =>
  (e x s s' j).bind fun ⟨r, t⟩ ⟨r', t'⟩ ⟨a, b⟩ => by cases a; exact u r t t' b
/-- The game P stays under the game G. -/
structure Under (P G : After D α) (ι : P.Q → G.Q) (m : ∀ x, G.R (ι x) → P.R x) (J : P.S → G.S → Prop) : Prop where
  init : J P.init G.init
  answer : ∀ x s s', J s s' → Twin (fun r r' => r.1 = m x r'.1 ∧ J r.2 r'.2) (P.answer x s) (G.answer (ι x) s')
  store : ∀ y s s', J s s' → J (P.store y s) (G.store y s')
  last : ∀ a s s', J s s' → Twin (· → ·) (P.last a s) (G.last a s')
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}
theorem Twin.cast (h : Twin I a b) {a' b'} (e : a' = a) (e' : b' = b) : Twin I a' b' := e ▸ e' ▸ h
theorem Under.engine {P G : After D α} {ι m J} (h : Under P G ι m J) (A) :
    Whole.Joins.forge T N C loads P A ≤ Whole.Joins.forge T N C loads G (retold ι m A) := by
  let K (u : Bool × Whole.Run × Whole.Joins.Rest P) (v : Bool × Whole.Run × Whole.Joins.Rest G) : Prop :=
    u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2.1 = v.2.2.2.1 ∧ J u.2.2.2.2 v.2.2.2.2
  have lift {β β' : Type} {p : Whole.Code (β × Whole.Run × Whole.Joins.Rest P)} {q : Whole.Code (β' × Whole.Run × Whole.Joins.Rest G)} {n : β' → β}
      (b : Bool) (e : Twin (fun r r' => r.1 = n r'.1 ∧ K (b, r.2) (b, r'.2)) p q) : Twin (fun r r' => r.1 = r'.1 ∧ K r.2 r'.2)
        ((fun r => (r.1, b, r.2)) <$> p) (((fun r => (r.1, b, r.2)) <$> q) >>= fun r => pure (n r.1, r.2)) :=
    (e.map (v := fun r => (n r.1, b, r.2)) fun _ _ e => e).cast rfl ((bind_map_left ..).trans rfl)
  unfold Whole.Joins.forge Host.chance
  refine Prog.Below.pr (Twin.bind (I := fun y y' => K (false, y.2) (false, y'.2)) ⟨_, (do
    pure (← sample (indep fun _ => Draw.law), ← sample (unif _), ← sample (unif _))), fun r => ((), Early.opening r.1 r.2.1 r.2.2, fun _ => none, none, P.init),
    fun r => ((), Early.opening r.1 r.2.1 r.2.2, fun _ => none, none, G.init), rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, h.init⟩⟩ fun y y' e => ?_) _
  simp only [retold, serve_via]
  refine Along.serve (I := K) (along_of ?_) _ e ?_
  · rintro x ⟨b, s, f, o, g⟩ ⟨_, _, _, _, g'⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩
    rcases x with (x | z | ⟨i, r, d⟩) | σ
    · exact lift (n := m x) b (((h.answer x g g' j).via _).map fun _ _ e => ⟨e.1, rfl, rfl, rfl, rfl, e.2⟩)
    · exact .of (call z) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, j⟩
    · refine lift (n := id) b ?_
      dsimp only [Whole.Joins.host]
      split_ifs
      swap; · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, j⟩
      refine .of _ fun y => ⟨rfl, rfl, rfl, ?_⟩
      unfold Whole.Joins.noted
      rcases y with ⟨_ | _ | p, y⟩
      · exact ⟨rfl, rfl, j⟩
      · dsimp only; split_ifs <;> exact ⟨rfl, rfl, j⟩
      · exact ⟨rfl, rfl, h.store _ _ _ j⟩
    · cases b
      · exact .of (sample Drawn.law) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, j⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, j⟩
  · rintro a ⟨b, s, f, o, g⟩ ⟨_, _, _, _, g'⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩
    exact (((h.last a g g' j).via _).map fun _ _ e => And.imp_right e).below
open Links Links.Joins in
theorem Under.wire {Λ : Tools} {P G : After Λ.Hist α} {ι m J} (h : Under P G ι m J) (A) :
    (wire Λ T N C loads P).chance N C A ≤ (wire Λ T N C loads G).chance N C (retoldWire ι m A) := by
  let K (u : Bool × Floor Λ P × Ring Λ) (v : Bool × Floor Λ G × Ring Λ) : Prop :=
    u.1 = v.1 ∧ u.2.1.1 = v.2.1.1 ∧ u.2.1.2.1 = v.2.1.2.1 ∧ u.2.2 = v.2.2 ∧ J u.2.1.2.2 v.2.1.2.2
  let L (u : Floor Λ P) (v : Floor Λ G) : Prop := u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ J u.2.2 v.2.2
  have lift {β β' : Type} {p : Steps Λ (β × Floor Λ P)} {q : Steps Λ (β' × Floor Λ G)} {n : β' → β} (b : Bool) (k : Ring Λ)
      (e : Twin (fun r r' => r.1 = n r'.1 ∧ L r.2 r'.2) p q) : Twin (fun r r' => r.1 = r'.1 ∧ K r.2 r'.2)
        ((fun r => (r.1, b, r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (below Λ N C) k)
        (((fun r => (r.1, b, r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> q.serve (below Λ N C) k) >>= fun r => pure (n r.1, r.2)) :=
    ((e.serve _ k).map (u := fun r => (r.1.1, b, r.1.2, r.2)) (v := fun r => (n r.1.1, b, r.1.2, r.2))
      fun _ _ e => ⟨e.1.1, rfl, e.1.2.1, e.1.2.2.1, e.2, e.1.2.2.2⟩).cast (Functor.map_map ..) ((bind_map_left ..).trans ((bind_map_left ..).trans rfl))
  refine Prog.Below.pr ?_ _
  simp only [retoldWire, serve_via]
  refine Along.serve (I := K) (along_of ?_) _ ⟨rfl, rfl, rfl, rfl, h.init⟩ ?_
  · rintro x ⟨b, ⟨s, f, g⟩, k⟩ ⟨_, ⟨_, _, g'⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩
    rcases x with (x | z | y | ⟨i, o⟩) | σ
    · exact lift (n := m x) b k (((h.answer x g g' j).via _).map fun _ _ e => ⟨e.1, rfl, rfl, e.2⟩)
    · exact lift (n := id) b k (.of (call (Sum.inl z)) fun _ => ⟨rfl, rfl, rfl, j⟩)
    · exact lift (n := id) b k (.of _ fun _ => ⟨rfl, rfl, rfl, j⟩)
    · refine lift (n := id) b k ?_
      dsimp only [Links.Joins.front]
      split_ifs
      · refine .of _ fun y => ⟨rfl, rfl, rfl, ?_⟩
        rcases y with ⟨_, _ | p, _⟩
        exacts [j, h.store _ _ _ j]
      · exact .pure ⟨rfl, rfl, rfl, j⟩
    · cases b
      · exact .of (sample Whole.Drawn.law) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, j⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, j⟩
  · rintro a ⟨b, ⟨s, f, g⟩, k⟩ ⟨_, ⟨_, _, g'⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, j⟩
    exact (((h.last a g g' j).via _).map fun _ _ e => And.imp_right e).below

variable {E : Evaluator} (F : Primitives E)
theorem entries_le (t : Tamper.Release.Test E) (κ g x r) :
    Tamper.Release.entries F T N t κ g x r ⊆ Tamper.Release.entries F T N Tamper.Release.Answered κ g x r := fun e m => by
  unfold Tamper.Release.entries at m ⊢
  split at m
  swap; · cases m
  dsimp only at m ⊢
  split at m
  swap; · cases m
  obtain ⟨a, u, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, v, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨l, w, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m
  exact List.mem_filterMap.2 ⟨a, u, by rw [v, Option.bind_some, w, Option.bind_some]; exact (if_pos trivial).trans m⟩
theorem counts_under : Under (counted F T N C .answered D) (counted F T N C .released D) id (fun _ => id)
    fun s s' => s.1.1 = s'.1.1 ∧ s.1.2.1 = s'.1.2.1 ∧ s'.1.2.2 ⊆ s.1.2.2 ∧ s.2 = s'.2 where
  init := ⟨rfl, rfl, List.Subset.refl _, rfl⟩
  store _ := by rintro ⟨⟨u, g, l⟩, t⟩ ⟨⟨_, _, l'⟩, _⟩ ⟨⟨⟩, ⟨⟩, sub, ⟨⟩⟩; exact ⟨rfl, rfl, sub, rfl⟩
  answer x := by
    rintro ⟨⟨u, g, l⟩, t⟩ ⟨⟨_, _, l'⟩, _⟩ ⟨⟨⟩, ⟨⟩, sub, ⟨⟩⟩
    rcases x with ⟨i, run, x⟩ | z
    swap; · exact z.elim
    refine (Twin.serve (Twin.via (I := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2.1 = r'.2.2.1 ∧ r'.2.2.2 ⊆ r.2.2.2) ?_ _) _ _).map
      fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2, e.2⟩
    dsimp only [Form.signing, id]
    split_ifs
    · exact .of _ fun r => ⟨rfl, rfl, rfl, List.append_subset.2 
        ⟨List.Subset.trans (entries_le F ..) (List.subset_append_left ..), List.Subset.trans sub (List.subset_append_right ..)⟩⟩
    · exact .pure ⟨rfl, rfl, rfl, sub⟩
  last a := by
    rintro ⟨⟨u, g, l⟩, t⟩ ⟨⟨_, _, l'⟩, _⟩ ⟨⟨⟩, ⟨⟩, sub, ⟨⟩⟩
    refine (Twin.serve (Twin.via (I := (· → ·)) (Twin.map (I := (· → ·)) (.of ((model F T N).valid g.log 4 a) fun _ => ?_)
      fun _ _ e => Or.imp_right e) _) _ _).map fun _ _ e => e.1
    have up {y z c r} (e : Release.Released F T N l' g.log y z c r) : Release.Released F T N l g.log y z c r :=
      ⟨e.1, e.2.imp fun _ v => ⟨v.1, sub v.2⟩⟩
    exact .imp_right fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own,
      enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))), fun c m u => up (all c m u), exact⟩
theorem ordered : Ordered := fun _ F T N C loads => by
  refine ⟨fun D A => ?_, fun Λ A => ?_⟩
  · have := (counts_under (T := T) (N := N) (C := C) (D := D) F).engine (T := T) (N := N) (C := C) (loads := loads) A
    with_reducible exact this
  · have := (counts_under (T := T) (N := N) (C := C) (D := Λ.Hist) F).wire (T := T) (N := N) (C := C) (loads := loads) A
    with_reducible exact this
end Graupel.Keygen.Joins.Control
