import MoulinUnaided.Proof.KeyChain.Gate
/-! # From exchanged keys to a random function, one table at a time -/
noncomputable section
namespace MoulinUnaided.KeyChain
open Classical Function Common Common.Channels Suite
open Exchanges (setAt setAt_self setAt_ne lookup_none lookup_some chosen chosen_spec)
variable {O K₀ K X Y Z α β τ τ' : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots}

theorem lookup_half {A B A' B' : Type} [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B'] {T : A → Option B} {T' : A' → Option B'} {x x'}
    (f : B → B') (e : (unif B).map f = unif B') (h : (T x).map f = T' x') : Many.Half
    (fun r r' => ∃ y, r = (y, setAt T x y) ∧ r' = (f y, setAt T' x' (f y))) (lookup T x : Prog O RO _) (lookup T' x') := by
  rcases c : T x with _ | y <;> rw [c] at h
  · rw [lookup_none c, lookup_none h.symm]
    intro k k' hk
    refine (Prog.Le.draw _ fun b => hk (b, _) (f b, _) ⟨b, rfl, rfl⟩).trans fun s H z => le_of_eq (congrArg (PMF.toOuterMeasure · _) ?_)
    simp only [Prog.bind, lawWith, ← e, PMF.bind_map]; rfl
  · rw [lookup_some c, lookup_some h.symm]
    exact .ret ⟨y, Prod.ext rfl (update_eq_self_iff.2 c.symm).symm, Prod.ext rfl (update_eq_self_iff.2 h).symm⟩
theorem setAt_apply {A B : Type} (T : A → Option B) (x z : A) (y : B) : setAt T x y z = if z = x then some y else T z := by
  split_ifs with c; exacts [c ▸ setAt_self, setAt_ne c]
variable [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] (F : K → X ⊕ π.Lab → Y × K)
theorem sum_draw {γ : Type} {T : β → γ → Prop} {k : K → K → Prog O RO β} {k' : K → Prog O RO γ} (h : ∀ a b, Many.Half T (k a b) (k' (a + b))) :
    Many.Half T (.draw (unif _) fun a => .draw (unif _) (k a)) (.draw (unif _) k') := fun f f' hf => by
  refine (Prog.Le.draw _ fun a => Prog.Le.draw _ fun b => h a b f f' hf).trans fun s H z => le_of_eq (congrArg (PMF.toOuterMeasure · _) ?_)
  simp only [Prog.bind, lawWith]
  refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const ..)
  exact (PMF.bind_map (unif K) (a + ·) fun b => lawWith H ((k' b).bind f') z).symm.trans (by rw [Ladder.unif_add_left])

/-! ## The hosts of the streams -/
def read (k : K) (d : Bool) (s : π.S) (x : X) : Y := (F (if d then (F k (.inr (π.label s))).2 else k) (.inl x)).1
abbrev Wide (π : Plan) (σ : Slots) (K X Y : Type) := Fin σ.n × (X ⊕ π.Lab) → Option (Y × K)
def byKeys (y : Use π σ X) (T : Fin σ.n → Option K) : Prog O RO (Y × (Fin σ.n → Option K)) :=
  (fun r => (read F r.1 y.2.1 y.1.1 y.2.2, r.2)) <$> lookup T y.1.2.1
def byWide : Use π σ X → Wide π σ K X Y → Prog O RO (Y × Wide π σ K X Y)
  | ((_, a, _), false, x), T => (fun r => (r.1.1, r.2)) <$> lookup T (a, .inl x)
  | ((s, a, _), true, x), T => (fun r => ((F r.1.2 (.inl x)).1, r.2)) <$> lookup T (a, .inr (π.label s))
def byStored : Use π σ X → (Fin σ.n × X → Option Y) × (Fin σ.n × π.Lab → Option K) →
    Prog O RO (Y × (Fin σ.n × X → Option Y) × (Fin σ.n × π.Lab → Option K))
  | ((_, a, _), false, x), T => (fun r => (r.1, r.2, T.2)) <$> lookup T.1 (a, x)
  | ((s, a, _), true, x), T => (fun r => ((F r.1 (.inl x)).1, T.1, r.2)) <$> lookup T.2 (a, π.label s)
abbrev Deep (π : Plan) (σ : Slots) (K X Y : Type) := (Fin σ.n × π.Lab) × (X ⊕ π.Lab) → Option (Y × K)
def byBoth : Use π σ X → (Fin σ.n × X → Option Y) × Deep π σ K X Y → Prog O RO (Y × (Fin σ.n × X → Option Y) × Deep π σ K X Y)
  | ((_, a, _), false, x), T => (fun r => (r.1, r.2, T.2)) <$> lookup T.1 (a, x)
  | ((s, a, _), true, x), T => (fun r => (r.1.1, T.1, r.2)) <$> lookup T.2 ((a, π.label s), .inl x)
def bySlot (y : Use π σ X) (E : Key π σ × X → Option Y) : Prog O RO (Y × (Key π σ × X → Option Y)) := lookup E (keyAt (y.1.1, y.2.1) y.1.2, y.2.2)
variable (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
  (D : Reader π κ σ O RO Z K X Y)
def world (u : Use π σ X → τ → Prog O RO (Y × τ)) (t : τ) : Prog O RO Prop := Prod.fst <$> (gated party D).serve (full F₀ w u) (fun _ => none, t)
omit [Fintype Y] in
theorem world_le {u : Use π σ X → τ → Prog O RO (Y × τ)} {u' : Use π σ X → τ' → Prog O RO (Y × τ')} {Rel : (π.S → Option (Fin σ.n × Fin σ.n)) → τ → τ' → Prop}
    (use : ∀ T k p d x s s', Apart T → T k = some p → Rel T s s' →
      Many.Half (fun r r' => r.1 = r'.1 ∧ Rel T r.2 r'.2) (u ((k, p), d, x) s) (u' ((k, p), d, x) s'))
    (more : ∀ T k a b s s', Free party T k a b → Rel T s s' → Rel (update T k (some (a, b))) s s') {t t'} (g : Rel (fun _ => none) t t') :
    (world party F₀ w D u t).Le (world party F₀ w D u' t') := by
  refine gated_le (h := full F₀ w u) (h' := full F₀ w u') (Rel := fun T z z' => z.1 = z'.1 ∧ Rel T z.2 z'.2)
    (fun T y _ _ g => full_side F₀ w (R := Rel T) y g) (fun T k p d x s s' A e g => ?_) (fun _ _ _ _ _ _ f g => ⟨g.1, more _ _ _ _ _ _ f g.2⟩) D ⟨rfl, g⟩
  simp only [full]
  exact (use T k p d x s.2 s'.2 A e g.2).map fun _ _ q => ⟨q.1, g.1, q.2⟩
theorem slot_get {T : π.S → Option (Fin σ.n × Fin σ.n)} {s t q p} (e : update T s (some q) t = some p) : t = s ∧ p = q ∨ T t = some p := by
  by_cases c : t = s
  · subst c; exact .inl ⟨rfl, by simpa using e.symm⟩
  · exact .inr ((update_of_ne c ..).symm.trans e)
theorem slot_keep {T : π.S → Option (Fin σ.n × Fin σ.n)} {s t q p} (n : T s = none) (e : T t = some p) : update T s (some q) t = some p :=
  (update_of_ne (fun c => nomatch (c ▸ e).symm.trans n) ..).trans e

/-! ## A random function at the label of a stored key gives a uniform key -/
theorem wide_le : (world party F₀ w D (byWide F) fun _ => none).Le (world party F₀ w D (byStored F) (fun _ => none, fun _ => none)) := by
  refine world_le party F₀ w D (u := byWide F) (u' := byStored F) (Rel := fun _ V W =>
    (∀ (a : Fin σ.n) (x : X), (V (a, .inl x)).map (·.1) = W.1 (a, x)) ∧ ∀ (a : Fin σ.n) (l : π.Lab), (V (a, .inr l)).map (·.2) = W.2 (a, l))
    ?_ (fun _ _ _ _ _ _ _ g => g) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rintro T s ⟨a, b⟩ (_ | _) x V W - - ⟨g₁, g₂⟩
  · refine (lookup_half (·.1) Ladder.unif_fst (g₁ a x)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ?_, fun a' l => (congrArg _ (setAt_ne (by simp))).trans (g₂ a' l)⟩
    simp only [setAt_apply, Prod.mk.injEq, Sum.inl.injEq]; split_ifs; exacts [rfl, g₁ ..]
  · refine (lookup_half (·.2) Ladder.unif_snd (g₂ a _)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => (congrArg _ (setAt_ne (by simp))).trans (g₁ ..), fun a' l => ?_⟩
    simp only [setAt_apply, Prod.mk.injEq, Sum.inr.injEq]; split_ifs; exacts [rfl, g₂ ..]
theorem both_le : (world party F₀ w D (byBoth (K := K)) (fun _ => none, fun _ => none)).Le (world party F₀ w D bySlot fun _ => none) := by
  refine world_le party F₀ w D (u := byBoth (K := K)) (u' := bySlot) (Rel := fun _ V E => ∀ (a : Fin σ.n) (x : X),
    V.1 (a, x) = E ((a, none), x) ∧ ∀ l, (V.2 ((a, l), .inl x)).map (·.1) = E ((a, some l), x)) ?_
    (fun _ _ _ _ _ _ _ g => g) fun _ _ => ⟨rfl, fun _ => rfl⟩
  rintro T s ⟨a, b⟩ (_ | _) x V E - - g
  · rw [bySlot, ← id_map (lookup E _)]
    refine (lookup_half id (PMF.map_id _) (Option.map_id'.trans (g a x).1)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ⟨?_, fun l => ((g a' x').2 l).trans (setAt_ne (by simp)).symm⟩⟩
    simp only [setAt_apply, Prod.mk.injEq, id, Bool.false_eq_true, if_false, and_true]; split_ifs; exacts [rfl, (g ..).1]
  · rw [bySlot, ← id_map (lookup E _)]
    refine (lookup_half (·.1) Ladder.unif_fst ((g a x).2 _)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ⟨(g a' x').1.trans (setAt_ne (by simp)).symm, fun l => ?_⟩⟩
    simp only [setAt_apply, Prod.mk.injEq, Sum.inl.injEq, id, if_true, Option.some.injEq]; split_ifs; exacts [rfl, (g ..).2 _]

/-! ## Keys and inputs name handles -/
def pass : (y : Outer π κ σ O Z X) → Prog (Inner κ σ O Z (π.H × X)) (InnerAns κ σ RO Z K (π.H × X) Y) (OuterAns π κ σ RO Z K X Y y)
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
  | .inl (.inr (.inl y)) => .ask (.inl (.inr y)) .ret
  | .inl (.inr (.inr _)) => pure ()
  | .inr y => .ask (.inr y) .ret
structure Named (T : Kept π σ X) (E : Key π σ × X → Option Y) (W : π.H × X → Option Y) : Prop where
  same : ∀ key x h, T.read (key, x) = some h → (∃ k p, π.root h = some k ∧ T.slots k.1 = some p ∧ key = keyAt k p) ∧ E (key, x) = W (h, x)
  right : ∀ h x, W (h, x) ≠ none → ∃ key, T.read (key, x) = some h
  left : ∀ z, E z ≠ none → T.read z ≠ none
omit [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] in
theorem Named.use {T : Kept π σ X} {E : Key π σ × X → Option Y} {W} (N : Named T E W) {h k p x} (r : π.root h = some k) (e : T.slots k.1 = some p)
    (c : ∀ h' ∈ T.read (keyAt k p, x), h' = h) : E (keyAt k p, x) = W (h, x) ∧
    ∀ y, Named { T with read := update T.read (keyAt k p, x) h } (setAt E (keyAt k p, x) y) (setAt W (h, x) y) := by
  have own {key x'} (q : T.read (key, x') = some h) : key = keyAt k p := by
    obtain ⟨⟨k', p', r', e', rfl⟩, -⟩ := N.same _ _ _ q
    cases r.symm.trans r'; cases e.symm.trans e'; rfl
  refine ⟨?_, fun y => ⟨fun key x' h' q => ?_, fun h' x' n => ?_, fun z n => ?_⟩⟩
  · rcases q : T.read (keyAt k p, x) with _ | h'
    · rw [show E (keyAt k p, x) = none from by_contra fun n => N.left _ n q, show W (h, x) = none from by_contra fun n => by
        obtain ⟨key, q'⟩ := N.right _ _ n
        rw [own q', q] at q'; cases q']
    · exact c h' q ▸ (N.same _ _ _ q).2
  · by_cases z : (key, x') = (keyAt k p, x)
    · cases z
      obtain rfl : h = h' := by simpa using q
      exact ⟨⟨k, p, r, e, rfl⟩, setAt_self.trans setAt_self.symm⟩
    · have q' := (update_of_ne z ..).symm.trans q
      refine ⟨(N.same _ _ _ q').1, (setAt_ne z).trans ((N.same _ _ _ q').2.trans (setAt_ne fun u => z ?_).symm)⟩
      cases u; rw [own q']
  · rw [setAt_apply] at n; split_ifs at n with u
    · cases u; exact ⟨_, update_self ..⟩
    · obtain ⟨key, q⟩ := N.right _ _ n
      refine ⟨key, (update_of_ne (fun z => u ?_) ..).trans q⟩
      cases z; rw [c h' q]
  · by_cases u : z = (keyAt k p, x)
    · subst u; simp
    · exact fun q => N.left z (fun q' => n ((setAt_ne u).trans q')) ((update_of_ne u ..).symm.trans q)
theorem slot_le : (world party F₀ w D bySlot fun _ => none).Le
    (Prod.fst <$> (D.via pass).serve (full F₀ w fun y W => lookup W y) (fun _ => none, fun _ => none)) := by
  rw [world, gated_serve, serve_via]
  refine (until_lost (h' := fun y v => (pass y).serve (full F₀ w fun y W => lookup W y) v) (φ := fun _ => True)
    (Rel := fun u v => u.2.1 = v.1 ∧ Named u.1 u.2.2 v.2) ?_ (fun _ _ _ _ => trivial) D (u := (.init, fun _ => none, fun _ => none))
    (v := (fun _ => none, fun _ => none)) ⟨rfl, fun _ _ _ e => (by cases e), fun _ _ n => (n rfl).elim, fun _ n => (n rfl).elim⟩).trans
    (Prog.Le.bind_leaves (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => .ret And.left)
  rintro y ⟨T, U, E⟩ ⟨_, W⟩ ⟨rfl, N⟩
  have one {β : Type} (z) (v) : (Prog.ask z .ret : Prog _ (InnerAns κ σ RO Z K (π.H × X) Y) _).serve (full F₀ w fun y W => lookup W y) v =
      id <$> full F₀ w (fun y W => lookup W y) z v := (serve_call ..).trans (id_map _).symm
  rcases y with (y | y | ⟨k, a, b⟩) | ⟨h, x⟩
  · simp only [through, gate, ask_through, pass, one (β := Unit)]
    exact .inr ((full_side F₀ w (R := Named T) (.inl y) ⟨rfl, N⟩).map fun _ _ e => e)
  · simp only [through, gate, ask_through, pass, one (β := Unit)]
    exact .inr ((full_side F₀ w (R := Named T) (.inr y) ⟨rfl, N⟩).map fun _ _ e => e)
  · refine .inr (.ret ⟨rfl, rfl, ?_⟩)
    dsimp only; split_ifs with f
    · exact ⟨fun key x h q => (N.same key x h q).imp_left fun ⟨k, p, r, e, z⟩ => ⟨k, p, r, slot_keep f.1 e, z⟩, N.right, N.left⟩
    · exact N
  · unfold through
    rcases gate_cases (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) (party := party) T h x with e | ⟨k, p, r, e', c, e⟩ <;> rw [e]
    · exact .inl trivial
    · obtain ⟨eq, next⟩ := N.use r e' c
      simp only [ask_through, pass, one (β := Unit), full, bySlot, Functor.map_map]
      refine .inr ((lookup_half id (PMF.map_id _) (by simpa using eq)).map ?_)
      rintro _ _ ⟨y, rfl, rfl⟩
      exact ⟨rfl, rfl, next y⟩
end MoulinUnaided.KeyChain
