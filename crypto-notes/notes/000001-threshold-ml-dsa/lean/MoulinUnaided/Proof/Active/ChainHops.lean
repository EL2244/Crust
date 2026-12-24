import MoulinUnaided.Proof.Active.ChainGate
/-! # From the keys of sides to a random function of key and hashed input -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite
open Exchanges (setAt setAt_self setAt_ne lookup_none lookup_some)
open KeyChain (Plan Context Inner InnerAns Below full full_side lookup_half setAt_apply sum_draw Once slot_self Entry)
variable {O K₀ K X Y Z α β τ τ' : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} [Fintype K] [Fintype Y] [Inhabited Y]
  [AddCommGroup K] (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (D : Reader π κ σ O RO Z K Y)

/-! ## The own secret of a side against the decapsulation of its peer -/
/-- The real keys, where `mine` gives the secret under which a side reads its own half. -/
def keyed (mine : Bool → Held κ σ → K₀) : (y : Inner κ σ O Z (Use π κ σ)) → Prog O RO (InnerAns κ σ RO Z K (Use π κ σ) Y y)
  | .inl (.inl y) => call y
  | .inl (.inr .keys) => pure fun j => (w.1 j).1
  | .inl (.inr (.send a)) => pure (w.2 a).1
  | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (w.1 j).2 c) (.inr (.inl (z, j, c))))
  | .inr ((s, b), p, stored, x) => pure (stream F hashed (F₀ (mine b p) (.inr (.inr (π.origin s, b, p.both))) +
      F₀ (κ.decaps (w.1 p.host).2 (p.from !b)) (.inr (.inr (π.origin s, !b, p.both)))) s stored x)
def net (ek : Fin σ.U → κ.EK) : (y : Inner κ σ O Z (Use π κ σ)) → Prog (O ⊕ Exchange κ σ (Context π κ σ Z)) (Two RO (Exchange.Ans κ σ K))
    (InnerAns κ σ RO Z K (Use π κ σ) Y y)
  | .inl (.inl y) => .ask (.inl y) .ret
  | .inl (.inr .keys) => pure ek
  | .inl (.inr (.send a)) => .ask (.inr (.send a)) .ret
  | .inl (.inr (.half j c z)) => .ask (.inr (.half j c (.inl (z, j, c)))) .ret
  | .inr ((s, b), p, stored, x) => .ask (.inr (.half (σ.host p.slot) (p.from b) (.inr (π.origin s, b, p.both)))) fun k =>
      .ask (.inr (.half p.host (p.from !b) (.inr (π.origin s, !b, p.both)))) fun k' => .ret (stream F hashed (k + k') s stored x)
omit [Fintype K] [Fintype Y] in
theorem network_eq (ek) : network party F hashed D ek = (gated party D).via (net F hashed ek) :=
  congrArg (gated party D).via (funext fun y => by rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl)
omit [Fintype K] [Fintype Y] in
theorem real_eq : real party F₀ F hashed D = sample drawAll >>= fun w => (gated party D).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2) :=
  congrArg (sample drawAll >>= ·) (funext fun w => congrArg (gated party D).via (funext fun y => by
    rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl))
omit [Fintype K] [Fintype Y] in
theorem realKeys_eq : realKeys F₀ (network party F hashed D) = sample drawAll >>= fun w =>
    (gated party D).via (keyed F hashed F₀ w fun b p => κ.decaps (w.1 (σ.host p.slot)).2 (p.from b)) :=
  congrArg (sample drawAll >>= ·) (funext fun w => by
    show (network party F hashed D _).via _ = _
    rw [network_eq, via_via]
    exact congrArg (gated party D).via (funext fun y => by
      rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> first | rfl | exact bind_pure (m := Prog O RO) _))
omit [Fintype K] [Fintype Y] in
theorem own_le (ok : ∀ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2) :
    ((gated party D).via (keyed F hashed F₀ w fun _ p => (w.2 p.slot).2)).Le
      ((gated party D).via (keyed F hashed F₀ w fun b p => κ.decaps (w.1 (σ.host p.slot)).2 (p.from b))) := by
  have e (g : (y : Inner κ σ O Z (Use π κ σ)) → Prog O RO (InnerAns κ σ RO Z K (Use π κ σ) Y y)) :
      (gated party D).via g = Prod.fst <$> (gated party D).serve (fun y (u : Unit) => (·, u) <$> g y) () := by
    rw [serve_still, Functor.map_map, id_map']
  rw [e, e]
  refine gated_le (ct := fun a => (w.2 a).1) (Rel := fun _ _ => True) (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ _ _ => ?_) ?_ D trivial
  · rcases y with _ | _ | _ | _ <;> exact (Many.Half.refl _).map fun _ _ e => ⟨e, trivial⟩
  · rintro ⟨s, b⟩ p d x _ _ f -
    have : κ.decaps (w.1 (σ.host p.slot)).2 (p.from b) = (w.2 p.slot).2 := by rw [show p.from b = _ from f.1, ok]
    simp only [keyed, this]
    exact .ret ⟨rfl, trivial⟩

/-! ## The hosts of the streams -/
def byKeys (y : Use π κ σ) (T : Key π κ → Option K) : Prog O RO (Y × (Key π κ → Option K)) :=
  (fun r => (stream F hashed r.1 y.1.1 y.2.2.1 y.2.2.2, r.2)) <$> lookup T (π.origin y.1.1, y.2.1.both)
abbrev Wide (π : Plan) (κ : Capsule K₀) (K X Y : Type) := Key π κ × (X ⊕ π.Lab) → Option (Y × K)
def byWide : Use π κ σ → Wide π κ K X Y → Prog O RO (Y × Wide π κ K X Y)
  | ((s, _), p, false, x), T => (fun r => (r.1.1, r.2)) <$> lookup T ((π.origin s, p.both), .inl (hashed x))
  | ((s, _), p, true, x), T => (fun r => ((F r.1.2 (.inl (hashed x))).1, r.2)) <$> lookup T ((π.origin s, p.both), .inr (π.label s))
def byStored : Use π κ σ → (Key π κ × X → Option Y) × (Key π κ × π.Lab → Option K) →
    Prog O RO (Y × (Key π κ × X → Option Y) × (Key π κ × π.Lab → Option K))
  | ((s, _), p, false, x), T => (fun r => (r.1, r.2, T.2)) <$> lookup T.1 ((π.origin s, p.both), hashed x)
  | ((s, _), p, true, x), T => (fun r => ((F r.1 (.inl (hashed x))).1, T.1, r.2)) <$> lookup T.2 ((π.origin s, p.both), π.label s)
abbrev Deep (π : Plan) (κ : Capsule K₀) (K X Y : Type) := (Key π κ × π.Lab) × (X ⊕ π.Lab) → Option (Y × K)
def byBoth : Use π κ σ → (Key π κ × X → Option Y) × Deep π κ K X Y → Prog O RO (Y × (Key π κ × X → Option Y) × Deep π κ K X Y)
  | ((s, _), p, false, x), T => (fun r => (r.1, r.2, T.2)) <$> lookup T.1 ((π.origin s, p.both), hashed x)
  | ((s, _), p, true, x), T => (fun r => (r.1.1, T.1, r.2)) <$> lookup T.2 (((π.origin s, p.both), π.label s), .inl (hashed x))
/-- A key, the label if it is stored, and a hashed input. -/
abbrev Spot (π : Plan) (κ : Capsule K₀) (X : Type) := Key π κ × Option π.Lab × X
def spotOf (s : π.S) (p : Held κ σ) (d : Bool) (x : π.H) : Spot π κ X := ((π.origin s, p.both), if d then some (π.label s) else none, hashed x)
def bySpot (y : Use π κ σ) (E : Spot π κ X → Option Y) : Prog O RO (Y × (Spot π κ X → Option Y)) :=
  lookup E (spotOf hashed y.1.1 y.2.1 y.2.2.1 y.2.2.2)
def world (u : Use π κ σ → τ → Prog O RO (Y × τ)) (t : τ) : Prog O RO Prop := Prod.fst <$> (gated party D).serve (full F₀ w u) (fun _ => none, t)
omit [Fintype Y] in
theorem world_le {u : Use π κ σ → τ → Prog O RO (Y × τ)} {u' : Use π κ σ → τ' → Prog O RO (Y × τ')} {Rel : τ → τ' → Prop}
    (use : ∀ y s s', Rel s s' → Many.Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (u y s) (u' y s')) {t t'} (g : Rel t t') :
    (world party F₀ w D u t).Le (world party F₀ w D u' t') := by
  refine gated_le (ct := fun a => (w.2 a).1) (h := full F₀ w u) (h' := full F₀ w u') (Rel := fun z z' => z.1 = z'.1 ∧ Rel z.2 z'.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ _ g => full_side F₀ w y g) (fun k p d x s s' _ g => ?_) D ⟨rfl, g⟩
  simp only [full]
  exact (use _ s.2 s'.2 g.2).map fun _ _ q => ⟨q.1, g.1, q.2⟩
theorem wide_le : (world party F₀ w D (byWide F hashed) fun _ => none).Le (world party F₀ w D (byStored F hashed) (fun _ => none, fun _ => none)) := by
  refine world_le party F₀ w D (u := byWide F hashed) (u' := byStored F hashed) (Rel := fun V W =>
    (∀ a x, (V (a, .inl x)).map (·.1) = W.1 (a, x)) ∧ ∀ a l, (V (a, .inr l)).map (·.2) = W.2 (a, l)) ?_ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rintro ⟨⟨s, b⟩, p, _ | _, x⟩ V W ⟨g₁, g₂⟩
  · refine (lookup_half (·.1) Ladder.unif_fst (g₁ _ _)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ?_, fun a' l => (congrArg _ (setAt_ne (by simp))).trans (g₂ a' l)⟩
    simp only [setAt_apply, Prod.mk.injEq, Sum.inl.injEq]; split_ifs; exacts [rfl, g₁ ..]
  · refine (lookup_half (·.2) Ladder.unif_snd (g₂ _ _)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => (congrArg _ (setAt_ne (by simp))).trans (g₁ ..), fun a' l => ?_⟩
    simp only [setAt_apply, Prod.mk.injEq, Sum.inr.injEq]; split_ifs; exacts [rfl, g₂ ..]
theorem both_le : (world party F₀ w D (byBoth (K := K) hashed) (fun _ => none, fun _ => none)).Le (world party F₀ w D (bySpot hashed) fun _ => none) := by
  refine world_le party F₀ w D (u := byBoth (K := K) hashed) (u' := bySpot hashed) (Rel := fun V E => ∀ a x,
    V.1 (a, x) = E (a, none, x) ∧ ∀ l, (V.2 ((a, l), .inl x)).map (·.1) = E (a, some l, x)) ?_ fun _ _ => ⟨rfl, fun _ => rfl⟩
  rintro ⟨⟨s, b⟩, p, _ | _, x⟩ V E g
  · rw [bySpot, ← id_map (lookup E _)]
    refine (lookup_half id (PMF.map_id _) (Option.map_id'.trans (g _ _).1)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ⟨?_, fun l => ((g a' x').2 l).trans (setAt_ne (by simp [spotOf])).symm⟩⟩
    simp only [setAt_apply, spotOf, Bool.false_eq_true, if_false, Prod.mk.injEq, id, true_and]; split_ifs; exacts [rfl, (g ..).1]
  · rw [bySpot, ← id_map (lookup E _)]
    refine (lookup_half (·.1) Ladder.unif_fst ((g _ _).2 _)).map ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine ⟨rfl, fun a' x' => ⟨(g a' x').1.trans (setAt_ne (by simp [spotOf])).symm, fun l => ?_⟩⟩
    simp only [setAt_apply, spotOf, if_true, Prod.mk.injEq, Sum.inl.injEq, id, Option.some.injEq, and_assoc]; split_ifs; exacts [rfl, (g ..).2 _]

/-! ## The key of a side is a random function of its origin and both ciphertexts -/
/-- The half that host `u` gets from `c`, if it is known. -/
def part (U : Origins κ σ (Context π κ σ Z) K) (u : Fin σ.U) (c : κ.CT) (x : Context π κ σ Z) : Option K :=
  (Channels.slotOf (fun s => (w.2 s).1) u c none).elim (some (F₀ (κ.decaps (w.1 u).2 c) (.inr x))) fun t => U (.inr (t, x))
omit [Fintype Y] [Inhabited Y] in
theorem half_some {U : Origins κ σ (Context π κ σ Z) K} {u c x k} (h : part F₀ w U u c x = some k) :
    byOrigin (RO := RO) F₀ (fun s => (w.2 s).1) (fun j => (w.1 j).2) (.inr (.half u c x)) U = .ret (k, U) := by
  unfold part at h
  simp only [byOrigin]
  cases e : Channels.slotOf (fun s => (w.2 s).1) u c none <;> rw [e] at h
  · cases h; rfl
  · exact lookup_some h
omit [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] in
theorem part_other {U : Origins κ σ (Context π κ σ Z) K} {u c x t x' y} (ne : x ≠ x') :
    part F₀ w (setAt U (.inr (t, x')) y) u c x = part F₀ w U u c x := by
  unfold part
  cases Channels.slotOf (fun s => (w.2 s).1) u c none
  exacts [rfl, setAt_ne fun e => ne (Prod.mk.inj (Sum.inr.inj e)).2]
omit [Fintype Y] [Inhabited Y] in
/-- Two halves, of which the first is fresh, give a uniform sum. -/
theorem fresh_sum {γ : Type} {T : β → γ → Prop} {U : Origins κ σ (Context π κ σ Z) K} {u c a x u' c' x'} (ne : x' ≠ x)
    (e : Channels.slotOf (fun s => (w.2 s).1) u c none = some a) (n : ∀ t, U (.inr (t, x)) = none) (n' : ∀ t, U (.inr (t, x')) = none)
    {k : K → K → Origins κ σ (Context π κ σ Z) K → Prog O RO β} {k' : K → Prog O RO γ}
    (h : ∀ y y' V, part F₀ w V u c x = some y → part F₀ w V u' c' x' = some y' → (∀ t z, z ≠ x → z ≠ x' → V (.inr (t, z)) = U (.inr (t, z))) →
      Many.Half T (k y y' V) (k' (y + y'))) :
    Many.Half T ((byOrigin (RO := RO) F₀ (fun s => (w.2 s).1) (fun j => (w.1 j).2) (.inr (.half u c x)) U).bind fun r =>
      (byOrigin (RO := RO) F₀ (fun s => (w.2 s).1) (fun j => (w.1 j).2) (.inr (.half u' c' x')) r.2).bind fun r' => k r.1 r'.1 r'.2)
      (.draw (unif K) k') := by
  have one (y : K) : part F₀ w (setAt U (.inr (a, x)) y) u c x = some y := by rw [part, e]; exact setAt_self
  have off {V : Origins κ σ (Context π κ σ Z) K} {t z a x y} (q : z ≠ x) : setAt V (.inr (a, x)) y (.inr (t, z)) = V (.inr (t, z)) :=
    setAt_ne fun e => q (Prod.mk.inj (Sum.inr.inj e)).2
  simp only [byOrigin, e, Option.elim, lookup_none (n a), Prog.bind]
  cases e' : Channels.slotOf (fun s => (w.2 s).1) u' c' none with
  | none =>
    intro f f' hf
    refine (Prog.Le.draw _ fun y => h y _ _ (one y) (by rw [part, e']; rfl) (fun _ _ q _ => off q) f f' hf).trans
      fun s H z => le_of_eq (congrArg (PMF.toOuterMeasure · _) ?_)
    simp only [Prog.bind, lawWith, add_comm _ (F₀ _ _)]
    exact (PMF.bind_map (unif K) (_ + ·) fun b => lawWith H ((k' b).bind f') z).symm.trans (by rw [Ladder.unif_add_left])
  | some t =>
    simp only [lookup_none ((off ne).trans (n' t)), Prog.bind]
    exact sum_draw fun y y' => h y y' _ ((part_other F₀ w ne.symm).trans (one y)) (by rw [part, e']; exact setAt_self)
      fun _ _ q q' => (off q').trans (off q)
/-- The tables agree on the halves for corrupt senders, and each key is the sum of its two halves. -/
def Sums (U : Origins κ σ (Context π κ σ Z) K) (z : Origins κ σ (Context π κ σ Z) K × (Key π κ → Option K)) : Prop :=
  (∀ a x, U (.inr (a, .inl x)) = z.1 (.inr (a, .inl x))) ∧ ∀ o c, z.2 (o, c) = none ∧ (∀ a d, U (.inr (a, .inr (o, d, c))) = none) ∨
    ∃ u u' k k', party u = (π.ends o).2 ∧ party u' = (π.ends o).1 ∧ part F₀ w U u c.1 (.inr (o, false, c)) = some k ∧
      part F₀ w U u' c.2 (.inr (o, true, c)) = some k' ∧ z.2 (o, c) = some (k + k')
omit [Fintype K] [Fintype Y] [Inhabited Y] in
theorem Sums.set {U V : Origins κ σ (Context π κ σ Z) K} {z} (g : Sums party F₀ w U z) {o c u u' k k'} (e : party u = (π.ends o).2)
    (e' : party u' = (π.ends o).1) (a : part F₀ w V u c.1 (.inr (o, false, c)) = some k) (a' : part F₀ w V u' c.2 (.inr (o, true, c)) = some k')
    (h : ∀ t z, z ≠ .inr (o, false, c) → z ≠ .inr (o, true, c) → V (.inr (t, z)) = U (.inr (t, z))) :
    Sums party F₀ w V (z.1, setAt z.2 (o, c) (k + k')) := by
  refine ⟨fun t x => (h t (.inl x) nofun nofun).trans (g.1 t x), fun o' c' => ?_⟩
  by_cases q : (o', c') = (o, c)
  · cases q; exact .inr ⟨u, u', k, k', e, e', a, a', setAt_self⟩
  have same (t d) : V (.inr (t, .inr (o', d, c'))) = U (.inr (t, .inr (o', d, c'))) :=
    h _ _ (fun e => q (by cases e; rfl)) fun e => q (by cases e; rfl)
  simpa only [setAt_ne q, part, same] using g.2 o' c'
theorem keys_le (inj : Injective party) (once : Once w) :
    (Prod.fst <$> (network party F hashed D fun j => (w.1 j).1).serve (byOrigin F₀ (fun s => (w.2 s).1) fun j => (w.1 j).2) fun _ => none).Le
    (world party F₀ w D (byKeys F hashed) fun _ => none) := by
  rw [network_eq, serve_via]
  refine gated_le (ct := fun a => (w.2 a).1) (h' := full F₀ w (byKeys F hashed)) (Rel := Sums party F₀ w) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ D
    ⟨fun _ _ => rfl, fun _ _ => .inl ⟨rfl, fun _ _ => rfl⟩⟩
  · rintro y U ⟨U', V⟩ g
    rcases y with y | _ | s | ⟨j, d, x⟩
    · exact .ask y fun _ => .ret ⟨rfl, g⟩
    · exact .ret ⟨rfl, g⟩
    · exact .ret ⟨rfl, g⟩
    simp only [net, full, KeyChain.publicSide, Prog.serve, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j d none with
    | none => exact .ret ⟨rfl, g⟩
    | some t =>
      refine (lookup_half id (PMF.map_id _) (Option.map_id'.trans (g.1 t _))).bind ?_
      rintro _ _ ⟨y, rfl, rfl⟩
      have o (s y') : setAt U (.inr (t, .inl (x, j, d))) y (.inr (s, .inr y')) = U (.inr (s, .inr y')) := setAt_ne nofun
      refine .ret ⟨rfl, fun s z => ?_, by simpa only [part, o] using g.2⟩
      simp only [setAt_apply, id]; split_ifs; exacts [rfl, g.1 ..]
  · rintro ⟨s, b⟩ p d x U ⟨U', V⟩ ⟨f₁, f₂, f₃⟩ g
    have own : Channels.slotOf (fun s => (w.2 s).1) (σ.host p.slot) (p.from b) none = some p.slot := by
      rw [show p.from b = _ from f₁]; exact slot_self w once _
    simp only [net, full, byKeys, Prog.serve, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
    rcases g.2 (π.origin s) p.both with ⟨n, z⟩ | ⟨u, u', k, k', e, e', a, a', n⟩
    · rw [lookup_none n]
      refine fresh_sum F₀ w (x := .inr (π.origin s, b, p.both)) (u' := p.host) (c' := p.from !b) (x' := .inr (π.origin s, !b, p.both))
        (k := fun y y' W => .ret (stream F hashed (y + y') s d x, W))
        (k' := fun y => .ret (stream F hashed y s d x, U', setAt V (π.origin s, p.both) y))
        (by simp) own (fun t => z t b) (fun t => z t (!b)) fun y y' W h h' o => .ret ⟨rfl, ?_⟩
      cases b
      · exact g.set party F₀ w f₃ f₂ h h' o
      · rw [add_comm]; exact g.set party F₀ w f₂ f₃ h' h fun t z q q' => o t z q' q
    · rw [lookup_some n]
      cases b
      · obtain rfl := inj (e.trans f₃.symm); obtain rfl := inj (e'.trans f₂.symm)
        rw [show p.from false = p.both.1 from rfl, half_some F₀ w a, Prog.bind_ret_left, show p.from (!false) = p.both.2 from rfl]
        erw [half_some F₀ w a']
        exact .ret ⟨rfl, g⟩
      · obtain rfl := inj (e.trans f₂.symm); obtain rfl := inj (e'.trans f₃.symm)
        rw [show p.from true = p.both.2 from rfl, half_some F₀ w a', Prog.bind_ret_left, show p.from (!true) = p.both.1 from rfl]
        erw [half_some F₀ w a]
        exact .ret ⟨by rw [add_comm], g⟩
end MoulinUnaided.Crossed
