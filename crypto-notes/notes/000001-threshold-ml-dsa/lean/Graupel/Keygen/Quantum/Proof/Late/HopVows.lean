import Graupel.Keygen.Quantum.Proof.Late.HopPrints
/-! # Commitments of honest parties hide -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Function Common Common.Hop Links
open Common.Channels (win Cp win_le_of_cp win_le_one)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open scoped ENNReal
namespace Hiding
variable {Cx Id Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
abbrev Spots (Cx Id Rnd Fp W : Type) := Tab (Spot.Ans (Cx := Cx) (Id := Id) (Rnd := Rnd) Fp W)

/-! ## The early game -/
structure Before (t s : Vows.State Cx Id Rnd Fp W) (T : Spots Cx Id Rnd Fp W) : Prop where
  com : ∀ x, t.1 x = (s.1 x).or (T (.base x.2.2 (x.1, x.2.1)))
  idle : ∀ i, s.2 i = none → t.2 i = none ∧ ∀ c, T (.name (c, i)) = none ∧ ∀ r, s.1 (c, i, r) = none
  shut : ∀ i c y x, s.2 i = some (c, y, some x, none) → ∃ r, T (.name (c, i)) = some r ∧ t.2 i = some (c, y, some x, some r)
  same : ∀ i c y x o, s.2 i = some (c, y, x, o) → x = none ∨ o ≠ none → t.2 i = some (c, y, x, o)
omit [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W] in
theorem Before.read {t s : Vows.State Cx Id Rnd Fp W} {T} (h : Before t s T) {x} (e : s.1 x = none) (y) :
    Before (update t.1 x (some y), t.2) s (update T (.base x.2.2 (x.1, x.2.1)) (some y)) :=
  ⟨fun z => by
    by_cases c : z = x
    · subst c; simp [e]
    · have : ¬ (z.2.2 = x.2.2 ∧ z.1 = x.1 ∧ z.2.1 = x.2.1) := fun e => c (Prod.ext e.2.1 (Prod.ext e.2.2 e.1))
      simp [c, this, h.com], by simpa using h.idle, by simpa using h.shut, h.same⟩
omit [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W] in
theorem Before.party {t s : Vows.State Cx Id Rnd Fp W} {T T'} (h : Before t s T) (i) {a b c y x o o'}
    (com : ∀ x, a x = (b x).or (T' (.base x.2.2 (x.1, x.2.1)))) (names : ∀ c j, j ≠ i → T' (.name (c, j)) = T (.name (c, j)))
    (off : ∀ c j r, j ≠ i → b (c, j, r) = s.1 (c, j, r)) (e : (x = none ∨ o ≠ none) ∧ o' = o ∨ o = none ∧ o' ≠ none ∧ x ≠ none ∧ T' (.name (c, i)) = o') :
    Before (a, update t.2 i (some (c, y, x, o'))) (b, update s.2 i (some (c, y, x, o))) T' := by
  refine ⟨com, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | d
  · simp
  · simpa [d, names _ _ d, off _ _ _ d] using h.idle j
  · rintro _ _ _ e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ : c = _ ∧ y = _ ∧ x = _ ∧ o = _ := by simpa using e'
    obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.1 (e.resolve_left (by simp)).2.1
    exact ⟨r, (e.resolve_left (by simp)).2.2.2, by simp⟩
  · simpa [d, names _ _ d] using h.shut j
  · rintro _ _ _ _ e' u
    obtain ⟨rfl, rfl, rfl, rfl⟩ : c = _ ∧ y = _ ∧ x = _ ∧ o = _ := by simpa using e'
    rw [(e.resolve_right fun k => u.elim k.2.2.1 (· k.1)).2]; simp
  · simpa [d] using h.same j
theorem early_step (x) (t : Vows.State Cx Id Rnd Fp W) (u : Vows.State Cx Id Rnd Fp W × Unit × Spots Cx Id Rnd Fp W) (h : Before t u.1 u.2.2) :
    Cp (fun r r' => r.1 = r'.1 ∧ Before r.2 r'.2.1 r'.2.2.2) (Vows.host true x t)
      (Common.under (Common.under (ro Spot.law) earlyHost) code x u) := by
  obtain ⟨s, ⟨⟩, T⟩ := u
  change Before t s T at h
  have base {x : Cx × Id × Rnd} (e : s.1 x = none) : Cp (fun r r' => r.1 = r'.1 ∧ Before (r.2, t.2) s r'.2) (value (unif _) t.1 x) (ro Spot.law (.base x.2.2 (x.1, x.2.1)) T) := by
    have := h.com x
    rw [e, Option.none_or] at this
    rcases e' : T (.base x.2.2 (x.1, x.2.1)) with _ | y
    · rw [ro_none _ e', value_none_r _ (this.trans e')]
      exact Cp.maps _ fun y _ => ⟨rfl, by convert h.read e y⟩
    · rw [ro_some _ e', value_some_r _ (this.trans e')]; exact Coupled.pure ⟨rfl, h⟩
  rcases x with x | ⟨c, i, x⟩ | ⟨i, x⟩
  · rcases e : s.1 x with _ | y
    · simp only [Common.under, code, e, Option.elim, lawWith_map, lawWith_call, earlyHost, PMF.map_comp, Vows.host]
      rw [show lawWith (ro Spot.law) (.ask (.base x.2.2 (x.1, x.2.1)) fun y => .ret (y, ())) T =
        (ro Spot.law (.base x.2.2 (x.1, x.2.1)) T).map fun r => ((r.1, ()), r.2) from PMF.bind_pure_comp .., PMF.map_comp]
      exact Coupled.map (base e)
    · simp only [Common.under, code, e, Option.elim, map_pure, lawWith_pure, PMF.pure_map, Vows.host,
        value_some_r _ ((h.com x).trans (by rw [e]; rfl))]
      exact Coupled.pure ⟨rfl, h⟩
  · rcases e : s.2 i with _ | ⟨c', y, x', o⟩
    · obtain ⟨a, b⟩ := h.idle i e
      rcases x with _ | x
      · simp only [Common.under, code, e, a, lawWith, Vows.host, PMF.map_bind, PMF.pure_map]
        exact Cp.maps (g := fun y => _) _ fun y _ => ⟨rfl, h.party i h.com (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (.inl ⟨.inl rfl, rfl⟩)⟩
      · simp only [Common.under, code, e, a, lawWith, Vows.host, earlyHost, ro_none _ (b c).1, PMF.map_bind, PMF.pure_map, PMF.bind_map,
          PMF.bind_bind, PMF.pure_bind, comp_def]
        refine Cp.same _ fun r => ?_
        have h' : ∀ x, t.1 x = (s.1 x).or (update T (.name (c, i)) (some r) (.base x.2.2 (x.1, x.2.1))) := by simpa using h.com
        have := h' (c, i, r)
        rw [(b c).2, Option.none_or] at this
        rcases e' : update T (.name (c, i)) (some r) (.base r (c, i)) with _ | y
        · rw [ro_none _ e', value_none_r _ (this.trans e'), PMF.map_comp, PMF.bind_map]
          refine Cp.maps (g := fun y => _) _ fun y _ => ⟨rfl, h.party i (fun z => ?_) (fun _ _ d => by simp [d]) (fun _ _ _ _ => rfl)
            (.inr ⟨rfl, nofun, nofun, by simp⟩)⟩
          by_cases k : z = (c, i, r)
          · subst k; simp [(b c).2]
          · have : ¬ (z.2.2 = r ∧ z.1 = c ∧ z.2.1 = i) := fun e => k (Prod.ext e.2.1 (Prod.ext e.2.2 e.1))
            simp [k, h.com, Prod.ext_iff, this]
        · rw [ro_some _ e', value_some_r _ (this.trans e'), PMF.pure_map, PMF.pure_bind]
          exact Coupled.pure ⟨rfl, h.party i h' (fun _ _ d => by simp [d]) (fun _ _ _ _ => rfl) (.inr ⟨rfl, nofun, nofun, by simp⟩)⟩
    · have : ∃ o', t.2 i = some (c', y, x', o') := by
        rcases x' with _ | x'
        · exact ⟨_, h.same i _ _ _ _ e (.inl rfl)⟩
        · rcases o with _ | o
          exacts [let ⟨_, _, b⟩ := h.shut i _ _ _ e; ⟨_, b⟩, ⟨_, h.same i _ _ _ _ e (.inr nofun)⟩]
      obtain ⟨o', this⟩ := this
      simp only [Common.under, code, e, this, lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩
  · rcases e : s.2 i with _ | ⟨c, y, x', _ | r⟩
    · simp only [Common.under, code, e, (h.idle i e).1, lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩
    · rcases x' with _ | x'
      · simp only [Common.under, code, e, h.same i _ _ _ _ e (.inl rfl), lawWith, Vows.host, PMF.map_bind, PMF.pure_map]
        refine Cp.maps (g := fun y => _) _ fun r _ => ⟨rfl, h.party i (fun z => ?_) (fun _ _ _ => rfl) (fun _ _ _ d => by simp [d])
          (.inl ⟨.inl rfl, rfl⟩)⟩
        by_cases k : z = (c, i, r) <;> simp [k, h.com]
      · obtain ⟨r, a, b⟩ := h.shut i _ _ _ e
        simp only [Common.under, code, e, b, lawWith, Vows.host, earlyHost, ro_some _ a, PMF.pure_map, PMF.pure_bind]
        refine Coupled.pure ⟨rfl, ?_⟩
        have := h.party i (c := c) (y := y) (x := some x') (o := some r) h.com (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (.inl ⟨.inr nofun, rfl⟩)
        rwa [show update t.2 i (some (c, y, some x', some r)) = t.2 by rw [← b, update_eq_self]] at this
    · simp only [Common.under, code, e, h.same i _ _ _ _ e (.inr nofun), lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩

/-! ## The late game -/
structure After (s : Vows.State Cx Id Rnd Fp W) (l : List ((Cx × Id) × Rnd)) (T : Spots Cx Id Rnd Fp W) (t : Vows.State Cx Id Rnd Fp W) : Prop where
  com : ∀ x, t.1 x = (s.1 x).or (if ((x.1, x.2.1), x.2.2) ∈ l then T (.own (x.1, x.2.1) (x.1, x.2.1)) else T (.base x.2.2 (x.1, x.2.1)))
  same : t.2 = s.2
  shown : ∀ p ∈ l, T (.own p.1 p.1) ≠ none
  idle : ∀ i, s.2 i = none → ∀ c, T (.own (c, i) (c, i)) = none ∧ ∀ r, s.1 (c, i, r) = none
  shut : ∀ i c y x, s.2 i = some (c, y, some x, none) →
    T (.own (c, i) (c, i)) = some (y.1, y.2 - x) ∧ ∀ r, s.1 (c, i, r) = none ∧ ((c, i), r) ∉ l
omit [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [Fintype W] in
theorem After.party {t s : Vows.State Cx Id Rnd Fp W} {l l' T T'} (h : After s l T t) (i) {a b c y x o}
    (com : ∀ x, a x = (b x).or (if ((x.1, x.2.1), x.2.2) ∈ l' then T' (.own (x.1, x.2.1) (x.1, x.2.1)) else T' (.base x.2.2 (x.1, x.2.1))))
    (shown : ∀ p ∈ l', T' (.own p.1 p.1) ≠ none) (own : ∀ c j, j ≠ i → T' (.own (c, j) (c, j)) = T (.own (c, j) (c, j)))
    (off : ∀ c j r, j ≠ i → b (c, j, r) = s.1 (c, j, r) ∧ (((c, j), r) ∈ l' → ((c, j), r) ∈ l))
    (e : ∀ w, x = some w → o = none → T' (.own (c, i) (c, i)) = some (y.1, y.2 - w) ∧ ∀ r, b (c, i, r) = none ∧ ((c, i), r) ∉ l') :
    After (b, update s.2 i (some (c, y, x, o))) l' T' (a, update s.2 i (some (c, y, x, o))) := by
  refine ⟨com, rfl, shown, fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | d
  · simp
  · simpa [d, own _ _ d, (off _ _ _ d).1] using h.idle j
  · rintro _ _ _ e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ : c = _ ∧ y = _ ∧ x = _ ∧ o = _ := by simpa using e'
    exact e _ rfl rfl
  · intro c y x e'
    have := h.shut j c y x (by simpa [d] using e')
    exact ⟨(own _ _ d).trans this.1, fun r => ⟨(off _ _ _ d).1.trans (this.2 r).1, fun m => (this.2 r).2 ((off _ _ _ d).2 m)⟩⟩
theorem late_step (x) (u : Vows.State Cx Id Rnd Fp W × List ((Cx × Id) × Rnd) × Spots Cx Id Rnd Fp W) (t : Vows.State Cx Id Rnd Fp W)
    (h : After u.1 u.2.1 u.2.2 t) : Cp (fun r r' => r.1 = r'.1 ∧ After r.2.1 r.2.2.1 r.2.2.2 r'.2)
      (Common.under (Common.under (ro Spot.law) lateHost) code x u) (Vows.host false x t) := by
  obtain ⟨s, l, T⟩ := u
  change After s l T t at h
  rcases x with x | ⟨c, i, x⟩ | ⟨i, x⟩
  · have a := h.com x
    rcases e : s.1 x with _ | y
    · rw [e, Option.none_or] at a
      simp only [Common.under, code, e, Option.elim, lawWith_map, lawWith_call, lateHost, PMF.map_comp, Vows.host]
      split <;> rename_i f
      · rename_i p
        obtain rfl : p = ((x.1, x.2.1), x.2.2) := by
          have := List.find?_some f
          simp only [decide_eq_true_eq] at this
          exact Prod.ext this.2 this.1
        have m := List.mem_of_find?_eq_some f
        obtain ⟨y, e'⟩ := Option.ne_none_iff_exists'.1 (h.shown _ m)
        rw [if_pos m] at a
        simp only [lawWith, ro_some _ e', value_some_r _ (a.trans e'), PMF.pure_bind, PMF.pure_map]
        exact Coupled.pure ⟨rfl, h⟩
      · have m : ((x.1, x.2.1), x.2.2) ∉ l := fun m => by simpa using List.find?_eq_none.1 f _ m
        rw [if_neg m] at a
        rcases e' : T (.base x.2.2 (x.1, x.2.1)) with _ | y
        · simp only [lawWith, ro_none _ e', value_none_r _ (a.trans e'), PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, comp_def]
          refine Cp.maps (f := fun y => _) _ fun y _ => ⟨rfl, fun z => ?_, h.same, by simpa using h.shown, by simpa using h.idle,
            by simpa using h.shut⟩
          by_cases k : z = x
          · subst k; simp [e, m]
          · have : ¬ (z.2.2 = x.2.2 ∧ z.1 = x.1 ∧ z.2.1 = x.2.1) := fun e => k (Prod.ext e.2.1 (Prod.ext e.2.2 e.1))
            simp [k, h.com, Prod.ext_iff, this]
        · simp only [lawWith, ro_some _ e', value_some_r _ (a.trans e'), PMF.pure_bind, PMF.pure_map]
          exact Coupled.pure ⟨rfl, h⟩
    · simp only [Common.under, code, e, Option.elim, map_pure, lawWith_pure, PMF.pure_map, Vows.host, value_some_r _ (a.trans (by rw [e]; rfl))]
      exact Coupled.pure ⟨rfl, h⟩
  · rcases e : s.2 i with _ | ⟨c', y, x', o⟩
    · have b := h.idle i e
      have m (c r) : ((c, i), r) ∉ l := fun m => h.shown _ m (b c).1
      rcases x with _ | x
      · simp only [Common.under, code, e, h.same, lawWith, Vows.host, PMF.map_bind, PMF.pure_map]
        exact Cp.maps (f := fun y => _) _ fun y _ => ⟨rfl, h.party i h.com h.shown (fun _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, id⟩) fun _ k => nomatch k⟩
      · simp only [Common.under, code, e, h.same, lawWith, Vows.host, lateHost, ro_none _ (b c).1, PMF.map_bind, PMF.pure_map, PMF.bind_map,
          PMF.bind_bind, PMF.pure_bind, comp_def]
        rw [← unif_map_equiv ((Equiv.refl Fp).prodCongr (Equiv.addRight x)), PMF.map_comp]
        refine Cp.maps (f := fun y => _) _ fun y _ => ⟨rfl, h.party i (fun z => ?_) (fun p k => ?_) (fun _ _ d => by simp [d])
          (fun _ _ _ _ => ⟨rfl, id⟩) fun w k _ => ⟨by cases k; simp, fun r => ⟨(b c).2 r, m c r⟩⟩⟩
        · rw [h.com]; split_ifs with k
          · have : z.2.1 ≠ i := fun e => m z.1 z.2.2 (e ▸ k)
            simp [this]
          · simp
        · have d : p.1 ≠ (c, i) := fun e => m c p.2 (e ▸ k)
          simpa [d] using h.shown p k
    · simp only [Common.under, code, e, h.same, lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩
  · rcases e : s.2 i with _ | ⟨c, y, x', _ | r⟩
    · simp only [Common.under, code, e, h.same, lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩
    · rcases x' with _ | x'
      · simp only [Common.under, code, e, h.same, lawWith, Vows.host, PMF.map_bind, PMF.pure_map]
        refine Cp.maps (f := fun y => _) _ fun r _ => ⟨rfl, h.party i (fun z => ?_) h.shown (fun _ _ _ => rfl)
          (fun _ _ _ d => ⟨by simp [d], id⟩) fun _ k => nomatch k⟩
        by_cases k : z = (c, i, r) <;> simp [k, h.com]
      · obtain ⟨a, b⟩ := h.shut i _ _ _ e
        have f : l.find? (·.1 = (c, i)) = none := List.find?_eq_none.2 fun p m k => (b p.2).2 (by rwa [← of_decide_eq_true k])
        simp only [Common.under, code, e, h.same, lawWith, Vows.host, lateHost, f, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
        refine Cp.maps (f := fun y => _) _ fun r _ => ⟨rfl, h.party i (fun z => ?_) (fun p k => ?_) (fun _ _ _ => rfl)
          (fun _ _ _ d => ⟨rfl, by simp [d]⟩) fun _ _ k => nomatch k⟩
        · by_cases k : z = (c, i, r)
          · subst k; simp [(b r).1, a]
          · have : ¬ ((z.1 = c ∧ z.2.1 = i) ∧ z.2.2 = r) := fun e => k (Prod.ext e.1.1 (Prod.ext e.1.2 e.2))
            simp [k, h.com, Prod.ext_iff, this]
        · rcases List.mem_append.1 k with k | k
          exacts [h.shown p k, by cases List.mem_singleton.1 k; exact fun z => nomatch a.symm.trans z]
    · simp only [Common.under, code, e, h.same, lawWith_pure, PMF.pure_map, Vows.host]
      exact Coupled.pure ⟨rfl, h⟩
end Hiding
open Hiding in
theorem hides (opens : Opens) : Hides := fun Cx Id Rnd Fp W _ _ _ _ _ _ A q d h u => by
  have : ∀ x : Vows.Call Cx Id Rnd W, Nonempty (x.Ans Fp) := fun x => by cases x <;> infer_instance
  obtain ⟨B, e, g⟩ := (u.code (c := fun _ => false) (M := 0) (o' := (· matches .ask ..)) (R' := Ask.Reply Fp W)
    ⟨_, fun _ : Unit => pure ((), fun _ => none, fun _ => none), code, fun a _ => pure (decide a)⟩ (w₁ := 0) (w := 0) (w₃ := 0)
    (B := fun _ => True) (by
      rintro (x | _ | _) s hx <;> try cases hx
      refine ⟨_, ?_, rfl⟩
      cases s.1 x
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]) (fun _ => calls_none _) (fun _ => trivial) (by
      rintro (x | _ | _) s hx - <;> simp only [code] <;> first | exact absurd rfl hx | split
      all_goals first | trivial | exact fun _ _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩) fun _ _ _ => trivial).gains
  have e' : Quantum.Same ((decide ·) <$> Prod.fst <$> A.serve code (fun _ => none, fun _ => none)) (B ()) := fun σ k s =>
    .trans (congrArg (lawWith k · s) (Functor.map_map ..)) (e () σ k s)
  have inner {τ : Type} (g : (x : Ask Cx Id Rnd) → τ → PMF (Ask.Reply Fp W x × τ)) (t : τ) :
      win g (Prod.fst <$> A.serve code (fun _ => none, fun _ => none)) t = win (Common.under g code) A ((fun _ => none, fun _ => none), t) :=
    (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
  have fin {σ : Type} {k : Hosting _ σ} {s} : win k A s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)
  have := opens Rnd (Cx × Id) (Val Cx Id Fp W) (fun _ => unif _) B _ (by convert g using 2 with x; cases x <;> rfl)
  simp only [early_eq, late_eq, box_win _ _ _ e', inner] at this
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono fin (win_le_of_cp early_step A ?_))).trans (this.trans (add_le_add_left
    (Real.sqrt_le_sqrt (add_le_add_left (ENNReal.toReal_mono fin (win_le_of_cp late_step A ?_)) _)) _))
  · exact ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, nofun, nofun⟩
  · exact ⟨fun _ => rfl, rfl, nofun, fun _ _ _ => ⟨rfl, fun _ => rfl⟩, nofun⟩
end Graupel.Keygen.Quantum.Late
