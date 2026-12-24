import SeedEngine.Keyed.Proof.Local
import SeedEngine.Keyed.Proof.Veiled
/-! The exposed run, with its calls answered by fixed streams or values, is the engine on tables. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

theorem hidden_plus (hS : G.plus ∈ S) {a : G.KeyName} (h : a ∈ hiddenKeys {G.plus}) : a ∈ hiddenKeys S := by
  rcases a with U | b | b
  · simp only [hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton] at h ⊢; exact h ▸ hS
  all_goals simpa only [hiddenKeys, mem_filter] using h

theorem opened_step (F : K.Fn) {c : G.Call} (hc : ¬ IsFix c) (s : G.Real × Option K.Named) :
    opened X S F (.run c) s =
      (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (route S F (s.2.getD (Classical.arbitrary _))) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem openedV_step (F : K.Fn) (g : K.Streams) {c : G.Call} (hc : ¬ IsFix c) (s : G.Real × Option K.Named) :
    openedV X S F g (.run c) s =
      (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeV S F g (s.2.getD (Classical.arbitrary _))) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem dress_step (F : K.Fn) (g : K.Streams) {c : G.Call} (hc : ¬ IsFix c) :
    dress S F g (.run c) = call c := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

/-- The exposed run on streams g' that agree with g off the veiled keys. -/
theorem exposed_veiled (hS : G.plus ∈ S) (F : K.Fn) {g g' : K.Streams}
    (e : ∀ l, (∀ u, l = .inl u → u.key ∉ hiddenKeys {G.plus}) → g' l = g l) (A : K.Holder α) :
    (exposed X S F A).via (answering g') =
      (veiled X S F g A).via (answering fun y : G.Program × G.Use => K.read y.1 y.2 (g' (.inl y.2))) := by
  have r (k : K.Named) : (fun c => (route S F k c).via (answering g')) = fun c =>
      (routeV S F g k c).via (answering fun y : G.Program × G.Use => K.read y.1 y.2 (g' (.inl y.2))) := by
    funext c
    rcases c with z | ⟨j, P, u⟩
    · simp only [route, routeV, via_call, answering]
    · by_cases h : u.key ∈ hiddenKeys {G.plus}
      · simp only [route, routeV, if_pos h, if_pos (hidden_plus hS h), via_map, via_call, answering, map_pure]
      · by_cases h' : u.key ∈ hiddenKeys S
        · simp only [route, routeV, if_neg h, if_pos h', via_map, via_call, answering, map_pure, via_pure]
          rw [e (.inl u) fun u' q => by cases q; exact h]
        · simp only [route, routeV, if_neg h, if_neg h', map_pure, via_pure]
  simp only [exposed, veiled, via_map, via_serve]
  congr 2
  funext c s
  rcases c with c | k | ⟨a, x⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; rfl
    · rw [opened_step F hc, openedV_step F g hc, via_map, via_map, via_via, via_via, r]
  · rfl
  · by_cases h : a ∈ hiddenKeys S
    · simp only [opened, openedV, if_pos h, via_map, via_call, answering, map_pure, via_pure]
      rw [e (.inr (a, x)) fun u q => by cases q]
    · simp only [opened, openedV, if_neg h, via_pure]

/-- With values that agree with a table at programs of the profile, the veiled run is the engine on this hidden table. -/
theorem veiled_tables (hX : X.Shaped) (F : K.Fn)
    (g : K.Streams) (h : G.Table) (w : (y : G.Program × G.Use) → Use.Ans G y.2)
    (e : ∀ P' u, Parsed X P' → u.key ∈ hiddenKeys {G.plus} → w (P', u) = entries h u) (A : K.Holder α) :
    (veiled X S F g A).via (answering w) = Prod.fst <$> (A.via (dress S F g)).serve (engine X) (.first h) := by
  let named (k : K.Named) (P : G.Program) : G.Table :=
    Answers.table fun u => K.read P u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u))
  let t (k : K.Named) (P' : G.Program) : G.Answers := fun u => if u.key ∈ hiddenKeys {G.plus} then w (P', u)
    else K.read P' u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u))
  have r (k : K.Named) : (fun c => (routeV S F g k c).via (answering w)) = give (t k) := by
    funext c
    rcases c with z | ⟨j, P', u⟩
    · simp only [routeV, via_call, answering, give]
    · by_cases q : u.key ∈ hiddenKeys {G.plus}
      · simp only [routeV, if_pos q, via_call, answering, give, t]
      · simp only [routeV, if_neg q, via_pure, give, t]
  have key := serve_abs_inv (fun s : G.Real × Option K.Named => dressed s.1 h (s.2.map named))
    (I := fun s => Inv X s.1 ∧ s.2.isSome = s.1.known.isSome)
    (h := fun c s => (openedV X S F g c s).via (answering w))
    (h' := fun c s => (dress S F g c).serve (engine X) s) ?_ ?_ A
    (s := (.first (Classical.arbitrary _), none)) ⟨Inv.first _, rfl⟩
  · rw [serve_via]
    have e0 : dressed (Real.first (Classical.arbitrary G.Table)) h ((none : Option K.Named).map named) = .first h := rfl
    simp only [e0] at key
    rw [← key]
    simp only [veiled, via_map, via_serve, Functor.map_map]
  · rintro c ⟨s, ko⟩ ⟨hs, hk⟩
    rcases c with c | k | ⟨a, x⟩
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; rfl
      · rw [dress_step F g hc, serve_call, openedV_step F g hc, via_map, via_via, r, Functor.map_map]
        refine step hX hs hc _ h (ko.map named) (by simpa using hk) fun q P' j u hp _ hj => ?_
        obtain ⟨k, rfl⟩ : ∃ k, ko = some k := Option.isSome_iff_exists.1 (hk.trans q)
        rw [entries_mix]
        by_cases v : u.key ∈ hiddenKeys {G.plus}
        · rw [if_pos ((veiled_iff hj).2 v)]
          simp only [t, if_pos v, e P' u hp v]
        · rw [if_neg fun z => v ((veiled_iff hj).1 z)]
          simp only [t, if_neg v, Option.map_some, Option.getD_some, named, entries_table]
    · simp only [dress, serve_call, engine]
      cases ko <;> rfl
    · rfl
  · rintro c ⟨s, ko⟩ ⟨hs, hk⟩
    rcases c with c | k | ⟨a, x⟩
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; exact ⟨hs, hk⟩
      · rw [openedV_step F g hc]
        exact Ends.via (Ends.map' (Ends.via (Ends.and (inv_asks hs c) (known_asks s hc)) _)
          fun a ha => ⟨ha.1, hk.trans ha.2.symm⟩) _
    · exact ⟨hs.dressed s.hid (k := some fun _ => s.hid) fun _ => rfl, rfl⟩
    · exact ⟨hs, hk⟩

theorem onTables : OnTables := by
  intro G _ X hX K P hP F S hS g α A
  rw [runOn, exposed_veiled hS F (g := g) (fun _ _ => rfl),
    veiled_tables hX F g
      (Answers.table fun u => K.read P u (g (.inl u)))]
  rintro P' u ⟨x, y, hy, rfl⟩ -
  simp only [entries_table, hP x y hy]

end SeedEngine.Keyed.Proof
