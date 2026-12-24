import SeedEngine.Specified.Proof.ClockValuesRun
/-! From streams to values, where time shows refused strings. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed Keyed.Proof
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type} {X : G.Profile} {C : Finset G.Sets}
  (g : S.long.Streams) (r : (u : G.Use) → S.long.Raw u)

theorem lowRaws_veiled (hC : G.plus ∈ C) {o : Option S.long.Named} {u : G.Use} (h : u.key ∈ hiddenKeys {G.plus} ∧ o.isSome) :
    lowRaws C (merged g r) o u = r u := by
  obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 h.2
  exact (if_pos (hidden_plus hC h.1)).trans (if_pos h.1)

theorem lowRaws_open {o : Option S.long.Named} {u : G.Use} (h : ¬ (u.key ∈ hiddenKeys {G.plus} ∧ o.isSome)) :
    lowRaws C (merged g r) o u = lowRaws C g o u := by
  cases o with
  | none => rfl
  | some n =>
    have e : merged g r (.inl u) = g (.inl u) := if_neg fun c => h ⟨c, rfl⟩
    simp only [lowRaws, Option.elim_some, e]

variable (w : (y : G.Program × G.Use) → Use.Ans G y.2)

/-- The values w, and what time shows of the streams r. -/
abbrev clockAnswers : (c : G.Hash ⊕ G.Program × G.Use) → Prog G.Hash (Hash.Ans G) (ClockPairs S c) :=
  answering fun y : G.Program × G.Use => (w y, S.shown y.1 y.2 (r y.2))

variable (C) in
/-- The values that parties get. -/
def clockGiven (o : Option S.long.Named) (P : G.Program) : G.Answers := fun u =>
  if u.key ∈ hiddenKeys {G.plus} ∧ o.isSome then w (P, u) else S.read P u (lowRaws C (merged g r) o u)

theorem clockPair_via (hC : G.plus ∈ C) (o : Option S.long.Named) (P : G.Program) (u : G.Use) :
    (clockPair C g o P u).via (clockAnswers r w) = pure (clockGiven C g r w o P u, S.shown P u (lowRaws C (merged g r) o u)) := by
  unfold clockPair clockGiven
  split_ifs with h
  · rw [lowRaws_veiled g r hC h]; rfl
  · rw [lowRaws_open g r h]; rfl

theorem clockRoute_via (hC : G.plus ∈ C) (o : Option S.long.Named) :
    (fun c => (clockRoute C g o c).via (clockAnswers r w)) = give (clockGiven C g r w o) := by
  funext c
  rcases c with z | ⟨j, P, u⟩
  · rfl
  · exact (via_map ..).trans (congrArg (Prod.fst <$> ·) (clockPair_via g r w hC o P u))

theorem clockLook_via (hC : G.plus ∈ C) (o : Option S.long.Named) (t : Option (Stage G)) (i : G.H) (u : G.Use) :
    (clockLook C g o t i u).via (clockAnswers r w) = clocked S t i u (pure (lowRaws C (merged g r) o u)) := by
  cases t with
  | none => rfl
  | some t =>
    simp only [clockLook, clocked]
    split
    · exact (via_map ..).trans (congrArg ((fun a => some a.2) <$> ·) (clockPair_via g r w hC o t.prog u))
    · rfl

/-- With values from the streams r, the run is that of the code in query form. -/
theorem clockVeiled_streams (hC : G.plus ∈ C) (B : ClockHolder S α) :
    (clockVeiled X C g B).via (clockAnswers r fun y => S.read y.1 y.2 (r y.2)) =
      Prod.fst <$> B.serve (hopsTimed C (realCode S X) realMark realStage (merged g r)) (.first (Classical.arbitrary _), none) := by
  rw [clockVeiled, via_map, via_serve]
  congr 2
  funext c s
  rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; rfl
    have e : hopsTimed C (realCode S X) realMark realStage (merged g r) (.inl (.run c)) s =
        (fun o => (o.1, o.2, s.2)) <$> (realCode S X c s.1).via (hopsDown C (merged g r) s.2) := by
      cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [clockOpened_run g hc, e, via_map, via_via, clockRoute_via g r _ hC, realCode, via_via]
    refine congrArg (fun k => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via k) (funext fun q => ?_)
    rcases q with z | ⟨j, P, u⟩
    · rfl
    · show pure (clockGiven C g r _ s.2 P u) = pure (S.read P u (lowRaws C (merged g r) s.2 u))
      unfold clockGiven
      split_ifs with h
      · rw [lowRaws_veiled g r hC h]
      · rfl
  · rfl
  · rfl
  · exact (via_map ..).trans (congrArg ((·, s) <$> ·) (clockLook_via g r _ hC ..))

/-- With values from a table, the run is the engine on this hidden table. -/
theorem clockVeiled_tables (hX : X.Shaped) (hC : G.plus ∈ C) (t : G.Answers) (B : ClockHolder S α) :
    (clockVeiled X C g B).via (clockAnswers r fun y => t y.2) =
      Prod.fst <$> (clockDressed C (merged g r) B).serve (looking (engine X) realStage) (.first t.table) := by
  let named (k : S.long.Named) (P : G.Program) : G.Table := Answers.table fun u => S.read P u (lowRaws C (merged g r) (some k) u)
  have key := serve_abs_inv (fun s : G.Real × Option S.long.Named => (s.2, dressed s.1 t.table (s.2.map named)))
    (I := fun s => Inv X s.1 ∧ s.2.isSome = s.1.known.isSome)
    (h := fun c s => (clockOpened X C g c s).via (clockAnswers r fun y => t y.2))
    (h' := fun c u => (fun a => (a.1.1, a.1.2, a.2)) <$> (clockDress C (merged g r) c u.1).serve (looking (engine X) realStage) u.2)
    ?_ (fun c s hs => Ends.via (clockOpened_keeps g c s hs) _) B (s := (.first (Classical.arbitrary _), none)) ⟨Inv.first _, rfl⟩
  · have e := congrArg (Prod.fst <$> ·) key
    rw [clockDressed, serve_map, serve_serve_pair, clockVeiled, via_map, via_serve]
    simp only [Functor.map_map] at e ⊢
    exact e
  · rintro c ⟨s, ko⟩ ⟨hs, hk⟩
    rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; rfl
      have e : clockDress C (merged g r) (.inl (.run c)) ko = (·, ko) <$> call (R := LookAns G) (.inl c) := by
        simp only [clockDress, dress_step _ _ hc, via_call]
      have k := Keyed.Proof.step hX hs hc (clockGiven C g r (fun y => t y.2) ko) t.table (ko.map named) (by simpa using hk) fun q P j u _ _ hj => by
        obtain ⟨k, rfl⟩ : ∃ k, ko = some k := Option.isSome_iff_exists.1 (hk.trans q)
        rw [entries_mix]
        by_cases v : u.key ∈ hiddenKeys {G.plus}
        · rw [if_pos ((veiled_iff hj).2 v), entries_table]
          exact (if_pos ⟨v, rfl⟩).symm
        · rw [if_neg fun z => v ((veiled_iff hj).1 z)]
          simp only [Option.map_some, Option.getD_some, named, entries_table, clockGiven, v, false_and, if_false]
      rw [e, serve_map, serve_call, clockOpened_run g hc, via_map, via_via, clockRoute_via g r _ hC]
      simp only [looking, ← k, Functor.map_map]
    · cases ko <;> rfl
    · rfl
    · obtain ⟨v, e⟩ := clocked_pure (S := S) (realStage s i n) i u (lowRaws C (merged g r) ko u)
      have l : (clockOpened X C g (.inr (i, n, u)) (s, ko)).via (clockAnswers r fun y => t y.2) = pure (v, s, ko) :=
        (via_map ..).trans (congrArg ((·, s, ko) <$> ·) ((clockLook_via g r _ hC ..).trans (e ..)))
      have l' : (clockDress C (merged g r) (.inr (i, n, u)) ko).serve (looking (engine X) realStage) (dressed s t.table (ko.map named)) =
          ((·, ko) <$> clocked S (realStage s i n) i u (pure (lowRaws C (merged g r) ko u))).serve (looking (engine X) realStage)
            (dressed s t.table (ko.map named)) := rfl
      simp only [l, l', e]
      rfl

theorem clockValues : ClockValues := by
  intro G _ Y S X hX δ apart hK hT C hC α B N m hN
  refine (statDist_le_iff (readCost_nonneg hK.pos N m apart)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [hopsPlain, mean_bind, mean_bind, mean_merged, mean_merged (fun g => mean ((unif G.Table).bind _) φ), ofReal_readCost hK.pos,
    ← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  simp only [← clockVeiled_streams g _ hC, mean_oracle, mean_bind, ← mean_unif_congr tableEquiv]
  refine (clockDecode (Raw := S.long.Raw) (δ := δ) S.read S.shown G.oracle.answer (Owns := Owns X) (Bad := fun T => apart = 1 ∧ Clash T)
    (fun z T P u h => owns_keep z T P u h) (fun z T h r hr => ⟨h.1, clash_stay z T h.2 r hr⟩) (fun T P₁ P₂ u hb h₁ h₂ => ?_)
    (fun T P₁ u h => ?_) (clockVeiled_reads g hN.reads) (clockVeiled_owned g B) hφ).trans ?_
  · by_cases e : apart = 1
    · rw [owns_one (fun c => hb ⟨e, c⟩) h₁ h₂]
      exact ⟨rfl, rfl⟩
    · obtain ⟨P, a⟩ := hK.one.resolve_left e
      obtain ⟨P', a'⟩ := hT.one.resolve_left e
      obtain ⟨x, y, -, hx, rfl, -⟩ := h₁
      obtain ⟨x', y', -, hx', rfl, -⟩ := h₂
      exact ⟨congrFun ((a x y hx).trans (a x' y' hx').symm) u, congrFun ((a' x y hx).trans (a' x' y' hx').symm) u⟩
  · obtain ⟨x, y, -, hx, rfl, -⟩ := h
    exact hT.near x y hx u
  · rw [add_comm (_ * ENNReal.ofReal δ), ← add_assoc, mean_comm]
    refine add_le_add_left ?_ _
    rw [← mean_add_const]
    refine mean_mono _ fun r _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun t _ => ?_
    rw [mean_add, lookLaw, show tableEquiv t = Answers.table t from rfl, ← clockVeiled_tables g r hX hC, mean_oracle]
    refine add_le_add_right ?_ _
    by_cases e : apart = 1
    · subst e
      simp only [true_and, Nat.cast_one, one_mul]
      refine clash_le ?_
      have := Prog.Calls.via (o' := fun _ => true) (k := 1) (g := clockAnswers r fun y => t y.2)
        (fun c => by rcases c with z | y; exacts [Prog.Calls.call z, trivial]) (clockVeiled_hashes (C := C) g hX hN)
      rwa [one_mul] at this
    · exact (mean_le _ fun r _ => (ind_neg fun h => e h.1).le).trans zero_le

end SeedEngine.Specified.Proof
