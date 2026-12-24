import SeedEngine.Keyed.Proof.LaidTop
/-! The run with keys, pages and own lists on tables, and the figure at size. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type} {fill : G.Fill} {Y : G.Paging}

theorem filling_reply (i n e y) (s : G.Real) :
    filling X fill (.reply i n e y) s = engine X (.reply i n (s.completed fill i n e) y) s := by
  cases k : s.runs i n <;> simp only [filling, k] <;> unfold Real.completed <;> rw [k]

/-- The run on the streams g is the world of the parties that complete strings. The named tables may come from other streams g₀ under
the keys that these parties read from the hidden table. -/
theorem laid_tables (hX : X.Shaped) {P : G.Program} (hP : K.Alike X P) (F : K.Fn) (hS : G.plus ∈ S) {g g₀ : K.Streams}
    (e : ∀ l, (∀ u, l = .inl u → u.key ∉ hiddenKeys {G.plus}) → K.keyOf l ∈ hiddenKeys S → g₀ l = g l) (A : K.Reader Y α) :
    Y.oracle.law ((exposedLaid X S F fill A).via (answering g)) =
      (Y.world (.pure (.first (Answers.table fun u => K.read P u (g (.inl u))))) (filling X fill)).law (A.via (dressPaged S F g₀)) := by
  set h : G.Table := Answers.table fun u => K.read P u (g (.inl u))
  have r (k : K.Named) : (fun c => (route S F k c).via (answering g)) = give fun P => entries (namedBy S F g k P) := by
    funext c
    rcases c with z | ⟨j, P, u⟩
    · rfl
    · simp only [route, give, namedBy, entries_table, via_map]
      split_ifs <;> rfl
  have one (c : G.Call) (hc : ¬ IsFix c) (s : G.Real) (ko : Option K.Named) (hs : Inv X s) (hk : ko.isSome = s.known.isSome) :
      (fun r => (r.1, dressed r.2.1 h (r.2.2.map (namedBy S F g₀)))) <$> (opened X S F (.run c) (s, ko)).via (answering g) =
        engine X c (dressed s h (ko.map (namedBy S F g₀))) := by
    rw [opened_step F hc, via_map, via_via, r, Functor.map_map]
    refine step hX hs hc _ h (ko.map (namedBy S F g₀)) (by simpa using hk) fun q P' j u ⟨x, y, hy, hp⟩ _ hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, ko = some k := Option.isSome_iff_exists.1 (hk.trans q)
    rw [entries_mix]
    by_cases v : u.key ∈ hiddenKeys {G.plus}
    · rw [if_pos ((veiled_iff hj).2 v)]
      simp only [h, namedBy, entries_table, if_pos (hidden_plus hS v), ← hp, hP x y hy]
    · rw [if_neg fun z => v ((veiled_iff hj).1 z)]
      simp only [Option.map_some, Option.getD_some, namedBy, entries_table]
      split_ifs with w
      · rw [e (.inl u) (fun u' q => by cases q; exact v) w]
      · rfl
  have key := serve_abs_inv (fun s : G.Real × Option K.Named => dressed s.1 h (s.2.map (namedBy S F g₀)))
    (I := fun s => Inv X s.1 ∧ s.2.isSome = s.1.known.isSome)
    (h := fun c s => (openedLaid X S F fill c s).via (answering g))
    (h' := fun c s => (dressPaged S F g₀ c).serve (Y.host (filling X fill)) s) ?_ ?_ A
    (s := (.first (Classical.arbitrary _), none)) ⟨Inv.first _, rfl⟩
  · rw [exposedLaid, via_map, via_serve, Paging.world, PMF.pure_bind]
    refine Eq.trans ?_ (Env.law_serve ..)
    rw [serve_via]
    have key' := congrArg (Prod.fst <$> ·) key
    simp only [Functor.map_map] at key'
    exact congrArg _ key'
  · rintro (c | r) ⟨s, ko⟩ ⟨hs, hk⟩
    · simp only [openedLaid, dressPaged, pages_answer, serve_via, serve_call, Paging.host]
      rw [← via_serve, ← via_map]
      congr 1
      rcases c with c | k | ⟨a, x⟩
      · by_cases hc : IsFix c
        · obtain ⟨t, rfl⟩ := hc; rfl
        rw [dress_step F g₀ hc, serve_call]
        cases c with
        | reply i n a y => rw [filling_reply]; exact one (.reply ..) nofun s ko hs hk
        | _ => exact one _ hc s ko hs hk
      · simp only [dress, serve_call, filling, engine]
        cases ko <;> rfl
      · simp only [openedFilled, opened, dress]
        split_ifs with w
        · rw [e (.inr (a, x)) nofun w]; rfl
        · rfl
    · rfl
  · have keep (c : KCall K) (s : G.Real × Option K.Named) (hs : Inv X s.1 ∧ s.2.isSome = s.1.known.isSome) :
        Common.Leaves (fun r => Inv X r.2.1 ∧ r.2.2.isSome = r.2.1.known.isSome) (opened X S F c s) := by
      refine Ends.and (inv_opened F c s hs.1) ?_
      rcases c with c | k | ⟨a, x⟩
      · by_cases hc : IsFix c
        · obtain ⟨t, rfl⟩ := hc; exact hs.2
        · rw [opened_step F hc]
          exact Ends.map' (Ends.via (known_asks s.1 hc) _) fun a ha => hs.2.trans ha.symm
      · exact rfl
      · simp only [opened]
        split_ifs
        exacts [fun _ => hs.2, hs.2]
    rintro (c | r) s hs
    · refine Ends.via (Ends.via ?_ _) _
      rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with k | ⟨i, n, a, a', y, rfl, k⟩ <;> rw [k]
      exacts [keep c s hs, keep (.run (.reply i n a' y)) s hs]
    · exact fun _ => hs

theorem laidOnTables : LaidOnTables := fun _ _ _ hX _ _ hP F _ hS _ _ _ _ A => laid_tables hX hP F hS (fun _ _ _ => rfl) A

set_option exponentiation.threshold 600 in
theorem laidAtSize : LaidAtSize := by
  intro G _ ok X M hX l s r K δ hK F S hS T hT fill Y near A N m p hN cap hm hδ
  have k : ∀ c ∈ X.used, q ^ 11 ≤ residues (G.ring c).Λ := s.elim (SeedEngine.Proof.least · r) (SeedEngine.Proof.least_paired · r)
  have dg : Fintype.card G.Dg = 2 ^ 512 := s.elim (·.digest) (·.digest)
  refine (realizesLaid G ok X M hX (q ^ 11) 1 (by norm_num) k (.inl rfl) K δ 1 hK F S hS T hT fill Y _ near A N m p hN hm).trans_lt
    (add_lt_add_left ?_ _)
  have a : bound X { N with hashes := N.hashes + p } (q ^ 11) 1 < 1 / 2 ^ 120 :=
    s.elim (fun s => SeedEngine.wholeBound G X l s (SeedEngine.Proof.rings_mono hX.rowed r) _ 1 le_rfl cap)
      fun s => SeedEngine.Proof.whole_paired s (SeedEngine.Proof.rings_mono hX.rowed r) cap
  have b := SeedEngine.Proof.Pages.cost_small G dg N p (δ := 1 / 2 ^ 260) (by
    have x : N.hashes + p + (2 + (Fintype.card G.H + 1) * parts G.deep) * N.steps ≤ 2 ^ 128 := cap.1
    have y : N.steps ≤ (2 + (Fintype.card G.H + 1) * parts G.deep) * N.steps := Nat.le_mul_of_pos_left _ (by omega)
    omega) (by positivity) le_rfl
  have c' : (Counts.calls { N with hashes := N.hashes + p } G : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have d : (Counts.calls { N with hashes := N.hashes + p } G : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  rw [readCost, dg, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_ofNat]
  refine (add_lt_add (add_lt_add_of_lt_of_le a (add_le_add hδ d)) b).trans_le ?_
  norm_num

end SeedEngine.Keyed.Proof
