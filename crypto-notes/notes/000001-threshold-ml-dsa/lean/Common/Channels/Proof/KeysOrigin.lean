import Common.Channels.Proof.KeysHops
import Common.Channels.Proof.Digests
/-! # Under random halves a key is a random function of its origin -/
noncomputable section
namespace Common.Channels
open Classical Function Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {O K Y X : Type} {RO : O → Type} {κ : Capsule K} {σ : Slots} [AddCommGroup Y] [Fintype Y]
  (F : K → Half κ σ X → Y) (E : Env O RO) (ct : Fin σ.n → κ.CT) (dk : Fin σ.U → κ.DK)

abbrev Halves (κ : Capsule K) (σ : Slots) (X Y : Type) := Fin σ.n × Half κ σ X → Option Y
/-- The slot under whose secret the second half is read. -/
def second (s : Fin σ.n) (c : κ.CT) : Option (Fin σ.n) := slotOf ct (σ.host (σ.back s)) c (σ.back s)
def other (T : Halves κ σ X Y) (s : Fin σ.n) (c : κ.CT) : Y :=
  (second ct s c).elim (F (κ.decaps (dk (σ.host (σ.back s))) c) (.inl (σ.back s, context ct s c)))
    fun t => (T (t, .inl (σ.back s, context ct s c))).getD 0
def Fits (T : Halves κ σ X Y) (U : Origins κ σ X Y) : Prop := (∀ s x, T (s, .inr x) = U (.inr (s, x))) ∧ ∀ s c,
  U (.inl (min s (σ.back s), context ct s c)) = (T (s, .inl (s, context ct s c))).map (· + other F ct dk T s c) ∧
    ∀ t ∈ second ct s c, (T (t, .inl (σ.back s, context ct s c))).isSome = (T (s, .inl (s, context ct s c))).isSome
variable {ct}
theorem back_inj {s s' : Fin σ.n} (h : σ.back s = σ.back s') : s = s' := by rw [← σ.back_back s, h, σ.back_back]
/-- One context in one pair of slots comes from one call, or from the matching call of the peer. -/
theorem same_context {s s' : Fin σ.n} {c c' : κ.CT} (h : s' = s ∨ s' = σ.back s) (e : context ct s' c' = context ct s c) :
    (s' = s ∧ c' = c) ∨ (s' = σ.back s ∧ c' = ct s ∧ c = ct (σ.back s)) := by
  unfold context at e
  rcases h with rfl | rfl
  · split_ifs at e <;> simp only [Prod.mk.injEq, true_and, and_true] at e <;> exact .inl ⟨rfl, e⟩
  · rw [σ.back_back] at e
    have := σ.back_ne s
    split_ifs at e with a b b <;> simp only [Prod.mk.injEq] at e
    · omega
    · exact .inr ⟨rfl, e.2, e.1.symm⟩
    · exact .inr ⟨rfl, e.1, e.2.symm⟩
    · omega
theorem context_back (s : Fin σ.n) : context ct (σ.back s) (ct s) = context ct s (ct (σ.back s)) := by
  unfold context
  have := σ.back_ne s
  rw [σ.back_back]
  split_ifs <;> first | rfl | omega
theorem second_matched (s : Fin σ.n) : second ct s (ct (σ.back s)) = some (σ.back s) := if_pos ⟨_, rfl, rfl⟩
theorem min_pair {s s' : Fin σ.n} (h : min s' (σ.back s') = min s (σ.back s)) : s' = s ∨ s' = σ.back s := by
  rcases min_choice s' (σ.back s') with a | a <;> rcases min_choice s (σ.back s) with b | b <;> rw [a, b] at h
  exacts [.inl h, .inr h, .inr (by rw [← h, σ.back_back]), .inl (back_inj h)]
/-- A first call of `derive s c`, which fills the halves of its context alone. -/
theorem Fits.fresh {T T' : Halves κ σ X Y} {U} (f : Fits F ct dk T U) (s c) (a : Y)
    (keep : ∀ t x, (∀ s', x = .inl (s', context ct s c) → s' ≠ s ∧ s' ≠ σ.back s) → T' (t, x) = T (t, x))
    (h1 : T' (s, .inl (s, context ct s c)) = some a) (h2 : ∀ t ∈ second ct s c, (T' (t, .inl (σ.back s, context ct s c))).isSome) :
    Fits F ct dk T' (update U (.inl (min s (σ.back s), context ct s c)) (some (a + other F ct dk T' s c))) := by
  refine ⟨fun t x => by
    rw [keep t _ fun _ h => Sum.noConfusion rfl rfl (heq_of_eq h), update_of_ne Sum.inr_ne_inl, f.1], fun s' c' => ?_⟩
  by_cases q : (s' = s ∨ s' = σ.back s) ∧ context ct s' c' = context ct s c
  · rcases same_context q.1 q.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [update_self, h1]; exact ⟨rfl, fun t ht => h2 t ht⟩
    · have sb := second_matched (ct := ct) (σ.back s)
      rw [σ.back_back] at sb
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h2 _ (second_matched s))
      simp only [other, sb, second_matched, Option.elim, context_back, σ.back_back, min_comm (σ.back s) s, update_self, h1, hb,
        Option.getD, Option.map, add_comm b a, true_and]
      rintro _ ⟨⟩
      rw [h1]; rfl
  · have off (t) (s'' : Fin σ.n) (h : s'' = s' ∨ s'' = σ.back s') :
        T' (t, .inl (s'', context ct s' c')) = T (t, .inl (s'', context ct s' c')) := keep t _ fun z e => by
      obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      refine ⟨fun w => q ⟨?_, e⟩, fun w => q ⟨?_, e⟩⟩ <;> rcases h with h | h
      exacts [.inl (h ▸ w), .inr (by rw [← w, h, σ.back_back]), .inr (h ▸ w), .inl (back_inj (h ▸ w))]
    have o : other F ct dk T' s' c' = other F ct dk T s' c' := by simp only [other, off _ _ (.inr rfl)]
    rw [update_of_ne fun e => q ⟨min_pair (Prod.ext_iff.1 (Sum.inl.inj e)).1, (Prod.ext_iff.1 (Sum.inl.inj e)).2⟩, o]
    simp only [off _ _ (.inl rfl), off _ _ (.inr rfl)]
    exact f.2 s' c'
/-- The answers when each half comes from a random function of slot and input. -/
def halves (y : O ⊕ Exchange κ σ X) (T : Halves κ σ X Y) : Prog O RO (Two RO (Exchange.Ans κ σ Y) y × Halves κ σ X Y) :=
  (exchange (Q := O ⊕ Fin σ.n × Half κ σ X) (R := Two RO fun _ => Y) ct (fun y => .ask (.inl y) .ret) (fun s x => .ask (.inr (s, x)) .ret)
    (spared F ct (fun s x => .ask (.inr (s, x)) .ret) fun j c => pure (κ.decaps (dk j) c)) y).serve (keeps fun _ => unif Y) T
theorem keeps_eq {Z : Type} (T : Z → Option Y) (z : Z) : keeps (V := RO) (fun _ : Z => unif Y) (.inr z) T = lookup T z := by
  simp only [keeps, lookup]; cases T z <;> rfl
theorem halves_inl (y : O) (T : Halves κ σ X Y) (e : E.σ) :
    under E.answer (halves (ct := ct) F dk) (.inl y) (T, e) = (E.answer y e).map fun r => (r.1, T, r.2) :=
  (congrArg (PMF.map _ <| lawWith E.answer · e) (bind_pure (m := Prog O RO) _)).trans (under_keeps_inl E y T e)
theorem halves_half (j c x) (T : Halves κ σ X Y) (e : E.σ) : under E.answer (halves (ct := ct) F dk) (.inr (.half j c x)) (T, e) =
    (slotOf ct j c none).elim (.pure (F (κ.decaps (dk j) c) (.inr x), T, e)) fun s =>
      (peek T (s, .inr x)).map fun r => (r.1, r.2, e) := by
  simp only [under, halves, exchange, spared]
  cases slotOf ct j c none with
  | none => exact PMF.pure_map _ _
  | some s =>
    refine (congrArg (PMF.map _ <| lawWith E.answer · e) ((bind_pure (m := Prog O RO) _).trans (keeps_eq T (s, .inr x)))).trans ?_
    simp only [lawWith_lookup, PMF.map_comp]; rfl
theorem halves_derive (s c) (T : Halves κ σ X Y) (e : E.σ) (G : Y × Halves κ σ X Y × E.σ → ℝ≥0∞) :
    mean (under E.answer (halves (ct := ct) F dk) (.inr (.derive s c)) (T, e)) G =
      mean (peek T (s, .inl (s, context ct s c))) fun r => (second ct s c).elim
        (G (r.1 + F (κ.decaps (dk (σ.host (σ.back s))) c) (.inl (σ.back s, context ct s c)), r.2, e)) fun t =>
          mean (peek r.2 (t, .inl (σ.back s, context ct s c))) fun r' => G (r.1 + r'.1, r'.2, e) := by
  have p : halves (RO := RO) (ct := ct) F dk (.inr (.derive s c)) T = lookup T (s, .inl (s, context ct s c)) >>= fun r =>
      (second ct s c).elim (pure (r.1 + F (κ.decaps (dk (σ.host (σ.back s))) c) (.inl (σ.back s, context ct s c)), r.2))
        fun t => (fun r' => (r.1 + r'.1, r'.2)) <$> lookup r.2 (t, .inl (σ.back s, context ct s c)) := by
    rw [← keeps_eq]
    refine congrArg (Prog.bind _) (funext fun r => ?_)
    simp only [spared, second]
    cases slotOf ct (σ.host (σ.back s)) c (some (σ.back s)) with
    | none => rfl
    | some t => simp only [Option.elim, ← keeps_eq]; rfl
  rw [under, mean_map, p, mean_lawWith_seq, lawWith_lookup, mean_map]
  refine mean_congr _ fun r _ => ?_
  cases second ct s c with
  | none => exact mean_lawWith_pure ..
  | some t => simp only [Option.elim, mean_lawWith_map, lawWith_lookup, mean_map]
theorem origin_step (y) (u : Halves κ σ X Y × E.σ) (u' : Origins κ σ X Y × E.σ) (h : Fits F ct dk u.1 u'.1 ∧ u.2 = u'.2) :
    Joint (fun u u' => Fits F ct dk u.1 u'.1 ∧ u.2 = u'.2) (under E.answer (halves (ct := ct) F dk) y u)
      (under E.answer (byOrigin F ct dk) y u') := by
  obtain ⟨T, e⟩ := u; obtain ⟨U, _⟩ := u'; obtain ⟨f, rfl⟩ := h
  dsimp only at f
  rcases y with y | s | ⟨s, c⟩ | ⟨j, c, x⟩
  · rw [halves_inl]
    simp only [under, byOrigin, lawWith_map, lawWith_call, PMF.map_comp]
    exact .map _ fun _ _ => ⟨f, rfl⟩
  · simp only [under, halves, exchange, byOrigin, serve_pure]
    exact (PMF.pure_map _ _).symm ▸ (PMF.pure_map _ _).symm ▸ .pure ⟨f, rfl⟩
  · intro G G' hG
    obtain ⟨f1, f2⟩ := f.2 s c
    have ne (t) : ((t, Sum.inl (σ.back s, context ct s c)) : Fin σ.n × Half κ σ X) ≠ (s, .inl (s, context ct s c)) :=
      fun q => σ.back_ne s (Prod.ext_iff.1 (Sum.inl.inj (Prod.ext_iff.1 q).2)).1
    rw [halves_derive]
    simp only [under, byOrigin, mean_map, lawWith_lookup]
    cases h1 : T (s, .inl (s, context ct s c)) with
    | some a =>
      rw [h1] at f1 f2
      rw [peek_some h1, peek_some f1, mean_pure, mean_pure]
      unfold other
      cases h2 : second ct s c with
      | none => exact hG _ _ _ ⟨f, rfl⟩
      | some t =>
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (f2 t h2)
        simp only [Option.elim, peek_some hb, mean_pure, hb, Option.getD]
        exact hG _ _ _ ⟨f, rfl⟩
    | none =>
      rw [h1] at f1 f2
      rw [peek_none h1, peek_none f1, mean_map, mean_map]
      cases h2 : second ct s c with
      | none =>
        let b := F (κ.decaps (dk (σ.host (σ.back s))) c) (.inl (σ.back s, context ct s c))
        rw [← mean_unif_equiv (Equiv.addRight b) fun a => G' _]
        refine mean_congr _ fun a _ => hG _ _ _ ⟨?_, rfl⟩
        have := f.fresh F dk (T' := update T (s, .inl (s, context ct s c)) (some a)) s c a (fun t x q => update_of_ne
          (fun w => (q s (Prod.ext_iff.1 w).2).1 rfl) ..) (update_self ..) (by rw [h2]; exact nofun)
        rwa [other, h2] at this
      | some t =>
        have hb : T (t, .inl (σ.back s, context ct s c)) = none := Option.not_isSome_iff_eq_none.1 (by rw [f2 t h2]; simp)
        simp only [Option.elim, peek_none ((update_of_ne (ne t) ..).trans hb), mean_map]
        rw [mean_comm]
        refine (mean_congr _ fun b _ => ?_).trans (mean_const ..)
        rw [← mean_unif_equiv (Equiv.addRight b) fun a => G' _]
        refine mean_congr _ fun a _ => hG _ _ _ ⟨?_, rfl⟩
        have := f.fresh F dk (T' := update (update T (s, .inl (s, context ct s c)) (some a))
          (t, .inl (σ.back s, context ct s c)) (some b)) s c a (fun t' x q => (update_of_ne
            (fun w => (q _ (Prod.ext_iff.1 w).2).2 rfl) ..).trans (update_of_ne (fun w => (q s (Prod.ext_iff.1 w).2).1 rfl) ..))
          ((update_of_ne (ne t).symm ..).trans (update_self ..)) (by rw [h2]; rintro _ ⟨⟩; rw [update_self]; rfl)
        rwa [other, h2, Option.elim, update_self] at this
  · rw [halves_half]
    simp only [under, byOrigin]
    cases slotOf ct j c none with
    | none => exact (PMF.pure_map _ _).symm ▸ .pure ⟨f, rfl⟩
    | some s =>
      simp only [Option.elim, lawWith_lookup, PMF.map_comp]
      refine .peek (f.1 s x) id (f := (·, e)) (g := (·, e)) fun v _ => ⟨⟨fun s' x' => ?_, fun s' c' => ?_⟩, rfl⟩
      · by_cases q : (s', x') = (s, x)
        · cases q; simp only [update_self]
        · dsimp only
          rw [update_of_ne fun w => q (by cases w; rfl), update_of_ne fun w => q (Sum.inr.inj w), f.1]
      · have off (t z) : update T (s, .inr x) (some v) (t, .inl z) = T (t, .inl z) :=
          update_of_ne (fun w => Sum.inl_ne_inr (Prod.ext_iff.1 w).2) ..
        simp only [other, off, update_of_ne Sum.inl_ne_inr]
        exact f.2 s' c'
variable [Fintype K] [Inhabited K] (D : Network κ σ O RO X Y)
theorem random_eq : E.law (aside (fun _ => unif Y) (toPrfOfSlots F D)) True = E.law (idealKeys F D) True := by
  rw [Env.law_true, Env.law_true]
  refine mean_congr _ fun e _ => ?_
  simp only [aside, toPrfOfSlots, idealKeys, serve_seq, serve_sample, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample,
    serve_via, mean_lawWith_serve]
  exact mean_congr _ fun w _ => wins_eq (origin_step F E _) _ ⟨⟨fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩, rfl⟩
theorem pairKeys : PairKeys := fun O K Y X RO _ _ _ _ κ σ E F D => by
  have h := real_le F D E
  rw [← stage_zero] at h
  have s1 (m) : stage F D E m ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have h' := toReal_le_add (s1 0) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal f0, ENNReal.toReal_natCast] at h'
  rw [Finset.sum_congr rfl fun m _ => cca_eq F D E m,
    Fin.sum_univ_eq_sum_range (fun m => (stage F D E m).toReal - (stage F D E (m + 1)).toReal), Finset.sum_range_sub', prfMany,
    Env.Pr, Env.Pr, Env.Pr, Env.Pr, random_eq, ← stage_last]
  linarith
end Common.Channels
