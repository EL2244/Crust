import GyreHelped.Proof.Blame.Lazy
/-! # Public blame: rounds 3 and 4 and the coordinator's takes under the kernel

Each of these steps tests a hidden key only when it tests a false value or opens a seed, and then decides that key. So each
is a mixture of refills, as `GyreHelped.Blame.mix_second` shows for round 2. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators

variable {N r : ℕ}

section Rows
variable {Γ : Setting N}

/-- Signer `i`'s hidden state after new sums are taken, with its binding and the sum of the digits kept. -/
theorem hidS_take_rows {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) (hd : t'.d = t.d)
    (hpub : t'.pub = t.pub) (hsg : ∀ k, (t'.sg k).dealt = (t.sg k).dealt) {i : Fin N} (hu : t'.under i = t.under i)
    (hdig : t'.took i .digits = t.took i .digits) (hnew : ∀ row, t'.took i row ≠ t.took i row → t.took i row = none) :
    HidS Γ (B.put a t') i ↔ HidS Γ B i ∧
      ∀ row M, t'.took i row = some M → t.took i row = none → M = sumTrue B t row (t.chalOf Γ i) := by
  have hch : t'.chalOf Γ i = t.chalOf Γ i := by simp only [Attempt.chalOf, hd, hu, hdig]
  have hsum : ∀ row c, sumTrue (B.put a t') t' row c = sumTrue B t row c := fun row c => by
    simp only [sumTrue, message, Batch.put, hsg, hpub]
  unfold HidS
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3a := h3 a t' (by rw [put_get ha, if_pos rfl])
    refine ⟨⟨h1, h2, fun a₀ t₀ h₀ row M hM => ?_⟩, fun row M hM _ => ?_⟩
    · by_cases e : a = a₀
      · subst e; rw [ha] at h₀; cases h₀
        have : t'.took i row = some M := by
          by_contra hne; have := hnew row (by rw [hM]; exact hne); rw [hM] at this; cases this
        rw [← hsum, ← hch]; exact h3a row M this
      · exact h3 a₀ t₀ (by rw [put_get ha, if_neg e]; exact h₀) row M hM
    · rw [← hsum, ← hch]; exact h3a row M hM
  · rintro ⟨⟨h1, h2, h3⟩, hN⟩
    refine ⟨h1, h2, fun a₀ t₀ h₀ row M hM => ?_⟩
    rw [put_get ha] at h₀
    by_cases e : a = a₀
    · subst e; rw [if_pos rfl] at h₀; cases h₀
      rw [hsum, hch]
      by_cases ht : t.took i row = none
      · exact hN row M hM ht
      · have : t'.took i row = t.took i row := by by_contra hne; exact ht (hnew row hne)
        rw [this] at hM; exact h3 a t ha row M hM
    · rw [if_neg e] at h₀; exact h3 a₀ t₀ h₀ row M hM
end Rows


section Third
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

/-- **Round 3 commutes with filling**, when the tests read the same under both keys and signer `i`'s key, if the step
reveals it or uses it on a false sum, is already in place. -/
theorem parties_third_fill (s : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b a : ℕ) (i : Fin N)
    (s₂ s₃ : Vec 6 Fq × Tag r)
    (hcase : ∀ B t β E₁ s₂' s₃', find s b a = some (B, t) → t.under i = some β → t.took i .digits = some E₁ →
      received B t .nonce i s₂ = some s₂' → received B t .rounding i s₃ = some s₃' → B.cert (some i) = none →
      t.took i .nonce = none →
      sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .nonce (t.chalOf Γ i) s₂'.1 =
        sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧
      sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .rounding (t.chalOf Γ i) s₃'.1 =
        sumTag B t i .rounding (t.chalOf Γ i) s₃'.1 ∧
      t.took i .rounding = none ∧
      (HidS Γ B i → FilledS B (K b) i ∨ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧
        s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧ s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧
        s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1))) :
    parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (fill Γ s K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (s, X) := by
  simp only [parties, fill_find]
  cases hf : find s b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some, fillA_under, fillA_took, received_fill]
    cases hu : t.under i with
    | none => rfl
    | some β =>
      cases hE : t.took i .digits with
      | none => rfl
      | some E₁ =>
        cases hr₂ : received B t .nonce i s₂ with
        | none => rfl
        | some s₂' =>
          cases hr₃ : received B t .rounding i s₃ with
          | none => rfl
          | some s₃' =>
            simp only [fillB_cert, chalOf_fill]
            by_cases hc : B.cert (some i) = none ∧ t.took i .nonce = none
            · obtain ⟨hchk2, hchk3, htr, hslot⟩ := hcase B t β E₁ s₂' s₃' hf hu hE hr₂ hr₃ hc.1 hc.2
              simp only [eq_true hc, if_true, hchk2, hchk3, trueEngine_accepts, and_true]
              have htook3 : ∀ row, ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).took i row ≠ t.took i row → t.took i row = none := fun row h => by
                simp only [take_took, true_and] at h
                split_ifs at h with h1 h2
                · subst h1; exact htr
                · subst h2; exact hc.2
                · exact absurd rfl h
              have hslot' : ∀ u : Attempt N r, u.sg = t.sg → u.pub = t.pub → u.d = t.d → u.under = t.under →
                  u.took = ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).took → u.got = t.got → u.started = t.started →
                  (s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1) →
                  (∀ j, (HidS Γ (B.put a u) j ↔ HidS Γ B j) ∨ FilledS (B.put a u) (K b) j) ∧
                  (HidC Γ (B.put a u) ↔ HidC Γ B) := fun u hsg hpub hd hu' htk' hgot hst hpass => by
                refine ⟨fun j => ?_, hidC_put ha hd hpub (fun _ => by rw [hsg]) hgot hst⟩
                by_cases e : j = i
                · subst e
                  have hT := hidS_take_rows (Γ := Γ) (t' := u) ha hd hpub (fun _ => by rw [hsg])
                    (by rw [hu']) (by rw [htk']; simp [take_took])
                    (fun row h => htook3 row (by rw [htk'] at h; exact h))
                  by_cases hH : HidS Γ B j
                  · rcases hslot hH with hfs | ⟨hM2, hM3, -, -⟩
                    · exact Or.inr (filledS_put hfs ha hsg hpub)
                    · refine Or.inl (hT.trans ⟨fun h => h.1, fun h => ⟨h, fun row M hM ht => ?_⟩⟩)
                      rw [htk'] at hM
                      simp only [take_took, true_and] at hM
                      split_ifs at hM with h1 h2
                      · subst h1; cases hM; exact hM3
                      · subst h2; cases hM; exact hM2
                      · rw [hM] at ht; cases ht
                  · exact Or.inl (hT.trans ⟨fun h => absurd h.1 hH, fun h => absurd h hH⟩)
                · refine Or.inl (hidS_put (t' := u) (j := j) ha hd hpub (fun _ => by rw [hsg]) (fun row => ?_) (by rw [hu']))
                  rw [htk']; simp only [take_took, e, false_and, ite_false]
              by_cases hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1
              · simp only [eq_true hp, if_true]
                by_cases hP : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E₁ s₂'.1 s₃'.1)
                · simp only [show ((fillA Γ B (K b) t).take i .nonce s₂'.1).take i .rounding s₃'.1 = fillA Γ B (K b) ((t.take i .nonce s₂'.1).take i .rounding s₃'.1)
                    from rfl, fillA_d]
                  simp only [show ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).d = t.d from rfl, eq_true hP, if_true]
                  rw [trueEngine_send, pure_bind', trueEngine_send, pure_bind', map_pure']
                  simp only [fillRes, fill_set, message_fillB]
                  rw [message_att (u := fillA Γ B (K b) ((t.take i .nonce s₂'.1).take i .rounding s₃'.1)) (u' := (t.take i .nonce s₂'.1).take i .rounding s₃'.1) (fun k => fillA_dealt k)]
                  obtain ⟨hs, hcC⟩ := hslot' (((t.take i .nonce s₂'.1).take i .rounding s₃'.1).send i .mask (message B ((t.take i .nonce s₂'.1).take i .rounding s₃'.1) i .mask (t.chalOf Γ i))) rfl rfl rfl rfl rfl rfl rfl hp
                  rw [fillB_put' (K b) hs (Or.inl hcC)]
                  rfl
                · simp only [show ((fillA Γ B (K b) t).take i .nonce s₂'.1).take i .rounding s₃'.1 = fillA Γ B (K b) ((t.take i .nonce s₂'.1).take i .rounding s₃'.1)
                    from rfl, fillA_d]
                  simp only [show ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).d = t.d from rfl, eq_false hP, if_false, map_pure', fillRes, fill_set]
                  obtain ⟨hs, hcC⟩ := hslot' ((t.take i .nonce s₂'.1).take i .rounding s₃'.1) rfl rfl rfl rfl rfl rfl rfl hp
                  rw [fillB_put' (K b) hs (Or.inl hcC)]
              · simp only [eq_false hp, if_false, map_pure', fillRes]
                rw [drop_fill s K b B i _ (fun h => ?_)]
                rcases hslot h with h' | ⟨-, -, h2, h3⟩
                · exact h'
                · exact absurd ⟨h2, h3⟩ hp
            · simp only [eq_false hc, if_false]; rfl
end Third

section ThirdMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- In round 3, a signer that takes a false sum or opens its seed is no longer hidden. -/
theorem third_decides (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) {B : Batch N r}
    {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {E₁ : Vec 6 Fq}
    (hE : t.took i .digits = some E₁) {s₂' s₃' : Vec 6 Fq × Tag r} (hr₂ : received B t .nonce i s₂ = some s₂')
    (hr₃ : received B t .rounding i s₃ = some s₃') (hc : B.cert (some i) = none ∧ t.took i .nonce = none)
    (htr : t.took i .rounding = none)
    (hnot : ¬ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
      s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1)) :
    Leaves (fun v => v.2.1.length = s.length ∧ ∀ B', v.2.1[b]? = some B' → ¬ HidS Γ B' i)
      (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hbl : b < s.length := (List.getElem?_eq_some_iff.1 hb).1
  simp only [parties, hf, hu, hE, hr₂, hr₃, eq_true hc, if_true, trueEngine_accepts, and_true]
  have hnew : ∀ (u : Attempt N r), u.d = t.d → u.pub = t.pub → u.sg = t.sg → u.under = t.under →
      u.took = ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).took →
      s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 → s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1 →
      ¬ HidS Γ (B.put a u) i := fun u hd hpub hsg hu' htk' h2 h3 hH => by
    have hT := (hidS_take_rows (Γ := Γ) (t' := u) ha hd hpub (fun _ => by rw [hsg]) (by rw [hu'])
      (by rw [htk']; simp [take_took]) (fun row h => by
        rw [htk'] at h; simp only [take_took, true_and] at h
        split_ifs at h with h1 h2
        · subst h1; exact htr
        · subst h2; exact hc.2
        · exact absurd rfl h)).1 hH
    apply hnot
    refine ⟨hT.2 .nonce s₂'.1 (by rw [htk']; simp [take_took]) hc.2,
      hT.2 .rounding s₃'.1 (by rw [htk']; simp [take_took]) htr, h2, h3⟩
  by_cases hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1
  · simp only [eq_true hp, if_true]
    split
    · rw [trueEngine_send, pure_bind']
      refine ⟨List.length_set .., fun B' hB' => ?_⟩
      rw [List.getElem?_set_self hbl] at hB'; cases hB'
      exact hnew _ rfl rfl rfl rfl rfl hp.1 hp.2
    · refine ⟨List.length_set .., fun B' hB' => ?_⟩
      rw [List.getElem?_set_self hbl] at hB'; cases hB'
      exact hnew _ rfl rfl rfl rfl rfl hp.1 hp.2
  · simp only [eq_false hp, if_false]
    refine ⟨List.length_set .., fun B' hB' => ?_⟩
    simp only [drop, List.getElem?_set_self hbl, Option.some.injEq] at hB'
    subst hB'
    exact not_hidS_cert _

/-- **Round 3 is a mixture of refills.** -/
theorem mix_third (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₂ s₃ : Vec 6 Fq × Tag r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) s)) := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hR₀ : Real Γ sh st₀ := hz _
  rw [hk]
  set host := fun s => parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) s
  have hlen : Leaves (fun v => v.2.1.length = st₀.length) (host (st₀, z.2)) :=
    parties_length Γ up _ (.third b a i s₂ s₃) rfl (st₀, z.2)
  have htr : ∀ B t, find st₀ b a = some (B, t) → t.took i .nonce = none → t.took i .rounding = none := fun B t hf hn => by
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hR₀ b B hb).att t (List.mem_of_getElem? ha)
    cases e : t.took i .rounding with
    | none => rfl
    | some _ => have := (hA.tookOrder i .rounding (by simp [e])).2 (by decide); simp [hn] at this
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  have full : (∀ B t β E₁ s₂' s₃', find st₀ b a = some (B, t) → t.under i = some β → t.took i .digits = some E₁ →
      received B t .nonce i s₂ = some s₂' → received B t .rounding i s₃ = some s₃' → B.cert (some i) = none →
      t.took i .nonce = none →
      ¬ HidS Γ B i ∨ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = tagTrue B t .nonce (t.chalOf Γ i) i ∧ s₃'.2 = tagTrue B t .rounding (t.chalOf Γ i) i)) →
      ((kern Γ (st₀, z.2)).bind (fun s => law (host s))).bind (refill Γ) =
        (kern Γ (st₀, z.2)).bind (fun s => law (host s)) := fun hfull => by
    refine mix_of_commute Γ host (st₀, z.2) (fun K => ?_) hlen
    refine parties_third_fill Γ sh up A st₀ z.2 K b a i s₂ s₃ fun B t β E₁ s₂' s₃' hf hu hE hr₂ hr₃ hc hn => ?_
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hR₀ b B hb).att t (List.mem_of_getElem? ha)
    rcases hfull B t β E₁ s₂' s₃' hf hu hE hr₂ hr₃ hc hn with hH | ⟨hM2, hM3, hT2, hT3⟩
    · exact ⟨sumTag_fill (fun h => absurd h hH) (List.mem_of_getElem? ha) _ _ _,
        sumTag_fill (fun h => absurd h hH) (List.mem_of_getElem? ha) _ _ _, htr B t hf hn, fun h => absurd h hH⟩
    · have hiS : i ∈ B.S := (mem_sdiff.1 (hA.under i (by simp [hu])).1).1
      have e2 : ∀ (row : Row) (M : Vec 6 Fq), M = sumTrue B t row (t.chalOf Γ i) →
          sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i row (t.chalOf Γ i) M = sumTag B t i row (t.chalOf Γ i) M :=
        fun row M hM => by
          rw [hM, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf) hiS,
            sumTrue_fill, sumTag_true_of_real Γ sh hR₀ hf hiS]
          simp only [tagTrue, message_fill, fillB_S]
      refine ⟨e2 _ _ hM2, e2 _ _ hM3, htr B t hf hn, fun _ => Or.inr ⟨hM2, hM3, ?_, ?_⟩⟩
      · rw [hM2, sumTag_true_of_real Γ sh hR₀ hf hiS]; exact hT2
      · rw [hM3, sumTag_true_of_real Γ sh hR₀ hf hiS]; exact hT3
  by_cases hact : ∃ B t β E₁ s₂' s₃', find st₀ b a = some (B, t) ∧ t.under i = some β ∧ t.took i .digits = some E₁ ∧
      received B t .nonce i s₂ = some s₂' ∧ received B t .rounding i s₃ = some s₃' ∧ B.cert (some i) = none ∧
      t.took i .nonce = none ∧ HidS Γ B i ∧
      ¬ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = tagTrue B t .nonce (t.chalOf Γ i) i ∧ s₃'.2 = tagTrue B t .rounding (t.chalOf Γ i) i)
  · obtain ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, hr₂, hr₃, hc, hn, hH, hD⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    have hiS : i ∈ B.S := (mem_sdiff.1 hH.1).1
    refine mix_of_slotS Γ host (st₀, z.2) ⟨b, hbl⟩ i (fun Kf Kf' hag => ?_) (fun Kf => ?_)
    · show host (fill Γ st₀ (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ st₀ (extK Kf), z.2)
      rw [← fill_fill Γ st₀ (extK Kf) (extK Kf')]
      refine parties_third_fill Γ sh up A (fill Γ st₀ (extK Kf)) z.2 (extK Kf') b a i s₂ s₃
        fun B' t' _ _ _ _ hf' _ _ _ _ _ _ => ?_
      rw [hfd B t _ hf] at hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      have hagree : (extK Kf' b).1 i = (extK Kf b).1 i := by simp [extK, hbl, hag]
      have hfs : HidS Γ (fillB Γ B (extK Kf b)) i → FilledS (fillB Γ B (extK Kf b)) (extK Kf' b) i :=
        fun h => filledS_fillB hagree ((hidS_fill i).1 h)
      have hmem : fillA Γ B (extK Kf b) t ∈ (fillB Γ B (extK Kf b)).attempts := mem_fillB.2 ⟨t, List.mem_of_getElem? ha, rfl⟩
      exact ⟨sumTag_fill hfs hmem _ _ _, sumTag_fill hfs hmem _ _ _, htr B t hf hn, fun h => Or.inl (hfs h)⟩
    · have hnot : ¬ (s₂'.1 = sumTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .nonce (t.chalOf Γ i) ∧
          s₃'.1 = sumTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .rounding (t.chalOf Γ i) ∧
          s₂'.2 = sumTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) i .nonce (t.chalOf Γ i) s₂'.1 ∧
          s₃'.2 = sumTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) i .rounding (t.chalOf Γ i) s₃'.1) := by
        rintro ⟨h1, h2, h3, h4⟩
        rw [sumTrue_fill] at h1 h2
        apply hD
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [h3, h1, ← sumTrue_fill (Γ := Γ) (K := extK Kf b) (t := t),
            sumTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf) hiS]
          simp only [tagTrue, message_fill, fillB_S]
        · rw [h4, h2, ← sumTrue_fill (Γ := Γ) (K := extK Kf b) (t := t),
            sumTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf) hiS]
          simp only [tagTrue, message_fill, fillB_S]
      have hL := third_decides Γ sh up A (fill Γ st₀ (extK Kf)) z.2 b a i s₂ s₃ (s₂' := s₂') (s₃' := s₃')
        (hfd B t _ hf) (show (fillA Γ B (extK Kf b) t).under i = some β from hu)
        (show (fillA Γ B (extK Kf b) t).took i .digits = some E₁ from hE) (by rw [received_fill]; exact hr₂)
        (by rw [received_fill]; exact hr₃) ⟨hc, hn⟩ (htr B t hf hn) hnot
      exact leaves_mono'' hL fun v ⟨h1, h2⟩ => ⟨by rw [h1, fill_length], h2⟩
  · refine full fun B t β E₁ s₂' s₃' hf hu hE hr₂ hr₃ hc hn => ?_
    by_cases hH : HidS Γ B i
    · right
      by_contra hD
      exact hact ⟨B, t, β, E₁, s₂', s₃', hf, hu, hE, hr₂, hr₃, hc, hn, hH, hD⟩
    · exact Or.inl hH
end ThirdMix

section Fourth
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

theorem viewOf_fill {B : Batch N r} {K : BKeys N r} (t : Attempt N r) (i : Fin N) :
    (fillA Γ B K t).viewOf Γ i = t.viewOf Γ i := rfl

/-- **Round 4 commutes with filling**, as round 2 does. -/
theorem parties_fourth_fill (s : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b a : ℕ) (i : Fin N)
    (s₄ : Vec 6 Fq × Tag r)
    (hcase : ∀ B t β m₀ v s₄', find s b a = some (B, t) → t.under i = some β → t.sent i .mask = some m₀ →
      t.viewOf Γ i = some v → received B t .mask i s₄ = some s₄' → B.cert (some i) = none → t.took i .mask = none →
      sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .mask 0 s₄'.1 = sumTag B t i .mask 0 s₄'.1 ∧
      (HidS Γ B i → FilledS B (K b) i ∨ (s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = sumTag B t i .mask 0 s₄'.1))) :
    parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) (fill Γ s K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) (s, X) := by
  simp only [parties, fill_find]
  cases hf : find s b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some, fillA_under, fillA_sent, viewOf_fill, received_fill]
    cases hu : t.under i with
    | none => rfl
    | some β =>
      cases hm : t.sent i .mask with
      | none => rfl
      | some m₀ =>
        cases hv : t.viewOf Γ i with
        | none => rfl
        | some v =>
          cases hr : received B t .mask i s₄ with
          | none => rfl
          | some s₄' =>
            simp only [fillB_cert, fillA_took, chalOf_fill]
            by_cases hc : B.cert (some i) = none ∧ t.took i .mask = none
            · obtain ⟨hchk, hslot⟩ := hcase B t β m₀ v s₄' hf hu hm hv hr hc.1 hc.2
              simp only [eq_true hc, if_true, hchk, trueEngine_accepts, and_true]
              by_cases hp : s₄'.2 = sumTag B t i .mask 0 s₄'.1
              · simp only [eq_true hp, if_true, map_pure', fillRes, fill_set]
                have hs : ∀ j, (HidS Γ (B.put a (t.take i .mask s₄'.1)) j ↔ HidS Γ B j) ∨
                    FilledS (B.put a (t.take i .mask s₄'.1)) (K b) j := fun j => by
                  by_cases e : i = j
                  · subst e
                    have hT := hidS_take_rows (Γ := Γ) (i := i) (t' := t.take i .mask s₄'.1) ha rfl rfl (fun _ => rfl) rfl
                      (by simp [take_took]) (fun row h => by
                        simp only [take_took, true_and] at h
                        split_ifs at h with h1
                        · subst h1; exact hc.2
                        · exact absurd rfl h)
                    by_cases hH : HidS Γ B i
                    · rcases hslot hH with hfs | ⟨hM, -⟩
                      · exact Or.inr (filledS_put hfs ha rfl rfl)
                      · refine Or.inl (hT.trans ⟨fun h => h.1, fun h => ⟨h, fun row M hM' ht => ?_⟩⟩)
                        simp only [take_took, true_and] at hM'
                        split_ifs at hM' with h1
                        · subst h1; cases hM'; rw [hM]; rfl
                        · rw [hM'] at ht; cases ht
                    · exact Or.inl (hT.trans ⟨fun h => absurd h.1 hH, fun h => absurd h hH⟩)
                  · refine Or.inl (hidS_put (t' := t.take i .mask s₄'.1) (j := j) ha rfl rfl (fun _ => rfl) (fun row => ?_) rfl)
                    simp only [take_took, Ne.symm e, false_and, ite_false]
                have hcC := hidC_put (Γ := Γ) (t' := t.take i .mask s₄'.1) ha rfl rfl (fun _ => rfl) rfl rfl
                rw [fillB_put' (K b) hs (Or.inl hcC)]
                rfl
              · simp only [eq_false hp, if_false, map_pure', fillRes]
                rw [drop_fill s K b B i _ (fun h => ?_)]
                rcases hslot h with h' | ⟨-, h'⟩
                · exact h'
                · exact absurd h' hp
            · simp only [eq_false hc, if_false]; rfl
end Fourth

section FourthMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem fourth_decides (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₄ : Vec 6 Fq × Tag r) {B : Batch N r}
    {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {m₀ : Msg N r}
    (hm : t.sent i .mask = some m₀) {v : Gyre.Online.View} (hv : t.viewOf Γ i = some v) {s₄' : Vec 6 Fq × Tag r}
    (hr : received B t .mask i s₄ = some s₄') (hc : B.cert (some i) = none ∧ t.took i .mask = none)
    (hnot : ¬ (s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = sumTag B t i .mask 0 s₄'.1)) :
    Leaves (fun v => v.2.1.length = s.length ∧ ∀ B', v.2.1[b]? = some B' → ¬ HidS Γ B' i)
      (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hbl : b < s.length := (List.getElem?_eq_some_iff.1 hb).1
  simp only [parties, hf, hu, hm, hv, hr, eq_true hc, if_true, trueEngine_accepts, and_true]
  by_cases hp : s₄'.2 = sumTag B t i .mask 0 s₄'.1
  · simp only [eq_true hp, if_true]
    refine ⟨List.length_set .., fun B' hB' hH => ?_⟩
    rw [List.getElem?_set_self hbl] at hB'; cases hB'
    have hT := (hidS_take_rows (Γ := Γ) (i := i) (t' := t.take i .mask s₄'.1) ha rfl rfl (fun _ => rfl) rfl
      (by simp [take_took]) (fun row h => by
        simp only [take_took, true_and] at h
        split_ifs at h with h1
        · subst h1; exact hc.2
        · exact absurd rfl h)).1 hH
    have := hT.2 .mask s₄'.1 (by simp [take_took]) hc.2
    exact hnot ⟨by rw [this]; rfl, hp⟩
  · simp only [eq_false hp, if_false]
    refine ⟨List.length_set .., fun B' hB' => ?_⟩
    simp only [drop, List.getElem?_set_self hbl, Option.some.injEq] at hB'
    subst hB'
    exact not_hidS_cert _

/-- **Round 4 is a mixture of refills.** -/
theorem mix_fourth (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₄ : Vec 6 Fq × Tag r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) s)) := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hR₀ : Real Γ sh st₀ := hz _
  rw [hk]
  set host := fun s => parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) s
  have hlen : Leaves (fun v => v.2.1.length = st₀.length) (host (st₀, z.2)) :=
    parties_length Γ up _ (.fourth b a i s₄) rfl (st₀, z.2)
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  have full : (∀ B t β m₀ v s₄', find st₀ b a = some (B, t) → t.under i = some β → t.sent i .mask = some m₀ →
      t.viewOf Γ i = some v → received B t .mask i s₄ = some s₄' → B.cert (some i) = none → t.took i .mask = none →
      ¬ HidS Γ B i ∨ (s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = tagTrue B t .mask 0 i)) →
      ((kern Γ (st₀, z.2)).bind (fun s => law (host s))).bind (refill Γ) =
        (kern Γ (st₀, z.2)).bind (fun s => law (host s)) := fun hfull => by
    refine mix_of_commute Γ host (st₀, z.2) (fun K => ?_) hlen
    refine parties_fourth_fill Γ sh up A st₀ z.2 K b a i s₄ fun B t β m₀ v s₄' hf hu hm hv hr hc hn => ?_
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hR₀ b B hb).att t (List.mem_of_getElem? ha)
    rcases hfull B t β m₀ v s₄' hf hu hm hv hr hc hn with hH | ⟨hM, hT⟩
    · exact ⟨sumTag_fill (fun h => absurd h hH) (List.mem_of_getElem? ha) _ _ _, fun h => absurd h hH⟩
    · have hiS : i ∈ B.S := (mem_sdiff.1 (hA.under i (by simp [hu])).1).1
      refine ⟨?_, fun _ => Or.inr ⟨hM, ?_⟩⟩
      · rw [hM, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf) hiS,
          sumTrue_fill, sumTag_true_of_real Γ sh hR₀ hf hiS]
        simp only [tagTrue, message_fill, fillB_S]
      · rw [hM, sumTag_true_of_real Γ sh hR₀ hf hiS]; exact hT
  by_cases hact : ∃ B t β m₀ v s₄', find st₀ b a = some (B, t) ∧ t.under i = some β ∧ t.sent i .mask = some m₀ ∧
      t.viewOf Γ i = some v ∧ received B t .mask i s₄ = some s₄' ∧ B.cert (some i) = none ∧ t.took i .mask = none ∧
      HidS Γ B i ∧ ¬ (s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = tagTrue B t .mask 0 i)
  · obtain ⟨B, t, β, m₀, v, s₄', hf, hu, hm, hv, hr, hc, hn, hH, hD⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    have hiS : i ∈ B.S := (mem_sdiff.1 hH.1).1
    refine mix_of_slotS Γ host (st₀, z.2) ⟨b, hbl⟩ i (fun Kf Kf' hag => ?_) (fun Kf => ?_)
    · show host (fill Γ st₀ (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ st₀ (extK Kf), z.2)
      rw [← fill_fill Γ st₀ (extK Kf) (extK Kf')]
      refine parties_fourth_fill Γ sh up A (fill Γ st₀ (extK Kf)) z.2 (extK Kf') b a i s₄
        fun B' t' _ _ _ _ hf' _ _ _ _ _ _ => ?_
      rw [hfd B t _ hf] at hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      have hagree : (extK Kf' b).1 i = (extK Kf b).1 i := by simp [extK, hbl, hag]
      have hfs : HidS Γ (fillB Γ B (extK Kf b)) i → FilledS (fillB Γ B (extK Kf b)) (extK Kf' b) i :=
        fun h => filledS_fillB hagree ((hidS_fill i).1 h)
      have hmem : fillA Γ B (extK Kf b) t ∈ (fillB Γ B (extK Kf b)).attempts := mem_fillB.2 ⟨t, List.mem_of_getElem? ha, rfl⟩
      exact ⟨sumTag_fill hfs hmem _ _ _, fun h => Or.inl (hfs h)⟩
    · have hnot : ¬ (s₄'.1 = sumTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .mask 0 ∧
          s₄'.2 = sumTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) i .mask 0 s₄'.1) := by
        rintro ⟨h1, h2⟩
        rw [sumTrue_fill] at h1
        apply hD
        refine ⟨h1, ?_⟩
        rw [h2, h1, ← sumTrue_fill (Γ := Γ) (K := extK Kf b) (t := t),
          sumTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf) hiS]
        simp only [tagTrue, message_fill, fillB_S]
      have hL := fourth_decides Γ sh up A (fill Γ st₀ (extK Kf)) z.2 b a i s₄ (s₄' := s₄')
        (hfd B t _ hf) (show (fillA Γ B (extK Kf b) t).under i = some β from hu)
        (show (fillA Γ B (extK Kf b) t).sent i .mask = some m₀ from hm)
        (show (fillA Γ B (extK Kf b) t).viewOf Γ i = some v from hv) (by rw [received_fill]; exact hr)
        ⟨hc, hn⟩ hnot
      exact leaves_mono'' hL fun v ⟨h1, h2⟩ => ⟨by rw [h1, fill_length], h2⟩
  · refine full fun B t β m₀ v s₄' hf hu hm hv hr hc hn => ?_
    by_cases hH : HidS Γ B i
    · right
      by_contra hD
      exact hact ⟨B, t, β, m₀, v, s₄', hf, hu, hm, hv, hr, hc, hn, hH, hD⟩
    · exact Or.inl hH
end FourthMix

section CoordSlots
variable {Γ : Setting N}

/-- The message is true on its share and on the tags of `S`. -/
def TrueM (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (m : Msg N r) : Prop :=
  m.1 = (message B t j row c).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row c).2.1 i

theorem message_chal {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} {c c' : Fin 256 → ℤ}
    (h : row = .nonce → c = c') : message B t j row c = message B t j row c' := by
  by_cases e : row = .nonce
  · rw [h e]
  · rw [message_ne_nonce B t j e c, message_ne_nonce B t j e c']

/-- Taking one more message keeps the coordinator hidden exactly when the message is true, if the challenge of the start
stays for the nonce row. -/
theorem hidC_got {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) {j : Fin N} {row : Row}
    {m : Msg N r} (hg0 : t.got j row = none)
    (hstab : ∀ j' m', ({ t with got := update t.got j (update (t.got j) row (some m)) } : Attempt N r).got j' .nonce =
      some m' → ({ t with got := update t.got j (update (t.got j) row (some m)) } : Attempt N r).chal0 Γ B.S =
        t.chal0 Γ B.S) :
    HidC Γ (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }) ↔
      HidC Γ B ∧ TrueM B t j row (t.chal0 Γ B.S) m := by
  set t' : Attempt N r := { t with got := update t.got j (update (t.got j) row (some m)) }
  have hgot : ∀ j' row' m', t'.got j' row' = some m' ↔ (t.got j' row' = some m' ∨ (j' = j ∧ row' = row ∧ m' = m)) := by
    intro j' row' m'
    by_cases e : j' = j
    · subst e
      by_cases er : row' = row
      · subst er; simp [t', hg0, eq_comm]
      · simp [t', er]
    · simp [t', update_of_ne e, e]
  have hmsg : ∀ j' row' c, message (B.put a t') t' j' row' c = message B t j' row' c := fun _ _ _ => rfl
  have hc : ∀ j' row' m', t'.got j' row' = some m' →
      message B t j' row' (t'.chal0 Γ B.S) = message B t j' row' (t.chal0 Γ B.S) :=
    fun j' row' m' h => message_chal fun e => by subst e; exact hstab j' m' h
  unfold HidC
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun a₀ t₀ h₀ j' row' m' hm => ?_⟩, ?_⟩
    · by_cases e : a = a₀
      · subst e; rw [ha] at h₀; cases h₀
        have h' := h3 a t' (by rw [put_get ha, if_pos rfl]) j' row' m' ((hgot j' row' m').2 (Or.inl hm))
        simp only [show (B.put a t').S = B.S from rfl, hmsg] at h'
        rw [hc j' row' m' ((hgot j' row' m').2 (Or.inl hm))] at h'
        exact h'
      · exact h3 a₀ t₀ (by rw [put_get ha, if_neg e]; exact h₀) j' row' m' hm
    · have h' := h3 a t' (by rw [put_get ha, if_pos rfl]) j row m ((hgot j row m).2 (Or.inr ⟨rfl, rfl, rfl⟩))
      simp only [show (B.put a t').S = B.S from rfl, hmsg] at h'
      rw [hc j row m ((hgot j row m).2 (Or.inr ⟨rfl, rfl, rfl⟩))] at h'
      exact h'
  · rintro ⟨⟨h1, h2, h3⟩, hT⟩
    refine ⟨h1, h2, fun a₀ t₀ h₀ j' row' m' hm => ?_⟩
    rw [put_get ha] at h₀
    by_cases e : a = a₀
    · subst e; rw [if_pos rfl] at h₀; cases h₀
      simp only [show (B.put a t').S = B.S from rfl, hmsg]
      rw [hc j' row' m' hm]
      rcases (hgot j' row' m').1 hm with hm' | ⟨rfl, rfl, rfl⟩
      · exact h3 a t ha j' row' m' hm'
      · exact hT
    · rw [if_neg e] at h₀; exact h3 a₀ t₀ h₀ j' row' m' hm

theorem hidS_cert_coord {B : Batch N r} {i : Fin N} (x : Stmt N r) :
    HidS Γ { B with cert := update B.cert none (some x) } i ↔ HidS Γ B i := by
  unfold HidS; simp only [update_of_ne (show (some i : Party N) ≠ none by simp)]; rfl

theorem not_hidC_cert {B : Batch N r} (x : Stmt N r) : ¬ HidC Γ { B with cert := update B.cert none (some x) } := by
  unfold HidC; simp

theorem filledC_put {B : Batch N r} {K : BKeys N r} (hf : FilledC B K) {a : ℕ} {t t' : Attempt N r}
    (ha : B.attempts[a]? = some t) (hco : t'.co = t.co) (hsg : t'.sg = t.sg) (hpub : t'.pub = t.pub) :
    FilledC (B.put a t') K := by
  refine ⟨hf.1, fun u hu => ?_⟩
  simp only [Batch.put] at hu
  rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact hf.2 u hu
  · have := hf.2 t (List.mem_of_getElem? ha)
    have e1 : coOf (B.put a u) u K.2 = coOf B t K.2 := by unfold coOf; rw [hpub, hsg, hco]; rfl
    rw [hco, e1]; exact this
end CoordSlots

section Deliver
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

theorem filledC_cert {B : Batch N r} {K : BKeys N r} (hf : FilledC B K) (x : Stmt N r) :
    FilledC { B with cert := update B.cert none (some x) } K := hf

/-- **The coordinator's take commutes with filling**, as round 2 does for a signer. -/
theorem parties_deliver_fill (s : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b a : ℕ) (row : Row) (j : Fin N)
    (m : Msg N r)
    (hcase : ∀ B t m', find s b a = some (B, t) →
      (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
        else none) = some m' →
      B.honest = true → B.cert none = none → j ∈ B.S → t.Due Γ B.S row → t.got j row = none →
      shareTag (fillB Γ B (K b)) (fillA Γ B (K b) t) j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1 =
        shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1 ∧
      (∀ j' m'', ({ t with got := update t.got j (update (t.got j) row (some m')) } : Attempt N r).got j' .nonce = some m'' →
        ({ t with got := update t.got j (update (t.got j) row (some m')) } : Attempt N r).chal0 Γ B.S = t.chal0 Γ B.S) ∧
      (HidC Γ B → FilledC B (K b) ∨ (TrueM B t j row (t.chal0 Γ B.S) m' ∧
        m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1))) :
    parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (fill Γ s K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (s, X) := by
  simp only [parties, fill_find]
  cases hf : find s b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some]
    have hscr : (if j ∈ Γ.C then some m else if rowChal row ((fillA Γ B (K b) t).chalOf Γ j) =
        rowChal row ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S) then (fillA Γ B (K b) t).sent j row else none) =
        (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
          else none) := rfl
    rw [hscr]
    split
    · rename_i m' hm'
      by_cases hc : B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none
      · have hc' : (fillB Γ B (K b)).honest = true ∧ (fillB Γ B (K b)).cert none = none ∧ j ∈ (fillB Γ B (K b)).S ∧
            (fillA Γ B (K b) t).Due Γ (fillB Γ B (K b)).S row ∧ (fillA Γ B (K b) t).got j row = none := hc
        rw [if_pos hc', if_pos hc]
        obtain ⟨hchk, hstab, hslot⟩ := hcase B t m' hf hm' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
        by_cases hp : m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1
        · have hp' : m'.2.2 = shareTag (fillB Γ B (K b)) (fillA Γ B (K b) t) j row
              (rowChal row ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S)) m'.1 m'.2.1 := by
            rw [show (fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S = t.chal0 Γ B.S from rfl, hchk]; exact hp
          rw [if_pos hp', if_pos hp, map_pure']
          simp only [fillRes, fill_set]
          have hs : ∀ i, (HidS Γ (B.put a { t with got := update t.got j (update (t.got j) row (some m')) }) i ↔
              HidS Γ B i) ∨ FilledS (B.put a { t with got := update t.got j (update (t.got j) row (some m')) }) (K b) i :=
            fun i => Or.inl (hidS_put (t' := { t with got := update t.got j (update (t.got j) row (some m')) }) (j := i)
              ha rfl rfl (fun _ => rfl) (fun _ => rfl) rfl)
          have hT := hidC_got (Γ := Γ) (m := m') ha hc.2.2.2.2 hstab
          have hcC : (HidC Γ (B.put a { t with got := update t.got j (update (t.got j) row (some m')) }) ↔ HidC Γ B) ∨
              FilledC (B.put a { t with got := update t.got j (update (t.got j) row (some m')) }) (K b) := by
            by_cases hH : HidC Γ B
            · rcases hslot hH with hfc | ⟨hTr, -⟩
              · exact Or.inr (filledC_put hfc ha rfl rfl rfl)
              · exact Or.inl (hT.trans ⟨fun h => h.1, fun h => ⟨h, hTr⟩⟩)
            · exact Or.inl (hT.trans ⟨fun h => absurd h.1 hH, fun h => absurd h hH⟩)
          rw [fillB_put' (K b) hs hcC]
          rfl
        · have hp' : ¬ m'.2.2 = shareTag (fillB Γ B (K b)) (fillA Γ B (K b) t) j row
              (rowChal row ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S)) m'.1 m'.2.1 := by
            rw [show (fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S = t.chal0 Γ B.S from rfl, hchk]; exact hp
          rw [if_neg hp', if_neg hp, map_pure']
          simp only [fillRes, fill_set]
          have hco : (fillB Γ B (K b)).co = B.co ∧
              (fillB Γ B (K b)).attempts.map (·.co) = B.attempts.map (·.co) := by
            by_cases hH : HidC Γ B
            · rcases hslot hH with hfc | ⟨-, h'⟩
              · refine ⟨by rw [fillB_co_pos hH]; exact hfc.1.symm, ?_⟩
                rw [fillB_attempts, List.map_map]
                exact List.map_congr_left fun u hu => by
                  simp only [Function.comp, fillA_co_pos hH]; exact (hfc.2 u hu).symm
              · exact absurd h' hp
            · refine ⟨fillB_co_neg hH, ?_⟩
              rw [fillB_attempts, List.map_map]
              exact List.map_congr_left fun u _ => by simp only [Function.comp, fillA_co_neg hH]
          rw [hco.1, hco.2]
          congr 3
          rw [fillB_update' (B := B) (B' := { B with cert := update B.cert none (some (.share b a row
            (rowChal row (t.chal0 Γ B.S)) j m')) }) (K b) rfl rfl rfl rfl (fun i => Or.inl (hidS_cert_coord _)) ?_]
          · rw [hco.1]; rfl
          · by_cases hH : HidC Γ B
            · rcases hslot hH with hfc | ⟨-, h'⟩
              · exact Or.inr (filledC_cert hfc _)
              · exact absurd h' hp
            · exact Or.inl ⟨fun h => absurd h (not_hidC_cert _), fun h => absurd h hH⟩
      · have hc' : ¬ ((fillB Γ B (K b)).honest = true ∧ (fillB Γ B (K b)).cert none = none ∧ j ∈ (fillB Γ B (K b)).S ∧
            (fillA Γ B (K b) t).Due Γ (fillB Γ B (K b)).S row ∧ (fillA Γ B (K b) t).got j row = none) := hc
        rw [if_neg hc', if_neg hc]; rfl
    · rfl
end Deliver

section DeliverMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

/-- On a run's state, taking a due message keeps the challenge of the start for the nonce row. -/
theorem stab_of_real {st : State N r} (hR : Real Γ sh st) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find st b a = some (B, t)) (hh : B.honest = true) {j : Fin N} (hj : j ∈ B.S) {row : Row}
    (hdue : t.Due Γ B.S row) (hg0 : t.got j row = none) (m : Msg N r) :
    ∀ j' m'', ({ t with got := update t.got j (update (t.got j) row (some m)) } : Attempt N r).got j' .nonce = some m'' →
      ({ t with got := update t.got j (update (t.got j) row (some m)) } : Attempt N r).chal0 Γ B.S = t.chal0 Γ B.S := by
  intro j' m'' hm
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
  -- the sum of the digits exists already
  have hsd : (t.sum B.S .digits).isSome := by
    by_cases e : j' = j ∧ row = .nonce
    · obtain ⟨rfl, rfl⟩ := e; exact hdue
    · have : t.got j' .nonce = some m'' := by
        by_cases e1 : j' = j
        · subst e1
          have er : row ≠ .nonce := fun h => e ⟨rfl, h⟩
          simpa [update_of_ne (Ne.symm er)] using hm
        · simpa [update_of_ne e1] using hm
      exact (hA.got hh j' .nonce (by simp [this])).2
  have hrow : row ≠ .digits := by
    rintro rfl
    have := sum_isSome.1 hsd j hj; simp [hg0] at this
  have hs : ({ t with got := update t.got j (update (t.got j) row (some m)) } : Attempt N r).sum B.S .digits =
      t.sum B.S .digits := by
    unfold Attempt.sum
    have : ∀ k, update t.got j (update (t.got j) row (some m)) k .digits = t.got k .digits := fun k => by
      by_cases e : k = j
      · subst e; simp [Ne.symm hrow]
      · simp [update_of_ne e]
    simp only [this]
  simp only [Attempt.chal0, hs]

theorem deliver_decides (s : State N r) (X : Hidden) (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r) {B : Batch N r}
    {t : Attempt N r} (hf : find s b a = some (B, t)) {m' : Msg N r}
    (hm' : (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
      else none) = some m')
    (hc : B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none)
    (hstab : ∀ j' m'', ({ t with got := update t.got j (update (t.got j) row (some m')) } : Attempt N r).got j' .nonce =
      some m'' → ({ t with got := update t.got j (update (t.got j) row (some m')) } : Attempt N r).chal0 Γ B.S =
        t.chal0 Γ B.S)
    (hnot : ¬ (TrueM B t j row (t.chal0 Γ B.S) m' ∧
      m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1)) :
    Leaves (fun v => v.2.1.length = s.length ∧ ∀ B', v.2.1[b]? = some B' → ¬ HidC Γ B')
      (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hbl : b < s.length := (List.getElem?_eq_some_iff.1 hb).1
  simp only [parties, hf]
  rw [hm']
  simp only [eq_true hc, if_true]
  by_cases hp : m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1
  · simp only [eq_true hp, if_true]
    refine ⟨List.length_set .., fun B' hB' hH => ?_⟩
    rw [List.getElem?_set_self hbl] at hB'; cases hB'
    have hT := ((hidC_got (Γ := Γ) (m := m') ha hc.2.2.2.2 hstab).1 hH).2
    exact hnot ⟨hT, hp⟩
  · simp only [eq_false hp, if_false]
    refine ⟨List.length_set .., fun B' hB' => ?_⟩
    rw [List.getElem?_set_self hbl] at hB'; cases hB'
    exact not_hidC_cert _
end DeliverMix

section DeliverMix2
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem shareTag_true_of_real {s : State N r} (hR : Real Γ sh s) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find s b a = some (B, t)) {j : Fin N} (hj : j ∈ B.S) (row : Row) (c₀ : Fin 256 → ℤ) {m : Msg N r}
    (hT : TrueM B t j row c₀ m) : shareTag B t j row (rowChal row c₀) m.1 m.2.1 = (message B t j row c₀).2.2 := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := hR b B hb
  obtain ⟨X, hX⟩ := (hB.att t (List.mem_of_getElem? ha)).pub
  rw [shareTag_eq hB.pub hX hj, message_rowChal, hT.1, sub_self, mac_zero, zero_add]
  have : macTags B.co.tagKey B.S (m.2.1 - (message B t j row c₀).2.1) = 0 := by
    rw [macTags_congr B.co.tagKey (u := 0) fun i hi => by simp [hT.2 i hi]]
    funext l; simp [macTags]
  rw [this, zero_add]

/-- **The coordinator's take is a mixture of refills.** -/
theorem mix_deliver (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (row : Row) (j : Fin N)
    (m : Msg N r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) s)) := by
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hR₀ : Real Γ sh st₀ := hz _
  rw [hk]
  set host := fun s => parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) s
  have hlen : Leaves (fun v => v.2.1.length = st₀.length) (host (st₀, z.2)) :=
    parties_length Γ up _ (.deliver b a row j m) rfl (st₀, z.2)
  have hfd : ∀ B t K, find st₀ b a = some (B, t) → find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) :=
    fun B t K hf => by rw [fill_find, hf]; rfl
  have full : (∀ B t m', find st₀ b a = some (B, t) →
      (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
        else none) = some m' →
      B.honest = true → B.cert none = none → j ∈ B.S → t.Due Γ B.S row → t.got j row = none →
      ¬ HidC Γ B ∨ (TrueM B t j row (t.chal0 Γ B.S) m' ∧ m'.2.2 = (message B t j row (t.chal0 Γ B.S)).2.2)) →
      ((kern Γ (st₀, z.2)).bind (fun s => law (host s))).bind (refill Γ) =
        (kern Γ (st₀, z.2)).bind (fun s => law (host s)) := fun hfull => by
    refine mix_of_commute Γ host (st₀, z.2) (fun K => ?_) hlen
    refine parties_deliver_fill Γ sh up A st₀ z.2 K b a row j m fun B t m' hf hm' hh hc hj hdue hg0 => ?_
    obtain ⟨hb, ha⟩ := find_some hf
    have hstab := stab_of_real Γ sh hR₀ hf hh hj hdue hg0 m'
    rcases hfull B t m' hf hm' hh hc hj hdue hg0 with hH | ⟨hTr, hT⟩
    · exact ⟨shareTag_fill (fun h => absurd h hH) (List.mem_of_getElem? ha) _ _ _ _ _, hstab, fun h => absurd h hH⟩
    · refine ⟨?_, hstab, fun _ => Or.inr ⟨hTr, ?_⟩⟩
      · have hTr' : TrueM (fillB Γ B (K b)) (fillA Γ B (K b) t) j row ((fillA Γ B (K b) t).chal0 Γ (fillB Γ B (K b)).S) m' := by
          unfold TrueM; simp only [message_fill, fillB_S, chal0_fill]; exact hTr
        have e1 := shareTag_true_of_real Γ sh (hz₀ K) (hfd B t K hf) (by simpa using hj) row _ hTr'
        simp only [chal0_fill, fillB_S, message_fill] at e1
        rw [e1, shareTag_true_of_real Γ sh hR₀ hf hj row _ hTr]
      · rw [shareTag_true_of_real Γ sh hR₀ hf hj row _ hTr]; exact hT
  by_cases hact : ∃ B t m', find st₀ b a = some (B, t) ∧
      (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
        else none) = some m' ∧
      B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none ∧ HidC Γ B ∧
      ¬ (TrueM B t j row (t.chal0 Γ B.S) m' ∧ m'.2.2 = (message B t j row (t.chal0 Γ B.S)).2.2)
  · obtain ⟨B, t, m', hf, hm', hh, hc, hj, hdue, hg0, hH, hD⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    refine mix_of_slotC Γ host (st₀, z.2) ⟨b, hbl⟩ (fun Kf Kf' hag => ?_) (fun Kf => ?_)
    · show host (fill Γ st₀ (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ st₀ (extK Kf), z.2)
      rw [← fill_fill Γ st₀ (extK Kf) (extK Kf')]
      refine parties_deliver_fill Γ sh up A (fill Γ st₀ (extK Kf)) z.2 (extK Kf') b a row j m
        fun B' t' m'' hf' hm'' hh' _ hj' hdue' hg0' => ?_
      rw [hfd B t _ hf] at hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      have hagree : (extK Kf' b).2 = (extK Kf b).2 := by simp [extK, hbl, hag]
      have hfc : HidC Γ (fillB Γ B (extK Kf b)) → FilledC (fillB Γ B (extK Kf b)) (extK Kf' b) :=
        fun h => filledC_fillB hagree (hidC_fill.1 h)
      have hmem : fillA Γ B (extK Kf b) t ∈ (fillB Γ B (extK Kf b)).attempts := mem_fillB.2 ⟨t, List.mem_of_getElem? ha, rfl⟩
      exact ⟨shareTag_fill hfc hmem _ _ _ _ _, stab_of_real Γ sh (hz₀ _) (hfd B t _ hf) hh' hj' hdue' hg0' m'',
        fun h => Or.inl (hfc h)⟩
    · have hstab := stab_of_real Γ sh (hz₀ (extK Kf)) (hfd B t _ hf) hh hj hdue hg0 m'
      have hnot : ¬ (TrueM (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) j row
          ((fillA Γ B (extK Kf b) t).chal0 Γ (fillB Γ B (extK Kf b)).S) m' ∧
          m'.2.2 = shareTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) j row
            (rowChal row ((fillA Γ B (extK Kf b) t).chal0 Γ (fillB Γ B (extK Kf b)).S)) m'.1 m'.2.1) := by
        rintro ⟨h1, h2⟩
        have e1 := shareTag_true_of_real Γ sh (hz₀ _) (hfd B t _ hf) (by simpa using hj) row _ h1
        apply hD
        refine ⟨by unfold TrueM at h1 ⊢; simpa [message_fill, fillB_S, chal0_fill] using h1, ?_⟩
        rw [h2, e1]; simp only [message_fill, chal0_fill, fillB_S]
      have hL := deliver_decides Γ sh up A (fill Γ st₀ (extK Kf)) z.2 b a row j m (m' := m') (hfd B t _ hf)
        hm' ⟨hh, hc, hj, hdue, hg0⟩ hstab hnot
      exact leaves_mono'' hL fun v ⟨h1, h2⟩ => ⟨by rw [h1, fill_length], h2⟩
  · refine full fun B t m' hf hm' hh hc hj hdue hg0 => ?_
    by_cases hH : HidC Γ B
    · right
      by_contra hD
      exact hact ⟨B, t, m', hf, hm', hh, hc, hj, hdue, hg0, hH, hD⟩
    · exact Or.inl hH
end DeliverMix2

section NeutralMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem mix_request (z : State N r × Hidden) (b : ℕ) (β : Binding) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.request b β)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.request b β)) s)) := by
  rw [← kern_fill Γ z.1 z.2 (fun _ => 0)]
  exact mix_of_commute Γ _ _ (fun K => parties_request Γ sh up A _ z.2 K b β)
    (parties_length Γ up _ (.request b β) rfl _)

theorem mix_bind (z : State N r × Hidden) (b : ℕ) (j : Fin N) (β : Binding) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.bind b j β)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.bind b j β)) s)) := by
  rw [← kern_fill Γ z.1 z.2 (fun _ => 0)]
  exact mix_of_commute Γ _ _ (fun K => parties_bind Γ sh up A _ z.2 K b j β)
    (parties_length Γ up _ (.bind b j β) rfl _)

theorem mix_start (hT : Γ.C.card < Γ.T) (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ)
    (β : Binding) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.start b a β)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.start b a β)) s)) := by
  rw [← kern_fill Γ z.1 z.2 (fun _ => 0)]
  exact mix_of_commute Γ _ _ (fun K => parties_start Γ sh up A _ z.2 K (by rw [fill_fill]; exact hz K) hT b a β)
    (parties_length Γ up _ (.start b a β) rfl _)

theorem mix_first (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (j : Fin N) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.first b a j)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.first b a j)) s)) := by
  rw [← kern_fill Γ z.1 z.2 (fun _ => 0)]
  exact mix_of_commute Γ _ _ (fun K => parties_first Γ sh up A _ z.2 K (by rw [fill_fill]; exact hz K) b a j)
    (parties_length Γ up _ (.first b a j) rfl _)
end NeutralMix
end GyreHelped.Blame
