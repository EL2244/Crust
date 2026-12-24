import Seed.Proof.LockBatchAlg
/-! One row of the reduction: its invariant, what each step keeps, and the real world with the same answers. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Seed.Keys Seed.Batch
variable {S U V P C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) {L : p.Layout R} {s : S} [Fintype R]

/-- The values of polynomials at a point. -/
def evals (τ : Fin 205 → Zp[X]) (x : Zp) : Fin 205 → Zp := fun g => (τ g).eval x
/-- The stand-in through the true points of τ. -/
def near (τ : Fin 205 → Zp[X]) (D : Finset (p.Party s)) (z : Fin 205 → Zp) : Fin 205 → Zp[X] :=
  standIn D (fun h => evals τ h.1) z

/-- What holds once the keys are open on the values a and the tail τ. -/
structure Opened (τ : Fin 205 → Zp[X]) (a : Vals) (E : Shifts L s) (q : RowState p R s) : Prop where
  deg : ∀ g, (τ g).natDegree ≤ p.f s
  y : q.y = a.1 * a.1
  sq : ∀ u, (squared E q.w u).eval 0 = q.y u
  key : HasKey q.y → q.r = rho a.2 ∧
    forms k q.y q.r (points E q.w 0) - (0, 0, q.z) = forms k q.y q.r a - (0, 0, evals τ 0)

variable (L) in
/-- What holds of a row. pl says that told values were planted, and w₀ is the world of the reduction's coins. -/
structure RInv (pl : Prop) (w₀ : BWorld p R s) (q : RowState p R s) : Prop where
  deg : Deg (L.plan s) q.w
  zero : ∀ j ∈ q.seen, ∀ r, (q.w.1 j r).2.eval 0 = 0
  small : pl → #q.seen ≤ p.f s
  plain : ¬ pl → Valid q.w ∧ ∀ E : Shifts L s, points E q.w 0 = points E w₀ 0

/-- What the reduction shows at the opening. -/
def pub (τ : Fin 205 → Zp[X]) (E : Shifts L s) (q : RowState p R s) : Zp → (Fin 8224 → Zp) × Option Forms :=
  shown k E q.w q.y q.r (evals (near τ q.seen q.z))

variable {k} {pl : Prop} {w₀ : BWorld p R s} {q : RowState p R s} {τ : Fin 205 → Zp[X]} {a : Vals} {E : Shifts L s}

theorem z_true (hq : RInv L pl w₀ q) (ho : Opened k τ a E q) (hp : ¬ pl) (ha : a = points E w₀ 0) (hk : HasKey q.y) :
    q.z = evals τ 0 := by
  have := (ho.key hk).2
  rw [(hq.plain hp).2 E, ← ha] at this
  have := congrArg (fun f : Forms => f.2.2) this
  simpa using this

theorem near_true (ho : Opened k τ a E q) (hz : q.z = evals τ 0) {D : Finset (p.Party s)} (hD : p.f s ≤ #D) :
    near τ D q.z = τ := funext fun g =>
  standIn_true L _ _ g ((ho.deg g).trans hD) (congrFun hz g) fun _ _ => rfl

variable (k) in
/-- The world after a party is seen, on the true points of the tail. -/
def lookW (o : Option (Shifts L s × (Fin 205 → Zp[X]))) (q : RowState p R s) (h : p.Party s) : BWorld p R s :=
  clean (L.plan s) q.seen h (match o with
    | some (E, τ) => if HasKey q.y then
        bump q.seen E (carry k L s q.y q.r (near τ (insert h q.seen) q.z - near τ q.seen q.z)) 0 q.w else q.w
    | none => q.w)

theorem gap_zero (L : p.Layout R) (D : Finset (p.Party s)) (h : p.Party s) (z : Fin 205 → Zp) (g : Fin 205) :
    ((near τ (insert h D) z - near τ D z) g).eval 0 = 0 := by
  simp only [near, Pi.sub_apply, eval_sub, standIn_zero L, sub_self]

theorem look_spec (hq : RInv L pl w₀ q) {o : Option (Shifts L s × (Fin 205 → Zp[X]))}
    (ho : ∀ E τ, o = some (E, τ) → Opened k τ a E q ∧ (¬ pl → a = points E w₀ 0)) {h : p.Party s}
    (hs : pl → #(insert h q.seen) ≤ p.f s) (got : p.Party s → Zp → p.Row) :
    let q' : RowState p R s := { q with w := lookW k o q h, seen := insert h q.seen, got := got }
    RInv L pl w₀ q' ∧ Agree (L.plan s) q.seen q.w q'.w ∧
      ∀ E τ, o = some (E, τ) → Opened k τ a E q' ∧ pub k τ E q' = pub k τ E q := by
  intro q'
  by_cases hsm : #(insert h q.seen) ≤ p.f s
  · have hD : #q.seen ≤ p.f s := (card_le_card (subset_insert _ _)).trans hsm
    obtain ⟨w, hw, hdeg, hag, hval, hpt, hop⟩ : ∃ w, q'.w = clean (L.plan s) q.seen h w ∧ Deg (L.plan s) w ∧
        Agree (L.plan s) q.seen q.w w ∧ (Valid q.w → Valid w) ∧ (∀ E : Shifts L s, points E w 0 = points E q.w 0) ∧
        ∀ E τ, o = some (E, τ) → (∀ u, squared E w u = squared E q.w u) ∧ (HasKey q.y → ∀ x,
          forms k q.y q.r (points E w x) - (0, 0, evals (near τ (insert h q.seen) q.z) x) =
            forms k q.y q.r (points E q.w x) - (0, 0, evals (near τ q.seen q.z) x)) := by
      have same : Agree (L.plan s) q.seen q.w q.w := fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      rcases o with _ | ⟨E, τ⟩
      · exact ⟨q.w, rfl, hq.deg, same, id, fun _ => rfl, fun _ _ e => by cases e⟩
      by_cases hk : HasKey q.y
      · have h0 := fun t => carry_eval k (L := L) (s := s) q.y q.r (gap_zero (τ := τ) L q.seen h q.z) t
        refine ⟨bump q.seen E (carry k L s q.y q.r (near τ (insert h q.seen) q.z - near τ q.seen q.z)) 0 q.w,
          by simp only [q', lookW, if_pos hk], deg_bump _ _ _ _ hD hq.deg (carry_deg k _ _ fun g => ?_),
          agree_bump _ _ _ _ fun t j hj => carry_eval k _ _ (fun g => ?_) t, fun hv => valid_bump _ _ _ hv h0,
          fun E' => points_bump_zero _ _ _ _ _ h0, fun E' τ' e => ?_⟩
        · exact (natDegree_sub_le _ _).trans (max_le ((standIn_deg L _ _ g).trans hsm) ((standIn_deg L _ _ g).trans hD))
        · simp only [near, Pi.sub_apply, eval_sub, standIn_mem L _ _ g hj,
            standIn_mem L _ _ g (mem_insert_of_mem hj), sub_self]
        · cases e
          refine ⟨fun u => by rw [squared_bump _ _ _ _ hD]; simp, fun _ x => ?_⟩
          have hy := (ho E τ rfl).1.y
          rw [points_bump _ _ _ _ _ hD, forms_add]
          rw [hy] at hk ⊢
          rw [lin_carry k _ hk]
          refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun g => ?_))
          simp [evals]; ring
      · exact ⟨q.w, by simp only [q', lookW, if_neg hk], hq.deg, same, id, fun _ => rfl,
          fun _ _ _ => ⟨fun _ => rfl, fun e => absurd e hk⟩⟩
    have hz : ∀ j ∈ q.seen, ∀ r, (w.1 j r).2.eval 0 = 0 := fun j hj r => (hag j hj).1 ▸ hq.zero j hj r
    have hpc : ∀ (E : Shifts L s) x, points E q'.w x = points E w x := fun E x => by rw [hw]; rfl
    refine ⟨⟨hw ▸ deg_clean h w hsm hdeg, hw ▸ zero_clean h w hz, fun _ => hsm, fun hp => ⟨?_, fun E => ?_⟩⟩,
      hag.trans (hw ▸ agree_clean h w hz) subset_rfl, fun E τ e => ?_⟩
    · rw [hw, clean_valid _ (hval (hq.plain hp).1)]; exact hval (hq.plain hp).1
    · rw [hpc, hpt, (hq.plain hp).2]
    · have hsq : ∀ u, squared E q'.w u = squared E q.w u := fun u => by
        rw [hw, squared_clean _ _ hsm, (hop E τ e).1]
      have o1 := (ho E τ e).1
      refine ⟨⟨o1.deg, o1.y, fun u => by rw [hsq]; exact o1.sq u, fun hk => ⟨(o1.key hk).1, ?_⟩⟩,
        shown_eq k E _ hsq fun hk x => by rw [hpc]; exact (hop E τ e).2 hk x⟩
      rw [hpc, hpt]; exact (o1.key hk).2
  · have hp : ¬ pl := fun e => hsm (hs e)
    have hbig : p.f s ≤ #q.seen := by have := card_insert_le h q.seen; omega
    have hn : ∀ E τ, o = some (E, τ) → HasKey q.y → near τ (insert h q.seen) q.z = near τ q.seen q.z := fun E τ e hk => by
      have hz := z_true hq (ho E τ e).1 hp ((ho E τ e).2 hp) hk
      rw [near_true (ho E τ e).1 hz hbig, near_true (ho E τ e).1 hz (by omega)]
    have hw : q'.w = q.w := by
      rcases o with _ | ⟨E, τ⟩
      · exact clean_valid _ (hq.plain hp).1 h
      · by_cases hk : HasKey q.y
        · simp only [q', lookW, if_pos hk, hn E τ rfl hk, sub_self, carry_zero, bump_zero]
          exact clean_valid _ (hq.plain hp).1 h
        · simp only [q', lookW, if_neg hk]
          exact clean_valid _ (hq.plain hp).1 h
    refine ⟨⟨hw ▸ hq.deg, fun j _ r => hw ▸ (hq.plain hp).1 j r, fun e => absurd e hp, fun _ => hw ▸ hq.plain hp⟩,
      hw ▸ fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, fun E τ e => ?_⟩
    have o1 := (ho E τ e).1
    exact ⟨⟨o1.deg, o1.y, hw ▸ o1.sq, hw ▸ o1.key⟩,
      shown_eq k E _ (fun u => by rw [hw]) fun hk x => by rw [hw, hn E τ e hk]⟩

theorem plant_spec (hq : RInv L False w₀ q) (hτ : ∀ g, (τ g).natDegree ≤ p.f s) (hs : pl → #q.seen ≤ p.f s)
    (ha : ¬ pl → a = points E w₀ 0) :
    let q' := q.plant k E (tell k a (evals τ 0))
    RInv L pl w₀ q' ∧ Agree (L.plan s) q.seen q.w q'.w ∧ Opened k τ a E q' := by
  intro q'
  have hv := hq.plain id
  have hlam := fun (b : Vals) (t : Place (L.plan s)) (h : p.Party s) (hh : h ∈ q.seen) =>
    show (Polynomial.C (placed L s b t) * vanish (L.plan s) q.seen).eval h.1 = 0 by
      rw [eval_mul, vanish_mem (p := L.plan s) hh, mul_zero]
  have hag : Agree (L.plan s) q.seen q.w q'.w := agree_bump _ _ _ _ (hlam _)
  have hy : q'.y = a.1 * a.1 := rfl
  have hf : HasKey (a.1 * a.1) → (tell k a (evals τ 0)).2.getD 0 =
      forms k (a.1 * a.1) (rho a.2) a - (0, 0, evals τ 0) := fun hk => by rw [tell_eq, if_pos hk]; rfl
  have hr : HasKey (a.1 * a.1) → q'.r = rho a.2 := fun hk => by
    show rho ((tell k a (evals τ 0)).2.getD 0).1 = _
    rw [hf hk]; simp [forms]
  have fin : (HasKey (a.1 * a.1) → (forms k q'.y q'.r (points E q'.w 0)).1 = (forms k q'.y q'.r a).1 ∧
      (forms k q'.y q'.r (points E q'.w 0)).2.1 = (forms k q'.y q'.r a).2.1) → HasKey q'.y → q'.r = rho a.2 ∧
      forms k q'.y q'.r (points E q'.w 0) - (0, 0, q'.z) = forms k q'.y q'.r a - (0, 0, evals τ 0) := fun H hk => by
    refine ⟨hr hk, Prod.ext (by simpa using (H hk).1) (Prod.ext (by simpa using (H hk).2) ?_)⟩
    have : q'.z = (forms k q'.y q'.r (points E q'.w 0)).2.2 - ((tell k a (evals τ 0)).2.getD 0).2.2 := rfl
    rw [this, hf hk, hr hk, hy]
    simp
  by_cases hp : pl
  · have hD := hs hp
    refine ⟨⟨deg_bump _ _ _ _ hD hq.deg fun t => (natDegree_C_mul_le _ _).trans ((vanish_deg _).trans hD),
      fun j hj r => (hag j hj).1 ▸ hq.zero j hj r, fun _ => hD, fun e => absurd hp e⟩, hag, hτ, hy, fun u => ?_,
      fin fun hk => ?_⟩
    · show (squared E (bump _ _ _ _ _) u).eval 0 = _
      rw [squared_bump _ _ _ _ hD]
      simp [vanish_zero]
      rfl
    · have e : points E q'.w 0 = points E q.w 0 + back k (a.1 * a.1) q'.r
          (((tell k a (evals τ 0)).2.getD 0).1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).1,
            ((tell k a (evals τ 0)).2.getD 0).2.1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).2.1, 0) := by
        show points E (bump _ _ _ _ _) 0 = _
        rw [points_bump _ _ _ _ _ hD, ptsOf_placed, vanish_zero, one_smul]
        exact congrArg _ (if_pos hk)
      rw [e, hy, forms_add, lin_back k _ hk, hf hk, hr hk]
      simp
  · have hpt : points E q.w 0 = a := (hv.2 E).trans (ha hp).symm
    have hw : q'.w = q.w := by
      have e1 : (if HasKey (a.1 * a.1) then back k (a.1 * a.1) q'.r
          (((tell k a (evals τ 0)).2.getD 0).1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).1,
            ((tell k a (evals τ 0)).2.getD 0).2.1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).2.1, 0) else 0) = 0 := by
        split_ifs with hk
        · rw [hf hk, hr hk, hpt]
          simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self]
          exact back_zero k (a.1 * a.1) (rho a.2)
        · rfl
      have e2 : (fun u => (a.1 * a.1) u - (squared E q.w u).eval 0) = 0 := funext fun u => by
        rw [squared_valid _ _ hv.1, hpt]; simp
      have e3 : (fun t => Polynomial.C (placed L s 0 t) * vanish (L.plan s) q.seen) = 0 := funext fun t => by
        have : placed L s 0 t = 0 := extend_ind (L.place s) _ (fun c : Zp => c = 0) rfl (fun u => by cases u <;> rfl) t
        simp [this]
      show bump q.seen E (fun t => Polynomial.C (placed L s (if HasKey (a.1 * a.1) then back k (a.1 * a.1) q'.r
          (((tell k a (evals τ 0)).2.getD 0).1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).1,
            ((tell k a (evals τ 0)).2.getD 0).2.1 - (forms k (a.1 * a.1) q'.r (points E q.w 0)).2.1, 0) else 0) t) *
          vanish (L.plan s) q.seen) (fun u => (a.1 * a.1) u - (squared E q.w u).eval 0) q.w = q.w
      rw [e1, e2, e3, bump_zero]
    refine ⟨⟨hw ▸ hq.deg, fun j _ r => hw ▸ hv.1 j r, fun e => absurd e hp, fun _ => hw ▸ hv⟩, hag, hτ, hy,
      fun u => by rw [hw, squared_valid _ _ hv.1, hpt]; rfl, fin fun _ => by rw [hw, hpt]; exact ⟨rfl, rfl⟩⟩

variable (k) in
/-- The change that brings the values to a and the stand-in to τ. -/
def lastD (τ : Fin 205 → Zp[X]) (a : Vals) (E : Shifts L s) (q : RowState p R s) : Place (L.plan s) → Zp[X] :=
  (fun t => Polynomial.C (placed L s (a - points E q.w 0) t) * vanish (L.plan s) q.seen) +
    carry k L s q.y q.r fun g => if HasKey q.y then τ g - near τ q.seen q.z g -
      Polynomial.C (evals τ 0 g - q.z g) * vanish (L.plan s) q.seen else 0
variable (k) in
/-- The real world that answers as the reduction did. -/
def lastW (τ : Fin 205 → Zp[X]) (a : Vals) (E : Shifts L s) (q : RowState p R s) : BWorld p R s :=
  strike (L.plan s) q.seen (bump q.seen E (lastD k τ a E q) 0 q.w)

theorem last_row (hq : RInv L pl w₀ q) (ho : Opened k τ a E q) (ha : ¬ pl → a = points E w₀ 0) :
    Deg (L.plan s) (lastW k τ a E q) ∧ Valid (lastW k τ a E q) ∧ Agree (L.plan s) q.seen q.w (lastW k τ a E q) ∧
      points E (lastW k τ a E q) 0 = a ∧ pub k τ E q = shown k E (lastW k τ a E q) (a.1 * a.1) (rho a.2) (evals τ) := by
  by_cases hD : #q.seen ≤ p.f s
  · have hv : ∀ h ∈ q.seen, (vanish (L.plan s) q.seen).eval h.1 = 0 := fun h hh => vanish_mem (p := L.plan s) hh
    have hlam : ∀ c : Zp, (Polynomial.C c * vanish (L.plan s) q.seen).natDegree ≤ p.f s := fun c =>
      (natDegree_C_mul_le _ _).trans ((vanish_deg _).trans hD)
    have hdeg : ∀ t, (lastD k τ a E q t).natDegree ≤ p.f s := fun t => by
      rw [lastD, Pi.add_apply]
      refine (natDegree_add_le _ _).trans (max_le (hlam _) (carry_deg k q.y q.r (fun g => ?_) t))
      split_ifs
      · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
          (max_le (ho.deg g) ((standIn_deg L _ _ g).trans hD))) (hlam _))
      · simp
    have hag : Agree (L.plan s) q.seen q.w (bump q.seen E (lastD k τ a E q) 0 q.w) := agree_bump _ _ _ _ fun t h hh => by
      simp only [lastD, Pi.add_apply, eval_add, eval_mul, hv h hh, mul_zero, zero_add]
      exact carry_eval k _ _ (fun g => by split_ifs <;> simp [near, standIn_mem L _ _ g hh, hv h hh, evals]) t
    have hz : ∀ j ∈ q.seen, ∀ r, ((bump q.seen E (lastD k τ a E q) 0 q.w).1 j r).2.eval 0 = 0 :=
      fun j hj r => (hag j hj).1 ▸ hq.zero j hj r
    have hpt : ∀ x, points E (lastW k τ a E q) x = points E q.w x + ptsOf (lastD k τ a E q) x := fun x => by
      rw [← points_bump E E (lastD k τ a E q) 0 q.w hD x]
      simp only [points, lastW, alpha_strike]
    have h0 : points E (lastW k τ a E q) 0 = a := by
      rw [hpt, lastD, ptsOf_add, ptsOf_placed, vanish_zero, one_smul]
      rw [ptsOf_carry, Finset.sum_eq_zero fun g _ => by
        split_ifs <;> simp [near, standIn_zero L, vanish_zero, evals]]
      simp
    have hsq : ∀ u, squared E q.w u = squared E (lastW k τ a E q) u := fun u => by
      have e1 := squared_bump E (lastD k τ a E q) 0 q.w hD u
      have e2 := congrArg (eval 0) e1
      have e3 : (alpha E (bump q.seen E (lastD k τ a E q) 0 q.w) (.inl (L.place s (.inl u)))).eval 0 = a.1 u := by
        have := congrFun (congrArg Prod.fst h0) u
        simpa only [points, lastW, alpha_strike] using this
      rw [squared, eval_add, eval_pow, e3, eval_add, ho.sq, ho.y] at e2
      rw [lastW, squared, squared, alpha_strike, zeta_strike _ _ _ _ (by simpa [sq] using e2)]
      simpa [squared] using e1.symm
    refine ⟨deg_strike hD (deg_bump _ _ _ _ hD hq.deg hdeg), zero_strike _ _, hag.trans (agree_strike _ hz) subset_rfl, h0, ?_⟩
    rw [pub, ← ho.y]
    refine shown_eq k E _ hsq fun hk x => ?_
    obtain ⟨hr, hf⟩ := ho.key hk
    have hl : lin k q.y q.r (a - points E q.w 0) = (0, 0, evals τ 0 - q.z) := by
      rw [map_sub, ← forms_sub, ← forms_sub]
      have : forms k q.y q.r a = forms k q.y q.r (points E q.w 0) - (0, 0, q.z) + (0, 0, evals τ 0) := by rw [hf]; abel
      rw [this]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp; abel
    rw [← hr, hpt, forms_add, lastD, ptsOf_add, ptsOf_placed, map_add, map_smul, hl]
    simp only [if_pos hk]
    have hy := ho.y
    rw [hy] at hk ⊢
    rw [lin_carry k _ hk]
    refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun g => ?_))
    simp [evals]; ring
  · have hp : ¬ pl := fun e => hD (hq.small e)
    have hv := hq.plain hp
    have hpt : points E q.w 0 = a := (hv.2 E).trans (ha hp).symm
    have hn : HasKey q.y → near τ q.seen q.z = τ := fun hk => near_true ho (z_true hq ho hp (ha hp) hk) (by omega)
    have hd : lastD k τ a E q = 0 := by
      funext t
      have : placed L s 0 t = 0 := extend_ind (L.place s) _ (fun c : Zp => c = 0) rfl (fun u => by cases u <;> rfl) t
      simp only [lastD, hpt, sub_self, Pi.add_apply, this]
      by_cases hk : HasKey q.y
      · have e := hn hk
        have e' := z_true hq ho hp (ha hp) hk
        simp only [if_pos hk, e]
        simp [e', carry]
      · simp [hk, carry]
    have hw : lastW k τ a E q = q.w := by rw [lastW, hd, bump_zero, strike_valid _ hv.1]
    rw [hw]
    refine ⟨hq.deg, hv.1, fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, hpt, ?_⟩
    rw [pub, ← ho.y]
    exact shown_eq k E _ (fun _ => rfl) fun hk x => by rw [hn hk, (ho.key hk).1]
end Seed.Setup.Bt
