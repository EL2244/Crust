import Common.Threshold.Proof.Rounds.RejectAttempt
/-! # Signers with rejection: the chance that attempts go on, beside any cheaters -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {pub : G × (Fin N → G)} {P : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}

theorem elim_le {A B : Type} {x : A ⊕ B} {f : B → ℝ≥0∞} {e : ℝ≥0∞} (h : ∀ b, x = .inr b → f b ≤ e) :
    x.elim (fun _ => 0) f ≤ e := by
  cases x with
  | inl _ => exact zero_le
  | inr b => exact h b rfl

section
variable {M : Model (scheme Φ bad ex)} {l : List (Record (scheme Φ bad ex))}
local notation "𝕂" => coordinator Φ bad ex K name
theorem mean_carry_act {i : Fin N} {x : Input (scheme Φ bad ex)} {u : Mail (scheme Φ bad ex)} {c : Config (scheme Φ bad ex)}
    (hl : (𝕂).link x.1 = s) (hu : u i = some (x, none)) (hi : ¬ c.log.Corrupt i) (ha : M.allows c.log i x.1 x.2)
    (hx : x.2.isLeft → ∀ t, ¬ c.log.Started i x.1 t) {past} (φ) :
    mean (fixed g (((𝕂).guard s c.log.pub past (.step i x.1 x.2) u).serve M.answer c)) φ = mean (scheme Φ bad ex).coins fun n =>
      let y := act Φ bad ex g i x.1 x.2 n (c.state i)
      φ ((some y.1, @update _ _ (fun a b => propDecidable (a = b)) u i (some (x, some (some y.1)))),
        ⟨c.log.add (.step i x.1 x.2 y.1.1 y.1.2), @update _ _ (fun a b => propDecidable (a = b)) c.state i y.2, ()⟩) :=
  (mean_carry hl hu hi ha hx φ).trans (mean_congr _ fun n _ => by
    rw [show fixed g _ = _ from act_law g i x.1 x.2 n (c.state i) c.log.Corrupt]; exact mean_pure _ _)
/-- Each earlier attempt was rejected by some signers. -/
def Past (r : Request (types F G N)) (past : List (Finset (Fin N))) : Prop := ∀ o ∈ past, o ≠ ∅ ∧ o ⊆ r.signers
/-- The attempts end with a fine verdict, or with the names after `K` rejected attempts. -/
theorem attempts_leads (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hT : Φ.T ≤ #r.signers)
    (a k past z) (h : Inv K name s l pub k z) : Leads g 𝕂 s M (.sign r.share P r.msg) l
      (attempts Φ bad ex name pub s r a k past) z fun x z => Inv K name s l pub x.2 z ∧ x.1.key = none := by
  induction a generalizing k past z with
  | zero => exact ⟨h, rfl⟩
  | succ a ih =>
    refine (leads_bind _ _ _ _).2 ((attempt_leads free hp hr hP hT h).mono fun x z ⟨i, q⟩ => ?_)
    cases x with
    | inl v => exact ⟨i, q.1⟩
    | inr out => exact ih _ _ _ i
/-- **The rule for the loop.** A payoff that vanishes on fine verdicts is bounded by a potential on the attempts that are left. -/
theorem attempts_le (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hT : Φ.T ≤ #r.signers)
    {φ : Verdict (types F G N) × ℕ → Place (scheme Φ bad ex) → ℝ≥0∞} {V : ℕ → List (Finset (Fin N)) → Place (scheme Φ bad ex) → ℝ≥0∞}
    (fine : ∀ v k z, Inv K name s l pub k z → Fine g pub r v z → φ (v, k) z = 0)
    (last : ∀ past k z, Inv K name s l pub k z → Past r past → past.length = K → φ ({ found := guilty (name past) }, k) z ≤ V 0 past z)
    (step : ∀ a past k z, value g 𝕂 s M (.sign r.share P r.msg) l (attempt Φ bad ex pub r (Nat.pair s k)) z
      (fun x z => x.elim (fun _ => 0) fun out => V a (out :: past) z) ≤ V (a + 1) past z)
    (a k past z) (h : Inv K name s l pub k z) (hp' : Past r past) (len : past.length + a = K) :
    value g 𝕂 s M (.sign r.share P r.msg) l (attempts Φ bad ex name pub s r a k past) z φ ≤ V a past z := by
  induction a generalizing k past z with
  | zero => exact last past k z h hp' len
  | succ a ih =>
    refine le_trans ?_ (step a past k z)
    rw [attempts, value_bind]
    refine Leads.value_mono ((attempt_leads free hp hr hP hT h).mono fun x z ⟨i, q⟩ => ?_)
    cases x with
    | inl v => exact (fine v _ z i q).le
    | inr out => exact ih _ _ _ i (List.forall_mem_cons.2 ⟨q, hp'⟩) (by simp; omega)
/-- The value of an attempt, by a bound on its second round. -/
theorem attempt_value {t} {z : Place (scheme Φ bad ex)} {run} {ψ : Finset (Fin N) → Place (scheme Φ bad ex) → ℝ≥0∞} {e : ℝ≥0∞}
    (h : ∀ u c said (D : Fin N → (G × G) × G), Plays g 𝕂 s M (opened 𝕂 s t l (fun c : Fin N => if c ∈ r.signers then
        some (run, .inl (.sign r)) else none) z.2.1 z.1, z.2.2) (u, c) → let r' := { r with aux := fun c => (D c).1 }
      mean (unif (Fin N → F)) (fun v => value g 𝕂 s M t l (round Φ bad ex r.signers run (.inr (r'.aux, v)))
        (after 𝕂 s t l (fun c : Fin N => if c ∈ r.signers then some (run, .inl (.sign r)) else none) z.2.1 u said c) fun o z =>
          (outcome Φ bad ex pub r' (fun c => (D c).2) v o (chal g r')).elim (fun _ => 0) fun out => ψ out z) ≤ e) :
    value g 𝕂 s M t l (attempt Φ bad ex pub r run) z (fun x z => x.elim (fun _ => 0) fun out => ψ out z) ≤ e := by
  refine value_round_le fun u c said p => ?_
  generalize heard _ s t l _ z.2.1 u said = o
  show value g _ s M _ l (if _ then _ else _) _ _ ≤ _
  split_ifs
  · exact zero_le
  refine le_trans (le_of_eq (mean_congr _ fun v _ => ?_)) (h u c said (fun c => (tokenOf (o c)).getD 0) p)
  refine (value_bind (round Φ bad ex r.signers run _) _ _ _).trans (congrArg _ (funext₂ fun o z => ?_))
  rw [Pg.map_eq, value_bind, value_oracles, chal_law, mean_pure]; rfl
theorem outcome_inr {U v o x out} (h : outcome Φ bad ex pub r U v o x = .inr out) :
    out = {c ∈ r.signers | Excused Φ bad ex (U c) (v c) (o c)} ∧ out ≠ ∅ ∧
      ∀ c ∈ r.signers, c ∉ out → ∃ z, o c = some (.share z) := by
  unfold outcome at h
  dsimp only at h
  split_ifs at h with w e
  cases h
  rw [not_not, Finset.filter_eq_empty_iff] at w
  exact ⟨rfl, e, fun c a b => (not_not.1 (w (mem_sdiff.2 ⟨a, b⟩))).imp fun _ q => q.1⟩
end

/-! ## Excuses -/
omit [Fintype F] in
theorem excused_true {U : G} {v : F} {o} (h : Excused Φ bad true U v o) : ∃ u : F, u • Φ.b = U ∧ u + v ∈ bad := by
  rcases o with _ | _ | _ | x | _ <;> simp only [Excused] at h
  obtain ⟨u, -, x⟩ := h trivial
  exact ⟨u, x⟩
/-- With a binding commitment, an attempt goes on only if the fresh values hit the committed coins. -/
theorem excuses_step {M : Model (scheme Φ bad true)} {l t z run} (hb : Binds Φ) (e : ℝ≥0∞) :
    value g (coordinator Φ bad true K name) s M t l (attempt Φ bad true pub r run) z (fun x _ => x.elim (fun _ => 0) fun _ => e) ≤
      .ofReal (1 - (1 - rate bad) ^ #r.signers) * e := by
  refine attempt_value (ψ := fun _ _ => e) fun u c said D _ => ?_
  let coin (c : Fin N) : F := if h : ∃ u : F, u • Φ.b = (D c).2 then h.choose else 0
  rw [← mean_some_bad r.signers coin, ← mean_mul_const]
  refine mean_mono _ fun v _ => value_round_le fun u c said _ => elim_le fun out q => ?_
  · obtain ⟨rfl, ne, -⟩ := outcome_inr q
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 ne
    obtain ⟨a, b⟩ := mem_filter.1 hc
    obtain ⟨u, x, y⟩ := excused_true b
    have : coin c = u := by
      have h : ∃ u : F, u • Φ.b = (D c).2 := ⟨u, x⟩
      simp only [coin, dif_pos h]
      exact hb (h.choose_spec.trans x.symm)
    rw [ind_pos ⟨c, a, this ▸ y⟩, one_mul]

/-! ## Counts -/
/-- A bound on the chance of `j` more rejections in `a` attempts. -/
def more (ρ : ℝ≥0∞) (a j : ℕ) : ℝ≥0∞ := a.choose j * ρ ^ j
omit [Field F] [Fintype F] in
theorem more_step {p : PMF ((F × F) × F)} {E : (F × F) × F → Prop} {ρ : ℝ≥0∞} (h : mean p (fun n => ind (E n)) ≤ ρ) (a j : ℕ) :
    mean p (fun n => if E n then more ρ a (j - 1) else more ρ a j) ≤ more ρ (a + 1) j := by
  cases j with
  | zero => simp [more]
  | succ j =>
    calc _ ≤ mean p fun n => ind (E n) * more ρ a j + more ρ a (j + 1) := mean_mono _ fun n _ => by
          split_ifs with q
          · rw [ind_pos q, one_mul]; exact le_self_add
          · exact le_add_self
      _ ≤ ρ * more ρ a j + more ρ a (j + 1) := by rw [mean_add_const, mean_mul_const]; gcongr
      _ = _ := by simp only [more, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
/-- The potential for counts: each good signer needs the rest of its `m` rejections. -/
def counts (ρ : ℝ≥0∞) (m : ℕ) (r : Request (types F G N)) (a : ℕ) (past : List (Finset (Fin N))) (z : Place (scheme Φ bad false)) : ℝ≥0∞ :=
  ∑ c ∈ r.signers, if Good c z then more ρ a (m - past.countP (c ∈ ·)) else 0
theorem counts_step {M : Model (scheme Φ bad false)} {l z m a past} (hP : r.signers ⊆ P) :
    value g (coordinator Φ bad false K name) s M (.sign r.share P r.msg) l (attempt Φ bad false pub r (Nat.pair s k)) z
      (fun x z => x.elim (fun _ => 0) fun out => counts (.ofReal (rate bad)) m r a (out :: past) z) ≤
      counts (.ofReal (rate bad)) m r (a + 1) past z := by
  set ρ : ℝ≥0∞ := .ofReal (rate bad)
  refine attempt_value fun u₁ c₁ said₁ D p₁ => mean_le _ fun v _ => ?_
  have bef := fun c => Good.before (said := said₁) (c := c) p₁
  generalize after _ s _ l _ z.2.1 u₁ said₁ c₁ = z₁ at bef ⊢
  refine le_trans ?_ (Finset.sum_le_sum (fun c _ => ?_) : counts ρ m r (a + 1) past z₁ ≤ _)
  swap
  · split_ifs with x y
    exacts [le_rfl, absurd (bef c x) y, zero_le, le_rfl]
  let term (c : Fin N) (x : Option (Input (scheme Φ bad false) × Taken (scheme Φ bad false))) : ℝ≥0∞ :=
    let j := m - past.countP (c ∈ ·)
    match x with
    | some (_, some (some y)) => if Rejects y.1 then more ρ a (j - 1) else more ρ a j
    | _ => more ρ (a + 1) j
  let Ψ (y : Mail (scheme Φ bad false) × Config (scheme Φ bad false)) : ℝ≥0∞ :=
    ∑ c ∈ r.signers, if Good c (y.1, z₁.2.1, y.2) then term c (y.1 c) else 0
  refine iSup_le fun p => le_trans (mean_mono _ fun y hy => ?_)
    ((mean_guarded_le (I := fun _ => True) (Ψ := Ψ) (fun _ _ _ _ => trivial) (fun x u c _ => ?_) p _ _ trivial).trans ?_)
  · have p₂ := plays_of_guarded _ _ _ y hy
    refine elim_le fun out q => ?_
    · obtain ⟨e, -, sh⟩ := outcome_inr q
      refine Finset.sum_le_sum fun c hc => ?_
      split_ifs with x x'
      · have hear := heard_good p₂ (sent_second hc hP) x
        by_cases o : c ∈ out
        · have ex := (mem_filter.1 (e ▸ o)).2
          rcases hear with w | ⟨_ | y', w, w'⟩
          · rw [w.1] at ex; cases ex
          · rw [w'] at ex; cases ex
          · rw [w', Option.map_some] at ex
            have : Rejects y'.1 := by revert ex; rcases y'.1 <;> simp [Excused, Rejects]
            simp only [term, w, if_pos this, List.countP_cons, o, decide_true, if_true, Nat.sub_add_eq, le_refl]
        · obtain ⟨x', w⟩ := sh c hc o
          rcases hear with w' | ⟨_ | y', w', w''⟩
          · rw [w'.1] at w; cases w
          · rw [w''] at w; cases w
          · have : ¬ Rejects y'.1 := by rw [w'', Option.map_some] at w; rw [Option.some.inj w]; exact id
            simp only [term, w', if_neg this, List.countP_cons, o, decide_false, Bool.false_eq_true, if_false, add_zero, le_refl]
      · exact absurd ⟨x.1, (x.before p₂).2⟩ x'
      · exact zero_le
      · exact le_rfl
  · rcases guard_cases (g := g) (K := coordinator Φ bad false K name) (s := s) (M := M) x u c with q | ⟨i, y, rfl, hl, hu, hi, ha, hx⟩
    · refine mean_le _ fun y hy => Finset.sum_le_sum fun d _ => ?_
      have mono : c.log.Corrupt d → y.2.log.Corrupt d := fun w => by
        rcases guard_moves x u c y hy with e | e
        · rwa [show y.2 = c from congrArg Prod.snd e]
        · exact e.suffix.subset w
      have e : term d (y.1.2 d) = term d (u d) := by
        rcases q y hy d with e | ⟨_, e, e'⟩
        · rw [e]
        · rw [e, e']
      dsimp only
      rw [e]
      split_ifs with x x'
      exacts [le_rfl, absurd ⟨fun w => x.1 (mono w), x.2⟩ x', zero_le, le_rfl]
    · rw [mean_carry_act hl hu hi ha hx]
      simp only [Ψ]
      rw [mean_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      have gd : ∀ o n st u', Good d (u', z₁.2.1, ⟨c.log.add (.step i y.1 y.2 o n), st, ()⟩) ↔ Good d (u, z₁.2.1, c) :=
        fun o n st u' => and_congr_left' (not_congr (corrupt_step _ _ _ _ _ _ _ _))
      simp only [gd]
      split_ifs
      · by_cases e : d = i
        · subst e
          simp only [up_self, term, show u d = _ from hu]
          exact more_step (rejects_le ..) a _
        · simp only [up_ne _ _ e, mean_const, le_refl]
      · simp
  · refine Finset.sum_le_sum fun c hc => ?_
    simp only [opened_sent (sent_second hc hP), term]
    exact le_rfl
theorem counts_le {m a} {ρ} (z : Place (scheme Φ bad false)) : counts ρ m r a [] z ≤ #r.signers * more ρ a m := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun c _ => by split_ifs <;> simp
/-- A good signer that reached `m` rejections makes the last potential at least 1. -/
theorem one_le_counts {m past ρ} {z : Place (scheme Φ bad false)} (hm : 0 < m) (hp : Past r past) {c} (hc : c ∈ often m past)
    (gd : c ∈ r.signers → Good c z) : 1 ≤ counts ρ m r 0 past z := by
  have cnt : m ≤ past.countP (c ∈ ·) := (mem_filter.1 hc).2
  obtain ⟨o, a, b⟩ := List.countP_pos_iff.1 (hm.trans_le cnt)
  have hs := (hp o a).2 (of_decide_eq_true b)
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => if Good c z then more ρ 0 (m - past.countP (c ∈ ·)) else 0)
    (fun _ _ => zero_le) hs)
  simp [gd hs, Nat.sub_eq_zero_of_le cnt, more]
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
/-- Once all attempts are rejected, some signer has rejected `m` times. -/
theorem often_nonempty {m} {past : List (Finset (Fin N))} (hp : Past r past) (h : #r.signers * (m - 1) < past.length) :
    (often m past).Nonempty := by
  have sum : past.length ≤ ∑ c ∈ r.signers, past.countP (c ∈ ·) := by
    clear h
    induction past with
    | nil => exact Nat.zero_le _
    | cons o past ih =>
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 (hp o List.mem_cons_self).1
      simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
      refine Nat.add_le_add (ih fun o h => hp o (List.mem_cons_of_mem _ h)) (le_trans ?_ (Finset.single_le_sum
        (f := fun c => if decide (c ∈ o) = true then 1 else 0) (fun _ _ => Nat.zero_le _) ((hp o List.mem_cons_self).2 hc)))
      simp [hc]
  by_contra n
  rw [Finset.not_nonempty_iff_eq_empty, often, Finset.filter_eq_empty_iff] at n
  have := Finset.sum_le_card_nsmul r.signers (fun c => past.countP (c ∈ ·)) (m - 1) fun c _ => by
    have := n (mem_univ c); omega
  rw [smul_eq_mul] at this; omega
end Common.Threshold.Rounds.Reject
