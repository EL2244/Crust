import RimeCapped.Levers.Proof.Front.CommitLaw
/-! # The step of Commit -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β γ : Type} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b N Q : ℕ} {t : St ρ} {ω : Hidden ρ}
  {T T' : Table D} {g : Dig}

/-! ## New secrets -/
theorem Below.fresh_unless {post : α × Table D → β → Prop} {e ε : ℝ≥0∞} {z : Spot ρ} (hz : T z = none) {f : Val D z → Code D α}
    {q : Val D z → PMF β} (P : Val D z → Prop) (hP : mean (oracle D z) (fun v => ind (P v)) ≤ ε)
    (h : ∀ v, ¬ P v → Below post e (f v) (update T z (some v)) (q v)) : Below post (ε + e) (call z >>= f) T ((oracle D z).bind q) :=
  (Below.fresh hz fun v => Below.unless (P v) (h v)).weaken (by rw [mean_add_const]; gcongr)
/-- The bytes, label, token or seed that a cell names. -/
def nameFresh : Spot ρ → Option Seed | .inr (.inl (.token _ _ x)) => some x | _ => none
def nameLabel : Spot ρ → Option Dig | .inr (.inr d) => some d | _ => none
def nameToken : Spot ρ → Option Dig | .inr (.inl (.seeds tk)) | .inr (.inl (.draw tk _ _)) => some tk | _ => none
def nameLow (i : Fin ρ.T) : Spot ρ → Option Seed | .inr (.inl (.low _ _ x)) => some x | .inr (.inl (.order _ sds _)) => some (sds i) | _ => none
def nameHigh (i : Fin ρ.T) : Spot ρ → Option Seed | .inr (.inl (.high _ _ x)) => some x | .inr (.inl (.rank _ sds _)) => some (sds i) | _ => none
/-- The value is named by a cell of the table or by one of the first c secrets. -/
def Old (T : Table D) (c : ℕ) (f : Spot ρ → Option α) (g : ℕ → α) (x : α) : Prop :=
  (∃ z, T z ≠ none ∧ f z = some x) ∨ ∃ k < c, x = g k
theorem Old.none {c f g} {x : α} (h : ¬ Old T c f g x) {z : Spot ρ} (e : f z = some x) : T z = none := by
  by_contra c; exact h (.inl ⟨z, c, e⟩)
theorem mean_old [Fintype α] [Nonempty α] {c : ℕ} (hT : Tab.size T ≤ Q) (hN : c ≤ N) (f : Spot ρ → Option α) (g : ℕ → α) :
    mean (unif α) (fun x => ind (Old T c f g x)) ≤ (Q + N) / Fintype.card α := by
  exact (mean_unif_set _ _ (encard_named hT hN f g)).trans_eq (by rw [Nat.cast_add])
theorem hides_new {σ : Secret ρ} (h1 : ¬ Old T t.count nameFresh (fun k => (ω k).fresh) σ.fresh)
    (h2 : ¬ Old T t.count nameToken (fun k => (ω k).tk) σ.tk) (h3 : ¬ Old T t.count (nameLow i) (fun k => (ω k).sd) σ.sd)
    (h4 : ¬ Old T t.count (nameHigh i) (fun k => (ω k).sd') σ.sd') (z : Spot ρ) (hz : Hides i t.gid σ (.gone false false) z) :
    T z = none ∧ ¬ Keyed i t ω z := by
  rcases z with y | c | d
  · exact hz.elim
  · cases c with
    | token g l x => exact ⟨Old.none h1 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h1 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | seeds tk => exact ⟨Old.none h2 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h2 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | draw tk n j => exact ⟨Old.none h2 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h2 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | low g l x => exact ⟨Old.none h3 (congrArg some hz.2.2.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h3 (.inr ⟨k, hk, hz.2.2.1.symm.trans e.2.2.1⟩)⟩
    | order vw sds j => exact ⟨Old.none h3 (congrArg some hz.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h3 (.inr ⟨k, hk, hz.1.symm.trans e.1⟩)⟩
    | high g l x => exact ⟨Old.none h4 (congrArg some hz.2.2.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h4 (.inr ⟨k, hk, hz.2.2.1.symm.trans e.2.2.1⟩)⟩
    | rank vw sds j => exact ⟨Old.none h4 (congrArg some hz.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h4 (.inr ⟨k, hk, hz.1.symm.trans e.1⟩)⟩
    | view => exact hz.elim
    | file => exact hz.elim
  · exact hz.elim
theorem real_entered (hs : t.Shape) (σ : Secret ρ) (r : Option (Dig × Dig × (Fin ρ.K → ρ.Index))) :
    (entered t r).real (update ω t.count σ) = { t.real ω with sessions := (t.real ω).sessions ++
      (r.map fun r => .committed ⟨σ.tk, σ.sd, σ.sd', r.1, r.2.1, σ.fine, σ.y⟩).toList } := by
  have e : ∀ u, (t.handles.map fun k => (update t.log t.count u k).fill (update ω t.count σ k)) =
      t.handles.map fun k => (t.log k).fill (ω k) := fun u => List.map_congr_left fun k hk => by
    rw [update_of_ne (hs.lt k hk).ne, update_of_ne (hs.lt k hk).ne]
  cases r <;> simp [entered, St.real, St.put, e]
  rfl

/-! ## The end of Commit -/
/-- The relation once all cells are filled, with the record that Commit makes. -/
theorem tabs_entered {S : Table D} {fr tk y} {s : Seed × Seed} {lo hi} (hg : t.gid = some g) (hs : t.Shape)
    (h : Tabs i a b (entered t none) (update ω t.count ⟨fr, tk, s.1, s.2, 0, 0⟩) S T') (hlo : S.low g i s.1 = some lo)
    (hhi : S.high g i s.2 = some hi) (hd : ∀ n j, n ≠ 0 → S (cell (.draw tk n j)) = none) (o : Option (Fin ρ.K → Pair)) (hy : o.getD 0 = y) :
    let v := o.bind fun y => made a.2 y lo hi
    Tabs i a b (entered t (v.map (·.1))) (update ω t.count ⟨fr, tk, s.1, s.2, y, (v.map (·.2)).getD 0⟩) S T' := by
  intro v
  have h' := (h.agree (ω' := update ω t.count ⟨fr, tk, s.1, s.2, y, (v.map (·.2)).getD 0⟩) fun k _ => by
    by_cases c : k = t.count
    · subst c; simp [entered, St.put, Rec.Same]
    · simp only [update_of_ne c]
      refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      split <;> simp).1
  rcases hv : v with _ | ⟨r, f⟩
  · rw [hv] at h'; exact h'
  rw [hv] at h'
  obtain ⟨y₀, rfl, h1⟩ := Option.bind_eq_some_iff.1 hv
  obtain rfl : y₀ = y := hy
  obtain ⟨p, hp, h3⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨p', hp', h4⟩ := Option.map_eq_some_iff.1 h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
  have h2 := (h'.put (k := t.count) (u := .committed lo.1 hi.1 fun j => idx a.2 (y₀ j) + pad (p j) (p' j).1) hg
    (by simp [entered, St.put, Rec.shown]) (by simp [entered, St.put, Rec.shown']) ?_ trivial ?_).handle (k := t.count)
    (Nat.lt_succ_self _) fun c => lt_irrefl _ (hs.lt _ c)
  · convert h2 using 1
    simp [entered, St.put]
  · rw [update_self]
    refine ⟨hlo.trans ?_, hhi.trans ?_⟩
    · rw [← Prod.mk.eta (p := lo), hp]; congr 3; funext j; simp [lowPads, low_add, low_pad]
    · rw [← Prod.mk.eta (p := hi), hp']; congr 3; funext j; simp [highPads, top_pad]
  · rw [update_self]; rintro _ n j ⟨rfl, hn⟩; exact hd n j hn
theorem not_hits {z : Spot ρ} {v : Val D z} (h : mark z v = none) : ¬ Hits t T z v := fun ⟨_, e, _⟩ => by rw [h] at e; cases e

/-- The last three calls, on the table S that holds the token and the coins. -/
theorem below_streams {fr : Seed} {lb tk : Dig} (w : Fin ρ.K → D.Coins) (hg : t.gid = some g) (h : Tabs i a b t ω T T')
    (hQ : b + cost (ρ := ρ) .commit ≤ Q) (hN : t.count + 1 ≤ N) (h1 : ¬ Old T t.count nameFresh (fun k => (ω k).fresh) fr)
    (h0 : T (.inr (.inr lb)) = none) (h2 : ¬ Old T t.count nameToken (fun k => (ω k).tk) tk) (o : Option (Fin ρ.K → Pair)) :
    Below (fun r r' => After i a (b + cost (ρ := ρ) .commit) r'.2 ((r.1.map (·.1), { t.real ω with
        sessions := (t.real ω).sessions ++ (r.1.map (.committed ·.2)).toList }), r.2) r'.1)
      (2 * ((Q + N) / 2 ^ 384) + (clash Q N + (clash Q N + 0))) (streams D i g tk (result a.2 tk o))
      (puts ρ.K (fun j => cell (.draw tk 0 j)) w (update (update T (cell (.token g i fr)) (some lb)) (.inr (.inr lb)) (some tk)))
      ((unif (Seed × Seed)).bind fun s => (padded D.short _).bind fun lo => (padded D.short' _).bind fun hi =>
        pure (landed a.2 t T' ω fr tk o s lo hi)) := by
  have hC : cost (ρ := ρ) .commit = ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2) := rfl
  have hT : Tab.size T ≤ Q := h.size.trans (by exact_mod_cast le_self_add.trans hQ)
  set S := puts ρ.K (fun j => cell (.draw tk 0 j)) w (update (update T (cell (.token g i fr)) (some lb)) (.inr (.inr lb)) (some tk)) with hS
  have keep : ∀ z, (∀ j, z ≠ cell (.draw tk 0 j)) → z ≠ cell (.token g i fr) → z ≠ .inr (.inr lb) → S z = T z := fun z e1 e2 e3 => by
    rw [hS, puts_other _ e1, update_of_ne e3, update_of_ne e2]
  refine Below.fresh_unless (z := cell (.seeds tk)) ((keep _ (by simp) (by simp) (by simp)).trans (Old.none h2 rfl))
    (fun s : Seed × Seed => Old T t.count (nameLow i) (fun k => (ω k).sd) s.1 ∨ Old T t.count (nameHigh i) (fun k => (ω k).sd') s.2) ?_
    fun s hs => ?_
  · refine (mean_ind_or_le _ _ _).trans ?_
    show mean (unif (Seed × Seed)) _ + mean (unif (Seed × Seed)) _ ≤ _
    simp only [mean_unif_prod (α := Seed), mean_const]
    rw [two_mul, ← card_Seed]
    exact add_le_add (mean_old hT (le_self_add.trans hN) _ _) (mean_old hT (le_self_add.trans hN) _ _)
  obtain ⟨h3, h4⟩ := not_or.1 hs
  set ω₁ := update ω t.count ⟨fr, tk, s.1, s.2, 0, 0⟩ with hω
  have own : ∀ z, Hides i t.gid ⟨fr, tk, s.1, s.2, 0, 0⟩ (.gone false false) z → Keyed i (entered t none) ω₁ z := fun z hz =>
    .inr ⟨t.count, Nat.lt_succ_self _, by simpa [hω, entered, St.put] using hz⟩
  have k0 : Tabs i a b (entered t none) ω₁ T T' := h.enter (by simp [hg]) (hides_new h1 h2 h3 h4)
  have k1 := k0.add_hidden (z := cell (.token g i fr)) (own _ rfl) (Old.none h1 rfl) (fun _ _ => id) (v := lb) (not_hits rfl)
  have k2 := k1.add_hidden (z := .inr (.inr lb)) (.inl ⟨_, rfl⟩) (by rw [update_of_ne (by simp)]; exact h0) (fun _ _ => id) (v := tk)
    (not_hits rfl)
  have k3 : Tabs i a (b + 1 + 1 + ρ.K) (entered t none) ω₁ S T' := by
    have := k2.add_draws (k := t.count) (Nat.lt_succ_self _) (s := false) (s' := false) (by simp [entered, St.put]) 0 (fun j => by
      rw [update_of_ne (by simp), update_of_ne (by simp)]; exact Old.none h2 (by simp [hω, nameToken])) w
    have key : ∀ tk' : Dig, tk' = tk → ∀ U : Table D, puts ρ.K (fun j => cell (.draw tk' 0 j)) w U =
        puts ρ.K (fun j => cell (.draw tk 0 j)) w U := by rintro _ rfl _; rfl
    rwa [key _ (by simp [hω])] at this
  have k4 := k3.add_hidden (z := cell (.seeds tk)) (own _ rfl) ((keep _ (by simp) (by simp) (by simp)).trans (Old.none h2 rfl))
    (fun _ _ => id) (v := s) (not_hits rfl)
  have e4 : update S (cell (.seeds tk)) (some s) (cell (.low g i s.1)) = none := by
    rw [update_of_ne (by simp), keep _ (by simp) (by simp) (by simp)]; exact Old.none h3 rfl
  refine Below.fresh_unless (z := cell (.low g i s.1)) e4 (Hits (entered t none) _ _)
    (mean_hits (k4.size.trans (by exact_mod_cast (by omega : b + 1 + 1 + ρ.K + 1 ≤ Q))) hN _) fun lo hlo => ?_
  have k5 := k4.add_hidden (z := cell (.low g i s.1)) (own _ ⟨hg, rfl, rfl, rfl⟩) e4 (fun _ _ => id) hlo
  have e5 : update (update S (cell (.seeds tk)) (some s)) (cell (.low g i s.1)) (some lo) (cell (.high g i s.2)) = none := by
    rw [update_of_ne (by simp), update_of_ne (by simp), keep _ (by simp) (by simp) (by simp)]; exact Old.none h4 rfl
  refine Below.fresh_unless (z := cell (.high g i s.2)) e5 (Hits (entered t none) _ _)
    (mean_hits (k5.size.trans (by exact_mod_cast (by omega : b + 1 + 1 + ρ.K + 1 + 1 ≤ Q))) hN _) fun hi hhi => ?_
  have k6 := k5.add_hidden (z := cell (.high g i s.2)) (own _ ⟨hg, rfl, rfl, rfl⟩) e5 (fun _ _ => id) hhi
  refine Below.pure ⟨?_, ?_, (tabs_entered hg h.shape k6 ?_ (update_self ..) (fun n j hn => ?_) o rfl).mono (by omega)⟩
  · cases o <;> simp [result, landed, Function.comp_def]
  · simp only [landed, real_entered h.shape]
    rcases o with _ | y
    · rfl
    · simp only [result, Option.bind_some]
      cases made a.2 y lo hi <;> rfl
  · exact (update_of_ne (by simp) _ _).trans (update_self ..)
  · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), keep _ (by simp [hn]) (by simp) (by simp)]
    exact Old.none h2 rfl

theorem step_commit : StepAt D i a x .commit := by
  intro t T' b Q N hQ hN
  rcases hg : t.gid with _ | g
  · refine matches_plain (fun _ => 0) (fun ω T h => ?_) (fun r hr => ?_) (by simp)
    · simp only [answer, Levers.answer, St.real, hg, Option.isSome_none, Bool.false_eq_true, if_false, Option.elim_none]
      exact Below.pure ⟨rfl, by simp only [St.real, hg], h.mono le_self_add⟩
    · simp only [answer, hg, Option.isSome_none, Bool.false_eq_true, if_false] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
  have hN' : t.count + 1 ≤ N := hN
  refine matches_of (eagerCommit D a.2 t T') (fun _ => (Q + N) / 2 ^ 384 + (((Q + (0 : ℕ)) / 2 ^ 512) + ((Q + N) / 2 ^ 512 +
    (2 * ((Q + N) / 2 ^ 384) + (clash Q N + (clash Q N + 0)))))) (fun ω T h => ?_)
    (fun _ Φ hΦ => (commit_law (by simp [hg]) Φ hΦ).le) ?_
  · have hT : Tab.size T ≤ Q := h.size.trans (by exact_mod_cast le_self_add.trans hQ)
    have e : Levers.answer D i a x .commit (t.real ω) = (fun r => (r.map (·.1), { t.real ω with
        sessions := (t.real ω).sessions ++ (r.map (.committed ·.2)).toList })) <$> (Levers.commit D i a.2 g).run := by
      show Option.elim t.gid _ _ = _
      rw [hg]; rfl
    rw [e, ← id_map (eagerCommit D a.2 t T' ω)]
    refine Below.map (mid := fun r r' => After i a (b + cost (ρ := ρ) .commit) r'.2 ((r.1.map (·.1), { t.real ω with
      sessions := (t.real ω).sessions ++ (r.1.map (.committed ·.2)).toList }), r.2) r'.1) ?_ fun _ _ c => c
    rw [commit_run]
    refine (Below.sample (e := fun fr => ind (Old T t.count nameFresh (fun k => (ω k).fresh) fr) + _) _
      fun fr _ => Below.unless _ fun h1 => ?_).weaken (by
        rw [mean_add_const]; exact add_le_add (card_Seed ▸ mean_old hT (le_self_add.trans hN') _ _) le_rfl)
    refine Below.fresh_unless (z := cell (.token g i fr)) (Old.none h1 rfl) (Old T 0 nameLabel fun _ => 0)
      (card_Dig ▸ mean_old hT le_rfl _ _) fun lb h0 => ?_
    refine Below.fresh_unless (z := .inr (.inr lb)) ((update_of_ne (by simp) _ _).trans (Old.none h0 rfl))
      (Old T t.count nameToken fun k => (ω k).tk) (card_Dig ▸ mean_old hT (le_self_add.trans hN') _ _) fun tk h2 => ?_
    have inj : Injective fun j : Fin ρ.K => cell (.draw tk 0 j) := fun _ _ e => by simpa using e
    refine Below.puts inj (fun j => by rw [update_of_ne (by simp), update_of_ne (by simp)]; exact Old.none h2 rfl) D.coins (fun _ v => v)
      (fun _ => (PMF.map_id _).symm) fun w => ?_
    have := below_streams w hg h hQ hN' h1 (Old.none h0 rfl) h2 (every fun j => D.nonce a.2 (w j))
    refine Below.congr (d := (every fun j => D.nonce a.2 (w j)).elim (pure none) fun y => streams D i g tk (result a.2 tk (some y))) ?_ ?_ rfl
    · revert this
      rcases every fun j => D.nonce a.2 (w j) with _ | y <;> intro this
      · refine Below.early (streams D i g tk fun _ _ _ => ()) (this.congr ?_ rfl)
        simp only [streams, bind_assoc, pure_bind]; rfl
      · exact this
    · rw [run_bind, run_each_pure (v := fun j => D.nonce a.2 (w j)) fun j => ?_, PMF.pure_bind]
      rw [run_map]
      exact (congrArg _ (run_known (puts_self inj _ j))).trans (PMF.pure_map _ _)
  · have h7 : (7 : ℝ≥0∞) ≤ cost (ρ := ρ) .commit := by exact_mod_cast (by omega : 7 ≤ ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2))
    rw [mean_const]
    calc _ ≤ 7 * (guess N + clash Q N) + stale Q := by
          simp only [guess, clash, stale, Nat.cast_zero, add_zero, div_eq_mul_inv]
          generalize (2 ^ 384 : ℝ≥0∞)⁻¹ = u; generalize (2 ^ 512 : ℝ≥0∞)⁻¹ = v
          exact le_self_add.trans_eq (b := _ + (4 * N * u + (5 * Q + 4 * N) * v)) (by ring)
      _ ≤ _ := by simp only [Move.isOracle, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]; gcongr
end RimeCapped.Levers.Mid
