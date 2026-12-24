import Sylvanite.Witness.ClientRom
/-! How often the steps of the client witnesses fail, over typed random oracles. -/
open ENNReal Matrix
namespace Sylvanite.Witness
open Suite Seeding Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk}
  {ε εt ε₁ εT f a δ η : ℝ≥0∞} {cp cv cpk cvk : ℕ}

/-- The chance of `false` with typed random oracles. -/
noncomputable def fails (c : Z.M Bool) : ℝ≥0∞ := Pr (out (unif Z.R) c []) (· = false)

theorem fails_eq (c : Z.M Bool) : fails c = Pr (c.run Z.rom Z.noLogs) (·.1 = false) := by
  rw [fails, out, Seeding.run_rom, Pr_map]

/-- KeyGen, then `k`. -/
noncomputable def keyed (k : S.ServerKey → Z.M Bool) : Z.M Bool := fullKey Z >>= fun o => o.elim (pure false) k

/-- Does Blind return, with `ρ rnd` for `rnd`? -/
noncomputable def returns (ρ : Z.Sd → Z.Sd) (ck : S.ClientKey) (t : S.H.Tag) (xs : S.Inputs) : Z.M Bool :=
  coin (PMF.uniformOfFintype Z.Sd) >>= fun r => (·.isSome) <$> Z.blind ck t xs (ρ r)

open Classical in
/-- Blind on `r` with the client key `p.1` returns, and the blind of slot `i` is not `p.2`. -/
noncomputable def misses (r : Z.Sd) (t : S.H.Tag) (xs : S.Inputs) (i : Fin S.P.nMain)
    (p : S.ClientKey × S.P.F) : Z.M Bool :=
  (fun o => decide (∃ a, o = some a ∧ a.2.blind (S.P.main i) ≠ p.2)) <$> Z.blind p.1 t xs r

section
variable (hZ : Z.Faithful Dcl Dpk ε) (hc : S.cl.Costs cp cv) {T₁ : ℕ} (hf : S.BlindFails T₁ f)
  (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT) {T : ℕ} (hT₁ : T ≤ T₁)
include hZ hc hf ht hs hT₁

theorem honest_fails (hW : W.Inj) (hk : S.pk.Costs cpk cvk) {T₀ : ℕ} (ha : S.KeyRate T₀ a)
    (h₀ : S.P.keyTries * (cpk + 1) ≤ T₀) (hT : honestCost S cp cpk ≤ T) (t xs) :
    fails (keyed fun sk => Z.blindOnly sk t xs) ≤ (1 - a) ^ S.P.keyTries + Z.keyErr ε 0
      + (f ^ S.P.blindTries + (0 + (1 + S.P.nMain + S.P.nMain * 2) : ℕ) * stuckRate εt ε₁ εT T
        + Z.seedErr ε T) := by
  refine le_trans (le_of_eq ?_) (pr_upTo (W := W) hZ hc hk ha h₀ hf ht hs (q := 0)
    (A := fun _ _ => pure (W.tag t, W.inputs xs)) (fun _ _ => .pure _ _) (by omega) hT₁)
  have h : Admissible W (W.tag t) (W.inputs xs) := ⟨⟨_, rfl⟩, _, rfl⟩
  rw [fails_eq]
  simp only [keyed, fullKey, upTo, bind_assoc, bind_map_left, pure_bind, dif_pos h]
  congr 3; funext s; congr 1; funext o
  rcases o with _ | ⟨a, sk⟩
  · rfl
  · simp only [Option.map_some, Option.elim_some, pure_bind, Sum.elim_inr, hW.tag h.1.choose_spec,
      hW.inputs h.2.choose_spec]

variable {X : Type} {c : Z.M (Option X)} {q : ℕ} (hq : c.QBound q)
  (hT : q + 3 * (1 + S.P.nMain + S.P.blindTries * cp) ≤ T)
include hq hT

theorem blind_fails (ck : X → S.ClientKey) (t xs) :
    fails (c >>= fun o => o.elim (pure true) fun x => returns id (ck x) t xs)
      ≤ f ^ S.P.blindTries + (q + (1 + S.P.nMain + 0) : ℕ) * stuckRate εt ε₁ εT T + Z.seedErr ε T := by
  refine le_trans (le_of_eq ?_) (pr_choice hZ hc hf ht hs (k := 0) ck (fun _ => t) (fun _ => xs)
    (K := fun _ r => pure r.2.isSome) (m := 0) (n := 0) hq
    (fun _ _ => .pure _ _) (fun _ _ => .pure _ _) (fun _ _ => .pure _ _) (fun x r L hr o ho e => ?_)
    (s := Z.noLogs) ⟨le_rfl, le_rfl, le_rfl⟩ (by simp [Stuck]) (by omega) hT₁)
  · rw [fails_eq]
    simp only [returns, Seeding.blind, Functor.map_map, bind_assoc]
    rfl
  · obtain rfl : o = (r.2.isSome, L) := by simpa using ho
    simp [hr] at e
end

theorem fixed_fails (hZ : Z.Faithful Dcl Dpk ε) (hδ : Spreads S δ) {c : Z.M (Option (S.ClientKey × S.P.F))}
    {T} (hq : c.QBound T) {xs} (hh : c.Cost (wHedge xs) 0) (r t i) :
    fails (c >>= fun o => o.elim (pure true) (misses r t xs i))
      ≤ fails (c >>= fun o => o.elim (pure true) fun p => returns id p.1 t xs)
        + (Z.seedErr ε T + S.P.blindTries * δ + Z.seedErr ε T) := by
  rw [fails_eq, fails_eq, run_bind, run_bind, pr_bind_ex, pr_bind_ex]
  refine ex_le_add _ fun o ho => ?_
  have hw := (Small.run hq (n := 0) ⟨le_rfl, le_rfl, le_rfl⟩ o ho).2.2
  have hu := Unhedged.run hh o ho
  obtain ⟨_ | ⟨ck, v⟩, s⟩ := o
  · exact le_self_add
  have h1 := (fixed_close hZ ck t xs r hu (hw.trans_eq (zero_add T))
    fun o => o.2 = none ∨ ∃ a, o.2 = some a ∧ a.2.blind (S.P.main i) = v).1
  have h2 := (blindN_CC hZ T 0 ck t xs _ .pure (fun _ => .pure _ _) s (hw.trans_eq (zero_add T)) (·.2 = none)).2
  have h3 := pr_blind_eq hδ ck t xs i v s.1
  rw [bind_pure', bind_pure'] at h2
  simp only [Pr_map] at h1 h2
  calc _ ≤ _ := by
        simp only [Option.elim_some, misses, Seeding.blind, run_map, Pr_map]
        refine Pr_mono _ fun o _ e => ?_
        rcases e' : o.1.2 with _ | a
        exacts [.inl rfl, .inr ⟨a, rfl, by simpa [e'] using e⟩]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add ((Pr_or ..).trans (add_le_add h2 (show _ ≤ S.P.blindTries * δ by
        rw [run_lift_quiet ((quiet_blindN ..).mono_weight wKid_le), Pr_map]; exact h3))) le_rfl
    _ = _ := by
        simp only [Option.elim_some, returns, Seeding.blind, Functor.map_map, coin_bind, run_sample, pr_bind_ex,
          run_map, Pr_map, id, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, seedErr, add_assoc, add_zero]
        rfl

/-! ### A key aimed at a point -/

open Classical in
/-- Whether a KeyGen attempt on the given secrets succeeds. -/
noncomputable def passes (x : S.H.Seed × S.P.KeyCoins × S.pk.Mask × Option Z.CPk) : S.M Bool := do
  let some A := S.H.toA (← hash (.expA x.1)) | pure false
  if ¬ (S.cert x.2.1.wit ∧ x.2.1.K2) then pure false else
  let some r := x.2.2.2 | pure false
  (·.isSome) <$> liftPk (Z.provePk ⟨x.1, x.2.1.pub A⟩ A x.2.1.wit x.2.2.1 r)

theorem run_passes {Q σ : Type} {R : Q → Type} (g : ∀ q, Comp Q R (S.R q)) (h : ∀ q, σ → PMF (R q × σ))
    (u : S.P.KeyCoins → S.P.KeyCoins) (t : Z.KT) (s : σ) :
    (((({ Z with keyCoins := fun t => u (Z.keyCoins t) } : Seeding S).keyAttempt t).subst g).run h s).map
        (·.1.isSome) =
      (((passes (Z := Z) (Z.rho t, u (Z.keyCoins t), Z.keyMask t, Z.keyProver t)).subst g).run h s).map Prod.fst := by
  simp only [Seeding.keyAttempt, passes, subst_bind, run_bind, PMF.map_bind]
  congr 1; funext o
  cases S.H.toA o.1 with
  | none => simp [PMF.pure_map]
  | some A =>
  dsimp only
  split_ifs
  swap; · simp [PMF.pure_map]
  cases Z.keyProver t with
  | none => simp [PMF.pure_map]
  | some r =>
  simp only [subst_bind, run_bind, PMF.map_bind, subst_map, run_map, PMF.map_comp]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | π, s'⟩
  · simp [PMF.pure_map]
  · simp [PMF.pure_map, PMF.map_bind]

theorem quiet_passes (x) : (passes (Z := Z) x).Cost (fun q => wKid q + wPt q) 0 := by
  refine .bind0 (Cost.ask _) fun r => ?_
  split
  · split_ifs
    · split
      · exact Cost.map (Cost.subst (fun q => Cost.ask (w := fun q => wKid q + wPt q) (.inr (.inr q))) (Cost.zero _)) _
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

/-- A point, negated and shifted, has almost the law of a key. -/
def Aims (S : Suite) (η : ℝ≥0∞) : Prop :=
  ∀ c, Close η ((PMF.uniformOfFintype S.H.R1).map fun r => -S.H.toX r - c) S.Dk

theorem aim_close (hη : Aims S η) (h) :
    Close η ((PMF.uniformOfFintype S.H.R1).bind fun r => S.keyCoins.map (withKey h (S.H.toX r))) S.keyCoins := by
  simp only [Suite.keyCoins, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]
  iterate 5 (rw [PMF.bind_comm]; refine Close.bind_left fun _ _ => ?_)
  simp only [piPMF_fin_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def, withKey, Fin.tail_cons, PMF.bind_const]
  rw [PMF.bind_comm, PMF.bind_comm S.Dk]
  refine Close.bind_left fun k _ => ?_
  convert (hη (h ⬝ᵥ k)).bind_same _ using 1
  rw [PMF.bind_map]; rfl

theorem aimed_fails (hZ : Z.Faithful Dcl Dpk ε) {T} (ha : S.KeyRate T a) (ht : S.TagFails εt) (hη : Aims S η)
    (κ t x) : fails ((·.isSome) <$> aimed Z W κ t x) ≤ εt + (1 - a + (ε + η + ε + ε)) := by
  classical
  let w : Z.Q → ℕ := Sum.elim wPt fun _ => 0
  let tup := fun (u : S.P.KeyCoins → S.P.KeyCoins) (t : Z.KT) => (Z.rho t, u (Z.keyCoins t), Z.keyMask t, Z.keyProver t)
  let p := fun y => ((passes (Z := Z) y).run S.rom S.noLogs).map Prod.fst
  let b := fun u => coin (PMF.uniformOfFintype Z.KT) >>= fun t => Z.lift (passes (tup u t))
  let k : S.H.RT → S.H.R1 → Z.M Bool := fun r r' => (S.H.toH r).elim (pure false) fun h => b (withKey h (S.H.toX r'))
  have hb : ∀ u, (b u).Cost w 0 := fun u => .sample _ _ _ fun _ =>
    pt_lift ((quiet_passes _).mono_weight fun _ => Nat.le_add_left ..)
  have hk : ∀ r r', (k r r').Cost w 0 := fun r r' => by
    simp only [k]; cases S.H.toH r; exacts [.pure _ _, hb _]
  have e0 : ∀ u, out (unif Z.R) (b u) [] = ((PMF.uniformOfFintype Z.KT).map (tup u)).bind p := fun u => by
    rw [out, Seeding.run_rom]; simp only [b]; rw [coin_bind, run_sample, PMF.map_bind, PMF.bind_map]
    congr 1; funext t
    rw [run_lift_quiet ((quiet_passes _).mono_weight fun _ => Nat.le_add_right ..), PMF.map_comp]; rfl
  have e1 : out (unif Z.R) ((·.isSome) <$> aimed Z W κ t x) [] = (PMF.uniformOfFintype S.H.RT).bind fun r =>
      (PMF.uniformOfFintype S.H.R1).bind fun r' => out (unif Z.R) (k r r') [] := by
    refine (Final.ro_eq_of_eval _ (c' := ask (Q := Z.Q) (.inl (.inl (.ht κ t))) >>= fun r =>
      ask (Q := Z.Q) (.inl (.inl (.h1 κ t x))) >>= k r) fun H _ => ?_).trans ?_
    · simp only [aimed, eval_map, eval_bind, Witness.eval_lift, eval_hash, eval_ask, PMF.pure_bind, k]
      rw [show induced H (.inl (.ht κ t)) = H (.inl (.inl (.ht κ t))) from rfl]
      cases S.H.toH (H (.inl (.inl (.ht κ t)))) with
      | none => exact PMF.pure_map ..
      | some h =>
        simp only [eval_bind, Witness.eval_lift, eval_point, PMF.pure_bind, publish, eval_map, attempt, eval_coin,
          PMF.map_comp, PMF.map_bind, Option.elim_some, b]
        congr 1; funext τ
        have := run_passes ask (fun q (u : Unit) => PMF.pure (induced H q, u)) (withKey h (S.H.toX (H (.inl (.inl (.h1 κ t x)))))) τ ()
        simp only [subst_ask_id, eval_eq_run, PMF.map_comp] at this
        refine Eq.trans ?_ (this.trans (PMF.map_id _))
        congr 1; funext o; simp
    · let w' : Z.Q → ℕ := fun | .inl (.inl (.ht ..)) => 1 | _ => 0
      have hw : ∀ q, w' q ≤ w q := by rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [w, w', wPt]
      refine (out_fresh (unif Z.R) (w := w') (q := .inl (.inl (.ht κ t))) one_ne_zero fun r =>
        .bind0 (Cost.ask (w := w') _) fun r' => (hk r r').mono_weight hw).trans ?_
      congr 1; funext r
      exact out_fresh (unif Z.R) (w := w) (q := .inl (.inl (.h1 κ t x))) one_ne_zero (hk r)
  rw [fails, e1]
  refine Pr_bind_le_add _ _ _ _ ht fun r hr => ?_
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hr
  simp only [k, hh, Option.elim_some, e0]
  let I := fun c : S.P.KeyCoins => (PMF.uniformOfFintype S.H.Seed).bind fun s =>
    S.DpkMask.bind fun m => Dpk.bind fun r => p (s, c, m, some r)
  have c1 : ∀ u, Close ε (((PMF.uniformOfFintype Z.KT).map (tup u)).bind p) ((S.keyCoins.map u).bind I) := fun u => by
    have := hZ.key.bind_same fun y => p (y.1, u y.2.1, y.2.2)
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at this ⊢
    rwa [PMF.bind_comm _ S.keyCoins] at this
  have c2 := (aim_close hη h).bind_same I
  have c3 := ((keyAttempt_RC hZ _ S.rom S.noLogs).map (·.1.isSome))
  rw [PMF.bind_bind] at c2
  have c4 : ((PMF.uniformOfFintype Z.KT).map (tup id)).bind p =
      ((coin (PMF.uniformOfFintype Z.KT) >>= Z.keyAttempt).run S.rom S.noLogs).map (·.1.isSome) := by
    rw [coin_bind, run_sample, PMF.map_bind, PMF.bind_map]
    congr 1; funext τ
    have := run_passes (Z := Z) ask S.rom id τ S.noLogs
    rw [subst_ask_id, subst_ask_id] at this
    exact this.symm
  have c5 := (((Close.bind_left fun r' _ => c1 (withKey h (S.H.toX r'))).trans c2).trans
    (PMF.map_id S.keyCoins ▸ c1 id).symm).trans (c4 ▸ c3)
  refine (c5 _).1.trans (add_le_add ?_ le_rfl)
  rw [Pr_map]
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top
    ((ha _ (leftover_nil _)).trans (Pr_le_one _ _))) ?_
  rw [← Pr_add_not (S.keyAttempt.run S.rom S.noLogs) fun o => o.1.isSome = true]
  exact add_le_add (ha _ (leftover_nil _)) (Pr_mono _ fun o _ e => by simp [e])

end Sylvanite.Witness
