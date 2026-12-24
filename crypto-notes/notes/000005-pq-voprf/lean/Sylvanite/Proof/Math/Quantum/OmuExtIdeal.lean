import Sylvanite.Proof.Math.Quantum.OmuExtReal
import Sylvanite.Proof.Math.Quantum.OmuPlay
import Sylvanite.Proof.Math.Quantum.Rt
/-! The game inside the extractor is the game against the server that answers from witnesses. -/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q} {α : Type}

theorem Ends.support {Q σ : Type} {R : Q → Type} {P : α → Prop} {c : Comp Q R α} (hc : c.Ends P)
    (h : ∀ q, σ → PMF (R q × σ)) (s : σ) : ∀ o ∈ (c.run h s).support, P o.1 := by
  induction hc generalizing s with
  | pure a ha => intro o ho; obtain rfl : o = (a, s) := by simpa using ho
                 exact ha
  | query q k _ ih =>
    intro o ho
    obtain ⟨_, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ _ o ho
  | sample p k _ ih =>
    intro o ho
    obtain ⟨_, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ _ o ho

theorem run_under {Q Y Y' σ : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}
    (H : ∀ q, R q) (F : ∀ y, RY' y) (k : ∀ y, σ → Comp Y' RY' (RY y × σ)) (c : Prog R M Y RY α)
    (ψ : Ket M.W) (s : σ) :
    (c.sim (under k) s).run (fixAt H fun y (u : Unit) => PMF.pure (F y, u)) (ψ, ()) =
      (c.run (fixAt H fun y s => (k y s).eval F) (ψ, s)).map
        fun o => ((o.1, o.2.2), o.2.1, ()) := by
  rw [run_sim, ← run_map_state' (h := fixAt H fun y s => (k y s).eval F)
    (fun x : Ket M.W × σ => (x.2, x.1, ())) _ c (ψ, s), PMF.map_comp]
  · rfl
  rintro ((I | q) | y) ⟨ψ, s⟩
  · simp [compose, under, fixAt, PMF.map_comp, Function.comp_def]
  · simp [compose, under, fixAt, PMF.pure_map]
  · simp [compose, under, inProg, fixAt, run_fixAt_liftR, eval_eq_run, PMF.map_comp,
      Function.comp_def]

variable (sk : S.ServerKey) (H : ∀ q, S.R q)

/-- The hash function and the symbols of the key. -/
def hsym : ∀ x : S.HS, S.HSR x
  | .inl q => H q
  | .inr s => symK sk.coins.k s

noncomputable def g₀ : ∀ y : S.Q ⊕ S.WitQ, Unit → PMF (SumR S.R S.WitR y × Unit) := fun y u =>
  (ProofSys.serve₂ (decServer sk) y u).eval H
noncomputable def g₁ : ∀ y : S.Q ⊕ S.WitQ, S.WState → PMF (SumR S.R S.WitR y × S.WState) :=
  fun y s => (witServer sk.pub y s).eval (hsym sk H)

theorem eval_checkMS (tag input out) : (checkMS sk.kid tag input out).eval (hsym sk H) =
    ((fun o => decide (o = some out)) <$> S.direct sk tag input).eval H := by
  simp only [checkMS, direct, prf, hash, eval_bind, eval_map, eval_liftL, eval_ask, PMF.pure_bind,
    hsym]
  cases S.H.toH (H (.inl (.ht sk.kid tag))) with
  | none => simp [PMF.pure_map]
  | some h =>
    simp only [eval_bind, eval_liftL, eval_liftR, eval_ask, PMF.pure_bind, hsym, symK,
      chi_eq_zero_iff]
    split <;> simp [PMF.pure_map, eval_liftL, hsym]

/-- The cached pairs explain what the key decrypts. -/
def SeenAt (s : S.WState) : Prop :=
  ∀ tag ct μγ, s.seen tag ct = some μγ → ∃ h, S.H.toH (H (.inl (.ht sk.kid tag))) = some h ∧
    ∀ j, decrypt sk.coins.S ct j = μγ.1 j * S.P.tagKey sk.coins.k h + μγ.2 j

theorem g_eval (hk : Decrypts sk) {s : S.WState} (hs : SeenAt sk H s) {tag ct w h} (w₀)
    (hh : S.H.toH (H (.inl (.ht sk.kid tag))) = some h) (hw : w.Short sk.full h ct) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.1.isSome ∧
        o'.2.cnt = Function.update s.cnt tag (s.cnt tag + 1) ∧ SeenAt sk H o'.2) 0
      (g₀ sk H (.inr (.eval tag ct w₀)) ()) (g₁ sk H (.inr (.eval tag ct w)) s) := by
  have hw' : w.Short sk.pub.full h ct := hw
  simp only [g₀, g₁, ProofSys.serve₂, decServer, witServer, hash, eval_bind, eval_map, eval_liftL,
    eval_ask, PMF.pure_bind, hsym]
  erw [hh]
  simp only [hw', not_true, if_false, eval_bind, eval_liftL, eval_liftR, hsym]
  generalize hμ : (s.seen tag ct).getD _ = μγ
  have hz : ∀ j, decrypt sk.coins.S ct j = μγ.1 j * S.P.tagKey sk.coins.k h + μγ.2 j := by
    subst hμ
    cases hsn : s.seen tag ct with
    | none => exact hk h _ _ (S.H.toH_short _ _ hh) hw
    | some μγ =>
      obtain ⟨h', e₂, e₃⟩ := hs _ _ _ hsn
      obtain rfl : h' = h := Option.some.inj (e₂.symm.trans hh)
      exact e₃
  rw [eval_forFin_pure _ _ (fun j => S.P.chi (decrypt sk.coins.S ct j))
    fun j => by rw [eval_symbol, hz], PMF.pure_bind, respondSym_chi]
  refine .of_map _ _ _ fun r _ => ⟨rfl, rfl, rfl, fun t c μγ' e => ?_⟩
  dsimp only at e
  split at e
  · rename_i htc
    obtain ⟨rfl, rfl⟩ := htc
    obtain rfl := Option.some.inj e
    exact ⟨h, hh, hz⟩
  · exact hs _ _ _ e

theorem g_check (tag input out) (s : S.WState) : g₁ sk H (.inr (.check tag input out)) s =
    (g₀ sk H (.inr (.check tag input out)) ()).map fun o => (o.1, s) := by
  simp only [g₀, g₁, ProofSys.serve₂, decServer, witServer, eval_map, PMF.map_comp]
  erw [eval_checkMS, eval_map, PMF.map_comp]
  rfl

variable {X : S.QExtractor} {dl cm : ℕ → ℕ → ℝ≥0∞} (hX : X.Sound S.RelCl dl cm)
  {N : Reg (S.cl.Q ⊕ S.Q)}

variable (X) in
/-- The extractor under `H`, with `g` for its classical calls. -/
noncomputable def gX {σ : Type} (g : ∀ y : S.Q ⊕ S.WitQ, σ → PMF (SumR S.R S.WitR y × σ)) :=
  compose (X.step (fun _ => sk.full) (M := N)) (fixAt H g)

include hX

omit hX in
theorem gX_silent (x) (hx : ∀ t, ∃ n ≤ 1,
      (X.step (fun _ => sk.full) (M := N) x t).Cost (weight 1 fun _ => 2) n) (t ψ s) :
    gX sk H X (g₁ sk H) x (t, ψ, s) =
      (gX sk H X (g₀ sk H) x (t, ψ, ())).map fun o => (o.1, o.2.1, o.2.2.1, s) := by
  obtain ⟨n, hn, h⟩ := hx t
  simp only [gX, compose]
  rw [run_fixAt_silent H _ (g₀ sk H) h hn ψ s (), PMF.map_comp, PMF.map_comp]
  rfl

theorem gX_hash {σ : Type} {g : ∀ y : S.Q ⊕ S.WitQ, σ → PMF (SumR S.R S.WitR y × σ)}
    (hg : ∀ q s, g (.inl q) s = PMF.pure (H q, s)) (q s) :
    gX sk H X (N := N) g (.inr (.inl (.inr q))) s = PMF.pure (H q, s) := by
  simp [gX, compose, hX.hash, fixAt, hg, PMF.pure_map]

theorem gX_pass {σ : Type} (g : ∀ y : S.Q ⊕ S.WitQ, σ → PMF (SumR S.R S.WitR y × σ)) (y s) :
    gX sk H X (N := N) g (.inr (.inr (.inr y))) s =
      (g (.inr y) s.2.2).map fun o => (o.1, s.1, s.2.1, o.2) := by
  simp [gX, compose, hX.pass, fixAt, PMF.map_comp, Function.comp_def]

theorem gX_wit {σ : Type} (g : ∀ y : S.Q ⊕ S.WitQ, σ → PMF (SumR S.R S.WitR y × σ)) (v s) :
    ∀ o ∈ (gX sk H X (N := N) g (.inr (.inr (.inl v))) s).support,
      ∀ w, o.1 = some w → S.RelCl v.1 sk.full w := by
  intro o ho
  rw [gX, compose, PMF.support_map] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  exact Ends.support (hX.wit (fun _ => sk.full) N v s.1) (fixAt H g) s.2 o ho

omit hX in
theorem g₀_hash (q s) : g₀ sk H (.inl q) s = PMF.pure (H q, s) := by
  simp [g₀, ProofSys.serve₂, PMF.pure_map]
omit hX in
theorem g₁_hash (q s) : g₁ sk H (.inl q) s = PMF.pure (H q, s) := by
  simp [g₁, witServer, eval_liftL, hsym, PMF.pure_map]

/-- The two runs are in step. -/
def StepX {τ κ : Type} (s : (S.H.Tag → ℕ) × τ × κ × Unit)
    (s' : (S.H.Tag → ℕ) × τ × κ × S.WState) : Prop :=
  s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ s'.2.2.2.cnt = s.1 ∧ SeenAt sk H s'.2.2.2

theorem step_lift (hk : Decrypts sk) (x : Op S.R M ⊕ S.OQ) (s s') (hs : StepX sk H s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ StepX sk H o.2 o'.2) 0
      (compose (fun x n => (trans accB sk.kid x n).subst S.cl.verdict) (gX sk H X (g₀ sk H)) x s)
      (compose (trans id sk.kid) (gX sk H X (g₁ sk H)) x s') := by
  obtain ⟨n, t, ψ, ⟨⟩⟩ := s
  obtain ⟨n', t', ψ', ws⟩ := s'
  obtain ⟨rfl, rfl, rfl, hc, hs⟩ := hs
  dsimp only at hc hs
  subst hc
  have op : ∀ o t, ∃ n ≤ 1, (X.step (fun _ => sk.full) (M := regV M) (.inl o) t).Cost
      (weight 1 fun _ => 2) n := fun o t => ⟨_, by cases o <;> simp [weight], hX.op _ _ o t _⟩
  rcases x with (I | q) | (q | q | q) | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · simp only [compose, trans, subst_map, subst_ask, ProofSys.verdict, run_map, run_ask]
    rw [gX_silent sk H _ (op _)]
    simp only [PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
  · simp only [compose, trans, subst_map, subst_ask, ProofSys.verdict, run_map, run_ask]
    rw [gX_silent sk H _ (op _)]
    simp only [PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨trivial, rfl, rfl, rfl, rfl, hs⟩
  · simp only [compose, trans, transC, askV, liftL, liftR, subst_map, subst_ask, ProofSys.verdict,
      run_map, run_ask, gX_hash sk H hX (g₀_hash sk H), gX_hash sk H hX (g₁_hash sk H),
      PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
  · simp only [compose, trans, transC, askV, liftL, liftR, subst_map, subst_ask, ProofSys.verdict,
      run_map, run_ask]
    rw [gX_silent sk H _ fun t => ⟨0, zero_le_one, hX.own _ _ q t _⟩]
    simp only [PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
  · simp only [compose, trans, transC, askV, liftL, liftR, subst_map, subst_ask, ProofSys.verdict,
      run_map, run_ask, gX_hash sk H hX (g₀_hash sk H), gX_hash sk H hX (g₁_hash sk H),
      PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
  · simp only [compose, trans, transC, askV, liftL, liftR, subst_bind, subst_ask, ProofSys.verdict,
      run_bind, run_ask, gX_hash sk H hX (g₀_hash sk H), gX_hash sk H hX (g₁_hash sk H),
      PMF.pure_bind]
    cases hh : S.H.toH (H (.inl (.ht sk.kid tag))) with
    | none =>
      simp only [pure_def, subst_pure, run_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
    | some h =>
      simp only [callVer, subst_bind, subst_ask, ProofSys.verdict, run_bind, run_ask,
        run_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
      rw [gX_silent sk H _ fun t => ⟨0, zero_le_one, hX.ver _ _ _ t _⟩, PMF.bind_map]
      refine .bind_same _ fun o ho => ?_
      have hw := gX_wit sk H hX (g₀ sk H) (⟨sk.kid, tag, h, req.ct⟩, req.π) (t', ψ', ()) o ho
      clear ho
      obtain ⟨_ | w, t, ψ, ⟨⟩⟩ := o
      · simp only [Option.isSome, accB, Function.comp_def, id, Bool.false_eq_true, if_false,
          pure_def, subst_pure, run_pure, PMF.pure_map]
        exact .pure ⟨rfl, rfl, rfl, rfl, rfl, hs⟩
      · simp only [Option.isSome_some, accB, Function.comp_def, id, if_true, callW, subst_bind,
          subst_ask, ProofSys.verdict, run_bind, run_ask, gX_pass sk H hX, PMF.bind_map,
          PMF.map_bind, pure_def, subst_pure, run_pure, PMF.pure_map]
        refine (add_zero (0 : ℝ≥0∞)) ▸ (g_eval sk H hk hs _ hh (hw w rfl)).bind ?_
        rintro ⟨r, ⟨⟩⟩ - ⟨_, ws'⟩ - ⟨rfl, h1, h2, h3⟩
        dsimp only at h1 h2 h3
        exact .pure ⟨rfl, rfl, rfl, rfl, by simp only [h1, h2, if_true], h3⟩
  · simp only [compose, trans, transC, callW, liftR, subst_map, subst_ask, ProofSys.verdict,
      run_map, run_ask, gX_pass sk H hX, g_check, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, hs⟩

theorem run_allX (tag) (l : List (S.H.Input × S.H.Out)) (s) :
    ((liftR (allC (l.map fun io => callW (β := Bool) (.check tag io.1 io.2))) :
        VProg M Bool Bool).subst S.cl.verdict).run (gX sk H X (g₀ sk H)) s =
      ((allC (l.map fun io => checkMS sk.kid tag io.1 io.2)).eval (hsym sk H)).map (·, s) := by
  induction l with
  | nil => simp [allC, liftR, PMF.pure_map]
  | cons io l ih =>
    simp only [liftR, callW] at ih
    simp only [List.map_cons, allC, liftR, callW, subst_bind, run_bind]
    erw [subst_ask]
    simp only [ProofSys.verdict, run_ask, gX_pass sk H hX, g₀, ProofSys.serve₂, decServer,
      eval_bind, eval_map, eval_checkMS, PMF.bind_map, PMF.map_bind, Function.comp_def]
    congr 1; funext o
    erw [ih]
    simp [PMF.bind_map, PMF.pure_map, Function.comp_def]

theorem eval_extract (hk : Decrypts sk) (A : S.QOmuAdv M) :
    Pr (((den (fun q => ask (R := SumR S.R S.WitR) (.inl q)) (((A.whole sk.pub).subst
        S.cl.verdict).sim (X.step fun _ => sk.full) X.init)).sim
        (ProofSys.serve₂ (decServer sk)) ()).eval H) (fun o => X.ok o.1.2 ∧ o.1.1 = true) ≤
      Pr ((den ask ((A.extract X).play.withSym (symK sk.coins.k) sk.pub)).eval H) (· = true) := by
  have e : Pr ((den ask ((A.extract X).play.withSym (symK sk.coins.k) sk.pub)).eval H) (· = true)
      = Pr (((A.extract X).play sk.pub).run
        (fixAt H fun y (u : Unit) => PMF.pure (hsym sk H y, u)) ((X.reg (regV M)).init, ()))
        (·.1 = true) := by
    have := congrArg (Pr · (·.1 = true)) (eval_eq_run H
      (den ask ((A.extract X).play.withSym (symK sk.coins.k) sk.pub)) ())
    rw [run_den_at (H := H) (fun q s => by simp)] at this
    simp only [Pr_map] at this
    rw [← this, After.withSym, run_subst]
    congr 2
    funext x ⟨ψ, u⟩
    rcases x with o | q | s
    · cases o <;> simp [underS, fixAt]
    · simp [underS, run_fixAt_liftR, fixSym, fixAt, hsym]
    · simp [underS, run_fixAt_liftR, fixSym, fixAt, hsym]
  rw [e, eval_sim]
  change Pr (Comp.run (g₀ sk H) _ _) _ ≤ _
  rw [run_den_at (H := H) (fun q s => by rw [run_ask, g₀_hash]), Pr_map, run_sim, Pr_map]
  simp only [WAdv.play, run_bind]
  erw [run_under]
  simp only [run_bind, QOmuAdv.extract, QOmuAdv.whole, subst_bind, subst_sim,
    run_map, run_sim, pr_bind_ex, ex_map]
  refine le_of_le_of_eq (run_lift_zero (StepX sk H) (step_lift sk H hX hk) (A sk.pk sk.π)
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ e => by simp at e⟩ _ _ (fun _ => Pr_le_one _ _) ?_) (add_zero _)
  rintro ⟨fg, n, t, ψ, ⟨⟩⟩ ⟨fg', n', t', ψ', ws⟩ ⟨h1, h2, h3, h4, hc, -⟩
  dsimp only [finalC] at h1 h2 h3 h4 hc ⊢
  subst h1 h2 h3 h4 hc
  split
  · erw [run_allX sk H hX, Pr_map]
    rename_i h1
    by_cases hok : X.ok t' = true
    · simp only [hok, if_true, h1, inProg, run_fixAt_liftR, eval_eq_run, Pr_map, true_and]
      exact le_rfl
    · exact (pr_eq_zero fun _ _ h => hok h.1).le.trans zero_le
  · simp [liftR]

end Sylvanite.Suite
