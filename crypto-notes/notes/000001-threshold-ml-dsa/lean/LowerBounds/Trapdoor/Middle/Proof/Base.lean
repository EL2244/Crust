import LowerBounds.Trapdoor.Middle.Statement
import LowerBounds.Trapdoor.Proof.Mean
import Common.Laws
import Common.Ladder.Proof.Merge
import Common.Tools.Given
/-! # Means, runs and keys found by search

Tools for the middle-layer bound: means on supports, programs with no calls, the forging game of a forger with one
request, and that a secret key drawn given its public key has the joint distribution of key generation. -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle
open Classical Function Common
open scoped ENNReal
variable {α β : Type} {Γ : Scheme}

theorem ex_swap (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    (ex p fun a => ex q fun b => F a b) = ex q fun b => ex p fun a => F a b := by
  simp only [ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; ext b; congr 1; ext a; ring
theorem ex_le_on (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x ∈ p.support, F x ≤ G x) : ex p F ≤ ex p G :=
  ENNReal.tsum_le_tsum fun x => by
    by_cases hx : p x = 0
    · simp [hx]
    · gcongr; exact h x hx
theorem ex_eq_on (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x ∈ p.support, F x = G x) : ex p F = ex p G :=
  le_antisymm (ex_le_on p fun x hx => (h x hx).le) (ex_le_on p fun x hx => (h x hx).ge)
/-- One if the proposition holds, and zero if not. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem true_eq_ex (p : PMF Prop) : p True = ex p ind := by
  rw [apply_eq_ex]; congr 1; funext x; simp [ind]
theorem apply_eq_ind (p : PMF α) (a : α) : p a = ex p fun x => ind (x = a) := apply_eq_ex p a
theorem eq_of_ex {p q : PMF α} (h : ∀ F, ex p F = ex q F) : p = q := by
  ext a; rw [apply_eq_ex, apply_eq_ex q, h]

theorem distr_fst (p : Prog Empty (fun _ => Unit) α) : distr p = (lawWith Env.closed.answer p ()).map Prod.fst :=
  PMF.pure_bind _ _
theorem distr_ret' (a : α) : distr (.ret a) = PMF.pure a := by rw [distr_fst]; exact PMF.pure_map _ _
theorem distr_bind' (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    distr (p.bind f) = (distr p).bind fun a => distr (f a) := by
  simp only [distr_fst, PMF.bind_map]
  exact (congrArg (PMF.map Prod.fst) (Common.lawWith_bind (h := Env.closed.answer) p f ())).trans (PMF.map_bind _ _ _)
theorem distr_draw' (q : PMF α) (k : α → Prog Empty (fun _ => Unit) β) :
    distr (.draw q k) = q.bind fun a => distr (k a) := by
  simp only [distr_fst]; exact PMF.map_bind _ _ _
theorem distr_and' (p : Prog Empty (fun _ => Unit) Prop) (P : Prop) :
    distr (p.bind fun v => .ret (v ∧ P)) True = ind P * distr p True := by
  by_cases h : P
  · simp only [h, and_true]; rw [bind_ret, ind_true trivial, one_mul]
  · simp only [h, and_false]; rw [distr_bind']; simp only [distr_ret', PMF.bind_const]; simp [PMF.pure_apply, ind]

theorem snd_eq {X : Type} (V : Arg X) (L : X → Prop) (B : V.Par → PMF (X × V.Pf)) :
    V.snd L B = (ex V.gen fun p => ex (B p) fun t => ind (V.accepts p t.1 t.2 ∧ ¬ L t.1)).toReal := by
  rw [Arg.snd, true_eq_ex, ex_bind]; simp only [ex_map]

/-- A secret key drawn given its public key has the joint distribution of key generation. -/
theorem ex_secret (F : Γ.PK → Γ.SK → ℝ≥0∞) :
    (ex (distr Γ.keygen) fun k => ex (secretOf Γ k.1) (F k.1)) = ex (distr Γ.keygen) fun k => F k.1 k.2 := by
  conv_rhs => rw [← Ladder.map_bind_given (distr Γ.keygen) Prod.fst, ex_bind]
  rw [← ex_map (distr Γ.keygen) Prod.fst fun pk => ex (secretOf Γ pk) (F pk)]
  refine ex_eq_on _ fun pk hpk => ?_
  rw [secretOf, ex_map]
  exact ex_eq_on _ fun k hk => by rw [Ladder.given_spec _ _ hpk hk]

/-- The forging game of a forger with at most one request. -/
theorem euf_oneRequest (before : Γ.PK → PMF α) (request : α → Option Bytes)
    (after : Γ.PK → α → Option Γ.Sig → PMF (Bytes × Γ.Sig)) :
    Γ.euf Env.closed (oneRequest before request after) = (ex (distr Γ.keygen) fun k => ex (before k.1) fun a =>
      ex (match request a with | some m => distr (Γ.sign k.2 m) | none => PMF.pure none) fun σ =>
        ex (after k.1 a σ) fun f => ind (request a ≠ some f.1) * distr (Γ.verify k.1 f.1 f.2) True).toReal := by
  have e : Γ.euf Env.closed (oneRequest before request after) = (distr (Γ.keygen.bind fun k =>
      ((oneRequest before request after k.1).serve (Γ.oracle k.2) []).bind fun r =>
        (Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ r.1.1 ∉ r.2.map Prod.fst)) True).toReal := rfl
  rw [e, distr_bind', PMF.bind_apply]
  congr 1
  refine congrArg (ex _) (funext fun k => ?_)
  have e2 : ∀ g : (Bytes × Γ.Sig) × List (Bytes × Option Γ.Sig) → Prog Empty (fun _ => Unit) Prop,
      ((oneRequest before request after k.1).serve (Γ.oracle k.2) []).bind g = .draw (before k.1) fun a =>
      (Prog.serve (Γ.oracle k.2) (match request a with
        | some m => .ask (Sum.inr m) fun σ => sample (after k.1 a σ)
        | none => sample (after k.1 a none)) []).bind g := fun _ => rfl
  rw [e2, distr_draw', PMF.bind_apply]
  refine congrArg (ex _) (funext fun a => ?_)
  rcases h : request a with _ | m
  · rw [ex_pure]
    refine (congrArg (· True) (distr_draw' (after k.1 a none) _)).trans ?_
    refine congrArg (ex _) (funext fun f => ?_)
    refine (distr_and' _ _).trans ?_
    simp [ind]
  · have e3 : ∀ g : (Bytes × Γ.Sig) × List (Bytes × Option Γ.Sig) → Prog Empty (fun _ => Unit) Prop,
        (Prog.serve (Γ.oracle k.2) (.ask (Sum.inr m) fun σ => sample (after k.1 a σ) : Asks Γ _) []).bind g =
        (((Γ.sign k.2 m).bind fun s => .ret (s, [(m, s)])).bind fun r =>
          (sample (after k.1 a r.1) : Asks Γ _).serve (Γ.oracle k.2) r.2).bind g := fun _ => rfl
    refine (congrArg (fun p => distr p True) (e3 _)).trans ?_
    rw [Law.bind_assoc, Law.bind_assoc, distr_bind', PMF.bind_apply]
    refine congrArg (ex _) (funext fun σ => ?_)
    refine (congrArg (· True) (distr_draw' (after k.1 a σ) _)).trans ?_
    refine congrArg (ex _) (funext fun f => ?_)
    refine (distr_and' _ _).trans ?_
    simp [ind, eq_comm]

theorem nma_sample (q : Γ.PK → PMF (Bytes × Γ.Sig)) : Γ.nma Env.closed (fun pk => sample (q pk)) =
    (ex (distr Γ.keygen) fun k => ex (q k.1) fun f => distr (Γ.verify k.1 f.1 f.2) True).toReal := by
  have e : Γ.nma Env.closed (fun pk => sample (q pk)) = (distr (Γ.keygen.bind fun k =>
      .draw (q k.1) fun f => Γ.verify k.1 f.1 f.2) True).toReal := rfl
  rw [e, distr_bind', PMF.bind_apply]
  congr 1
  exact congrArg (ex _) (funext fun k => congrArg (· True) (distr_draw' _ _))

/-- Passing a bound from `[0, ∞]` to the reals. -/
theorem toReal_le_add {a b c : ℝ≥0∞} (h : a ≤ b + c) (hb : b ≤ 1) (hc : c ≤ 1) : a.toReal ≤ b.toReal + c.toReal := by
  have hb' := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hc' := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  rw [← ENNReal.toReal_add hb' hc']; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb', hc'⟩) h

/-- **Guessing a uniform value through a short one.** A guess that sees the salt through a value of `N` alone is right
with chance at most `card N / card Salt`. -/
theorem guess_le {Salt N : Type} [Fintype Salt] [Nonempty Salt] [Fintype N] (K : Salt → PMF N) (g : N → PMF Salt) :
    (ex (unif Salt) fun r => ex (K r) fun s => g s r) ≤ Fintype.card N / Fintype.card Salt := by
  have h1 : ∀ r, (ex (K r) fun s => g s r) ≤ ∑ s : N, g s r := fun r => by
    rw [ex, tsum_fintype]
    exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_left' (PMF.coe_le_one _ _)
  refine (ex_mono _ h1).trans ?_
  rw [ex]
  simp only [PMF.uniformOfFintype_apply]
  rw [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_comm]
  have : ∀ s : N, ∑ r, g s r = 1 := fun s => by rw [← (g s).tsum_coe, tsum_fintype]
  simp [this, div_eq_mul_inv, mul_comm]

/-- If each value that may come gives the bound, so does the mean, but for the chance that none comes. -/
theorem one_le_option (p : PMF (Option β)) (G : Option β → ℝ≥0∞) {d e : ℝ≥0∞} (hn : p none ≤ e)
    (h : ∀ b, some b ∈ p.support → 1 ≤ G (some b) + d) : 1 ≤ ex p G + d + e := by
  calc 1 = ex p fun _ => 1 := (ex_const _ _).symm
    _ ≤ ex p fun o => G o + d + ind (o = none) := ex_le_on _ fun o ho => by
        cases o with
        | none => simp [ind]
        | some b => simpa [ind] using h b ho
    _ = ex p G + d + p none := by rw [ex_add, ex_add, ex_const, ← apply_eq_ind]
    _ ≤ _ := by gcongr

theorem secret_support {pk : Γ.PK} (h : pk ∈ ((distr Γ.keygen).map Prod.fst).support) {sk : Γ.SK}
    (hs : sk ∈ (secretOf Γ pk).support) : (pk, sk) ∈ (distr Γ.keygen).support := by
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  rw [← Ladder.given_spec _ _ h hk]
  exact support_given_subset hk
theorem changed_gen {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt) : @Eq (PMF (V.Par × Γ.PK)) (V.changed ρ).gen
    (V.gen.bind fun p => (distr Γ.keygen).map fun k => (p, k.1)) := rfl
theorem changed_support {X Salt : Type} {V : Arg X} {ρ : Room Γ X V.Pf Salt} {p : V.Par × Γ.PK}
    (h : p ∈ @PMF.support (V.Par × Γ.PK) (V.changed ρ).gen) : p.2 ∈ ((distr Γ.keygen).map Prod.fst).support := by
  have h' : p ∈ (V.gen.bind fun p => (distr Γ.keygen).map fun k => (p, k.1)).support := changed_gen ρ ▸ h
  rw [PMF.mem_support_bind_iff] at h'
  obtain ⟨_, _, h⟩ := h'
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  rw [PMF.mem_support_map_iff]
  exact ⟨k, hk, rfl⟩
theorem ex_changed {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt) (F : V.Par × Γ.PK → ℝ≥0∞) :
    @ex (V.Par × Γ.PK) (V.changed ρ).gen F = ex V.gen fun p => ex (distr Γ.keygen) fun k => F (p, k.1) := by
  rw [changed_gen, ex_bind]; simp only [ex_map]
/-- A signature that the signer may give makes the changed verifier accept. -/
theorem accepts_join {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt) {η : ℝ} (hs : Signs Γ η) {pk : Γ.PK} {sk : Γ.SK}
    (hk : (pk, sk) ∈ (distr Γ.keygen).support) (p : V.Par) (x : X) (r : Salt) {σ : Γ.Sig}
    (h : some σ ∈ (distr (Γ.sign sk (ρ.enc (x, r)))).support) : (V.changed ρ).accepts (p, pk) x (ρ.join r σ) := by
  refine Or.inr ?_
  simp only [Room.spell, ρ.fits sk _ r σ h]
  exact (hs _ hk _).2 σ h

/-! ## The real game -/
section Real
variable {X P M : Type} {W₁ : Arg X} {W₂ : Arg (Mid W₁ P M)} (S : Layers W₁ W₂)
/-- The chance that the verifier accepts what the program sends, from the oracle's state `o`. -/
def acc (p₁ : W₁.Par) (p₂ : W₂.Par) (pp : P) (a : Prog S.Q S.A (Option S.Out)) (o : S.oracle.σ) : ℝ≥0∞ :=
  ((lawWith S.oracle.answer (a >>= S.verify p₁ p₂ pp) o).map Prod.fst) True
theorem acc_draw (p₁ p₂ pp) (q : PMF α) (k : α → Prog S.Q S.A (Option S.Out)) (o) :
    acc S p₁ p₂ pp (.draw q k) o = ex q fun a => acc S p₁ p₂ pp (k a) o :=
  congrArg (· True) (PMF.map_bind q (fun a => lawWith S.oracle.answer (k a >>= S.verify p₁ p₂ pp) o) Prod.fst)
theorem forges_eq (B : S.Attacker) : S.forges B = (ex S.oracle.start fun o => ex W₁.gen fun p₁ => ex W₂.gen fun p₂ =>
    ex (lawWith S.oracle.answer (S.setup p₁ p₂) o) fun r => acc S p₁ p₂ r.1 (B p₁ p₂ r.1) r.2).toReal := by
  have e : S.forges B = ((S.oracle.start.bind fun o => (W₁.gen.bind fun p₁ => W₂.gen.bind fun p₂ =>
      lawWith S.oracle.answer ((S.setup p₁ p₂).bind fun pp => B p₁ p₂ pp >>= S.verify p₁ p₂ pp) o).map Prod.fst)
      True).toReal := rfl
  rw [e]; congr 1
  simp only [PMF.map_bind, Common.lawWith_bind]
  rfl
/-- A bound at each point of the real game bounds the chance to forge. -/
theorem forges_ge (B : S.Attacker) {d : ℝ} (hd : 0 ≤ d) (h : ∀ p₁ ∈ W₁.gen.support, ∀ p₂ ∈ W₂.gen.support,
    ∀ o ∈ S.oracle.start.support, ∀ r ∈ (lawWith S.oracle.answer (S.setup p₁ p₂) o).support,
      1 ≤ acc S p₁ p₂ r.1 (B p₁ p₂ r.1) r.2 + ENNReal.ofReal d) : 1 - d ≤ S.forges B := by
  rw [forges_eq]
  have h1 : 1 ≤ (ex S.oracle.start fun o => ex W₁.gen fun p₁ => ex W₂.gen fun p₂ =>
      ex (lawWith S.oracle.answer (S.setup p₁ p₂) o) fun r => acc S p₁ p₂ r.1 (B p₁ p₂ r.1) r.2) + ENNReal.ofReal d := by
    have := ex_le_on S.oracle.start fun o ho => ex_le_on W₁.gen fun p₁ h₁ => ex_le_on W₂.gen fun p₂ h₂ =>
      ex_le_on _ fun r hr => h p₁ h₁ p₂ h₂ o ho r hr
    simpa only [ex_add, ex_const] using this
  have hb := ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_one S.oracle.start fun o => ex_le_one W₁.gen fun p₁ =>
    ex_le_one W₂.gen fun p₂ => ex_le_one (lawWith S.oracle.answer (S.setup p₁ p₂) o) fun r =>
      (PMF.coe_le_one _ _ : acc S p₁ p₂ r.1 (B p₁ p₂ r.1) r.2 ≤ 1))
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at this
  simp only [ENNReal.toReal_one] at this; exact sub_le_iff_le_add.2 this
theorem one_le_of_toReal {a : ℝ≥0∞} (ha : a ≤ 1) {d : ℝ} (h : 1 - d ≤ a.toReal) : 1 ≤ a + ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
end Real

end LowerBounds.Trapdoor.Middle
