import RerandomisableKeys.Extraction
/-! The signer as a Sig: sweep_law gives g1 for any finite-coin signer that realises the sweep; sweep_forge_bound for this signer. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset NegacyclicNorm
open scoped ENNReal
noncomputable def law {Ω Z : Type} [Fintype Ω] (g : Ω → Option Z) (z : Z) : ℝ≥0∞ := ∑ ω, if g ω = some z then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0
theorem ex_law {Ω Z : Type} [Fintype Ω] [Nonempty Ω] (g : Ω → Option Z) (F : Option Z → ℝ) (h : ∀ o, 0 ≤ F o) :
    ex (law g) (fun o => .ofReal (F o)) = .ofReal (avg fun ω => F (g ω)) := by
  have a : ∀ φ : Z → ℝ≥0∞, ∑' z, law g z * φ z = ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * (g ω).elim 0 φ := fun φ => by
    simp only [law, sum_mul]; rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine sum_congr rfl fun ω _ => ?_
    cases g ω with
    | none => simp
    | some v => rw [tsum_eq_single v fun z e => by simp [Ne.symm e]]; simp
  have b : 1 - ∑' z, law g z = ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * (g ω).elim 1 fun _ => 0 := by
    have := a fun _ => 1
    simp only [mul_one] at this
    refine ENNReal.sub_eq_of_eq_add' ENNReal.one_ne_top ?_
    rw [this, ← sum_add_distrib, sum_congr rfl (g := fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹) fun ω _ => by cases g ω <;> simp]
    simp [ENNReal.mul_inv_cancel]
  rw [ex, a, b, sum_mul, ← sum_add_distrib, avg, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => h _,
    ENNReal.ofReal_natCast, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun ω _ => by cases g ω <;> simp [mul_comm]
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {N : NegacyclicNorm.Neg d K} {ι κ : Type} [Fintype ι] [Fintype κ] (p : Par N ι κ)
  {Z I Kl : Type} [AddCommGroup Z] [Fintype I] (P : Kl → Pub Z I)
/-- A signer on finite coins whose sampler, table draws and test lie under the law of a sweep (any Wit) and miss at most dl of it (capped loops), and a simulator above T / γ on a box that holds the signer's outputs.
    l fixes class, build and r; ok(t, r) refuses. -/
structure Impl where
  (Mu Nn Sk : Type)
  [fN : Fintype Nn] [nN : Nonempty Nn] [fS : Fintype Sk] [nS : Nonempty Sk]
  sk : Sk → ι ⊕ κ → N.R
  skS : ∀ k, p.PS (sk k)
  ok : Kl → p.Y → Prop
  wit : ∀ l k, ok l (p.f (sk k)) → Wit (P l)
  hiF : Kl → p.Y → Z → p.W1
  y0 : Kl → Nn → Z
  tr : Kl → Sk → (I → Bool) → Nn → Option Z
  path : ∀ l k c y z, tr l k c y = some z → hiF l (p.f (sk k)) z = hiF l (p.f (sk k)) (y0 l y)
  real : ∀ l k h o, law (fun ω : (I → Bool) × Nn => (tr l k ω.1 ω.2).map (ω.1, ·)) o ≤
    (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * (wit l k h).pass (fun _ => o.1) fun z => if z = o.2 then 1 else 0
  dl : ℝ≥0∞
  miss : ∀ l k h, ∑' o : (I → Bool) × Z, (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * (wit l k h).pass (fun _ => o.1) (fun z => if z = o.2 then 1 else 0) ≤
    ∑' o, law (fun ω : (I → Bool) × Nn => (tr l k ω.1 ω.2).map (ω.1, ·)) o + dl
  sm : Kl → (I → Bool) × Nn → Option ((I → Bool) × Z)
  γ : ℝ
  γ1 : 1 ≤ γ
  box : Set Z
  inbox : ∀ l k c y z, tr l k c y = some z → z ∈ box
  above : ∀ l (o : (I → Bool) × Z), o.2 ∈ box → (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ *
    (if Fits (P l) (fun _ => o.1) (P l).l o.2 then (P l).D o.2 / (P l).W0 else 0) ≤ .ofReal γ * law (sm l) o
  rate : ∀ l, dl + (P l).d ≠ ⊤ ∧ ∑' o, law (sm l) o + (dl + (P l).d) ≤ ∑' o : (I → Bool) × Z, (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ *
    if Fits (P l) (fun _ => o.1) (P l).l o.2 then (P l).D o.2 / (P l).W0 else 0
  par : N.R → I → Bool
  Sp : N.R → Prop
  spec : ∀ z, Sp z → Spec N p.T0 z
  m : ℝ
  m0 : 0 ≤ m
  g2 : ∀ l t w, Pr (fun y => hiF l t (y0 l y) = w) ≤ m
attribute [instance] Impl.fN Impl.nN Impl.fS Impl.nS
variable {p P} [Fintype p.Y] (J : Impl p P)
noncomputable def Impl.out (l : Kl) (t : p.Y) (o : Option ((I → Bool) × Z)) : Oc Unit Z p.W1 × (I → Bool) :=
  o.elim (.rej (), default) fun o => (.ok o.2 (J.hiF l t o.2), o.1)
@[reducible] noncomputable def Impl.sig : Sig where
  toLin := lin p
  Mu := J.Mu; Kl := Kl; Nn := J.Nn; Ct := I → Bool; Sk := J.Sk; Rj := Unit; Rz := Z; Wp := p.W1
  fY := ‹Fintype p.Y›
  sk := J.sk; skS := J.skS; wp := Prod.fst
  sib c w := if h : J.Sp w.2 ∧ J.par w.2 = c then some ⟨w.2, J.spec _ h.1⟩ else none
  pt l t y := J.hiF l t (J.y0 l y)
  trial l k c y := (J.out l (p.f (J.sk k)) (if J.ok l (p.f (J.sk k)) then (J.tr l k c y).map (c, ·) else none)).1
  hide _ := default
  sim l t c y := J.out l t (if J.ok l t then J.sm l (c, y) else none)
  γ := J.γ; γ1 := J.γ1
  g1 l k F h := by
    by_cases o : J.ok l (p.f (J.sk k))
    swap; · simpa [o, avg_const, Impl.out, Oc.vis] using le_mul_of_one_le_left (h _) J.γ1
    obtain ⟨a, b⟩ := fresh (J.wit l k o) (fun _ => (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])
    have r := ratio (fun z => (J.real l k o z).trans (a z)) (b.trans ((add_le_add_left (J.miss l k o) _).trans_eq (add_assoc ..))) (J.rate l).1
      (ENNReal.one_le_ofReal.2 J.γ1) (fun z m => J.above l z (by
      obtain ⟨ω, _, e⟩ := exists_ne_zero_of_sum_ne_zero m
      obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 (byContradiction fun c => e (if_neg c))
      exact J.inbox _ _ _ _ _ e')) (J.rate l).2 fun u => .ofReal (F (J.out l (p.f (J.sk k)) u))
    have g := zero_le_one.trans J.γ1
    rw [ex_law _ _ fun _ => h _, ex_law _ _ fun _ => h _, ← ENNReal.ofReal_mul g,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg g (avg_nonneg fun _ => h _)), avg_prod, avg_prod] at r
    refine (avg_mono fun c => avg_mono fun y => le_of_eq ?_).trans (r.trans_eq (by simp [o]))
    rw [if_pos o]; cases J.tr l k c y <;> rfl
  g1pt l k c y z w h := by
    split at h; swap; · cases h
    cases e : J.tr l k c y <;> rw [e] at h <;> cases h
    exact J.path _ _ _ _ _ e
  p := J.m; p0 := J.m0; g2 := J.g2
/-- coordinates of a = (z0, v) -/
noncomputable def Impl.emb (u : Fin3 J.sig (J.sig.Wc × J.sig.X)) (q : Option (ι ⊕ κ) × Fin d) : ℝ := N.b.repr (q.1.elim u.2.1.1.2 u.2.1.2 : N.R) q.2
theorem Impl.facts {β : ℝ} (hβ : p.T0 ^ 2 + (p.B + p.T0 * p.Rx) ^ 2 ≤ β ^ 2) : (∀ c w h, J.sig.sib c w = some h → J.par h.1 = c) ∧
    ∀ t0 u, ST t0 u.1 u.2.1 u.2.2 → ∑ i, J.emb u i ^ 2 ≤ β ^ 2 := by
  have s : ∀ c w h, J.sig.sib c w = some h → h.1 = w.2 ∧ J.par w.2 = c := fun c w h e => by
    simp only at e; split at e <;> cases e; next a => exact ⟨rfl, a.2⟩
  exact ⟨fun c w h e => by rw [(s c w h e).1]; exact (s c w h e).2, fun t0 u ⟨_, h, e, _, g⟩ => (norm_a ((s _ _ _ e).1 ▸ h.2) g).trans hβ⟩
/-- sweep_forge_bound: classical, true coins: beta^2 = T0^2 + (B + T0 Rx)^2 -/
theorem sweep_forge_bound {β : ℝ} (β0 : 0 < β) (hβ : p.T0 ^ 2 + (p.B + p.T0 * p.Rx) ^ 2 ≤ β ^ 2)
    (n Q R q : ℕ) (A : (Fin n → J.sig.Y) → Adv J.sig n) (b : ∀ t, (A t).Le Q R q) (eSIS eKey : ℝ)
    (si : avg (fun ω : Tape J.sig n q × J.sig.Y => (solver A q ω.1 ω.2).fork (Ker J.emb (1.458 * β) ω.2) (fun _ => none) 0) ≤ eSIS)
    (ky : ∀ k c, |advKey (test A q k c)| ≤ eKey) :
    gameT A ≤ J.γ ^ R * (Real.exp 1 * (q + 2) * (17 * (Q + R + 2 : ℕ) / 2 ^ Fintype.card I + √(17 * (Q + R + 2 : ℕ) * eSIS) +
      2 * R * (Q + R + 1) * J.m) + 2 * Real.exp 1 * n * eKey) := by
  simpa [one_add_one_eq_two] using forge_bound (Sg := J.sig) (fun h => J.par h.1) (J.facts hβ).1
    (fun w w' e => congrArg p.gam e) J.emb β0 (J.facts hβ).2 n Q R q A b _ _ si ky
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.Impl.sig
#print axioms EitherOrderSigning.ManyMessageSet.sweep_forge_bound
