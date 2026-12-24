import ExactSeeds.Robust.Proof.ProgressAccountsActs
import ExactSeeds.Robust.Proof.ProgressAccountsSound
import RobustTools.Proof.Verdict
/-! Progress: one account. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Quad Claim Checks Affine Lies veil)
open SeedEngine (Meets)
open Shares (Rg)
open SeedEngine (Points)
open scoped Polynomial
section Verdict
variable {H K : Type} [Fintype H] [CommRing K] {π : Points H K} {f : ℕ} {C : Finset H} {value : H → Option K} {j : H} {Fits : K[X] → Prop}
  (out : ∀ g, Fits g → g.natDegree ≤ f ∧ ∃ T : Finset H, 2 * f + 1 ≤ #T ∧ ∀ i ∈ T, value i = some (g.eval (π.x i))) (few : #C ≤ f)
include out few
/-- If the honest holders send points of one polynomial, a fit is this polynomial. -/
theorem fit_true {y : H → K} {v : K} (sh : π.Shares (π.x j) Set.univ f y v) (hv : ∀ l ∉ C, value l = some (y l)) {g} (fit : Fits g) :
    g.eval (π.x j) = v ∧ ∀ i z, value i = some z → z ≠ g.eval (π.x i) → i ∈ C := by
  obtain ⟨d, T, hT, e⟩ := out g fit
  obtain ⟨a, b⟩ := (RobustTools.Proof.verdict H K π f C (π.x j) v y (fun l => (value l).getD 0) few sh
    fun l hl => by rw [hv l hl]; rfl).1 T g hT d fun l hl => by rw [e l hl]; rfl
  exact ⟨a, fun i z hz ne => b i (by rw [hz]; exact ne.symm)⟩
end Verdict

variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight} {j : Y.G.H} {l : Y.G.Items ℕ} {c : Rg}
  {p : Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop} {st g : Y.G.Dg} {t : Y.G.accounts.Talk} {S : Y.G.accounts.Statement}
/-- The noted rounds of an honest member are true. -/
theorem honest_true (P : J.Paused m u w) (hj : j ∉ Y.X.C) {z} (hz : z ∈ m.trail j) (c i) : TrueAt w j z c i := by
  have k := (P.base.good.trail j z ((P.mirror j hj).trail ▸ hz :)).2.2.2.2
  cases i with
  | none => exact fun x hx en he => congrFun (k.2 en he x hx) c
  | some e => exact congrFun (congrFun k.1 c) e
theorem TrueAt.apart {D z i} (a : Apart D w w') (h : TrueAt w' j z c i) : TrueAt w j z c i := by
  cases i <;> simpa only [TrueAt, (a.held j).1] using h
/-- The verdict on the answers to one summary, which an honest prover has signed. All honest holders answer, and each ring has a fit. -/
theorem verdict_spec (base : Base m w) {y : Y.G.Summary} (ad : w.m.Admits y) (yj : y.j = j) {o : Y.G.H → Y.G.Answer Y.ρ}
    (own : j ∉ Y.X.C → ∃ sm, Y.T (.summary y) = some sm ∧ w.m.signed j sm)
    (ko : ∀ i ∈ univ.erase j \ Y.X.C, ∃ sm, Y.T (.summary y) = some sm ∧
      o i = if y.j ∈ Y.X.C ∨ w.m.signed y.j sm then .value (valueAt w y sm i) else .refused)
    {value : Y.G.H → (c : Rg) → Option (Y.G.K c)} {Fits : (c : Rg) → (Y.G.K c)[X] → Prop} {named late : Finset Y.G.H}
    (hn : ∀ i, i ∈ named ↔ ∃ c, ∃ z ∈ value i c, (∃ g, Fits c g) ∧ z ≠ (epsilon (Fits c)).eval ((Y.G.ptsK c).x i))
    (hd : ∀ i, i ∈ late ↔ ∃ c, value i c = none ∨ i = j ∧ ¬ ∃ g, Fits c g)
    (vj : ∀ c, value j c = some 0) (vi : ∀ i ≠ j, ∀ c z, o i = .value z → value i c = some (z c))
    (out : ∀ c g, Fits c g → g.natDegree ≤ Y.Γ.f ∧ ∃ T : Finset Y.G.H, 2 * Y.Γ.f + 1 ≤ #T ∧
      ∀ i ∈ T, value i c = some (g.eval ((Y.G.ptsK c).x i)))
    (into : ∀ c (g : (Y.G.K c)[X]), g.natDegree ≤ Y.Γ.f → ∀ T : Finset Y.G.H, 2 * Y.Γ.f + 1 ≤ #T →
      (∀ i ∈ T, value i c = some (g.eval ((Y.G.ptsK c).x i))) → Fits c g) :
    named ∪ late ⊆ Y.X.C ∧ (j ∉ named → ∀ c, y.Δ c (w.held j, cells (Y.μ.mix w.m.streams) j c) = 0) := by
  have few : #Y.X.C ≤ Y.Γ.f := Setup.few Y.X
  have many : 2 * Y.Γ.f + 1 ≤ #Y.X.Cᶜ := by
    have : Y.Γ.N = 3 * Y.Γ.f + 1 := Y.fits.profile.holders
    have e : #Y.X.Cᶜ = Y.Γ.N - #Y.X.C := by rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨sm, esm, sg⟩ : ∃ sm, Y.T (.summary y) = some sm ∧ (y.j ∈ Y.X.C ∨ w.m.signed y.j sm) := by
    by_cases hj : j ∈ Y.X.C
    · obtain ⟨l, hl⟩ : (Y.X.Cᶜ).Nonempty := card_pos.1 (by omega)
      obtain ⟨sm, e, -⟩ := ko l (mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => mem_compl.1 hl (e ▸ hj), mem_univ _⟩, mem_compl.1 hl⟩)
      exact ⟨sm, e, .inl (yj ▸ hj)⟩
    · obtain ⟨sm, e, s⟩ := own hj
      exact ⟨sm, e, .inr (yj ▸ s)⟩
  have hv (c l) (hl : l ∉ Y.X.C) : value l c = some (valueAt w y sm l c) := by
    by_cases n : l = j
    · subst n
      obtain ⟨y', e', -, -, z⟩ := base.signed _ sm (sg.resolve_left (yj ▸ hl))
      obtain rfl : y' = y := Hash.summary.inj (Y.calm.apart _ _ _ _ e' esm rfl)
      rw [vj, ← yj, (value_shares ad sm c).2, z]
    · obtain ⟨sm', e', eo⟩ := ko l (mem_sdiff.2 ⟨mem_erase.2 ⟨n, mem_univ _⟩, hl⟩)
      obtain rfl : sm' = sm := Option.some.inj (e'.symm.trans esm)
      exact vi l n c _ (eo.trans (if_pos sg))
  have ex (c) : ∃ g, Fits c g := by
    obtain ⟨g, d, -, e⟩ := (value_shares ad sm c).1
    exact ⟨g, into c g d Y.X.Cᶜ many fun l hl => by rw [hv c l (mem_compl.1 hl), e l trivial]⟩
  have fit (c) := fit_true (out c) few (value_shares ad sm c).1 (hv c) (epsilon_spec (ex c))
  refine ⟨union_subset (fun i hi => ?_) fun i hi => ?_, fun n c => ?_⟩
  · obtain ⟨c, z, hz, -, n⟩ := (hn i).1 hi
    exact (fit c).2 i z hz n
  · obtain ⟨c, e | ⟨-, e⟩⟩ := (hd i).1 hi
    · by_contra h
      cases e.symm.trans (hv c i h)
    · exact (e (ex c)).elim
  · have := (fit c).1
    rw [yj] at this
    exact this.symm.trans (by_contra fun ne => n ((hn j).2 ⟨c, 0, vj c, ex c, Ne.symm ne⟩))
theorem account_spec (P : J.Paused m u w) (ne : m.trail j ≠ []) (k : Current J m j p) {b : Y.G.Blame}
    (run : Runs (account Y.H Y.E Y.X.pk m j (m.items j p)) w b w') : Base m w' ∧ Apart ∅ w w' ∧ b.named ∪ b.late ⊆ Y.X.C ∧
      (j ∉ b.named ∪ b.late → ∀ z ∈ m.trail j, ∀ c i, p z.u c i → TrueAt w j z c i) := by
  unfold account at run
  obtain ⟨st, w₀, r₀, q₀⟩ := runs_bind.1 run
  clear run
  obtain ⟨est, rfl⟩ := runs_hashes.1 r₀
  obtain ⟨o₁, w₁, r₁, q₁⟩ := runs_bind.1 q₀
  clear q₀
  obtain ⟨⟨b₁, a₁, -⟩, k₁, -⟩ := runs_toAll (fun D v => Base m v ∧ Apart ∅ w₀ v ∧ (D = ∅ → v = w₀))
    (fun _ y v => ∃ t, y = .proved (some t) ∧ Vouched Y.T v.m.signed j st (m.claim Y.X.A Y.X.t j (m.items j p)) t)
    (fun D i v y v' sub hi ni ⟨_, _, e⟩ a => by
      obtain ⟨hi, hc⟩ := mem_sdiff.1 hi
      obtain rfl := mem_singleton.1 hi
      have none (l) (hl : l ∈ D) : False := ni (mem_singleton.1 (mem_sdiff.1 (sub hl)).1 ▸ hl)
      obtain rfl := e (eq_empty_of_forall_notMem none)
      obtain ⟨h₁, h₂, h₃⟩ := asks_account P hc ne k est a
      exact ⟨⟨h₂, h₃, fun e => (insert_ne_empty _ _ e).elim⟩, h₁, fun l hl => (none l hl).elim⟩) ⟨P.base, .refl _ _, fun _ => rfl⟩ r₁
  have P₁ := P.apart a₁ b₁
  have late (hj : j ∈ Y.X.C) (run : Runs (pure (⟨∅, {j}⟩ : Y.G.Blame)) w₁ b w') : Base m w' ∧ Apart ∅ w₀ w' ∧ b.named ∪ b.late ⊆ Y.X.C ∧
      (j ∉ b.named ∪ b.late → ∀ z ∈ m.trail j, ∀ c i, p z.u c i → TrueAt w₀ j z c i) := by
    obtain ⟨rfl, rfl⟩ := runs_pure.1 run
    exact ⟨b₁, a₁, by simpa using hj, fun h => (h (by simp)).elim⟩
  split at q₁
  swap
  · rename_i no
    refine late (by_contra fun hj => ?_) q₁
    obtain ⟨t, e, -⟩ := k₁ j (mem_sdiff.2 ⟨mem_singleton_self _, hj⟩)
    exact no t e
  rename_i t₀ e₀
  obtain ⟨o₂, w₂, r₂, q₂⟩ := runs_bind.1 q₁
  clear q₁ late
  obtain ⟨rfl, t, g, rfl, len, wk, same⟩ := runs_talk r₂
  have own (hj : j ∉ Y.X.C) : ∃ sm, Y.T (.summary (summary j st (m.claim Y.X.A Y.X.t j (m.items j p)) t)) = some sm ∧ w₂.m.signed j sm := by
    obtain ⟨t₁, e, told⟩ := k₁ j (mem_sdiff.2 ⟨mem_singleton_self _, hj⟩)
    obtain rfl : t₀ = t₁ := Option.some.inj (Answer.proved.inj (e₀.symm.trans e))
    exact same told.1 told.2.1 ▸ told.2.2
  obtain ⟨o, w₃, r₃, q₃⟩ := runs_bind.1 q₂
  clear q₂
  obtain ⟨eb, rfl⟩ := runs_pure.1 q₃
  clear q₃
  have ad := (summary_admits (st := st) (t := t) P₁ (items_has k)).2
  generalize ey : summary j st (m.claim Y.X.A Y.X.t j (m.items j p)) t = y at ad own
  have yj : y.j = j := ey ▸ rfl
  obtain ⟨rfl, k₃, -⟩ := runs_toAll (fun _ v => v = w₂) (fun i z _ => ∃ sm, Y.T (.summary y) = some sm ∧
      z = if y.j ∈ Y.X.C ∨ w₂.m.signed y.j sm then .value (valueAt w₂ y sm i) else .refused)
    (fun D i v z v' _ hi _ e a => by
      subst e
      obtain ⟨h₁, h₂⟩ := asks_answer b₁ (mem_sdiff.1 hi).2 ad (ey ▸ a)
      exact ⟨h₁, h₂, fun _ _ _ => id⟩) rfl r₃
  have hn := fun i => (congrArg (fun b : Y.G.Blame => i ∈ b.named) eb).to_iff.trans (mem_filter.trans (and_iff_right (mem_univ i)))
  have hl := fun i => (congrArg (fun b : Y.G.Blame => i ∈ b.late) eb).to_iff.trans (mem_filter.trans (and_iff_right (mem_univ i)))
  have H := verdict_spec b₁ ad yj own k₃ hn hl (fun _ => if_pos rfl) (fun i n c z e => (if_neg n).trans (by rw [e]))
    (fun c g h => ⟨h.1, _, h.2, fun i hi => (mem_filter.1 hi).2⟩)
    fun c g d T hT e => ⟨d, hT.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, e i hi⟩)⟩
  refine ⟨b₁, a₁, H.1, fun hn z hz c i hp => ?_⟩
  by_cases hj : j ∈ Y.X.C
  · exact (unfooled P₁ hj k est wk len (ey ▸ H.2 fun h => hn (mem_union_left _ h)) z hz c i hp).apart a₁
  · exact honest_true P hj hz c i
end ExactSeeds.Robust.Proof.Progress
