import QuantumRewinding.SeenContents
import QuantumRewinding.ClassicalMainTheorem
import QuantumRewinding.ClockOracleRead
/-! The bounds with one slack δ, for hashes without collisions; the path above the leaf as a path with a node at the bottom. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical
set_option synthInstance.maxSize 2048

theorem card_at {α β : Type} [Fintype β] (s : Finset (α × β)) (z : α) (h : ∀ a ∈ s, a.1 = z) :
    (s.card : ℝ) ≤ Fintype.card β := Nat.cast_le.2 (card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  fun a ha b hb e => Prod.ext ((h a ha).trans (h b hb).symm) e)
theorem turns {e : ℝ} (h : 0 < e) : ∃ C, 1 ≤ C ∧ (3 / 4 : ℝ) ^ C ≤ e := by
  obtain ⟨C, k⟩ := exists_pow_lt_of_lt_one h (show (3 / 4 : ℝ) < 1 by norm_num)
  exact ⟨C + 1, by omega, (pow_le_pow_of_le_one (by norm_num) (by norm_num) C.le_succ).trans k.le⟩

/-- Parameters for the slack δ and B = Λ²: τ₀ = δ/7B, ζ = δ/3, ζ' = δ/3d. -/
theorem par_rounded {M : Data} (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) {B δ εh : ℝ} (B0 : 0 < B) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1) (h0 : 0 ≤ εh) {sT sR : M.Pt → ℝ} (h1 : ∀ z, 0 < sT z) (h2 : ∀ z, 0 < sR z)
    (h3 : ∀ z, sT z * dens M.ok z * M.eps z ≤ εh)
    (s1 : ∀ z, ((univ.filter fun β : M.TS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showT β b.1).card : ℝ) ≤ sT z)
    (s2 : ∀ z, ((univ.filter fun β : M.RS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showR β b.1).card : ℝ) ≤ sR z) {np : ℕ}
    (p1 : ∀ ρ, (M.pos ρ).card ≤ np) (p2 : np ≤ Fintype.card M.Pos) :
    ∃ (P : Par M) (Φ : FP M), (P.on 𝒜 hr).Hyp ∧ (P.on 𝒜 hr).Sites ∧ Φ.Hyp P.ν ∧ P.τ0 = δ / (7 * B) ∧ P.εh = εh ∧
      Φ.Jmax = ⌈Real.logb (5 / 4) (4 * M.r * (np + 1) / (δ / (3 * max (M.d : ℝ) 1)))⌉₊ ∧
      1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
        ≤ 1.03 * B * εh + δ + 2 * M.d / (Fintype.card M.K - 2) := by
  have m : (1 : ℝ) ≤ max (M.d : ℝ) 1 := le_max_right _ _
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (30 * max (M.d : ℝ) 1)) (by positivity)
  obtain ⟨ψ, μT, μR, nT, nR, n, hP⟩ := par_ex h (fun _ => 𝒜.frames hr) (fun _ => 𝒜.frames_comm hr) (τ0 := δ / (7 * B))
    (by positivity) h0 c1 h1 h2 h3
  obtain ⟨J, n', C', hΦ⟩ := fp_ex h hP.ν_nonneg (ζ := δ / 3) (ζ' := δ / (3 * max (M.d : ℝ) 1)) (by positivity)
    (div_le_div_of_nonneg_left δ0.le (by norm_num) (by linarith)) (by linarith) p1 p2
  exact ⟨⟨_, fun _ => 𝒜.frames hr, ψ, _, εh, sT, sR, μT, μR, nT, nR, n, C⟩, _, hP, ⟨s1, s2⟩, hΦ, rfl, rfl, rfl,
    rounded_term δ0 B0 fun d0 => by
      have e : max (M.d : ℝ) 1 = M.d := max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero d0)
      exact ⟨by rw [e], e ▸ c2⟩⟩

/-- h_dg and h_tr are injective, and h_nm is injective on the contents of accepted paths. -/
structure Data.NoColl (M : Data) (t : Tree M) : Prop where
  dg : Function.Injective M.hdg
  tr : Function.Injective t.htr
  nm : Set.InjOn M.hnm M.seen

namespace WideBottomModel
variable {M : Data} [Fintype M.Msg] [Nonempty M.Slot] [Nonempty M.Idx] (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb)
include h hr
omit [Fintype M.Msg] in
theorem par_all {τ0 εh : ℝ} (hτ : 0 < τ0) (h0 : 0 ≤ εh) (he : ∀ z, Fintype.card M.Slot * dens M.ok z * M.eps z ≤ εh)
    {C : ℕ} (hC : 1 ≤ C) : ∃ P : Par M, (P.on 𝒜 hr).Hyp ∧ (P.on 𝒜 hr).Sites ∧ P.τ0 = τ0 ∧ P.εh = εh ∧ P.C = C := by
  obtain ⟨ψ, μT, μR, nT, nR, n, hP⟩ := par_ex h (fun _ => 𝒜.frames hr) (fun _ => 𝒜.frames_comm hr) hτ h0 hC
    (sT := fun _ => Fintype.card M.Slot) (sR := fun _ => Fintype.card (M.Slot × M.Idx × M.Slot))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos) he
  exact ⟨⟨_, fun _ => 𝒜.frames hr, ψ, τ0, εh, _, _, μT, μR, nT, nR, n, C⟩, hP,
    ⟨fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1, fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1⟩, rfl, rfl, rfl⟩
variable {εh δ : ℝ} (h0 : 0 ≤ εh) (he : ∀ z, Fintype.card M.Slot * dens M.ok z * M.eps z ≤ εh) (δ0 : 0 < δ) (δ1 : δ ≤ 1)
  {t : Tree M} (ht : t.Hyp) (i1 : Function.Injective M.hdg) (i2 : Function.Injective t.htr) (i3 : Set.InjOn M.hnm M.seen)
include h0 he δ0 δ1 ht i1 i2 i3
theorem read_rounded (bt : M.bot) : ∃ P₀ : Par M, let P := P₀.on 𝒜 hr; ∃ (hP : P.Hyp) (Φ : FP M), Φ.Hyp ∧ 3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧
    P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧ Par.AdvF hP h Φ t (Par.md1 M) (Par.exper M) 𝒜.φ 0 0 0 0 ∧
    (P.nameG.adv 𝒜.φ ≤ 0 ∧ P.nameG1.adv 𝒜.φ ≤ 0 ∧ P.nameG2.adv 𝒜.φ ≤ 0) ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) 𝒜.φ
      ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ + 2 * (M.d + 1) / (Fintype.card M.K - 2) := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  have d0 : (1 : ℝ) ≤ M.d + 1 := by simp
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (3 * (M.d + 1))) (by positivity)
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all h 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he c1
  obtain ⟨Φ, hΦ, f1, f2, f3, -⟩ := fp_ex h (ν := (P.on 𝒜 hr).ν) (by have := hP.α_pos; rw [Par.ν]; positivity)
    (ζ := δ / (3 * (M.d + 1))) (by positivity) le_rfl (by rw [div_le_one (by positivity)]; linarith) fun _ _ _ => card_le_univ _
  obtain ⟨n0, n1, n2⟩ := Par.names_seen hP h i3 𝒜.φ
  have a := Par.advF_inj hP h hΦ ht (Par.md1_ok hP h f3.ge) (Par.exper_prior h) i1 i2 𝒜.φ
  have f := Par.forks_on h 𝒜 hr hP.τ0 s
  refine ⟨P, hP, Φ, hΦ, f3.ge, f, a, ⟨n0, n1, n2⟩,
    (Par.node_bottom_read_bound hP h hΦ f3.ge ht bt 𝒜.φ_norm f a n0 n1 n2).trans ?_⟩
  simp only [Par.on, Par.HF, e1, e2, e3, f2, eta, mul_zero, add_zero]
  have a : Lam 𝒜.q M.rb ^ 2 * (δ / (7 * Lam 𝒜.q M.rb ^ 2)) = δ / 7 := by
    have := (Lam_pos 𝒜.q hr).ne'; field_simp
  have b : (M.d + 1) * (δ / (3 * (M.d + 1))) = δ / 3 := by field_simp
  have c := mul_le_mul_of_nonneg_left c2 (zero_le_one.trans d0)
  have e : 2 * (M.d + 1) / (Fintype.card M.K - 2 : ℝ) = (M.d + 1) * (2 / (Fintype.card M.K - 2)) := by ring
  nlinarith
theorem chain_rounded (lf : ¬ M.bot) {nx : M.Item → M.Idx × M.Slot} (ch : M.Chain nx) {e : NExt M} (ne : e.Hyp) :
    ∃ P₀ : Par M.ext, let P := P₀.on 𝒜 hr; ∃ (hP : P.Hyp) (Φ : FP M.ext), Φ.Hyp ∧ 2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧
    Φ.ζ = Φ.ζ' ∧ P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧ Par.AdvLevels hP h.ext Φ e.ext t.ext 𝒜.φ 0 0 0 0 ∧
    (∀ k, (P.keyT nx k).adv 𝒜.φ ≤ 0 ∧ (P.keyR nx k).adv 𝒜.φ ≤ 0) ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (Par.chainX hP h.ext Φ e.ext).pr (Par.okSuccess e.ext) 𝒜.φ
      ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ + (M.d + 2) ^ 2 / (Fintype.card M.K - 2) := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  have d0 : (1 : ℝ) ≤ (M.d + 2) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M.d])
  have lv := h.lev lf ch
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (3 * (M.d + 2) ^ 2)) (by positivity)
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all (M := M.ext) h.ext 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he c1
  obtain ⟨Φ, hΦ, f1, f2, f3, -⟩ := fp_ex h.ext (ν := 2 + (M.d + 1) * (M.r * (P.on 𝒜 hr).α + 1))
    (by have := hP.α_pos; positivity) (ζ := δ / (M.d + 2) ^ 2) (by positivity) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) fun _ _ _ => card_le_univ _
  have f := Par.forks_on h.ext 𝒜 hr hP.τ0 s
  have n := Par.keys_seen hP h lf ch i3 𝒜.φ
  have a : Par.AdvLevels hP h.ext Φ e.ext t.ext 𝒜.φ 0 0 0 0 := ⟨le_rfl, le_rfl,
      fun j _ => Par.advF_inj hP h.ext hΦ ht.ext (Par.md2_ok hP h.ext lv f3.ge j)
        (Par.prior_pick (Par.st_le hP h.ext _ lv hΦ f3.ge j) j) i1 i2 _,
      fun j j' _ _ => Par.advF_inj hP h.ext hΦ ht.ext (Par.md1_ok hP h.ext (Par.ν_le hP f3.ge))
        (Par.prior_pick (Par.failp_le hP h.ext _ lv hΦ f3.ge j) j') i1 i2 _,
      (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i1 b)).le⟩
  refine ⟨P, hP, Φ, hΦ, f3.ge, f1.trans f2.symm, f, a, n, (Par.chain_extract hP h lf ch hΦ f3.ge (f1.trans f2.symm) ht ne
    𝒜.φ_norm f a (fun k _ => (n k).1) fun k _ => (n k).2).trans ?_⟩
  simp only [Par.on, Par.HF, e1, e2, e3, f1, eta, mul_zero, add_zero]
  change 1.03 * Lam 𝒜.q M.rb ^ 2 * _ + _ ≤ _
  have a : Lam 𝒜.q M.rb ^ 2 * (δ / (7 * Lam 𝒜.q M.rb ^ 2)) = δ / 7 := by
    have := (Lam_pos 𝒜.q hr).ne'; field_simp
  have b : (M.d + 2) ^ 2 * (δ / (M.d + 2) ^ 2) = δ := by field_simp
  have b' : (M.d + 2) ^ 2 * (δ / (3 * (M.d + 2) ^ 2)) = δ / 3 := by field_simp
  have c := mul_le_mul_of_nonneg_left c2 (zero_le_one.trans d0)
  have e : (M.d + 2) ^ 2 / (Fintype.card M.K - 2 : ℝ) = (M.d + 2) ^ 2 / 2 * (2 / (Fintype.card M.K - 2)) := by ring
  nlinarith
end WideBottomModel

namespace WideBottomModel
/-- The same paths without their leaf.  The index n₀ is no entry of any content. -/
abbrev above (M : QuantumRewinding.Data) (n₀ : M.Idx) : Data := { wide M with
  d := M.d - 1
  bot := True
  dep a := M.dep a - 1
  rc a j := M.rc a (j + 1)
  sl a j := M.sl a (j + 1)
  ct a j := M.ct a (j + 1)
  ix a j := if j = 0 then n₀ else M.ix a (j + 1)
  acc b := M.acc b ∧ 1 ≤ M.dep b.1 }
variable {M : QuantumRewinding.Data} {n₀ : M.Idx}
def aboveT (t : QuantumRewinding.Tree M) (n₀ : M.Idx) : Tree (above M n₀) :=
  ⟨t.htr, fun i => if i = 0 then t.lb else 0, t.lk, t.len, t.sel⟩
theorem aboveT_hyp {t : QuantumRewinding.Tree M} (h : t.Hyp) : (aboveT t n₀).Hyp := { wideT_hyp h with }
theorem above_hyp (h : M.Hyp) (n : ∀ R, ¬ M.has R n₀) : (above M n₀).Hyp := { wide_hyp h with
  dep_le := fun a => Nat.sub_le_sub_right (h.dep_le a) 1
  ALeaf := fun b a => iff_true_intro (h.ANode b a.1 0 a.2)
  ABot := fun _ _ _ => n _
  ANode := fun b a j (hj : j < M.dep b.1 - 1) => h.ANode b a.1 (j + 1) (by omega)
  AEnt := fun b a j (hj : j < M.dep b.1 - 1) => h.AEnt b a.1 (j + 1) (by omega)
  AName := fun b a j (hj : j ≤ M.dep b.1 - 1) => h.AName b a.1 (j + 1) (by have := a.2; omega)
  AOk := fun b a j (hj : j ≤ M.dep b.1 - 1) => h.AOk b a.1 (j + 1) (by have := a.2; omega)
  AFits := fun b a j (hj : j ≤ M.dep b.1 - 1) => h.AFits b a.1 (j + 1) (by have := a.2; omega)
  ACheck := fun b a => by
    show M.Check (M.rc b.1 (M.dep b.1 - 1 + 1)) _
    rw [Nat.sub_add_cancel a.2]; exact h.ACheck b a.1
  ADistinct := fun b a j (hj : j ≤ M.dep b.1 - 1) j' (hj' : j' ≤ M.dep b.1 - 1) e => by
    have := a.2
    have := h.ADistinct b a.1 (j + 1) (by omega) (j' + 1) (by omega) e
    omega }
theorem above_seen : (above M n₀).seen ⊆ M.seen := fun _ ⟨b, a, j, (hj : j ≤ M.dep b.1 - 1), e⟩ =>
  ⟨b, a.1, j + 1, by have := a.2; omega, e⟩
end WideBottomModel

/-- The clock form for every adversary with at least one query, when no round grinds. -/
theorem clock_rounded {M : Data} [Fintype M.Msg] [Nonempty M.Slot] [Nonempty M.Idx] (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val)
    (hr : 0 < M.rb) {εh δ : ℝ} (h0 : 0 ≤ εh) (he : ∀ z, Fintype.card M.Slot * dens M.ok z * M.eps z ≤ εh) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1) (d1 : 1 ≤ M.d) (q1 : 1 ≤ 𝒜.q) (r1 : 1 ≤ M.rb) (g : ∀ z, dens M.ok z = 1) {t : Tree M} (ht : t.Hyp)
    (nc : M.NoColl t) : ∃ (P : CPar M 𝒜) (b : P.Hyp) (Φ : FP M), Φ.Hyp P.apar.ν ∧
    Φ.ζ = P.δ / 4 ∧ Φ.ζ' = P.δ / 4 / M.d ∧ APar.AdvFinal (b.apar h) h Φ t 𝒜.φ 0 0 0 0 0 ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) 𝒜.φ ≤
      1.07 * Lam 𝒜.q M.rb ^ 2 * εh + δ + 5 * M.d / (Fintype.card M.K - 1) := by
  have n1 : 1 ≤ ⌈2 * √𝒜.q + √M.rb⌉₊ := Nat.one_le_ceil_iff.2 (by have := Real.sqrt_pos.2 hr; positivity)
  obtain ⟨v, v1, v2, v3⟩ := segments q1 n1
  have c : ∀ (X : Type) [Fintype X] [Nonempty X], (1 : ℝ) ≤ Fintype.card X := fun X _ _ => by
    exact_mod_cast Fintype.card_pos
  obtain ⟨ψ, μT, μR, nT, nR, n', m, k', b⟩ := CPar.Base.ex h (P := ⟨hr, 1, δ, εh, 1,
    max (𝒜.q + 8 * 1 * M.rb) (1250 * M.d ^ 2 * 1 / δ), _, v, fun _ => Fintype.card M.Slot,
    fun _ => Fintype.card (M.Slot × M.Idx × M.Slot), 0, 0, 0, 0, 0, 0, 0⟩) ⟨d1, q1, δ0, δ1, Nat.le_ceil _, v1, v2, v3, r1,
      le_rfl, fun z => by simp [g], le_max_left _ _, le_max_right _ _, fun _ => c _, fun _ => c _,
      fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1, fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1, h0, he⟩
  have k := b.apar h
  have d0 : (1 : ℝ) ≤ M.d := by exact_mod_cast d1
  obtain ⟨J, n, C, hΦ⟩ := fp_ex h (show 0 ≤ APar.ν _ by
      have := k.α_pos; rw [APar.ν]; split_ifs <;> exact add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) this))
    (ζ := δ / 4) (ζ' := δ / 4 / M.d) (by positivity) (div_le_self (by positivity) d0) (by linarith) (fun _ => card_le_univ _) le_rfl
  have a := APar.advFinal_seen h ht nc.dg nc.tr nc.nm 𝒜.φ k hΦ
  refine ⟨_, b, _, hΦ, rfl, rfl, a, (CPar.main_clock h b _ hΦ rfl rfl (a.games k h hΦ ht)).trans_eq ?_⟩
  simp

end QuantumRewinding
