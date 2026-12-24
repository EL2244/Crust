import Refine.Glaze.Statement.RimeKeys
import Refine.Glaze.Witness.Zero
import Refine.Glaze.Proof.Listed.Load
import Glaze.Game.Proof.RimeKeys.Top
import Common.Tools.GaussVec
/-! # The key check in integers meets the premises on the check -/
noncomputable section
namespace Refine.Glaze.RimeKeys
open Rust glaze Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP
open Common (Pair)
open Fips204 (R)
open _root_.Glaze (Checked value avg sd)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
open _root_.Glaze.Game.RimeKeys
open _root_.Glaze.Game.Generated (Checks solver' guessed)

theorem numbered : Numbered := by
  intro ρ row e
  obtain ⟨a, ea, t⟩ := spec_imp_exists Wide.tabled
  have : ∀ ρ ∈ rows, ρ.T = ρ.N → ∃ c ∈ a.val.map Wide.shown, (c.1.1 matches .MlDsa65) ∧ c.1.2 = [7200, 1475] ∧ c.2 =
      ([c.2[0]!, ρ.T, ρ.N, ρ.T, 10, ρ.dev₁, ρ.dev₂, 0, 10 * ρ.bt, 10 * ρ.level, ρ.chain, ρ.K, 0] : List ℤ) := by
    rw [t]; decide +kernel
  obtain ⟨_, m, c₁, c₂, c₃⟩ := this ρ row e
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 m
  obtain ⟨d, -, D, -⟩ := spec_imp_exists (Wide.claim.2.1.1 r ⟨a, ea, hr⟩)
  refine ⟨r, d, ⟨a, ea, hr⟩, D, _, Prod.ext (Prod.ext ?_ c₂) c₃⟩
  generalize (Wide.shown r).1.1 = f at c₁ ⊢
  cases f
  exacts [rfl, nomatch c₁]
theorem scaled_eq {ρ : Row} (row : ρ ∈ rows) : multiplier (10 * ρ.bt) = ρ.m₀ ∧ scaled (10 * ρ.bt) = ρ.b := by
  have near : ∀ ρ ∈ rows, let m := multiplier (10 * ρ.bt); let b := scaled (10 * ρ.bt); m = ρ.m₀ ∧ 1 ≤ m ∧ 0 ≤ b ∧
      b * 1000 * m * hi ≤ 6 * 9 ^ 6 * ρ.bt * 2 ^ 140 ∧ 6 * 9 ^ 6 * ρ.bt * 2 ^ 140 < (b + 1) * 1000 * m * lo := by decide +kernel
  obtain ⟨n3, n4, n5, n7, n8⟩ := near ρ row
  refine ⟨n3, ?_⟩
  generalize scaled (10 * ρ.bt) = b at *
  rw [n3] at n4 n7 n8
  have p := log_pos
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast n4
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast n5
  have c1 : (b : ℝ) * 1000 * ρ.m₀ * hi ≤ 6 * 9 ^ 6 * ρ.bt * 2 ^ 140 := by exact_mod_cast n7
  have c2 : (6 * 9 ^ 6 * ρ.bt * 2 ^ 140 : ℝ) < (b + 1) * 1000 * ρ.m₀ * lo := by exact_mod_cast n8
  have a := (between (a := b * 1000 * ρ.m₀) (by positivity)).2
  have b' := (between (a := (b + 1) * 1000 * ρ.m₀) (by positivity)).1
  rw [Row.b, eq_comm, Int.floor_eq_iff, Row.scale, div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith
/-- The check reads the values of kappa, the load, the reserve and the length alone. -/
theorem carry {a b : ℕ} {M : Checked a} {M' : Checked b} {τ A D D' : ℝ} (h : M.Passes τ A D) (k : M'.kappa = M.kappa) (l : M'.load = M.load)
    (r : M'.reserve = M.reserve) (n : M'.len = M.len) (le : D' ^ 2 ≤ D ^ 2) : M'.Passes τ A D' := by
  have s : M'.kappaSq = M.kappaSq := funext fun j => by simp only [Checked.kappaSq, k]
  unfold Checked.Passes at h ⊢
  rw [k, l, r, n, s]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by linarith)⟩
theorem checks {ρ r d} (row : ρ ∈ rows) (e : ρ.T = ρ.N) (hr : IsListed r) (D : Derives r d) (P : Prints r ρ) (L) :
    Checks (rules ρ d L) (passes d) := by
  rintro x ⟨⟨κ, g⟩, ok⟩
  obtain ⟨ins, s1, s2, -⟩ := Listed.atRows r d (.inr hr) D
  obtain ⟨num, P⟩ := P
  simp only [Wide.shown, Wide.c65, Prod.mk.injEq, List.cons.injEq, and_true] at P
  obtain ⟨⟨fm, -⟩, -, -, -, sg, cb, d1, d2, d0, bt, -⟩ := P
  obtain ⟨⟨fd, -, cell⟩, ⟨em, -, eb, -⟩, -, -, vs, v0⟩ := D
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs v0
  have f : d.format = .MlDsa65 := fd.trans fm
  have hl : (Listed.rowOf d).l = 5 := by simp only [Listed.rowOf, KeyCheck.rowOf, f]; rfl
  have hk : (Listed.rowOf d).k = 6 := by simp only [Listed.rowOf, KeyCheck.rowOf, f]; rfl
  obtain ⟨k1, -, -, pass⟩ := Listed.passes _ (polys x) 1 κ g (realScale d) ins (by rw [hl, hk]; simp [polys]) one_pos ok s1 s2
  have sh : (rules ρ d L).shape x = fun t => κ[t.val]! := by simp only [rules, ok]
  obtain ⟨m₀, b⟩ := scaled_eq row
  rw [bt] at em eb
  have S : realScale d = ρ.scale := by rw [realScale, Row.scale, em, m₀, mul_comm (6 : ℝ)]; rfl
  have S0 : ρ.scale ≠ 0 := by
    have : (0 : ℝ) < ρ.m₀ := by exact_mod_cast (by decide : ∀ ρ ∈ rows, 0 < ρ.m₀) ρ row
    have := log_pos
    unfold Row.scale; positivity
  obtain ⟨T0, D1, p1, p2⟩ := (by decide +kernel : ∀ ρ ∈ rows, ρ.T = ρ.N → 0 < ρ.T ∧ ρ.D = 1 ∧ 256 * ρ.T ≤ ρ.dev₁ ^ 2 ∧
    ρ.T * 8184 ^ 2 + 256 * (12 * ρ.T) ≤ 12 * ρ.dev₂ ^ 2) ρ row e
  have T0' : (0 : ℝ) < ρ.T := by exact_mod_cast T0
  have a1 : (256 * ρ.T : ℝ) ≤ ρ.dev₁ ^ 2 := by exact_mod_cast p1
  have a2 : (ρ.T * 8184 ^ 2 + 256 * (12 * ρ.T) : ℝ) ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast p2
  have cl : d.cell.val = 8184 := by rw [cell, show r.cell_bits.val = 10 by exact_mod_cast cb]; decide +kernel
  have v₁ : (((Listed.rowOf d).v₁.1 : ℝ) / (Listed.rowOf d).v₁.2) = ρ.dev.1 ^ 2 - 16 ^ 2 := by
    simp only [Listed.rowOf, KeyCheck.rowOf, vs.1.1, vs.1.2, sg, d1, Row.dev]
    rw [Real.sq_sqrt (by positivity)]; push_cast; field_simp; ring
  have w : √((12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2) / (12 * ρ.T) : ℝ) ^ 2 = (12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2) / (12 * ρ.T) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have v₂ : (((Listed.rowOf d).v₂.1 : ℝ) / (Listed.rowOf d).v₂.2) = ρ.dev.2 ^ 2 - 16 ^ 2 := by
    simp only [Listed.rowOf, KeyCheck.rowOf, vs.2.1, vs.2.2, sg, d2, cl, Row.dev]
    rw [w]; push_cast; field_simp; ring
  have v₀ : (((Listed.rowOf d).v₀.1 : ℝ) / (Listed.rowOf d).v₀.2) = ρ.dev.2 ^ 2 - 16 ^ 2 := by
    simp only [Listed.rowOf, v0.1, v0.2, sg, d2, d0, if_true, cl, Row.dev]
    rw [w]; push_cast; field_simp; ring
  have pos : 0 ≤ ρ.dev.1 ^ 2 - 16 ^ 2 ∧ 0 ≤ ρ.dev.2 ^ 2 - 16 ^ 2 := by
    obtain ⟨⟨x, y⟩, -, z, u⟩ := ins.real
    exact ⟨v₁ ▸ by positivity, v₂ ▸ by positivity⟩
  rw [sh]
  refine ⟨fun t => ?_, ?_⟩
  · have lt : t.val < 256 := by omega
    beta_reduce
    rw [getElem!_pos κ t.val lt]
    split
    · next z => subst z; exact k1.1
    · next z => exact k1.2 ⟨t, lt⟩ fun c => z (Fin.ext (Fin.mk.inj c))
  have tau : (((Listed.rowOf d).tau : ℝ)) = 49 := by simp only [Listed.rowOf, KeyCheck.rowOf, f]; norm_cast
  have spread : (((Listed.rowOf d).spread : ℝ)) / 100 = 44.76 := by simp only [Listed.rowOf, KeyCheck.rowOf, f, Steering.spreadOf]; norm_num
  rw [tau, spread, S] at pass
  refine carry pass (funext fun t => ?_) (funext fun z => ?_) ?_ ?_ (by norm_num)
  · have adj := pass.1
    show ((Glaze.Game.selfAdjoint _ t : ℤ) : ℝ) / _ = (κ[t] : ℤ) / _
    unfold Glaze.Game.selfAdjoint
    split
    · next c => beta_reduce; rw [getElem!_pos κ t.val t.isLt]; rfl
    have adj : Nonce.real κ ρ.scale (-t) = -((κ[t] : ℤ) / ρ.scale) := adj t fun c => by simp [c] at *
    split
    · next c c' =>
      rw [show -t = t from Fin.ext (by rw [Fin.neg_def]; simp [c'])] at adj
      have adj : ((κ[t] : ℤ) : ℝ) / ρ.scale = -((κ[t] : ℤ) / ρ.scale) := adj
      push_cast; linarith [zero_div ρ.scale]
    · next c c' =>
      have := t.isLt
      beta_reduce
      rw [getElem!_pos κ (256 - t.val) (show 256 - t.val < 256 by omega)]
      rw [show -t = ⟨256 - t, by omega⟩ from Fin.ext (by rw [Fin.neg_def]; exact Nat.mod_eq_of_lt (by omega))] at adj
      push_cast; rw [neg_div]; exact neg_eq_iff_eq_neg.2 adj
  · let F (p : ℕ) : ℝ := ‖value (Nonce.real (polys x)[p]! (1 : ℤ)) z‖ ^ 2 / (if p < 5 then √(ρ.dev.1 ^ 2 - 16 ^ 2) else √(ρ.dev.2 ^ 2 - 16 ^ 2)) ^ 2
    have left : (ρ.checked x fun t => κ[t.val]!).load z = ∑ p ∈ range 11, F p := by
      rw [sum_range]
      refine sum_congr rfl fun p _ => ?_
      simp only [F, Row.checked, D1]
      congr 4
      funext k
      rw [polys, getElem!_pos _ _ (by simp), List.getElem_ofFn, Nonce.real]
      simp
    rw [left, ← show (Listed.rowOf d).l + (Listed.rowOf d).k = 11 by rw [hl, hk], sum_range]
    refine sum_congr rfl fun p _ => ?_
    simp only [F, Listed.model, KeyCheck.model, v₁, v₂, v₀, ite_self, hl]
  · simp only [Row.checked, Listed.model, KeyCheck.model, v₁, v₂, Real.sq_sqrt pos.1, Real.sq_sqrt pos.2]
    rw [max_comm, show (Listed.rowOf d).smooth = 1183 by simp only [Listed.rowOf, f]]; norm_num
  · simp only [Row.checked, Listed.model, KeyCheck.model, Row.B, Listed.rowOf, KeyCheck.rowOf, eb, b]
theorem format_eq {ρ r} (P : Prints r ρ) : r.format = .MlDsa65 := let ⟨_, P⟩ := P; congrArg (·.1.1) P
theorem eleven {r d} (D : Derives r d) (f : r.format = .MlDsa65) : (Listed.rowOf d).l + (Listed.rowOf d).k = 11 := by
  simp only [Listed.rowOf, KeyCheck.rowOf, D.format.1.trans f]; rfl
theorem computes : Computes := by
  intro ρ _ _ r d hr D P _ rest x hx hs
  have len : rest.x.length = (Listed.rowOf d).l + (Listed.rowOf d).k := by
    have := congrArg List.length hx
    simp only [List.length_map, polys, List.length_ofFn] at this
    rw [eleven D (format_eq P)]; exact this
  refine spec_mono (Listed.computes d rest (Listed.atRows r d (.inr hr) D).1).1 fun o h => ?_
  rw [h, Listed.verdict, if_pos ⟨len, by omega, by omega⟩, hx, hs]; rfl
theorem serves : Serves := by
  intro ρ row e r d hr D P ds more
  refine ⟨fun L x h => checks row e hr D P L x h.1, ?_⟩
  have zero {r d} (hr : IsListed r) (D : Derives r d) (f : r.format = .MlDsa65) : passes d 0 := by
    obtain ⟨y, ok⟩ := Listed.met r d (.inr hr) D 1 one_pos
    have p : polys 0 = .replicate 11 0 := (congrArg List.ofFn (funext fun p => Vector.ext fun k hk => by simp)).trans (List.ofFn_const ..)
    exact ⟨y, by rw [verdict, p, ← ok, eleven D f]⟩
  have z : passesAll d ds 0 := ⟨zero hr D (format_eq P), fun d' m => let ⟨_, a, b, c⟩ := more d' m; zero a b c⟩
  have at0 : 0 < Common.gauss₂ 7.2 1.475 0 := by
    rw [Common.Gauss.gauss₂_apply]
    exact ENNReal.mul_pos (prod_ne_zero_iff.2 fun _ _ => (Common.Gauss.gauss_pos (by norm_num) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Common.Gauss.gauss_pos (by norm_num) ..).ne')
  refine ENNReal.toReal_pos (fun c => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  · exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 c) ((PMF.mem_support_iff ..).2 at0.ne') z
  · rw [PMF.toOuterMeasure_apply, ← (Common.gauss₂ 7.2 1.475).tsum_coe]
    exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
theorem closed_of (h : Unforged) : Closed := by
  intro ρ row e r d hr D P ds more L Qa Qs q qM Γ n test a s cap C j Qr runs _ U A sub hj cnt B
  obtain ⟨ck, pos⟩ := serves ρ row e r d hr D P ds more
  have rd := ready_of row e [] L a s cap
  have := h Γ test _ C j n Qr runs U A ⟨⟨row, e, fun _ _ _ => rfl⟩, ck L, rd.rotation, rd.covers, rd.caps⟩ (fun _ => rfl) pos sub hj cnt
  refine ⟨this.1, fun o d a key => Common.Law.calls_mono (this.2 o d a key) ?_⟩
  simp only [n, guessed, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Refine.Glaze.RimeKeys
