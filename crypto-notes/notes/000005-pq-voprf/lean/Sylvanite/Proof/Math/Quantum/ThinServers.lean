import Sylvanite.Spec.Math.Quantum.ThinServers
import Sylvanite.Proof.Math.Quantum.ThinRed
import Sylvanite.Proof.Math.Quantum.QSuites
import Sylvanite.Proof.Math.Quantum.LazyInst
import Sylvanite.Proof.Math.Cost.Suites
/-! Unforgeability over strings from reductions of the form `Final.Thin`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum Seeding Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes} (T : Setting C N)
  (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
  (E : (C.suite N).cl.Thin) (Y : Parts (C.suite N)) (c : List Word → Comp Bytes (RB Bytes Block) Bool)
  (pub : P.MatA → P.PubMat → U (C.suite N) (Option (C.suite N).Pub))

variable {ρ E Y c pub} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

variable (ρ Y c pub) in
/-- The bound for typed forgers. -/
def Setting.ThinOne (w : (C.suite N).cl.Q → ℕ) (K g : ℕ) : Prop :=
  ∀ {B : TypedForger (qromT T.β M)} {qH qE qV s V : ℕ}, (T.thin ρ E Y c pub).Reads B →
    B.Bounded qH qE qV →
    B.Hot w 32 (4 * s) → qE ≤ s → s ≤ V → qH + 513 * qE + 2 * qV + 3 ≤ V →
    (C.suite N).omuAdv (B.apart T.β).typed.den ≤
      (rt (K * hardSum P ((T.thin ρ E Y c pub).play κ₁ κ₂ V B) + (K * (g * s ^ 2 + 1) + 34 * s ^ 2) / 2 ^ num(level)
        + V ^ 3 / 2 ^ num(digestBits - 13) + V / 2 ^ num(digestBits - 18) + 1 / 2 ^ 200) + 12 * V * rt qE / 2 ^ num(digestBits / 2)) ^ 2 ∧
    (T.thin ρ E Y c pub).Uses B (2 ^ 42) V (2 ^ 32 * V) qE ((2 * P.nMain + P.nChk) * qE + qV + 1)

/-- The forger: one key is guessed, strings are parsed, repeated requests are answered. -/
noncomputable def Setting.thinForger (t : (C.suite N).H.Tag) {Leak} (f : ℕ → Leak) (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery) : TypedForger (qromT T.β M) :=
  cache T.W t (T.qguess u (seeing (Srv.relabel f) A))

theorem Setting.thin_unforgeable {cF K g : ℕ} {k : Numbers} (hk : k.K = K) (hK : K ≤ 2 ^ 19)
    (hC : T.sch.Costs T.sim (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3)
    (kdf : T.sch.KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2))
    (h256 : P.keyTries = 256) (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) (hc : T.cv + 1 ≤ 2 ^ 9)
    {w} (hw : ∀ q, w q ≤ 4) (hv : ∀ st K π, ((C.suite N).cl.verify st K π).Cost w 28)
    (one : T.ThinOne ρ Y c pub κ₁ κ₂ w K g) (t good)
    (rd : ∀ u A, Calls A wOther 0 → (T.thin ρ E Y c pub).Reads (M := M) (cache T.W t (T.qguess (u + 1) A)))
    (hρ : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0) :
    (T.thin ρ E Y c pub).Unforgeable κ₁ κ₂ ((T.sch.lower T.β.lower).play good (Qrom M))
      (T.sch.lower T.β.lower) k (fun u A => cache T.W t (T.qguess u A)) (K * g + 34) := by
  intro A n V a hu h1 h2 h3 hU
  obtain ⟨u, e⟩ : ∃ v, n.key = v + 1 := ⟨n.key - 1, by omega⟩
  have hH := a.hash.upA (ι := T.β.lower) askStr_qbound
  have c : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls (upA T.β.lower askStr A) w m :=
    fun h => .upA (h.mono_weight (by simp))
  have o : Calls (upA T.β.lower askStr A) wOther 0 := by
    have := ((c a.value).add (c a.session)).add (c a.close)
    rwa [h1, h2, h3] at this
  have o' : Calls A wOther 0 := by
    have c : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls A w m :=
      fun h => h.mono_weight (by simp)
    have := ((c a.value).add (c a.session)).add (c a.close)
    rwa [h1, h2, h3] at this
  rw [e] at hU
  have ck := e ▸ c a.key
  have b : (T.sch.fresh.guess (u + 1) (upA T.β.lower askStr A)).Bounded _ _ _ :=
    fun k => ⟨guess_hashes hC.fresh hH ck (c a.upkeep) (c a.eval) (c a.check) o k,
      guess_eval (c a.eval) k, guess_check (c a.check) k⟩
  obtain ⟨p, q⟩ := one (V := V) (s := n.sharp) (rd u A o') (cache_bounded (W := T.W) T.costCl t b)
    (cache_hot hv _ t (by omega) fun k => (guess_hot hC (warm_attempts hv hw _ _) hH (c a.eval)
      (c a.check) o k).mono (by unfold Count.sharp; omega))
    (by unfold Count.sharp; omega) (by unfold Count.sharp; omega) (by nlinarith)
  have p := (T.q_one_closed t b (n := V) h256 hε hc (by omega)).2 _ p
  rw [e]
  refine ⟨?_, q, fun p₀ v m hm k => (playR_strings (p₀ := p₀) (fun q => (hρ q).odd v) k ((forger_strings (p₀ := p₀) (v := fun b => if Used b then 0 else v b)
    T.W T.Good t _ o' (hm.mono_weight ?_) k.pk k.π).mono_weight ?_)).mono_weight ?_⟩
  rotate_left
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro ((_ | _ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl
  refine (omuAdv_up T.sch (askStr_lower T.β) A).trans_le
    ((omu_le_one (T.qpointwise M) kdf hH ck o).trans ?_)
  have : ((8 * (u + 1) * (n.hash + (u + 1)) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ (u + 1 : ℕ) * (16 * V / 2 ^ num(digestBits / 2)) := by
    rw [← mul_div_assoc]; gcongr
    exact_mod_cast (by nlinarith : 8 * (u + 1) * (n.hash + (u + 1)) ≤ (u + 1) * (16 * V))
  refine (add_le_add this (mul_le_mul' le_rfl p)).trans ?_
  rw [← mul_add, add_comm (16 * _ / _), Numbers.qserver, hk]
  simp only [add_assoc (rt _)]
  grw [sq_add_le]
  gcongr
  exact rt_mono ((add_le_add le_self_add le_rfl).trans (slack_le hK (by omega) _ (by omega)))

theorem Thin.Unforgeable.mapLeak {U : Thin C N} {κ₁ : (carve U.β U.E).dom M ↪ K₁} {Leak Leak'}
    {S : Scheme Bytes (RB Bytes Block) Leak} (f : Leak → Leak') {good k red g}
    (h : U.Unforgeable κ₁ κ₂ (S.play good (Qrom M)) S k red g) :
    U.Unforgeable κ₁ κ₂ ((S.mapLeak f).play good (Qrom M)) (S.mapLeak f) k
      (fun u A => red u (seeing (Srv.relabel f) A)) g := fun A n T a b c d e w =>
  have := h _ n T (a.seeing (Srv.relabel f)) b c d e w
  ⟨(S.omuAdv_mapLeak f A).trans_le this.1, this.2.1, fun p v m h => this.2.2 p v m (Comp.Cost.subst (by
    rintro ((_ | _) | q); exacts [Comp.Cost.ask _, Comp.Cost.ask _, (Comp.Cost.ask _).map _]) h)⟩

theorem Thin.Uses.mono {U : Thin C N} {B : U.Forger M} {a b c e d a' b' c' d'} (h : U.Uses B a b c e d)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') : U.Uses B a' b' c' e d' :=
  ⟨fun A m => (h.start A m).mono ha, h.quiet, fun k => (h.queries k).mono hb,
    fun k => (h.ops k).mono hc, h.meas, fun k => (h.syms k).mono hd⟩

open Nizk Consts Suite
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {cl : ClientCfg P F} {k : KeyCfg P}

/-- No typed query has more than `m` strings. -/
theorem card_class_le (h : C.Fits) (f : ProofFits cl k) {m : ℕ}
    (hm : P.n * P.n * C.B ≤ m ∧ P.e * 64 + 1 ≤ m ∧ 2 * cl.B ≤ m ∧ 2 * k.B ≤ m ∧
      1 + Nat.card (KeyId P) * C.B ≤ m ∧ Nat.card (BlindId P) * C.B ≤ m) (q) :
    Fintype.card ((bridge h (proofBytes h f)).I q) ≤ m := by
  obtain ⟨a, b, c, d, e, g⟩ := hm
  rw [← Nat.card_eq_fintype_card]
  have one : Nat.card Unit ≤ m := by simp; omega
  rcases q with (q | (q | q) | q | q) | q
  · cases q
    case expA => exact (show Nat.card ((Fin P.n × Fin P.n) × Fin C.B) ≤ m by simpa using a)
    case ht => exact (show Nat.card (Option (Fin P.e × Fin 64)) ≤ m by
      rw [Finite.card_option, Nat.card_prod]; simpa using b)
    all_goals exact one
  · exact one
  · exact (show Nat.card (Fin 2 × Fin cl.B) ≤ m by simpa using c)
  · exact one
  · exact (show Nat.card (Fin 2 × Fin k.B) ≤ m by simpa using d)
  · cases q
    case ktape => exact (show Nat.card (Unit ⊕ KeyId P × Fin C.B) ≤ m by
      rw [Nat.card_sum, Nat.card_prod]; simpa using e)
    case btape => exact (show Nat.card (BlindId P × Fin C.B) ≤ m by rw [Nat.card_prod]; simpa using g)
    all_goals exact one

theorem rate_one (a b : ℕ) (h : a = 1000) (hb : 0 < b) :
    1 ≤ ENNReal.ofReal ((a : ℚ) / b : ℚ) * ((b : ℕ) / 1000 : ℝ≥0∞) := by
  subst h
  have : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (b : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel this (by simp), one_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

theorem thin_reads (h : C.Fits) (f : ProofFits cl k) (s : C.Small cl k) (z : LazyFits cl k) {ta}
    (hc : cl.Ok) (hn : cl.Norms num(level)) (ha : cl.k + cl.l ≤ ta) (pk Y d nZ zS Good t u)
    (A : (Qrom M).Adv Srv (Srv.Ans ℕ) Scheme.Forgery) (hA : Calls A wOther 0) :
    Thin.Reads (M := M) ⟨bridge h (proofBytes h f), lazyTyped (bridge h (proofBytes h f)),
      hc.thin C.hashes hn ha pk, Y, d, pubS (bridge h (proofBytes h f)) nZ zS⟩
      (cache (C.wire cl k) t ((typed (C.wire cl k) (attempts (C.wire cl k)) Good).fresh.guess (u + 1)
        (upA (bridge h (proofBytes h f)).lower askStr A))) :=
  ⟨fun key => ShortPk C k key.π, pubS_short h f s z nZ zS, fun _ hk =>
    val_lazy h f s z hc hn ha pk _ Good t _ hA hk⟩

set_option maxRecDepth 8000 in
theorem thin_parts {th ta : ℕ} {hc : cl.Ok} {hn : cl.Norms num(level)} {hk : k.Ok num(level) th} {r cR : ℚ}
    {n b g' : ℕ} {g : List ℕ} (h : C.Fits) (f : ProofFits cl k) {ha' : cl.k + cl.l ≤ ta} (pk : cl.Picks)
    (h₀ : ∀ F DL, OmuHyp (C.setup hc hn hk F DL) cl.cp cl.cv k.cp k.cv epsExt epsZkPk (maskLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax P) (64 * wideMax P))
    (hx : ProofSys.QExt.Sound (P := (C.full cl k).cl)
      (hc.qext (C.full cl k).R (C.full cl k).WitR C.hashes hn ha' pk) (C.full cl k).RelCl
      (dl192 (2 * (cl.μ + 3) + 1) cl.cv) (cm384 cl.cv))
    (hx' : ProofSys.QExt.Fine (P := (C.full cl k).cl)
      (hc.qext (C.full cl k).R (C.full cl k).WitR C.hashes hn ha' pk) hot (2 * (cl.μ + 3) + 1)
      (dlAt Digest Digest (2 ^ num(level))⁻¹ (2 * (cl.μ + 3) + 1) cl.cv) (cm384 cl.cv))
    (hz : (KeyCfg.sim hk C.hashes).ZKFirst (C.full cl k).HonPk deltaPk)
    (hp : (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR) →
      (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (gaussZ P.q k.J g b).dist (execLoss cR))
    (hZ : (C.seeded cl k).Faithful (C.coinsCl cl k) (C.coinsPk cl k) epsCoins)
    (hN : (C.full cl k).OmuNums r (cR * (1 + 1 / 2 ^ 20)) n cl.cv)
    (hg : (C.full cl k).guessFactor = g')
    (num : 0 ≤ cR ∧ P.q ≤ 2 ^ C.qb ∧ C.qb ≤ 64 ∧ P.N * 256 ≤ 17 * C.B ∧
      256 * (k.cp + 1) ≤ 2 ^ 41 ∧ k.nCoins * P.q ≤ 2 ^ 80 ∧ nAll P * P.N ≤ 2 ^ 20 ∧ P.q ≤ 2 ^ 50 ∧
      (P.e + 2) * P.m ≤ 30 ∧ 2 * (cl.μ + 3) + 1 ≤ 32 ∧ cl.cv ≤ 512 ∧ P.e ≤ 1 ∧ P.nMain ≤ 64 ∧
      (cl.μ + 3) * (2 * cl.B + 1) + cl.l * (cl.logN + 1) + 2 * cl.B + num(nonceBlocks + 3) ≤ 2 ^ 23 ∧ cl.logN ≤ 31)
    (hm : ∀ q, Fintype.card ((bridge h (proofBytes h f)).I q) ≤ 2 ^ 31)
    {a : ℝ≥0∞} (ha : (C.full cl k).KeyRate (2 ^ 41) a) (har : 1 ≤ ENNReal.ofReal r * a)
    {d sd a₀ c₀} (hd : CodeLaw (bridge h (proofBytes h f)) d sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33) {pub m}
    (hpub : Thin.Pub ⟨bridge h (proofBytes h f), lazyTyped (bridge h (proofBytes h f)), hc.thin C.hashes hn ha' pk, gaussParts C cl k g b,
      d, pub⟩ m) (hm' : m ≤ 2 ^ 41)
    (κ₁ : (carve (bridge h (proofBytes h f)) (hc.thin C.hashes hn ha' pk)).dom M ↪ K₁)
    {B : TypedForger (qromT (bridge h (proofBytes h f)) M)} {qH qE qV s V : ℕ}
    (hr : Thin.Reads ⟨bridge h (proofBytes h f), lazyTyped (bridge h (proofBytes h f)), hc.thin C.hashes hn ha' pk,
      gaussParts C cl k g b, d, pub⟩ B)
    (hB : B.Bounded qH qE qV) (hH : B.Hot hot 32 (4 * s)) (hE : qE ≤ s) (hs : s ≤ V)
    (hV : qH + 513 * qE + 2 * qV + 3 ≤ V) :
    let U : Thin C (proofs C.hashes cl k) :=
      ⟨bridge h (proofBytes h f), lazyTyped (bridge h (proofBytes h f)), hc.thin C.hashes hn ha' pk, gaussParts C cl k g b, d, pub⟩
    (C.full cl k).omuAdv (B.apart _).typed.den ≤
      (rt (n * hardSum P (U.play κ₁ κ₂ V B) + (n * (g' * s ^ 2 + 1) + 34 * s ^ 2) / 2 ^ num(level)
        + V ^ 3 / 2 ^ num(digestBits - 13) + V / 2 ^ num(digestBits - 18) + 1 / 2 ^ 200) + 12 * V * rt qE / 2 ^ num(digestBits / 2)) ^ 2 ∧
    U.Uses B (2 ^ 42) V (2 ^ 32 * V) qE ((2 * P.nMain + P.nChk) * qE + qV + 1) := by
  obtain ⟨n0, n1, n2, n3, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := num
  intro U
  have h₁ := h₀ (B.apart _).typed.den (PMF.pure (C.full cl k).noLogs)
  have z := thin_sizes h f hc hn ha' pk n13 (n := 2 ^ 23) (by omega)
  have z' := lazy_sizes h f hc hn ha' pk n13 (n := 2 ^ 23) (by omega)
  have k256 : P.keyTries = 256 := hN.1
  refine ⟨(Thin.omu_le (U := U) κ₁ κ₂ ⟨h₁.noWrap, hx, ⟨h₁.pkCosts, hz, execLoss_mono _, hp h₁.hides,
      Sylvanite.Cost.full_expands n1 n2 n3 _ _, h₁.key⟩, G9.g9Le h₁.spread h₁.fold⟩
    hx' (fun q => (hot_le q).trans (by omega)) h₁.spread h₁.fold
    (C.eta_law _ (by omega)) rfl (pubHyp (zS := gaussZ P.q k.J g b) hk (reads_gaussZ ..)) (fits ..) hZ
    hN n0 n6 (pubErr_le n7)
    (hardErr_le n8 n9 n10 (hN.p.2.trans (Nat.pow_le_pow_right two_pos (by decide)))) ha har hd hc₀
    hpub (thin_single h f hc hn ha' pk) (hc.thin_implements _ _ _ n16 pk _ _) z z' hr hB (L := V) (T := V)
    (by omega) hH n11 hE (by omega)).trans ?_,
    (Thin.uses (U := U) hd hpub z' (lazySize_le _ (by norm_num) hm) (by norm_num) hB).mono (by rw [k256]; omega) (by omega)
      (by have := Nat.mul_le_mul_left qE n14; omega) (le_of_eq (by show qE * (P.nMain + P.nChk) + qV + (qE * P.nMain + 1) = _; ring))⟩
  have c := extract_at (cc := 2 * (cl.μ + 3) + 1) (qH := qH + 1) (qE := qE) (T := V) (le_refl (4 * s))
    n11 n12 (by omega) hs
  have d := (extract_closed (qH := qH + 1) (qE := qE) (T := V) n11 n12 (by omega)).2
  refine pow_le_pow_left' (add_le_add (rt_mono ((regroup_le c).trans_eq ?_)) d) 2
  rw [show (C.suite (proofs C.hashes cl k)).guessFactor = g' from hg]

end Sylvanite.Final
