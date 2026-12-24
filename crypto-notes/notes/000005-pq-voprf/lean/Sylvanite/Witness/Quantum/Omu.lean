import Sylvanite.Witness.Quantum.Zero
import Sylvanite.Witness.Quantum.Premises
import Sylvanite.Witness.ServerRefuted
/-!
The first bound of `qomu`, with its reductions and numbers: it is small for forgers that miss the winning length, false
when the game counts wrongly, beaten on a server that does not check proofs, and its assumption term is needed.
-/
open ENNReal
namespace Sylvanite.Witness.QOmu
open Final Final.Model Final.Scheme Bridge Suites Live Counts Quantum Cost Claim QZero
set_option maxRecDepth 8000
set_option exponentiation.threshold 500

/-- The terms other than the assumptions, for one key, `2 ^ 22` requests and `2 ^ t` queries. -/
theorem qserver_le (k : Numbers) {g e h T t j : ℕ} (a) (hg : g ≤ 79) (he : e ≤ 2 ^ 22) (hh : h ≤ 2 ^ t) (hT : T ≤ 2 ^ t)
    (h₁ : (79 * (2 ^ t) ^ 2 / 2 ^ 202 + 2 ^ t / 2 ^ 187 + (2 ^ t) ^ 3 / 2 ^ 435 : ℝ≥0∞) ≤ (1 / 2 ^ (j + 1)) ^ 2)
    (h₂ : (12 * 2 ^ t * 2 ^ 11 / 2 ^ 224 + 2 ^ t / 2 ^ 213 + 1 / 2 ^ 116 : ℝ≥0∞) ≤ 1 / 2 ^ (j + 1)) :
    k.qserver g a 1 e h T ≤ (rt (k.K * a) + 1 / 2 ^ j) ^ 2 := by
  have c : ∀ {x y : ℕ}, x ≤ 2 ^ y → (x : ℝ≥0∞) ≤ 2 ^ y := fun h => by exact_mod_cast h
  have r : rt e ≤ 2 ^ 11 := rt_le_of_le_sq ((c he).trans (by norm_num))
  have := c hh; have := c hT; have : (g : ℝ≥0∞) ≤ 79 := by exact_mod_cast hg
  have half : (1 / 2 ^ (j + 1) + 1 / 2 ^ (j + 1) : ℝ≥0∞) = 1 / 2 ^ j := by
    rw [← two_mul, pow_succ, one_div, one_div, ENNReal.mul_inv (by simp) (by simp), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  rw [Numbers.qserver, Nat.cast_one, one_mul, ← half]
  simp only [add_assoc] at *
  gcongr ?_ ^ 2
  refine (add_le_add_left (rt_add_le ..) _).trans ((add_assoc ..).trans_le ?_)
  gcongr rt _ + (?_ + ?_)
  · exact rt_le_of_le_sq (le_trans (by gcongr) h₁)
  · exact le_trans (by gcongr) h₂

theorem le₇₂ (s : SuiteId) {e h T} (a) (he : e ≤ 2 ^ 22) (hh : h ≤ 2 ^ 72) (hT : T ≤ 2 ^ 72) :
    s.row.plain.qserver s.q.g a 1 e h T ≤ (rt (s.row.plain.K * a) + 1 / 2 ^ 24) ^ 2 :=
  qserver_le _ a (by cases s <;> decide) he hh hT (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num)) (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num))

/-- With the assumption terms at zero the bound is at most 1/4 at `2 ^ 95` queries. -/
theorem le₉₅ (s : SuiteId) {e h T} (he : e ≤ 2 ^ 22) (hh : h ≤ 2 ^ 95) (hT : T ≤ 2 ^ 95) :
    s.row.plain.qserver s.q.g 0 1 e h T ≤ 1 / 4 :=
  (qserver_le (j := 1) _ 0 (by cases s <;> decide) he hh hT (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num)) (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num))).trans (by
    rw [mul_zero, rt_zero, zero_add]; (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num))

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (s : SuiteId) (M : Reg Bytes) (pk : s.row.cl.Picks)
  (κ₁ : (Seeding.carve (s.q.thin pk).β (s.q.thin pk).E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

/-- The assumption term of the claim. -/
noncomputable abbrev term {Leak} (f : ℕ → Leak) (u T : ℕ) (A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery) : ℝ≥0∞ :=
  hardSum s.row.P ((s.q.thin pk).play (K₁ := K₁) κ₁ κ₂ T (s.row.D.forger f u A))

theorem zero {Leak} (f : ℕ → Leak) (T) {A} (h : Misses (Parses s.D) s.P.nMain A) : term s M pk κ₁ κ₂ f 1 T A = 0 :=
  forger_zero s.D s.codec_ok.tag _ _ _ _ f κ₁ κ₂ T h

/-- The adversary of Premises.lean (key, superposition query, request, measurement) is such a forger if it names no pair. -/
theorem misses_premises (ψ I) (t : Fin I.n → Bytes) :
    Misses (Parses s.D) s.P.nMain (QPremises.A ψ I fun i => (0, t i, [])) :=
  ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => by simp [Tr]⟩⟩⟩⟩

/-- The bound of the claim for the games `Γ` of a scheme `S`. -/
def Bound {Leak} (f : ℕ → Leak) (Γ : Play (Qrom M) Leak) (S : Scheme Bytes (RB Bytes Block) Leak) : Prop :=
  ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T →
    Γ.servers (S.omu A) ≤ s.row.plain.qserver s.q.g (term s M pk κ₁ κ₂ f n.key T A) n.key n.eval n.sharp T

theorem bound_of_claim (twice h) (π : s.row.Z.pk.Proof) :
    Bound s M pk κ₁ κ₂ Impl.Code.noAttempt (s.row.qgame twice h M) s.row.qspec :=
  fun A n T a b c d e f => ((qomu s twice h M pk π κ₁ κ₂).1 A n T a b c d e f).1

/-- **On the code**: the claim applies at `T = 2 ^ 95`, and its right side is at most 1/4, for every quantum forger with one key,
no reload, `2 ^ 22` requests and `2 ^ 94` queries that misses the winning length. -/
theorem claim_small (twice hO) (π : s.row.Z.pk.Proof) {A} {n : Count} (h : Misses (Parses s.D) s.P.nMain A) (a : AtServers A n)
    (hk : n.key = 1) (hu : n.upkeep = 0) (hv : n.value = 0) (hs : n.session = 0) (hc : n.close = 0) (he : n.eval ≤ 2 ^ 22)
    (hh : n.hash + 8 * n.check ≤ 2 ^ 94) :
    let b := s.row.plain.qserver s.q.g (term s M pk κ₁ κ₂ Impl.Code.noAttempt n.key (2 ^ 95) A) n.key n.eval n.sharp (2 ^ 95)
    (s.row.qgame twice hO M).servers (s.row.qspec.omu A) ≤ b ∧ b ≤ 1 / 4 := by
  refine ⟨bound_of_claim s M pk κ₁ κ₂ twice hO π A n _ a (by omega) hv hs hc (by omega), ?_⟩
  rw [hk, zero s M pk κ₁ κ₂ _ _ h]
  exact le₉₅ s he (by unfold Count.sharp; omega) le_rfl

theorem bound_spec : Bound s M pk κ₁ κ₂ id ((spec s.setting).play s.D.good (Qrom M)) (spec s.setting) := by
  have h : Bound s M pk κ₁ κ₂ id ((s.D.spec.mapLeak id).play s.D.good (Qrom M)) (s.D.spec.mapLeak id) :=
    fun A n T a b c d e f => (s.thinUnforgeable pk id M κ₁ κ₂ A n T a b c d e f).1
  rwa [mapLeak_self] at h

variable {s M pk κ₁ κ₂} in
theorem Bound.le {S : Scheme Bytes (RB Bytes Block) ℕ} {good} (b : Bound s M pk κ₁ κ₂ id (S.play good (Qrom M)) S)
    {A : Rom.Adv Srv (Srv.Ans ℕ) Forgery} {e n} (d : Does A e 0) (hh : Model.Hashes A n) (hn : n ≤ 2 ^ 71) (he : e ≤ 2 ^ 22) :
    S.omuAdv (ofRomAdv M A) ≤ (rt (s.row.plain.K * term s M pk κ₁ κ₂ id 1 (2 ^ 72) (ofRomAdv M A)) + 1 / 2 ^ 24) ^ 2 :=
  (b _ _ (2 ^ 72) (within_ofRomAdv M (d.atServers hh le_rfl)) Nat.one_pos rfl rfl rfl (by simp only []; omega)).trans
    (le₇₂ s _ he (by simp only [Count.sharp]; omega) le_rfl)

theorem small : (rt 0 + 1 / 2 ^ 24 : ℝ≥0∞) ^ 2 = 1 / 2 ^ 48 := by
  rw [rt_zero, zero_add, one_div, one_div, ← ENNReal.inv_pow, ← pow_mul]

/-- A request is credited with one output less than it gives: the bound is false. -/
theorem not_lessOne (good) : let S := Omu.lessOne (spec s.setting)
    ¬ Bound s M pk κ₁ κ₂ id (S.play good (Qrom M)) S := fun b => by
  have c := s.ready.client
  have w := (Counts.half_le (by omega)).trans (s.lessOne_won (t := []) (allowed_many [] (by simp)) (manyInputs_nodup (by cases s <;> decide)))
  have l := b.le (does_client _ _ _ _ _)
    (Omu.client_hashes (S := Omu.lessOne (spec s.setting)) c.validate c.blind c.finalize [] [] [manyInputs s.P.nMain] s.P.nMain)
    (by simp) (by simp)
  rw [zero s M pk κ₁ κ₂ _ _ (misses_ofRomAdv M (misses_client le_rfl _)), mul_zero, small, omuAdv_ofRomAdv] at l
  exact absurd (w.trans l) (by rw [not_le, ← toReal_lt_toReal (by finiteness) (by finiteness)]; simp; norm_num)

omit s pk κ₁ in
/-- The server does not check the client's proof: with one key, at most 2^22 requests and 2^29 hash calls, fixed probes win
in the QROM, the reductions gain nothing from them, and against the real server they lose. -/
theorem sep_noProof (pk κ₁) {xs : List Bytes} (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) : let s := SuiteId.P192T; let S := withParties s.setting (noProof s.setting.W)
    let A := ofRomAdv M (Prober.prober S Rom [] (probeReqs probe_P192T) (forge s.setting.W probe_P192T s.setting.β []) xs)
    AtServers A (few (2 ^ 29) (2 ^ 22) 0 0) ∧ 1 / 2 ≤ S.omuAdv A ∧ term (K₁ := K₁) s M pk κ₁ κ₂ id 1 (2 ^ 72) A = 0 ∧ (spec s.setting).omuAdv A ≤ 1 / 2 ^ 48 := by
  intro s S A
  let A₀ := Prober.prober S Rom [] (probeReqs probe_P192T) (forge s.setting.W probe_P192T s.setting.β []) xs
  have he : (probeReqs probe_P192T).length = num(probes_P192T + 1) - 1 := by rw [length_probeReqs]; decide +kernel
  have d : Does A₀ (num(probes_P192T + 1) - 1) 0 := he ▸ does_prober _ _ _ _ _
  have hh : Model.Hashes A₀ (num(probes_P192T + 1) * 67) := (prober_hashes _ _ _ _ _ _
    (forge_cost _ _ SuiteId.P192T.setting.fits SuiteId.P192T.setting.E _)).mono (by rw [hl])
  have z := zero s M pk κ₁ κ₂ id (2 ^ 72) (A := ofRomAdv M A₀) (misses_ofRomAdv M (P192T_misses_probes (by omega)))
  have l := (bound_spec s M pk κ₁ κ₂).le d hh (by omega) (by omega)
  rw [z, mul_zero, small] at l
  have a : AtServers A₀ (few (2 ^ 29) (num(probes_P192T + 1) - 1) 0 0) := d.atServers hh (by omega)
  exact ⟨within_ofRomAdv M { a with eval := a.eval.mono (by simp) }, ((Counts.half_le (by omega)).trans (P192T_noProof_won (allowed_rep (n := 0) [] (by simp)) hn hl hx)).trans_eq
    (omuAdv_ofRomAdv M S A₀).symm, z, l⟩

/-- The assumption term is needed: a forger without a time bound makes it large. -/
theorem needed {t x} (h : Allowed 1 s.tagged t [x]) :
    1 / 4 ≤ s.row.plain.K * term s M pk κ₁ κ₂ id 1 (2 ^ 72) (ofRomAdv M (Omu.solver (spec s.setting) Rom t x)) := by
  have l := (bound_spec s M pk κ₁ κ₂).le (does_solver _ t x) (hashes_solver _ s.ready.fn ..) (by norm_num) (by omega)
  rw [omuAdv_ofRomAdv] at l
  by_contra n
  have r := rt_le_of_le_sq (y := 1 / 2) ((not_le.1 n).le.trans (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num)))
  have := ((s.solver_won h).trans l).trans (pow_le_pow_left' (add_le_add_left r _) 2)
  refine absurd (tsub_le_iff_right.1 this) ?_
  rw [not_le, ← toReal_lt_toReal (by finiteness) (by finiteness), toReal_add (by finiteness) (by finiteness), toReal_pow,
    toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

end Sylvanite.Witness.QOmu
