import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.NizkKeyGame
/-!
Clients whose key verifier omits the test on the sums of the `Q_j`, or the comparison of the root,
accept a key that has no witness. The columns are checked only through the root.
-/
set_option linter.unusedSectionVars false
open ENNReal Polynomial
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Params Final Consts

section TailB
variable {F St X Con Grp : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- The messages for zero targets, except that each `Q_j` is the constant with the required sum. -/
noncomputable def flatMsg (st : St) (W : Fin m → Fin k → F) (c : TailB.Coins F m k l η ρ nb)
    (xs : List X) : TailB.Msg F (k + l) η nz ρ dq :=
  if xs.length ≤ 2 then (zeroTargets T).msg st W c xs else .q fun j => toFn _ (C ((k : F)⁻¹ *
    T.formT st (xs.getD 1 default) (T.chalβ xs j) ((zeroTargets T).front.proj st (xs.getD 1 default) W)))

variable {T} {g : ℕ} (wf : T.Wf g)
include wf

theorem flatMsg_passes (st W) : Passes T.iop (flatMsg T) T.grind st W := by
  refine ⟨fun _ h => h, fun c xs hx _ => ?_⟩
  obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.1 hx
  simp only [TailB.iop, TailB.final, decide_eq_true_eq]
  intro j
  change T.sumΩ (ofFn _ (toFn _ (C (_ * T.formT st x₁ (T.chalβ [x₀, x₁, x₂] j)
    ((zeroTargets T).front.proj st x₁ W))))) =
    T.formT st x₁ (T.chalβ [x₀, x₁, x₂] j) ((zeroTargets T).front.proj st x₁ W)
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (by rw [natDegree_C]; omega)]
  simp [TailB.sumΩ, wf.k_ne]

theorem zeroMsg_opens (st) : Opens (noFinal T.iop) (zeroTargets T).msg T.grind st 0 := by
  intro c xs hx hok x S hg hS i hi
  have wf₀ : (zeroTargets T).Wf g := { wf with }
  have := (TailB.complete wf₀ st 0 c xs (zeroTargets_holds T st) hx hok).2 i
    ((wf.pos.shape x S hS).2.2 i hi)
  exact this

theorem zero_fails [DecidableEq (Q St (TailB.Msg F (k + l) η nz ρ dq) (Leaf F (TailB.Row m ρ nb) η) Digest)]
    {φΓ φβ φp : ℝ≥0∞} {fin msg gr st}
    (hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ) (hβ : Pr (U X) (fun x => T.decβ x = none) ≤ φβ)
    (hp : Pr (U X) (fun x => gr x = true ∧ T.pos x = none) ≤ φp * Pr (U X) fun x => gr x = true)
    (hz : T.front.zok st 0 = true)
    (h2 : ∀ st W r xs, xs.length ≤ 2 → msg st W r xs = (zeroTargets T).msg st W r xs)
    (L : Log _ (Ans _ _ _ Digest X)) (hL : L.length ≤ 0) :
    Pr ((forger (aim { T.iop with final := fin } msg gr) st 0).run (ro (unif _)) L)
      (fun o => o.1 = none) ≤ (φΓ + φβ) + (Pr (U X) (fun x => gr x = false) ^ T.maxNonce + φp)
      + (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
  have : Inhabited (TailB.Msg F (k + l) η nz ρ dq) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => 0
    | _ => φβ
  refine (aim_fails (V := { T.iop with final := fin }) (φ := φ) (TailB.hvzk wf).fresh
    (fun r xs hx => ?_) hp L hL).trans (le_of_eq ?_)
  · match xs, hx with
    | [], _ => exact (Pr_isSome_false _).trans_le hΓ
    | [x₀], _ =>
      refine (Pr_eq_zero _ fun x h => ?_).le
      change T.front.zok st (TailB.getZ [_, msg st 0 r [x₀, x]]) = false at h
      rw [h2 _ _ _ [x₀, x] le_rfl] at h
      change T.front.zok st ((zeroTargets T).front.proj st x 0) = false at h
      rw [zeroTargets_proj, hz] at h; cases h
    | [_, _], _ => exact (Pr_isSome_false _).trans_le hβ
    | _ :: _ :: _ :: _, hx => exact absurd (show _ < 3 from hx) (by simp)
  · change ∑ i ∈ Finset.range 3, φ i + _ + _ = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, φ, zero_add, add_zero, Nat.cast_one,
      one_mul]
    rfl
end TailB

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
open Classical

/-- Sizes under which restarts that are not due to `z` or the nonce are rare. -/
structure KeySmall (k : KeyCfg P) : Prop where
  ok : ∃ a, k.Ok num(level) a
  g : k.g ≤ 24
  n : k.η * (k.nr + k.ρ * k.nb + k.ρ) + k.ρ * (k.J + k.nc) ≤ 2 ^ 20
  l : k.l ≤ 2 ^ 5 ∧ 2 * k.l ≤ 2 ^ k.logD
  logD : k.logD ≤ 16

/-- A prover whose first two messages are those for zero targets, on the zero table. -/
theorem zero_forges (s : KeySmall k) (A) (fin msg) (pk : PubKey C.hashes)
    (h2 : ∀ st W r xs, xs.length ≤ 2 → msg st W r xs = (zeroTargets (underA k C.hashes A)).msg st W r xs)
    (h3 : ∀ st W r (xs : List _), xs.length = 3 → ∃ Q, msg st W r xs = .q Q) :
    let V := { (underA k C.hashes A).iop with final := fin }
    (∀ L : Log _ (Ans _ _ _ Digest _), L.length ≤ 0 →
      Pr ((forger (aim V msg V.grind) pk 0).run (ro (unif _)) L) (fun o => o.1 = none) ≤ (2 ^ 190)⁻¹) ∧
    ∀ H π, May H (forger (aim V msg V.grind) pk 0) (some π) →
      Sendable (C.pkCodec k) k.l k.logD π := by
  intro V
  obtain ⟨a, ok⟩ := s.ok
  have : Inhabited (KeyMsg k) := ⟨.z 0⟩
  have wf : (underA k C.hashes A).Wf k.g := pull_wf _ _ (ok.wf C.hashes)
  constructor
  · intro L hL
    have key : ∀ a b l B : ℕ, 256 * (a + b + l) + 1 ≤ 17 * B → a + b ≤ 2 ^ 20 → a * 256 ≤ 17 * B ∧
      b * 256 ≤ 17 * B ∧ l * 256 + 1 ≤ 17 * B ∧ a ≤ 2 ^ 20 ∧ b ≤ 2 ^ 20 ∧ 1 ≤ 17 * B := by omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key _ _ _ _ ok.blocks s.n
    have u : ∀ {a b : ℕ}, a ≤ b → ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ := fun h =>
      ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)
    have v : ∀ n : ℕ, n ≤ 2 ^ 20 → (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 200)⁻¹ := fun n h => by
      have := div_le_inv_of_nat (x := n) (y := 2 ^ 256) (z := 2 ^ 200)
        ((Nat.mul_le_mul_left _ h).trans (by norm_num))
      rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    have g2 : Pr (U (Raw k.B)) (fun x => Raw.grind k.g x = false) ^ 2 ^ 32 ≤ (2 ^ 200)⁻¹ := by
      rw [Raw.grind_false ok.num.g_le k6]
      exact (grind_tail s.g).trans (u (by norm_num))
    have g3 : k.l * ((k.l : ℝ≥0∞) / 2 ^ k.logD) ^ 256 ≤ (2 ^ 200)⁻¹ := by
      have : (k.l : ℝ≥0∞) / 2 ^ k.logD ≤ 2⁻¹ := by
        simpa using div_le_inv_of_nat (z := 2) s.l.2
      refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' this _)) ?_
      rw [← ENNReal.inv_pow]; exact v _ (s.l.1.trans (by norm_num))
    have g4 := ok.num.fresh_le.trans (u (show 200 ≤ num(digestBits) by norm_num))
    have hΓ : Pr (U (Raw k.B)) (fun x => (underA k C.hashes A).decΓ x = none) ≤ (2 ^ 200)⁻¹ := by
      simp only [underA, pull, KeyCfg.tail, TailB.ofStreams]
      exact (Raw.mat_none ok.num.bits_le ok.num.le_q (TailB.rowIx k.nr k.ρ k.nb) k1).trans (v _ k4)
    have hβ : Pr (U (Raw k.B)) (fun x => (underA k C.hashes A).decβ x = none) ≤ (2 ^ 200)⁻¹ := by
      simp only [underA, pull, KeyCfg.tail, TailB.ofStreams]
      exact (Raw.mat_none (n := k.J + 0 + k.nc) ok.num.bits_le ok.num.le_q finSumFinEquiv k2).trans
        (v _ k5)
    have hz : (underA k C.hashes A).front.zok pk 0 = true := by
      simp [underA, pull, KeyCfg.tail, TailB.ofStreams, Front.ofProj, Proj.zok]
    refine (zero_fails wf (gr := Raw.grind k.g) hΓ hβ (Raw.pos_none ok.num.g_le ok.num.logN_le k3)
      hz h2 L hL).trans ?_
    rw [KeyCfg.card_digest, ZMod.card]
    refine (add_le_add (add_le_add le_rfl (add_le_add g2 g3))
      (add_le_add g4 (u (show 200 ≤ num(digestBits) by norm_num)))).trans ?_
    have := div_le_inv_of_nat (x := 6) (y := 2 ^ 200) (z := 2 ^ 190) (by norm_num)
    rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
    refine le_trans (le_of_eq ?_) this
    generalize ((2 : ℝ≥0∞) ^ 200)⁻¹ = x
    ring
  · refine fun H π => aim_sendable (V := V) rfl le_rfl (fun _ _ e => (Sampler.run_queries e).2.2)
      fun st W r xs i hx hi hok => ?_
    change i < 3 at hi
    change (TailB.encMsg _ _ _ _ _).isSome
    match i, hi with
    | 0, _ => rw [h2 _ _ _ _ (by omega)]; simp [TailB.msg, hx, TailB.encMsg]
    | 1, _ =>
      obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1 hx
      change (underA k C.hashes A).ok st [_, msg st W r [x₀, x₁]] [x₀, x₁] = true at hok
      rw [h2 _ _ _ _ le_rfl] at hok ⊢
      exact encZ_isSome (B := k.B) (st := (st, A)) (p₀ := k.guard) (p₁ := k.noProj) hok
    | 2, _ => obtain ⟨Q, e⟩ := h3 st W r xs hx; rw [e]; rfl

variable (C k) in
/-- The key verifier without the test on the sums. -/
noncomputable def keyNoSum : KeyVerifier C k := fun A => whole (noFinal (underA k C.hashes A).iop)
variable (C k) in
/-- The key verifier without the comparison of the root. -/
noncomputable def keyNoRoot : KeyVerifier C k := fun A => rootless (underA k C.hashes A).iop

theorem noSum_forges (s : KeySmall k) (A pk) : Forges (keyNoSum C k A)
    (Sendable (C.pkCodec k) k.l k.logD) (forger (aim (noFinal (underA k C.hashes A).iop)
      (zeroTargets (underA k C.hashes A)).msg (underA k C.hashes A).grind) pk 0) pk 0 (2 ^ 190)⁻¹ := by
  have z := zero_forges s A (fun _ _ _ => true) _ pk (fun _ _ _ _ _ => rfl)
    fun st W r xs e => ⟨_, by simp only [TailB.msg, e]; rfl⟩
  obtain ⟨a, ok⟩ := s.ok
  have : Inhabited (KeyMsg k) := ⟨.z 0⟩
  have wf : (underA k C.hashes A).Wf k.g := pull_wf _ _ (ok.wf C.hashes)
  exact ⟨fun H π e => ⟨(aim_sound ⟨fun _ h => h, fun _ _ _ _ => rfl⟩ (wf.pos.opens ok.num.l_pos) e).2
    (zeroMsg_opens wf pk), z.2 H π e⟩, z.1⟩

theorem noRoot_forges (s : KeySmall k) (A pk) : Forges (keyNoRoot C k A)
    (Sendable (C.pkCodec k) k.l k.logD) (forger (aim (underA k C.hashes A).iop
      (flatMsg (underA k C.hashes A)) (underA k C.hashes A).grind) pk 0) pk 0 (2 ^ 190)⁻¹ := by
  have z := zero_forges s A (underA k C.hashes A).final (flatMsg (underA k C.hashes A)) pk
    (fun _ _ _ _ h => if_pos h) fun st W r xs e => ⟨_, if_neg (by omega)⟩
  obtain ⟨a, ok⟩ := s.ok
  have : Inhabited (KeyMsg k) := ⟨.z 0⟩
  have wf : (underA k C.hashes A).Wf k.g := pull_wf _ _ (ok.wf C.hashes)
  exact ⟨fun H π e => ⟨(aim_sound (flatMsg_passes wf pk 0) (wf.pos.opens ok.num.l_pos) e).1,
    z.2 H π e⟩, z.1⟩

theorem toA_rare (h2 : 2 ^ C.qb ≤ 2 * P.q) (hb : C.qb ≤ 64) (hB : P.N * 256 ≤ 17 * C.B)
    (hn : P.n * P.n * P.N ≤ 2 ^ 56) :
    Pr (PMF.uniformOfFintype (C.full c k).H.RA) (fun r => C.toA r = none) ≤ 1 / 2 ^ 200 := by
  refine (Live.toA_none h2 hb hB).trans ?_
  have := div_le_inv_of_nat (x := P.n * P.n * P.N) (y := 2 ^ 256) (z := 2 ^ 200)
    ((Nat.mul_le_mul_left _ hn).trans (by norm_num))
  rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← one_div (2 ^ 200)] at this

/-- One load and `2 ^ 66` hash calls win with probability at least `1 - 2 ^ -189`, and the claim is false. -/
def KeyTaken (T : Setting C (proofs C.hashes c k)) (V : KeyVerifier C k) : Prop :=
  (∃ A, AtClients A (oneLoad (2 ^ 66)) ∧ 1 - 1 / 2 ^ 189 ≤ keyLoss T V A) ∧ KeyFails T V

set_option exponentiation.threshold 500 in
theorem keyTaken {T : Setting C (proofs C.hashes c k)} (hW : T.W = C.wire c k) (h : C.Fits)
    (f : ProofFits c k) (s : C.Small c k)
    (hA : Pr (PMF.uniformOfFintype (C.full c k).H.RA) (fun r => C.toA r = none) ≤ 1 / 2 ^ 200)
    (hw : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32) {V} {G : KeyForger C k} {mat}
    (hG : ∀ A, Forges (V A) (Sendable (C.pkCodec k) k.l k.logD) (G A) ⟨(0 : Digest), mat⟩ 0 (2 ^ 190)⁻¹)
    (hq : ∀ A, (G A).QBound (2 ^ 33)) (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w) :
    KeyTaken T V := by
  have q := (qbound_forgeKey (mat := mat) hw (by norm_num) hq).mono (show _ ≤ 2 ^ 66 by norm_num)
  have p : (1 - 1 / 2 ^ 189 : ℝ≥0∞) ≤ _ := (tsub_le_tsub_left (show (2 ^ 190 : ℝ≥0∞)⁻¹ + 1 / 2 ^ 200 ≤ 1 / 2 ^ 189 by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp; norm_num) _).trans (keyAdv_ge hW h f s hA hG hm fun _ => rfl)
  refine ⟨⟨_, at_loader q, p⟩, keyFails_of q p ?_⟩
  refine lt_of_lt_of_le (b := 1 - 2⁻¹) ?_ (tsub_le_tsub_left (by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by norm_num)) _)
  rw [ENNReal.one_sub_inv_two, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

theorem qbound_aim (s : KeySmall k) (A fin msg gr pk W) : (forger (aim
    { (underA k C.hashes A).iop with final := fin } msg gr) pk W).QBound (2 ^ 33) := by
  refine (qbound_forger _).mono ?_
  change 2 * 2 ^ k.logD + 2 * 3 + 2 ^ 32 + 1 ≤ _
  have := Nat.pow_le_pow_right two_pos s.logD
  omega

/-- What the attacks use of a suite. -/
structure KeyReady (T : Setting C (proofs C.hashes c k)) : Prop where
  W : T.W = C.wire c k
  fits : C.Fits
  proofFits : ProofFits c k
  small : C.Small c k
  toA : Pr (PMF.uniformOfFintype (C.full c k).H.RA) (fun r => C.toA r = none) ≤ 1 / 2 ^ 200
  card : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32
  key : KeySmall k

variable {T : Setting C (proofs C.hashes c k)} (r : KeyReady T) {mat : P.PubMat}
  (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w)
include r hm

theorem KeyReady.noSum : KeyTaken T (keyNoSum C k) :=
  keyTaken r.W r.fits r.proofFits r.small r.toA r.card (noSum_forges r.key · _)
    (fun _ => qbound_aim r.key ..) hm

theorem KeyReady.noRoot : KeyTaken T (keyNoRoot C k) :=
  keyTaken r.W r.fits r.proofFits r.small r.toA r.card (noRoot_forges r.key · _)
    (fun A => qbound_aim r.key A (underA k C.hashes A).final ..) hm

end Sylvanite.Witness.Cheat

namespace Sylvanite.Witness.Cheat
open Nizk Suites Final
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.keyReady (s : SuiteId) : KeyReady s.setting where
  W := rfl
  fits := s.fits
  proofFits := s.proofFits
  small := s.small
  toA := toA_rare (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
  card := s.small_clientsuites.card
  key := ⟨⟨_, s.keyOk⟩, by cases s <;> decide +kernel, by cases s <;> (rw [KeyLayout.nc_eq]; decide +kernel),
    by cases s <;> decide +kernel, by cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.keyNoSum (s : SuiteId) : KeyTaken s.setting (keyNoSum s.C s.key) :=
  s.keyReady.noSum s.noWitness

protected theorem _root_.Sylvanite.SuiteId.keyNoRoot (s : SuiteId) : KeyTaken s.setting (keyNoRoot s.C s.key) :=
  s.keyReady.noRoot s.noWitness

end Sylvanite.Witness.Cheat
