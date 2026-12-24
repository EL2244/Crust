import Sylvanite.Proof.Math.Quantum.ThinMid
import Sylvanite.Spec.QuantumRed
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Math.Cost.Main
import Sylvanite.Proof.Math.Cost.Closed
import Sylvanite.Proof.Math.Quantum.OmuNum
/-! From KeyGen to reductions that publish the key over a table of strings. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Cost
open Quantum Suite Seeding Bridge
open Sylvanite.Comp hiding pure
variable {S : Suite} {Z : Seeding S} {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}
  {X : S.pk.Sim} {Zl : PMF X.Z} {res : S.P.MatA → PMF S.H.RA} {δp : ℕ → ℝ≥0∞} {T₀ : ℕ}

theorem play_closeQ {N : Reg S.Q} (B : S.After N) (hp : PubHyp Y X Zl res δp) {T : S.Logs}
    (hT : S.Leftover T₀ T) (M mat G) :
    Close (δp T₀) (published Y M mat (serveQ B G M) T)
      (((B.toPlay X Zl res (PMF.pure T)).play M mat).eval G) := by
  convert hp.close T₀ T hT M mat (serveQ B G M) using 1
  simp only [Suite.Play.play, After.toPlay, eval_bind, eval_coin, PMF.pure_bind]
  refine bind_congr_support _ fun seed _ => bind_congr_support _ fun raw _ =>
    bind_congr_support _ fun ρ _ => bind_congr_support _ fun z _ => bind_congr_support _ ?_
  rintro ⟨_ | π, L⟩ -
  · rfl
  · simp only [eval_bind, onLogs, eval_coin, After.eval_sym, outS, serveQ, run_bind, PMF.map_bind]

variable (Y) in
/-- The reductions' game: attempts until one succeeds, then `aft`, asking at `a + h k₁`. -/
noncomputable def playQ (c : List Word → Comp Bytes (RB Bytes Block) Bool)
    (aft : S.P.MatA → S.P.PubMat → U S Bool) : Play S.P := fun k₁ M mat =>
  (tries Y c (aft M mat) S.P.keyTries).ideal.subst fun q => ask (q.2 + q.1 ⬝ᵥ k₁)

variable {c : List Word → Comp Bytes (RB Bytes Block) Bool} {aft : S.P.MatA → S.P.PubMat → U S Bool}
  {N : Reg S.Q} {φ : ℝ≥0∞ → ℝ≥0∞} {n : ℕ} {d b : ℝ≥0∞}

theorem won_le_real {B : S.After N} (hz : ∀ DL, (B.toPlay X Zl res DL).ZkStep T₀ d)
    (mono : Monotone φ) (hides : S.PkHides X Zl φ) (expands : S.ExpandsUniformly res)
    (hp : PubHyp Y X Zl res δp) {a δr κ d' : ℝ≥0∞} (hφ : ∀ x, φ x ≤ κ * x + d')
    (ht : RateTyped S T₀ a) (hf : ∀ j, KeyOnly (fails S j)) (hpub : ∀ M mat, Public (aft M mat))
    (hl : ∀ p : S.M Bool, KeyOnly p → ∀ M mat G, ((p.run S.rom S.noLogs).bind fun o =>
        if o.1 then published Y M mat (serveQ B G M) o.2 else PMF.pure false) =
      outU (onPub (strs β p) >>= fun b => if b then aft M mat else pure false) G {})
    (hr : RateReal β Y c a δr) (DL) :
    a * Ex (S.keyGen.run S.rom S.noLogs) (pwon (B.toPlay X Zl res DL)) ≤
      (d + T₀ / Fintype.card S.H.Seed + d' + κ * δp T₀) +
      κ * ((Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k =>
        (tries Y c (aft M (k.pub M)) S.P.keyTries).ideal.eval (symK k.k) true) + δr) := by
  set n := S.P.keyTries
  set e := d + T₀ / Fintype.card S.H.Seed + d' + κ * δp T₀
  let V := fun (M : S.P.MatA) (k : S.P.KeyCoins) (T : S.Logs) =>
    published Y M (k.pub M) (serveQ B (symK k.k) M) T true
  have one : ∀ T, S.Leftover T₀ T → Ex (S.keyAttempt.run S.rom T) (pwon (B.toPlay X Zl res DL)) ≤
      e + κ * Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => V M k T := by
    intro T hT
    have := attempt_ple (B.toPlay X Zl res (PMF.pure T)) (hz _) mono hides expands
      fun L hL => by obtain rfl : L = T := by simpa [After.toPlay] using hL
                     exact hT
    erw [ex_pure] at this
    refine le_trans this ?_
    have r : (B.toPlay X Zl res (PMF.pure T)).real true ≤
        (Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => V M k T) + δp T₀ := by
      simp only [Suite.Play.real, bind_apply_ex]
      exact ex_le_add _ fun M _ => ex_le_add _ fun k _ =>
        (close_true (play_closeQ B hp hT M _ _)).2
    grw [hφ, r]
    exact le_of_eq (by simp only [e]; ring)
  let U := fun j (M : S.P.MatA) (k : S.P.KeyCoins) => outU (onPub (strs β (fails S j)) >>= fun b =>
    if b then aft M (k.pub M) else pure false) (symK k.k) {} true
  have step : ∀ j ∈ Finset.range n, (Ex ((fails S j).run S.rom S.noLogs) fun o =>
        if o.1 then Ex (S.keyAttempt.run S.rom o.2) (pwon (B.toPlay X Zl res DL)) else 0) ≤
      outS (fails S j) S.noLogs true * e +
        κ * Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => U j M k := by
    intro j hj
    calc _ ≤ Ex ((fails S j).run S.rom S.noLogs) fun o => (if o.1 = true then 1 else 0) * e +
          κ * Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k =>
            if o.1 then V M k o.2 else 0 := by
          refine ex_mono _ fun o ho => ?_
          split_ifs with b
          · simpa using one _ (ht.1 j (Finset.mem_range.1 hj) o ho b)
          · exact zero_le
      _ ≤ _ := by
          rw [ex_add, ex_mul_const, ex_ite_eq_pr, ex_const_mul]
          gcongr
          · rw [outS, ← pr_true_eq, Privacy.Pr_map]
          rw [ex_swap]
          refine ex_mono _ fun M _ => ?_
          rw [ex_swap]
          refine ex_mono _ fun k _ => le_of_eq ?_
          simp only [U, ← hl _ (hf j)]
          rw [bind_apply_ex]
          congr 1; funext o
          split_ifs
          · rfl
          · simp
  have rate : a * ∑ j ∈ Finset.range n, (Ex (PMF.uniformOfFintype S.P.MatA) fun M =>
      Ex S.keyCoins fun k => U j M k) ≤ (Ex (PMF.uniformOfFintype S.P.MatA) fun M =>
      Ex S.keyCoins fun k => (tries Y c (aft M (k.pub M)) n).ideal.eval (symK k.k) true) + δr := by
    rw [← ex_sum, ← ex_const_mul]
    refine ex_le_add _ fun M _ => ?_
    rw [← ex_sum, ← ex_const_mul]
    refine ex_le_add _ fun k _ => ?_
    rw [Upper.ideal_eval]
    exact hr _ (hpub M _) _
  refine (mul_le_mul' le_rfl ((ht.2.2 _ fun _ => rfl).trans (Finset.sum_le_sum step))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_add, ← mul_assoc a _ e,
    mul_left_comm a κ]
  gcongr
  exact (mul_le_mul' ht.2.1 le_rfl).trans (one_mul _).le

theorem ideal_leQ {ι : Type} {B : ι → S.After N} {T : ℕ} (hB : ∀ i, (B i).Bounded T n)
    (hb : ∀ i, (B i).IdealLe b) (hp : PubHyp Y X Zl res δp)
    (hl : ∀ L, Shared Y L → ∃ μ : PMF (S.Logs × ι), (∀ x ∈ μ.support, S.Leftover L.length x.1) ∧
      ∀ M mat G sv pr, outU (aft M mat) G ⟨L, sv, pr⟩ =
        μ.bind fun x => published Y M mat (serveQ (B x.2) G M) x.1)
    (hr : RateIdeal Y c T₀) (M mat) :
    (Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
      Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
        (tries Y c (aft M mat) S.P.keyTries).ideal.eval
          (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true)
    ≤ (n : ℝ≥0∞) ^ 2 / (2 * S.P.p) + b + δp T₀ := by
  refine le_of_eq_of_le ?_ (hr ((PMF.uniformOfFintype (Fin S.P.e → S.P.F)).bind fun k₁ =>
      (PMF.uniformOfFintype (S.P.F → S.P.Mu)).map (k₁, ·)) (aft M mat)
    (fun i q => (i.2 (q.2 + q.1 ⬝ᵥ i.1) : S.P.F)) _ fun L sv pr hL hT => ?_)
  · simp only [ex_bind, ex_map, Upper.ideal_eval]
  obtain ⟨μ, hμ, hc⟩ := hl L hL
  simp only [hc, bind_apply_ex]
  rw [ex_swap]
  refine ex_le_of_le _ fun x hx => ?_
  have hx' := (hμ x hx).mono hT
  refine (ex_mono _ fun i _ => (close_true (play_closeQ (B x.2) hp hx' M mat _)).1).trans ?_
  rw [ex_add, ex_const]
  gcongr
  set C : S.Play := (B x.2).toPlay X Zl res (PMF.pure x.1)
  let p : Comp S.SymQ (fun _ => S.P.Mu) Bool := (C.play M mat).subst fun q => Subtype.val <$> ask q
  have hp' : p.QBound n := Cost.subst (fun q => (Cost.ask q).map _)
    (C.play_qbound (After.sym_qbound (hB _)) M mat)
  have ev : ∀ G : S.SymQ → S.P.Mu, p.eval G = (C.play M mat).eval fun q => (G q : S.P.F) :=
    fun G => eval_subst_of (fun q => (G q : S.P.F)) G _ (fun _ => rfl) _
  have t := (close_true (Tweak.tweak_sq hp')).1
  simp only [ev, ZMod.card, bind_apply_ex] at t
  rw [ex_bind]; simp only [ex_map]
  refine t.trans ((add_le_add ?_ le_rfl).trans_eq (add_comm _ _))
  simp only [← pr_true_eq, Suite.Play.play, C, After.toPlay, eval_bind, eval_coin, pr_bind_ex, ex_pure]
  iterate 5 (rw [Hidden.ex_comm]; refine ex_le_of_le _ fun _ _ => ?_)
  rename_i seed _ raw _ ρ _ z _ o _
  obtain ⟨_ | π, Lpk⟩ := o
  · simp [ex_const]
  simp only [onLogs, eval_bind, eval_coin, pr_bind_ex]
  rw [Hidden.ex_comm]
  refine ex_le_of_le _ fun o ho => ?_
  rw [← pr_bind_ex]
  refine hb _ _ _ fun y hy => ?_
  simp only [Suite.hash, run_ask, Suite.rom, sumH, PMF.support_map, Set.mem_image] at ho
  obtain ⟨u, hu, rfl⟩ := ho
  have base : ∀ y ∈ (⟨.expA seed, raw⟩ :: x.1.1 : Log S.HQ S.HR),
      (∃ s, y.1 = .expA s) ∨ ∃ pk π, y.1 = .kid pk π := fun y hy =>
    Or.inl ((List.mem_cons.1 hy).elim (fun e => ⟨seed, by rw [e]⟩) (hx'.1 y))
  rcases mem_support_ro _ hu with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e] at hy
  · exact base y hy
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inr ⟨_, _, rfl⟩
    · exact base y hy

theorem real_leQ (hη : S.η = Consts.cbdElt S.P) (hk : S.Dk = wideLaw S.P) {y : ℝ≥0∞}
    (hi : ∀ M mat, (Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
      Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
        (tries Y c (aft M mat) S.P.keyTries).ideal.eval
          (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true) ≤ y) :
    (Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k =>
        (tries Y c (aft M (k.pub M)) S.P.keyTries).ideal.eval (symK k.k) true) ≤
      (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * (hardSum S.P (playQ Y c aft) + y)
        + hardErr S.P := by
  have ev : ∀ k₁ M mat (H : S.P.F → S.P.F), (playQ Y c aft k₁ M mat).eval H =
      (tries Y c (aft M mat) S.P.keyTries).ideal.eval fun q => H (q.2 + q.1 ⬝ᵥ k₁) :=
    fun k₁ M mat H => eval_subst_of (fun q : S.SymQ => H (q.2 + q.1 ⬝ᵥ k₁)) H _ (fun _ => rfl) _
  refine le_of_eq_of_le ?_ ((real_le S hη hk (playQ Y c aft)).trans ?_)
  · simp only [bind_apply_ex, Play.key, ev]
    congr 1; funext M; congr 1; funext k; congr 2; funext q
    rw [symK, ← tagKey_cons, Fin.cons_self_tail]
  have k1 : 1 ≤ (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) := one_le_pow₀ le_self_add
  rw [hardSum, mul_add, mul_add, mul_add]
  gcongr ?_ + ?_ + ?_ * _ + _ * ?_ + _
  exacts [le_mul_of_one_le_left' k1, le_mul_of_one_le_left' k1,
    le_self_pow₀ le_self_add (Nat.succ_ne_zero _), by
      simp only [Play.ideal, ev]
      iterate 4 (rw [ex_swap]; refine ex_le_of_le _ fun _ _ => ?_)
      exact hi _ _]

/-- The errors of the steps in closed form. -/
theorem mid_closed {r cR : ℚ} {K cv A B qE qV T : ℕ} (h : S.OmuNums r (cR * (1 + 1 / 2 ^ 20)) K cv)
    (hcR : 0 ≤ cR) (hO : (Fintype.card S.H.Out : ℝ≥0∞) = 2 ^ num(digestBits))
    (hS : (Fintype.card S.H.Seed : ℝ≥0∞) = 2 ^ num(digestBits)) (hE : qE ≤ A)
    (hT : B + 2 ^ 9 * qE + 2 * qV + 2 ≤ T) {δ e₁ e₂ x : ℝ≥0∞} (hδ : δ ≤ 2 ^ num(digestBits - 234) * (2 ^ num(digestBits))⁻¹)
    (h₁ : e₁ ≤ 2 ^ num(digestBits - 244) * (2 ^ num(digestBits))⁻¹) (h₂ : e₂ ≤ 2 ^ num(digestBits - 223) * (2 ^ num(digestBits))⁻¹) :
    let κ := (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 + 1 / 2 ^ 20)
    ENNReal.ofReal r * ((deltaPk (2 ^ 41) B + (2 ^ 41 : ℕ) / Fintype.card S.H.Seed
        + ((1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + 1 / 2 ^ 216) + κ * δ)
      + κ * ((1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * (x + ((S.symQueries qE qV : ℝ≥0∞) ^ 2 /
        (2 * S.P.p) + G9.boundAt S (Consts.wideMax S.P) (64 * Consts.wideMax S.P) A B qE qV + δ))
        + e₁ + e₂))
      ≤ K * x + K * (S.guessFactor * A ^ 2 + 1) / 2 ^ num(level) + T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + T / 2 ^ num(digestBits - 18)
        + 1 / 2 ^ 200 := by
  obtain ⟨-, ⟨p1, p2⟩, hl, he, c0, ⟨r0, r1⟩, cK, ⟨K3, K13⟩, -, hn⟩ := h
  have hK := factor_le p2 he r0 c0 cK
  have e20 : ENNReal.ofReal ((cR * (1 + 1 / 2 ^ 20) : ℚ) : ℝ) =
      ENNReal.ofReal cR * (1 + 1 / 2 ^ 20) := by
    push_cast
    rw [ofReal_mul (by exact_mod_cast hcR), ofReal_add (by norm_num) (by positivity),
      ofReal_div_of_pos (by positivity), ofReal_pow (by norm_num)]; simp
  rw [e20, ← mul_assoc (1 + 1 / 2 ^ 104)] at hK
  have hρ : ENNReal.ofReal r ≤ 256 := by
    rw [← ENNReal.ofReal_ofNat]; exact ofReal_le_ofReal (by exact_mod_cast r1)
  generalize ENNReal.ofReal r = ρ at *
  have hw := wideMax_tiny p1
  have hg := guess_closed (S := S) (T := T) (qV := qV) hl hE (by omega)
  set w := Consts.wideMax S.P
  intro κ
  set κ₀ := (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR
  set k := (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1)
  have k1 : 1 ≤ k := one_le_pow₀ le_self_add
  have hK : ρ * κ * k ≤ K := hK
  have hκ : ρ * κ ≤ K := le_trans (le_mul_of_one_le_right' k1) hK
  have hκ₀ : ρ * κ₀ ≤ K := le_trans (by gcongr; exact le_mul_of_one_le_right' le_self_add) hκ
  have hp : (2 * (S.P.p : ℝ≥0∞))⁻¹ ≤ w :=
    le_trans (ENNReal.inv_le_inv.2 (by rw [two_mul]; exact le_self_add)) le_self_add
  clear p1 p2 hl cK c0 r0 r1
  have t1 : S.symQueries qE qV ^ 2 ≤ T ^ 3 :=
    (Nat.pow_le_pow_left (by unfold symQueries; nlinarith) 2).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have t2 : B + qE * (S.P.nMain + 2) + 2 * qV + 2 ≤ T := by nlinarith
  have tA : (B : ℝ≥0∞) ≤ T := by exact_mod_cast (by omega : B ≤ T)
  have st : (S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p) + G9.boundAt S w (64 * w) A B qE qV
      ≤ T ^ 3 * (521 * (2 ^ num(fpBits - 1))⁻¹) + (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level) + 17 * T) * (2 ^ num(digestBits))⁻¹ := by
    rw [G9.boundAt, hO, div_eq_mul_inv]
    calc _ ≤ (T : ℝ≥0∞) ^ 3 * (2 ^ num(fpBits - 1))⁻¹ + (8 * T ^ 3 * ((2 ^ num(fpBits - 1))⁻¹ + 64 * (2 ^ num(fpBits - 1))⁻¹)
          + (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level) + 17 * T) * (2 ^ num(digestBits))⁻¹) := by
          refine add_le_add (mul_le_mul' (by exact_mod_cast t1) (hp.trans hw)) (add_le_add ?_ hg)
          gcongr
      _ = _ := by ring
  have K' : (K : ℝ≥0∞) ≤ 2 ^ 13 := by exact_mod_cast K13
  have a1 : (K : ℝ≥0∞) * 521 * (2 ^ num(fpBits - 1))⁻¹ ≤ (2 ^ num(fpBits / 2 * 2 - 24))⁻¹ :=
    two_pow_inv_le _ num(fpBits % 2 + 23) (by grw [K']; norm_num) rfl
  have a2 : ((K : ℝ≥0∞) * 17 + 256) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 18))⁻¹ :=
    two_pow_inv_le _ 18 (by grw [K']; norm_num) rfl
  have a3 : (256 * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216)) + K * (2 ^ num(digestBits - level - 27) + 2 * 2 ^ num(digestBits - 234) + 2 ^ num(digestBits - 244) + 2 ^ num(digestBits - 223))
      : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ 200)⁻¹ := two_pow_inv_le _ num(digestBits - 200) (by grw [K']; norm_num) rfl
  have a4 : ((2 : ℝ≥0∞) ^ 1198)⁻¹ ≤ (2 ^ num(digestBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  have e192 : ((2 : ℝ≥0∞) ^ num(level))⁻¹ = 2 ^ num(digestBits - level) * (2 ^ num(digestBits))⁻¹ := inv_two_pow num(level) num(digestBits - level) rfl
  have e216 : ((2 : ℝ≥0∞) ^ 216)⁻¹ = 2 ^ num(digestBits - 216) * (2 ^ num(digestBits))⁻¹ := inv_two_pow 216 num(digestBits - 216) rfl
  have e219 : ((2 : ℝ≥0∞) ^ num(level + 27))⁻¹ = 2 ^ num(digestBits - level - 27) * (2 ^ num(digestBits))⁻¹ := inv_two_pow num(level + 27) num(digestBits - level - 27) rfl
  clear_value κ κ₀ k
  simp only [deltaPk, hS, div_eq_mul_inv, one_mul, e216, e219, Nat.cast_pow, Nat.cast_ofNat] at st ⊢
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = u at *
  calc _ ≤ ρ * (((2 * 2 ^ 41 + 2) * u + T * u + 2 ^ 41 * u + (κ₀ * (2 ^ num(digestBits - level - 27) * u + (2 ^ num(level))⁻¹)
          + 2 ^ num(digestBits - 216) * u) + κ * (2 ^ num(digestBits - 234) * u)) + κ * (k * (x + (T ^ 3 * (521 * (2 ^ num(fpBits - 1))⁻¹)
          + (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level) + 17 * T) * u + 2 ^ num(digestBits - 234) * u)) + 2 ^ num(digestBits - 244) * u
          + 2 ^ num(digestBits - 223) * u)) := by
          gcongr _ * (_ + ?_ + _ + _ + _ * ?_ + _ * (_ * (_ + (?_ + ?_)) + ?_ + ?_))
          exact mul_le_mul' tA a4
    _ = ρ * κ * k * x + (ρ * κ * k * (S.guessFactor * A ^ 2 * (2 ^ num(digestBits - level) * u))
          + ρ * κ₀ * (2 ^ num(level))⁻¹) + T ^ 3 * (ρ * κ * k * 521 * (2 ^ num(fpBits - 1))⁻¹)
          + T * ((ρ * κ * k * 17 + ρ) * u) + (ρ * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216))
          + (ρ * κ₀ * 2 ^ num(digestBits - level - 27) + (ρ * κ * 2 ^ num(digestBits - 234) + ρ * κ * k * 2 ^ num(digestBits - 234)) + ρ * κ * 2 ^ num(digestBits - 244)
          + ρ * κ * 2 ^ num(digestBits - 223))) * u := by ring
    _ ≤ K * x + (K * (S.guessFactor * A ^ 2 * (2 ^ num(digestBits - level) * u)) + K * (2 ^ num(level))⁻¹)
          + T ^ 3 * (K * 521 * (2 ^ num(fpBits - 1))⁻¹) + T * ((K * 17 + 256) * u)
          + (256 * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216)) + (K * 2 ^ num(digestBits - level - 27) + (K * 2 ^ num(digestBits - 234) + K * 2 ^ num(digestBits - 234))
          + K * 2 ^ num(digestBits - 244) + K * 2 ^ num(digestBits - 223))) * u := by gcongr
    _ ≤ _ := by
        rw [← e192]
        gcongr ?_ + _ * ?_ + _ * ?_ + ?_
        · exact le_of_eq (by ring)
        · exact le_of_eq_of_le (by ring) a3

end Sylvanite.Cost
