import Meta.Num
import Sylvanite.Witness.ClientLive
import Sylvanite.Witness.ClientSuites
import Sylvanite.Proof.Math.Live.EndTheorems
/-! The client witnesses with numbers, in the random-oracle model and with no hypothesis on the run. -/
open ENNReal
namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge Privacy Consts Live Suites

/-- Under a Gaussian of width `s ≥ 4`, a slot takes a given value with all coefficients below `p / 2` with probability at
most `2 / s`, since at most one such value of its first coefficient gives it. -/
theorem pr_slot_eq {P : Params} {s : ℝ} (h4 : 4 ≤ s) (j : P.Slot) (v : P.F) :
    Pr (gaussOn (coeffs P (Fin P.m)) fun _ => s)
      (fun w => P.slots w j = v ∧ ∀ x, 2 * |coeffs P _ w x| < P.p) ≤ ENNReal.ofReal (2 / s) := by
  classical
  let i : Idx P (Fin P.m) :=
    ((P.slotPos j).1.1, (P.slotPos j).1.2, Neg.pos P.hN (P.slotPos j).2 0)
  rw [gaussOn, Pr_map, dGaussVec_eq_piPMF fun _ => by linarith]
  refine pr_piPMF_le _ i fun x => ?_
  have key (a : ℤ) : P.slots ((coeffs P _).symm (Function.update x i a)) j =
      a + ∑ k ∈ Finset.univ.erase 0,
        (x (i.1, i.2.1, Neg.pos P.hN (P.slotPos j).2 k) : P.F) * P.y0 ^ (k : ℕ) := by
    rw [Params.slots, Params.pi, Neg.evalAt_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e (k) : Neg.coeff (Neg.slot P.hN ((coeffs P _).symm (Function.update x i a)
        (P.slotPos j).1.1 (P.slotPos j).1.2) (P.slotPos j).2) k =
        Function.update x i a (i.1, i.2.1, Neg.pos P.hN (P.slotPos j).2 k) := by
      rw [Neg.coeff_slot]
      generalize Function.update x i a = y
      conv_rhs => rw [← (coeffs P (Fin P.m)).apply_symm_apply y, coeffs_apply]
    simp only [e]
    congr 1
    · simp [i]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne]; · simp
      intro h
      have := (Neg.posEquiv P.hN).injective (a₁ := (_, k)) (a₂ := (_, 0)) (congrArg (·.2.2) h)
      exact (Finset.mem_erase.1 hk).1 (congrArg Prod.snd this)
  by_cases hE : ∃ a₀ : ℤ, P.slots ((coeffs P _).symm (Function.update x i a₀)) j = v ∧ 2 * |a₀| < P.p
  · obtain ⟨a₀, h0, h1⟩ := hE
    refine (Pr_mono _ (F := (· = a₀)) fun a _ ha => ?_).trans
      ((Pr_eq_apply _ _).trans_le (dGauss_le h4 _))
    have h2 := ha.2 i
    rw [AddEquiv.apply_symm_apply, Function.update_self] at h2
    have h3 : ((a₀ : ℤ) : P.F) = a := by
      have := ha.1.trans h0.symm
      rw [key, key] at this
      exact (add_right_cancel this).symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
    have := Int.eq_zero_of_abs_lt_dvd h3 (by
      have := abs_sub a a₀; omega)
    omega
  · refine (Pr_mono _ (F := fun _ => False) fun a _ ha => hE ⟨a, ha.1, ?_⟩).trans
      ((Pr_false _).trans_le zero_le)
    simpa using ha.2 i

/-- The unit of the bounds below. -/
noncomputable abbrev unit76 : ℝ≥0∞ := (2 ^ 76)⁻¹

theorem div_le_units {a b n : ℕ} (h : a * 2 ^ 76 ≤ n * b) (hb : b ≠ 0) : (a : ℝ≥0∞) / b ≤ n * unit76 := by
  rw [ENNReal.div_le_iff (by simpa) (by simp), mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem pow_le_units {a n : ℕ} (j k : ℕ) (h : a ≤ n * 2 ^ j) (hk : j + 76 ≤ k) :
    (a : ℝ≥0∞) / 2 ^ k ≤ n * unit76 := by
  have := div_le_units (a := a) (b := 2 ^ k) (n := n) ((Nat.mul_le_mul_right _ h).trans (by
    rw [mul_assoc, ← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hk))) (Nat.two_pow_pos k).ne'
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem pow_le_unit {a : ℕ} (j k : ℕ) (h : a ≤ 2 ^ j) (hk : j + 76 ≤ k) : (a : ℝ≥0∞) / 2 ^ k ≤ unit76 := by
  have := pow_le_units (a := a) (n := 1) j k (by rwa [one_mul]) hk
  rwa [Nat.cast_one, one_mul] at this

theorem one_le_unit (k : ℕ) (hk : 76 ≤ k) : (1 : ℝ≥0∞) / 2 ^ k ≤ unit76 := by
  have := pow_le_unit (a := 1) 0 k le_rfl (by omega)
  rwa [Nat.cast_one] at this

theorem sq_le_unit : ((2 ^ 46 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 6) ≤ unit76 := by
  rw [← Nat.cast_pow]; exact pow_le_unit 92 _ (by norm_num) (by norm_num)

theorem tag_le_unit {q : ℕ} (h : q ≤ 2 ^ 44) {εt : ℝ≥0∞} (h3 : εt ≤ (2 ^ 121)⁻¹) :
    ((q + 128 : ℕ) : ℝ≥0∞) * εt ≤ unit76 :=
  (mul_le_mul_right h3 _).trans (pow_le_unit 45 121 (by omega) le_rfl)

theorem clash_le_units : ((2 ^ 44 + 2 : ℕ) : ℝ≥0∞) * ((2 ^ 44 + 2 : ℕ) * kap) ≤ 8 * unit76 := by
  rw [← mul_assoc, ← Nat.cast_mul]
  exact (pow_le_unit 90 _ (by norm_num) (by norm_num)).trans (le_mul_of_one_le_left' (by norm_num))

theorem units_le {n k : ℕ} (h : n * 2 ^ k ≤ 2 ^ 76) : n * unit76 ≤ 1 / 2 ^ k := by
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}

theorem spreads_of {pc} (hM : Matches C pc) {w b} (hB : (C.suite N).Bounded w b) (hq : P.q ≤ P.p)
    (hW : 2 ^ 36 ≤ 2143 * pc.Ww) (hu : P.G * Sample.gaussUnits C.ladW (P.m * P.N) ≤ 2 ^ 40) :
    Spreads (C.suite N) (2 ^ 60 * unit76) := fun j v => by
  have h := hM.widths
  have hs : (2 ^ 18 : ℝ) ≤ Sample.width C.ladW := le_of_sq_le_sq (by
    have : (2 ^ 36 : ℝ) ≤ 2143 * pc.Ww := by exact_mod_cast hW
    have := h.w
    have : (0 : ℝ) ≤ pc.Ww := by positivity
    linarith) h.pos.2.2.1.le
  refine (Pr_mono _ (F := fun w => P.slots w j = v ∧ ∀ x, 2 * |coeffs P _ w x| < P.p) fun u hu e => ⟨e, ?_⟩).trans
    ((Dw_close N hM.blind.w _).1.trans ((add_le_add (pr_slot_eq (by linarith) j v) le_rfl).trans ?_))
  · rintro ⟨γ, i, k⟩
    have : |Neg.coeff (N := P.N) (u γ i) k| ≤ w := hB.w u hu γ i k
    have h2 := hB.hw
    have : (0 : ℤ) ≤ (∑ k, |Neg.coeff (C.suite N).P.t k|) * (C.suite N).P.compErr (C.suite N).P.dv := by positivity
    rw [coeffs_apply]
    change 2 * |Neg.coeff (N := P.N) (u γ i) k| < _
    change 2 * (_ + _) < (P.q : ℤ) at h2
    omega
  have a : ENNReal.ofReal (2 / Sample.width C.ladW) ≤ (2 ^ 59 : ℕ) * unit76 :=
    (ENNReal.ofReal_le_ofReal (show _ ≤ (1 : ℝ) / 2 ^ 17 by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith)).trans (by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      have := div_le_units (a := 1) (b := 2 ^ 17) (n := 2 ^ 59) (by norm_num) (by norm_num)
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_one,
        Nat.cast_pow, Nat.cast_ofNat] using this)
  have b := pow_le_units (n := 2 ^ 59) 40 116 (hu.trans (by norm_num)) le_rfl
  rw [Nat.cast_mul] at b
  exact (add_le_add a b).trans_eq (by rw [← add_mul]; norm_num)

theorem aims_of (hp : P.p ≤ 2 ^ num(fpBits + 6)) : Aims (C.suite N) (2 * unit76) := fun c => by
  have h := (C.key_close N).mono (pow_le_unit num(fpBits + 6) num(64 * wideWords) hp (by norm_num))
  let σ : P.F ≃ P.F := (Equiv.neg _).trans (Equiv.subRight c)
  have e : (PMF.uniformOfFintype P.F).map σ = PMF.uniformOfFintype P.F := by
    ext a; rw [map_equiv_apply]; simp
  have := (h.map σ).trans (e ▸ h.symm)
  exact ((Close.of_eq (ε := 0) (PMF.map_comp ..).symm).trans this).mono (by rw [zero_add, two_mul])

theorem alive_of {Dcl Dpk cp cv cpk cvk} {a f εt : ℝ≥0∞} (hW : W.Inj)
    (hZ : (C.seeding N).Faithful Dcl Dpk epsCoins) (hc : (C.suite N).cl.Costs cp cv)
    (hk : (C.suite N).pk.Costs cpk cvk) (ha : (C.suite N).KeyRate (2 ^ 41) a)
    (hf : (C.suite N).BlindFails (2 ^ num(digestBits / 2 + 8)) f) (ht : (C.suite N).TagFails εt)
    (hδ : Spreads (C.suite N) (2 ^ 60 * unit76))
    (n : P.blindTries = 32 ∧ P.keyTries = 256 ∧ 2 ^ num(fpBits) ≤ P.p ∧ P.p ≤ 2 ^ num(fpBits + 6) ∧ 256 * (cpk + 1) ≤ 2 ^ 41 ∧
      honestCost (C.suite N) cp cpk ≤ 2 ^ 46 ∧ 3 * (1 + P.nMain + 32 * cp) ≤ 2 ^ 44 ∧ P.nMain ≤ 40)
    (h1 : (1 - a) ^ 256 ≤ 1 / 2 ^ 76) (h2 : f ^ 32 ≤ 1 / 2 ^ 76) (h3 : εt ≤ (2 ^ 121)⁻¹)
    (h4 : 1 - a ≤ (471 : ℕ) / 1000) :
    Alive (C.seeding N) W (8 * unit76) ((2 ^ 75 - 16 : ℕ) * unit76) ((2 ^ 65 + 16) * unit76) := by
  obtain ⟨nb, nk, p1, p2, c1, c2, c3, nm⟩ := n
  have nb' : (C.suite N).P.blindTries = 32 := nb
  have nk' : (C.suite N).P.keyTries = 256 := nk
  have u1 : (1 : ℝ≥0∞) / 2 ^ 76 = unit76 := one_div _
  have uT := sq_le_unit
  have u2 := one_le_unit
  have ut := fun q (h : q ≤ 2 ^ 44) => tag_le_unit h h3
  have m1 : 2 ^ 44 + 3 * (1 + P.nMain + 32 * cp) ≤ 2 ^ 46 := by clear p1 p2; omega
  have m2 : 2 ^ 44 + (1 + P.nMain + 0) ≤ 2 ^ 44 + 128 := by clear p1 p2; omega
  have m3 : 0 + (1 + P.nMain + P.nMain * 2) ≤ 0 + 128 := by clear p1 p2; omega
  have sd : (C.seeding N).seedErr epsCoins (2 ^ 44) ≤ 2 * unit76 := by
    have := blind_closed (C.seeding N) Nizk.KeyCfg.card_digest nb' p1 (εt := 0) (n := 0) (q := 0) (T := 2 ^ 46)
      (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_mul, zero_add, mul_zero] at this
    refine le_trans ?_ (this.trans ((add_le_add uT (u2 _ (by norm_num))).trans_eq (two_mul _).symm))
    clear p1 p2; unfold seedErr; gcongr <;> norm_num
  have bl : ∀ {X} (c : (C.seeding N).M (Option X)) (ck : X → _) t xs, c.QBound (2 ^ 44) →
      fails (c >>= fun o => o.elim (pure true) fun x => returns id (ck x) t xs) ≤ 4 * unit76 := fun c ck t xs hq => by
    refine (blind_fails hZ hc hf ht C.spread (T := 2 ^ 46) (by norm_num) hq
      (by rw [nb']; exact m1) ck t xs).trans ?_
    rw [add_assoc, nb']
    refine (add_le_add le_rfl (blind_closed (C.seeding N) Nizk.KeyCfg.card_digest nb' p1 (q := 2 ^ 44)
      (T := 2 ^ 46) m2 (m2.trans (by norm_num)))).trans ?_
    grw [h2, ut _ le_rfl, uT, u2 234 (by norm_num), u1]
    exact le_of_eq (by ring)
  have cl : ∀ {V} {val : ∀ q, (C.seeding N).R q → Option V}, (∀ q v, Pr (unif _ q) (fun r => val q r = some v) ≤ kap) →
      ∀ c : (C.seeding N).M _, c.QBound (2 ^ 44) → fails (noClash val c) ≤ 8 * unit76 := fun h c hq =>
    (pr_clash _ h hq).trans clash_le_units
  refine ⟨fun t xs => ?_, fun c ck t xs hq => (bl c ck t xs hq).trans (by gcongr; norm_num),
    fun c t xs r i hq hh => ?_, fun κ t x => ?_, cl ?_, cl ?_⟩
  · refine (honest_fails hZ hc hf ht C.spread (T := 2 ^ 46) (by norm_num) hW hk ha (by rw [nk']; exact c1) c2 t xs).trans ?_
    rw [nb', nk']
    refine (honest_closed (C.seeding N) Nizk.KeyCfg.card_digest nb' p1 (q := 0) (T := 2 ^ 46) m3
      (m3.trans (by norm_num)) nk').trans ?_
    grw [h1, h2, ut _ (by norm_num), uT,
      u2 231 (by norm_num), u1]
    exact le_of_eq_of_le (show _ = 5 * unit76 by ring) (by gcongr; norm_num)
  · refine (fixed_fails hZ hδ hq hh r t i).trans ?_
    grw [bl c _ t xs hq, sd, nb']
    exact le_of_eq_of_le (show _ = (2 ^ 65 + 8) * unit76 by push_cast; ring) (by gcongr; norm_num)
  · refine (aimed_fails hZ ha ht (aims_of p2) κ t x).trans ?_
    have e : epsCoins ≤ unit76 := pow_le_unit 16 256 le_rfl (by norm_num)
    have := div_le_units (a := 471) (b := 1000) (n := 2 ^ 75 - 22) (by norm_num) (by norm_num)
    grw [h4, h3, e, show ((2 : ℝ≥0∞) ^ 121)⁻¹ ≤ unit76 from (one_div _).ge.trans (u2 121 (by norm_num))]
    erw [add_comm unit76, add_assoc]
    refine (add_le_add this le_rfl).trans (le_of_eq ?_)
    norm_num; ring
  · rintro (((_ | _ | _ | _ | _ | _) | _) | _) v
    case inl.inl.h1 =>
      refine (Pr_mono _ fun r _ e => Option.some.inj e).trans ((C.spread.x v).trans (le_trans ?_ (wideMax_le p1)))
      exact le_mul_of_one_le_left' (by norm_num)
    all_goals exact (pr_eq_zero (by simp [valX])).le.trans zero_le
  · rintro (((_ | _ | _ | _ | _ | _) | _) | _) v
    case inl.inl.h2 =>
      refine (Pr_mono _ fun r _ e => Option.some.inj e).trans ((Pr_eq_apply ..).trans_le ?_)
      exact (PMF.uniformOfFintype_apply _).trans_le (by erw [Nizk.KeyCfg.card_digest])
    all_goals exact (pr_eq_zero (by simp [valO])).le.trans zero_le

theorem ge_of_fails {p : PMF Bool} {ε : ℝ≥0∞} (h : Pr p (· = false) ≤ ε) : 1 - ε ≤ p true := by
  rw [← pr_true_eq, tsub_le_iff_right, ← Pr_add_not p (· = true)]
  exact add_le_add le_rfl ((Pr_mono _ fun b _ e => by simpa using e).trans h)

/-- The empty tag, and the one-byte input `b` in every place. -/
def emptyTag (P : Params) : Consts.Tag P := ⟨⟨[], by decide⟩, fun _ => rfl⟩
def byteIn (b : Byte) (_ : Fin P.nMain) : Short := ⟨[b], by simp⟩

theorem byteIn_ne (i : Fin P.nMain) : byteIn 0 i ≠ byteIn 1 i := by simp [byteIn]

theorem byteIn_len {wcl wpk} :
    SameLengths ((C.codec N wcl wpk).inputs (byteIn 0)) ((C.codec N wcl wpk).inputs (byteIn 1)) :=
  (List.map_ofFn ..).trans (List.map_ofFn (f := fun i => (byteIn (P := P) 1 i).1) (g := List.length)).symm

variable (W Good) (β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- With a random oracle and any limit of at least 2, servers with `Few` calls have advantage at least `c (1 - 2^-70)` in the
verifiability game and in POPRIV2 against clients that finish with `fin`. -/
def ShiftLost (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs))
    (c : ℝ≥0∞) : Prop :=
  let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
  ∀ lim : ℕ∞, 2 ≤ lim →
    (∃ A : Env (Final.rom _ _) ℕ Unit, Few A ∧ c * (1 - 1 / 2 ^ 70) ≤ S.verifAdv lim A) ∧
    ∃ A, Few A ∧ c * (1 - 1 / 2 ^ 70) ≤ S.popriv2Adv (M := Final.rom _ _) lim A

/-- With a random oracle, a server with `Few` calls has advantage at least `c` against request privacy. -/
def PrivBroken (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (c : ℝ≥0∞) : Prop :=
  ∃ A, Few A ∧ c ≤ S.privAdv (M := Final.rom _ _) A

variable {W Good β} (F : Facts W Good) (hs : Small W β)
  (A : Alive (C.seeding N) W (8 * unit76) ((2 ^ 75 - 16 : ℕ) * unit76) ((2 ^ 65 + 16) * unit76))
include F hs A

variable (t : (C.suite N).H.Tag) {x₀ x₁ : (C.suite N).Inputs} (hx : SameLengths (W.inputs x₀) (W.inputs x₁))
include t hx

theorem shiftLost {fin c} (h : ShiftWins W Good β fin c) : ShiftLost W Good β fin c := fun lim hl => by
  obtain ⟨d, i, hd, h⟩ := h
  obtain ⟨⟨B, b, h1⟩, h2⟩ := h _ _ Model.lifts_rom lim t x₀ x₁ hl
  have n : ∀ k : ℕ, k ≤ 8 → (k : ℝ≥0∞) * (8 * unit76) ≤ 1 / 2 ^ 70 := fun k hk => by
    rw [← mul_assoc]; exact_mod_cast units_le (n := k * 8) (k := 70) (by omega)
  refine ⟨⟨B, b, le_trans (mul_le_mul_right (ge_of_fails ((shift_fails F hs A t hd x₀ [x₀] [x₀]
    fun _ _ => le_self_add).trans (n _ (by simp)))) c) h1⟩, (h2 hx).imp fun B b => ⟨b.1, le_trans
      (mul_le_mul_right (ge_of_fails ((shift_fails F hs A t hd x₀ [x₁, x₀] [x₀, x₁] fun _ _ => ?_).trans
        (n _ (by simp)))) c) b.2⟩⟩
  rw [lift_every]
  exact failsAt_every _

omit F hs A t hx in
theorem PrivLost.broken {S done c} (h : PrivLost S done)
    (hd : Pr ((Final.rom _ _).run (Model.hon done)) (· = false) ≤ c) : PrivBroken S (1 - c) :=
  (h _ _ Model.lifts_rom).imp fun _ b => ⟨b.1, (ge_of_fails hd).trans b.2⟩

theorem unbound_broken {i} (hi : x₀ i ≠ x₁ i) (κ) :
    PrivBroken (scheme W (changed W (checkUnbound (S := C.suite N) κ) (C.suite N).finalize id) Good β) (1 - 1 / 2 ^ 1) :=
  (privLost_unbound F hs t hx i κ).broken ((unbound_fails F hs A t hi κ).trans
    (le_of_eq_of_le (by norm_num; ring) (units_le (n := 2 ^ 75) (k := 1) (by norm_num))))

theorem unchecked_broken {i mat} (hf : Fixes (S := C.suite N) mat i) (hi : x₀ i ≠ x₁ i) :
    PrivBroken (scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β)
      (1 - 1 / 2 ^ 70) :=
  (privLost_unchecked F hs t hx hf).broken ((unchecked_fails F hs A t hi mat).trans
    (le_of_eq_of_le (by norm_num; ring) (units_le (n := 24) (k := 70) (by norm_num))))

theorem replay_broken (hi : x₀ ≠ x₁) (r) :
    PrivBroken (scheme W (changed W (C.suite N).checkKey (C.suite N).finalize fun _ => r) Good β)
      (1 - 1 / 2 ^ 9) :=
  (privLost_replay F hs t hx r).broken ((replay_fails F hs A t hi r).trans
    (le_of_eq_of_le (by norm_num; ring) (units_le (n := 2 ^ 66 + 56) (k := 9) (by norm_num))))

end Sylvanite.Witness
