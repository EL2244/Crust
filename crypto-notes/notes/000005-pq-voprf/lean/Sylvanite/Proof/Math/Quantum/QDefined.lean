import Sylvanite.Proof.Math.Quantum.QDefinedCores
import Sylvanite.Spec.Final.QDefined
/-! `QDefined` from the cores. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Quantum Model Bridge Nizk Consts Scheme

theorem aims_failing {M : Reg Bytes} {Leak α} (S : Scheme Bytes (RB Bytes Block) Leak) (ok)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak) α} {q} (h : Aims A q) : Aims (S.failing ok A) q := by
  refine Comp.Cost.map (Comp.Cost.sim (fun x s => ?_) h _) _
  rcases x with x | x
  exacts [(Comp.Cost.ask _).map _, (Comp.Cost.ask _).map _]

theorem ideal_le {a b c d : ℝ≥0∞} (h : a ≤ c) (g : gap a b ≤ d) : b ≤ c + d :=
  (tsub_le_iff_left.1 (le_sup_right.trans g)).trans (add_le_add h le_rfl)

theorem QDefined.of {Leak : Type} {M : Reg Bytes} {S : Scheme Bytes (RB Bytes Block) Leak} {good X k w ok f t}
    (s' : QPrivate (S.play good (Qrom M)) S X k w)
    (h : ∀ H, S.Refusing ok H)
    (r : ∀ (A : (Qrom M).Adv Srv _ Unit) n T, AtServers A n → n.work ≤ T →
      S.real (S.failing ok A) true ≤ qfailBound f t n (n.tags S.nOut) T) :
    QDefined (S.play good (Qrom M)) S k w ok f t where
  real := r
  popriv1 A n T a w := by
    have c := fun b => (each_close (Pointwise.qrom _ M) (fun H _ => h H) b A).mono
      (show _ ≤ qfailBound f t n (n.tags S.nOut) T by
        rw [failing_map, ← failing_map fun _ => ()]
        exact r _ n T ((within_each a b).map _) (by omega))
    have p := s'.popriv1 _ n T (a.seeing Scheme.apart) w
    have a0 := c false (· = true)
    have a1 := c true (· = true)
    simp only [pr_true_eq] at a0 a1
    have p0 := tsub_le_iff_left.1 (le_sup_left.trans p)
    have p1 := tsub_le_iff_left.1 (le_sup_right.trans p)
    refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
    · exact a0.1.trans ((add_le_add (p0.trans (add_le_add a1.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))
    · exact a1.1.trans ((add_le_add (p1.trans (add_le_add a0.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {f b t : ℕ}

theorem qwornErr_le {zk u n U : ℕ} (hz : 116 ≤ zk) (hu : u ≤ 2000000) (h : T.QLive f b t)
    (hU : n + 2 ^ 40 + 2 ^ 10 ≤ U) :
    qwornErr C N (fun n => (f : ℕ) / 1000 + ((epsZkCl zk 0 + u / 2 ^ 116) +
      ((2 ^ zk)⁻¹ + epsQzk n + u / 2 ^ 116))) T.cp T.ε n ≤ 1 / 2 ^ b + 305 * (U / 2 ^ num(digestBits / 2)) := by
  obtain ⟨h1, h2, h3, h4, -, h6, -, h8, hp⟩ := h.num
  have h4' : (C.suite N).P.blindTries = 32 := h4
  have one : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ 1 / 2 ^ 116 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have z' : ((4 * 0 + 3 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ 3 / 2 ^ 116 := by gcongr <;> norm_num
  have hu' : (u : ℝ≥0∞) ≤ 2000000 := by exact_mod_cast hu
  have c : (32 : ℝ≥0∞) * (1 / 2 ^ 116 + 3 / 2 ^ 116 + 2000000 / 2 ^ 116 + (1 / 2 ^ 116 + 2000000 / 2 ^ 116))
      ≤ 1 / 2 ^ 89 := by
    calc _ = ((32 * (4000000 + 5) : ℕ) : ℝ≥0∞) * (2 ^ 116)⁻¹ := by
          simp only [div_eq_mul_inv]; push_cast; ring
      _ ≤ _ := by rw [one_div]; exact two_pow_inv_le _ 27 (by exact_mod_cast (by norm_num)) rfl
  have d : ((f : ℕ) / 1000 : ℝ≥0∞) ^ 32 + 1 / 2 ^ 89 ≤ 1 / 2 ^ b := by
    have e : ((f : ℕ) / 1000 : ℝ≥0∞) ^ 32 + 1 / 2 ^ 89 =
        (f ^ 32 * 2 ^ 89 + 1000 ^ 32 : ℕ) / (1000 ^ 32 * 2 ^ 89 : ℕ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ (by simp) (by simp), div_eq_mul_inv,
        mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
        ← ENNReal.mul_div_mul_left 1 (2 ^ 89) (c := 1000 ^ 32) (by simp) (by simp), mul_one]
    rw [e, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast h2
  have g : Suites.epsCoins * 32 ≤ U / 2 ^ num(digestBits / 2) := by
    refine le_trans ?_ (ENNReal.div_le_div_right one _)
    rw [Suites.epsCoins, one_div, mul_right_comm]
    exact two_pow_inv_le _ num(256 - digestBits / 2) (by norm_num) rfl
  rw [qwornErr, qBlindErr, h4', h4, h.coins]
  grw [min_pow_le (ENNReal.div_le_of_le_mul (by exact_mod_cast (by omega))),
    seedErr_le (n := U) (by omega) (by omega), epsQzk_le (U := U) (by omega) (by omega), ← d, ← c]
  unfold epsZkCl
  grw [z, z', hu']
  rw [Nat.cast_ofNat, mul_comm 32 Suites.epsCoins]
  grw [g]
  simp only [div_eq_mul_inv]
  push_cast
  exact le_of_eq (by ring)

theorem qfail_num {n : Count} {h U : ℕ} {x z : ℝ≥0∞} (hU : 1 ≤ U)
    (hx : x ≤ n.session * (1 / 2 ^ b + 305 * ((2 * U : ℕ) / 2 ^ num(digestBits / 2)))) (hz : z ≤ 9 * U ^ 3 / 2 ^ num(digestBits)) :
    n.key * (1 / 2 ^ 230) + x + (z + 8 * h ^ 2 * (2 ^ t)⁻¹) + n.key * (16 * U / 2 ^ num(digestBits / 2)) ≤
      qfailBound b t n h U := by
  have one : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast hU
  have a : (1 : ℝ≥0∞) / 2 ^ 230 ≤ U / 2 ^ num(digestBits / 2) := by gcongr <;> norm_num
  have e : ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 10))⁻¹ = 2 ^ 10 * (2 ^ num(digestBits / 2))⁻¹ := by
    rw [show num(digestBits / 2) = 10 + num(digestBits / 2 - 10) from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have c : (9 : ℝ≥0∞) * U ^ 3 / 2 ^ num(digestBits) ≤ U ^ 3 / 2 ^ num(digestBits - 4) :=
    calc _ = (U : ℝ≥0∞) ^ 3 * (9 * (2 ^ num(digestBits))⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; exact two_pow_inv_le _ 4 (by norm_num) rfl
  grw [hx, hz, a, c]
  simp only [qfailBound, div_eq_mul_inv, e]
  push_cast
  generalize ((2 : ℝ≥0∞) ^ num(digestBits / 2))⁻¹ = κ
  generalize ((2 : ℝ≥0∞) ^ num(digestBits - 4))⁻¹ = κ'
  calc _ = (n.session : ℝ≥0∞) * (2 ^ b)⁻¹ + 8 * h ^ 2 * (2 ^ t)⁻¹ +
        (n.key * 17 + n.session * 610) * (U * κ) + U ^ 3 * κ' := by ring
    _ ≤ (n.session : ℝ≥0∞) * (2 ^ b)⁻¹ + 8 * h ^ 2 * (2 ^ t)⁻¹ +
        (n.key * 2 ^ 10 + n.session * 2 ^ 10) * (U * κ) + U ^ 3 * κ' := by
        gcongr <;> norm_num
    _ = _ := by ring

theorem Setting.q_failing {b' f' t'} (c : T.ClientCores b') (r : T.Rates f' t') (l : T.QLive f b t)
    (kdf : T.sch.KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2))
    {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Unit} {n U} (a : AtServers A n) (hU : n.work ≤ U) :
    (scheme T.W (attempts T.W) T.Good T.β).real
      ((scheme T.W (attempts T.W) T.Good T.β).failing T.ok A) true ≤
      qfailBound b t n (n.tags P.nMain) U := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  obtain ⟨zk, u, hz, hu, hf⟩ := l.fails
  have hp := l.num.2.2.2.2.2.2.2.2
  have cl : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls (upA T.β.lower askStr A) w m :=
    fun h => .upA (h.mono_weight (by simp))
  have bd : SrvBound (upA T.β.lower askStr A) n.hash n.key n.upkeep n.eval n.value n.check n.session
      n.close := ⟨a.hash.upA askStr_qbound, cl a.key, cl a.upkeep, cl a.eval, cl a.value,
    cl a.check, cl a.session, cl a.close⟩
  have e : (scheme T.W (attempts T.W) T.Good T.β).failing T.ok A =
      downA T.β.lower (T.sch.failing T.ok (upA T.β.lower askStr A)) := by
    rw [failing, failing, downA_map, downA_wrap, downA_upA (askStr_lower T.β)]
    congr 2
  rw [e, scheme, real_down]
  have kd := (kdf (T.sch.failing T.ok (upA T.β.lower askStr A)) n.hash n.key
    ((Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => (Hashes.call q).map _) bd.hash
      (Calls.zero _) _).map _) ((Calls.wrap (fun q _ => (Calls.call _ q).map _) bd.key _).map _)
    (· = true)).1
  rw [pr_true_eq, pr_true_eq] at kd
  obtain ⟨W, hW⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  have w1 := (Setting.fail_work (m := T.sch.fresh.nOut) hU hF (c.main.2.trans (by norm_num)) hW hW').1
  have w2 : W' + 13 ≤ U := by
    have n1 := Nat.mul_le_mul_right n.session (c.main.2.trans (by norm_num : 31 ≤ 32))
    have n2 := Nat.mul_le_mul_right n.session hF
    have n3 := Nat.mul_le_mul_right n.close hF
    rw [Count.work] at hU
    simp only [allWork, add_mul, mul_assoc] at hW'
    change W' = _ + (_ + (_ + 3 * (P.nMain * _))) at hW'
    omega
  have hb : P.blindTries ≠ 0 := by rw [r.tries]; simp
  have hK : Pr ((T.qmodel M).run (hon T.sch.fresh.make)) (·.2 = none) ≤ 1 / 2 ^ 230 := by
    rw [run_hon_qrom]; exact r.key
  have m := failing_le' hC.fresh bd (T.qpointwise M) (fresh_fresh _) T.admits
    (fun H o => T.defLaws c.lens r.uncut r.yields hb o) hK
    (T.q_tiredCore hb hf hC.blind) (zero_fresh (T.q_zeroCore M C.spread))
    (T.q_tag l.tag (((once_attempts T.W T.Good).full T.admits bd).map _)) hW hW'
  beta_reduce at m
  rw [Count.work] at hU
  have k1 : ((8 * n.key * (n.hash + n.key) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ n.key * (16 * U / 2 ^ num(digestBits / 2)) := by
    rw [← mul_div_assoc]; gcongr
    exact_mod_cast (by nlinarith : 8 * n.key * (n.hash + n.key) ≤ n.key * (16 * U))
  have k2 : n.hash + (n.eval + 2 * n.value + n.check +
      ((typed T.W (attempts T.W) T.Good).nOut + 2) * n.session) + 1 = n.tags P.nMain := by
    change _ + (_ + (P.nMain + 2) * _) + 1 = _; rw [Count.tags]; omega
  rw [k2] at m
  refine kd.trans ((add_le_add m k1).trans (qfail_num (by omega) ?_
    ((Claim.badErr_le hp _).trans (by gcongr))))
  rcases Nat.eq_zero_or_pos n.session with z | z
  · simp [z]
  · exact mul_le_mul_right (qwornErr_le hz hu l (by omega)) _

theorem Setting.qdefined [Nonempty (Fin (C.suite N).P.m)] {setup k w Leak} {φ : ℕ → Leak}
    (s' : (T.data setup).QPrivate ((T.data setup).qplay φ M) k w φ)
    {b' f' t'} (c : T.ClientCores b') (r : T.Rates f' t') (l : T.QLive f b t)
    (kdf : T.sch.KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2)) :
    (T.data setup).QDefined ((T.data setup).qplay φ M) φ k w b t :=
  QDefined.of s' (T.refusing φ) fun A n U a w => by
    refine le_trans (le_of_eq ?_) (T.q_failing c r l kdf (a.seeing (Srv.relabel φ)) w)
    rw [real_mapLeak, failing, failing, seeing_map, seeing_wrap_of (Srv.relabel φ) (Srv.relabel φ)]
    · rfl
    intro q s
    simp only [Scheme.watch, seeing_map, seeing_call, Functor.map_map]
    cases q <;> rfl

end Sylvanite.Final
