import Potluck.Quantum.SimGate
import Potluck.Quantum.SimReal
import Faest.QProof.HopKey
/-! Games 3 to 6: from the ideal tree to a public key without a valid key. -/
namespace Faest.Quantum
open Prog hiding pure bind
open Ctx
open Single (Token)
variable {C : Ctx}

/-- Hidden gate labels clash, or seven sessions share an IV. -/
def epsGate (C : Ctx) (n : Nat) : Rat :=
  n * (1 / 2 ^ C.P.lam) + (n * n * (C.P.lam / 2 ^ 128 * (C.P.nmult * (2 / 2 ^ C.P.lam))) + C.epsMult n)

namespace Sim

theorem run_range {m d} (H : Fn m) (p : QProg (RO m) m d Bool) : 0 ≤ p.run H (qinit d) b2r ∧ p.run H (qinit d) b2r ≤ 1 :=
  ⟨(run_QF H p b2r_range).nonneg _, Rat.le_trans ((run_QF H p b2r_range).le _) (qnorm_init_le d)⟩

/-- The game on given sessions (newest first), lost if seven of them share an IV. -/
noncomputable def capped (strong : Bool) (A : C.QPreForger) (pk : PK C.P) (l : List (Token C × BitVec 128)) (H : Fn C.P.M) : Rat :=
  ind (¬ ∃ v, 7 ≤ (l.map (·.2)).count v) * (play C strong A pk ((l.map (·.1)).reverse.map (fixed C))).run H (qinit A.d) b2r

theorem capped_le_sim (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (strong A n) (H : Fn C.P.M) :
    ((reps (raw (2 ^ 32) H k pk) n).expect fun xs => draw H xs fun l => capped strong A pk (l.map (·.1)) (writes l H)) ≤
      (simGame C strong A n pk (· == k)).run H (qinit A.d) b2r := by
  rw [← vec_draw (token_sim hC hk H), simGame, run_first]
  refine ev_mono _ _ fun ts => ?_
  rw [run_overwrite, ← List.map_reverse, ← override_writes hC.params, capped]
  have e : ((ts.toList.reverse.map (obsOf k)).map (·.1)).map (·.2) = Cap.ivs { recs := ts.toList.reverse.map (·.2) } := by
    simp only [Cap.ivs, List.map_map]; rfl
  have e' : (((ts.toList.reverse.map (obsOf k)).map (·.1)).map (·.1)).reverse.map (fixed C) = ts.toList.map (fixed C ·.1) := by
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]; rfl
  rw [e, e']
  by_cases m : ∃ v, 7 ≤ (Cap.ivs { recs := ts.toList.reverse.map (·.2) }).count v
  · rw [ind_false (fun h => h m), Rat.zero_mul]; exact (run_range _ _).1
  · rw [ind_true m, Rat.one_mul, Cap.cap_eq _ m]; exact Rat.le_refl

def gameIdeal (strong : Bool) (A : C.QPreForger) (n : Nat) (k : C.Key) (pk : PK C.P) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg (vec ((treeToken C k pk).lift C.treeIdeal) n)).bind fun ts => play C strong A pk (ts.toList.map (fixed C))

theorem sessions_le (hC : C.OK) (strong A pk) {L} (hL : ∀ iv e l, (⟨.H5, C.h5Input iv e l⟩ : Query) ∈ L) (B) (xs : List (Raw C)) :
    Es L (fun H => (play C strong A pk ((xs.map (·.real H)).reverse.map (fixed C))).run H (qinit A.d) b2r) B ≤
      ind (Clash xs) + ind (∃ v, 7 ≤ (xs.map (·.iv)).count v) +
        Es L (fun H => draw H xs fun l => capped strong A pk (l.map (·.1)) (writes l H)) B := by
  by_cases b : Clash xs ∨ ∃ v, 7 ≤ (xs.map (·.iv)).count v
  · have ar {a s c : Rat} (h1 : a ≤ 1) (h2 : 1 ≤ s) (h3 : 0 ≤ c) : a ≤ s + c := by clear b hL; grind
    exact ar (Es_le fun _ => (run_range _ _).2) (ind_true b ▸ ind_or_le _ _)
      (Es_nonneg fun _ => draw_nonneg _ _ fun _ => Rat.mul_nonneg (ind_nonneg _) (run_range _ _).1)
  · rw [not_or] at b
    rw [← Es_draw hC.params hL b.1, ind_false b.1, ind_false b.2, Rat.zero_add, Rat.zero_add]
    simp only [capped, List.map_map, Function.comp_def, ind_true b.2, Rat.one_mul, Rat.le_refl]

theorem ar_sum {a b c a' b' c' : Rat} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : a + b + c ≤ a' + b' + c' := by grind

theorem thin_le (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (strong A) (n : Nat) {L}
    (hL : ∀ iv e l, (⟨.H5, C.h5Input iv e l⟩ : Query) ∈ L) (h5 : ∀ q ∈ L, q.tag = .H5) {B : Fn C.P.M}
    (hB : ¬ SimBad.Fat fun x => B (SimBad.enc4 C x)) :
    Es L (fun H => (gameIdeal strong A n k pk).run H (qinit A.d) b2r) B ≤
      n * (1 / 2 ^ C.P.lam) + n * n * (Mult.rho C * (C.P.nmult * (2 / 2 ^ C.P.lam))) + (n : Rat) ^ 7 * Mult.rho C ^ 6 +
        Es L (fun H => (simGame C strong A n pk (· == k)).run H (qinit A.d) b2r) B := by
  have h1 := fun H => vec_reps (token_ideal hC H k pk) n fun l => (play C strong A pk (l.map (fixed C))).run H (qinit A.d) b2r
  have h2 := capped_le_sim hC hk strong A n
  generalize 2 ^ 32 = N at h1 h2
  have same {H} (s : Same L B H) : raw N H k pk = raw N B k pk := raw_congr N (fun t i h => s _ fun m => h (h5 _ m)) k pk
  simp only [gameIdeal, run_first]
  rw [Es_congr_on fun H s => same s ▸ h1 H, Es_expect]
  refine Rat.le_trans (expect_mono _ (sessions_le hC strong A pk hL B)) ?_
  rw [expect_add, expect_add, ← Es_expect]
  refine ar_sum (reps_clash (Rat.mul_nonneg Mult.rho_nonneg two_nonneg) (raw_off hC.params N k pk) (raw_hits hC.params N hB k pk) n)
    ?_ (Es_mono_on fun H s => same s ▸ h2 H)
  simpa only [Mult.G_nil, List.count_nil, Nat.add_zero] using reps_many N hB k pk n []

theorem ar_eps {f f' a b c s : Rat} (h : f ≤ f') : f + (a + b + c) + s ≤ a + (b + (c + f')) + s := by grind

theorem ideal_le_sim (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (strong A) (n : Nat) :
    probQROM (gameIdeal strong A n k pk) ≤ epsGate C n + probQROM (simGame C strong A n pk (· == k)) := by
  obtain ⟨L, _, hc, w1, w2⟩ := exists_list (gameIdeal strong A n k pk) (simGame C strong A n pk (· == k)) (160 + 2 * C.P.lam)
  have f1 := SimBad.avg_fat hC.params
  rw [← Es_enc (SimBad.enc4_inj (C := C)) (L := L) (fun x => hc _ (by simp [SimBad.enc4, zH4])) _ fun _ => 0] at f1
  have sub : ∀ x ∈ L.filter (·.tag = .H5), x ∈ L := fun x m => (List.mem_filter.1 m).1
  have thin := fun B => thin_le hC hk strong A n (L := L.filter (·.tag = .H5)) (B := B)
    (fun iv e l => List.mem_filter.2 ⟨hc _ (by simp only [h5Input_length]; omega), rfl⟩) (fun q m => by simpa using (List.mem_filter.1 m).2)
  rw [probQROM_eq w1, probQROM_eq w2]
  refine Rat.le_trans ?_ (ar_eps f1)
  have nn : (0 : Rat) ≤ n * (1 / 2 ^ C.P.lam) + n * n * (Mult.rho C * (C.P.nmult * (2 / 2 ^ C.P.lam))) + (n : Rat) ^ 7 * Mult.rho C ^ 6 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))))
      (Rat.mul_nonneg (sq_pos _) (Rat.mul_nonneg Mult.rho_nonneg two_nonneg)))
      (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg Mult.rho_nonneg))
  generalize (n : Rat) * (1 / 2 ^ C.P.lam) + n * n * (Mult.rho C * (C.P.nmult * (2 / 2 ^ C.P.lam))) + (n : Rat) ^ 7 * Mult.rho C ^ 6 = ε at *
  generalize gameIdeal strong A n k pk = P at *
  generalize simGame C strong A n pk (· == k) = Q at *
  rw [E0, E0, ← Es_tower sub (P.run · _ _), ← Es_tower sub (Q.run · _ _), ← Es_const (m := C.P.M) L ε fun _ => 0, ← Es_add, ← Es_add]
  refine Es_mono fun B => ?_
  by_cases hB : SimBad.Fat fun x => B (SimBad.enc4 C x)
  · rw [ind_true hB]
    exact Cap.ar4 (Es_le fun _ => (run_range _ _).2) Rat.le_refl (Es_nonneg fun _ => (run_range _ _).1) nn
  · rw [ind_false hB, Rat.zero_add]; exact thin B hB

theorem sim_noKey (strong A n pk) : probQROM (simGame C strong A n pk fun _ => false) = probQROM (gameNoKey C strong A n pk) := by
  refine probQROM_congr fun H => ?_
  have this (l) : C.overrideCap (fun _ => false) { recs := l } = fun _ => none := funext fun q => by
    rw [hk_cap_false, hk_override_false]; rfl
  simp only [simGame, gameNoKey, run_first, run_overwrite, this, ovr_none]

def gateRest (P : Params) (n : Rat) : Rat :=
  n * n * (P.lam / 2 ^ 128 * (P.nmult * (2 / 2 ^ P.lam))) +
    (n ^ 7 * (P.lam / 2 ^ 128) ^ 6 + 2 ^ (2 * P.lam + 128) / (Ctx.fact (P.lam + 1) : Rat))

theorem gateRest_mono {n m : Nat} (h : n ≤ m) : gateRest C.P n ≤ gateRest C.P m := by
  have a : (n : Rat) * n ≤ m * m := by exact_mod_cast Nat.mul_le_mul h h
  have b : (n : Rat) ^ 7 ≤ (m : Rat) ^ 7 := by exact_mod_cast Nat.pow_le_pow_left h 7
  simp only [gateRest, ← Rat.add_assoc]
  exact ar_sum (Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg Mult.rho_nonneg two_nonneg))
    (Rat.mul_le_mul_of_nonneg_right b (Rat.pow_nonneg Mult.rho_nonneg)) Rat.le_refl

theorem gateRest_max (s : ParamSet) : gateRest s.params (2 ^ 64 : Nat) ≤ 2 ^ 19 / 2 ^ s.params.lam := by
  cases s <;> decide +kernel

theorem ar_div {n p r c : Rat} (h : r ≤ c / p) : n * (1 / p) + r ≤ (n + c) / p := by
  simp only [Rat.div_def] at *; grind

end Sim

theorem treeIdeal_le (hC : C.OK) (strong : Bool) (A : C.QPreForger) (qp : Nat) {η : Rat} (h0 : 0 ≤ η) (hη : (1 + η) * C.qRho < 1) :
    probQROM ((treeAdv C strong A qp).lift C.treeIdeal) ≤ epsGate C qp +
      16 * (C.P.lam + 1) / 3 * ((1 + η) * pNoKey C strong A qp + C.advQPrg η (pkAdv C strong A qp)) / (1 - (1 + η) * C.qRho) := by
  haveI := hC.field
  rw [Sim.treeAdv_lift fun _ => rfl, probQROM_keyGen]
  refine Rat.le_trans (expect_mono_on (keyGen_valid_g2 (C := C)) fun kp hk => Sim.ideal_le_sim hC hk strong A qp) ?_
  rw [expect_add, expect_const]
  refine Rat.add_le_add_left.2 (key_abs (by have := hC.params.lam_ge; omega) (fun pk sel => probQROM (simGame C strong A qp pk sel))
    (fun _ _ => probQROM_nonneg _) h0 hη (by simp only [Sim.sim_noKey, pNoKey, Rat.le_refl])
    (fun pk => probQROM (pkAdv C strong A qp pk)) (fun pk => ?_) ?_)
  · exact (hk_unif _ _).trans (avg_congr fun s => (hk_bits _ _).trans (avg_congr fun a => hk_bits _ _))
  · unfold advQPrg
    rw [hk_keyGen, hk_bits]
    simp only [hk_bits]
    grind

theorem epsGate_le (s : ParamSet) (T : Tables s.params) (b : Bool) {qp : Nat} (h : qp ≤ 2 ^ 64) :
    epsGate (faest s T b) qp ≤ (qp + 2 ^ 19) / 2 ^ s.params.lam :=
  Sim.ar_div (Rat.le_trans (Sim.gateRest_mono (C := faest s T b) h) (Sim.gateRest_max s))

end Faest.Quantum
