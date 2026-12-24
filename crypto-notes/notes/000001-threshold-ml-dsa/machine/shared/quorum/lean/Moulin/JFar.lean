import Moulin.QMix
import Moulin.JCoinsA
/-! From chunks of 64 bytes to answers of type Big, by power sums of order 4097. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical
namespace Ren

theorem pow_up {d ε : Rat} (h1 : -ε ≤ d) (h2 : d ≤ ε) (k : Nat) (hk : k * ε ≤ 1) : (1 + d) ^ k ≤ 1 + k * d + k * k * (ε * ε) := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    have c : ((k + 1 : Nat) : Rat) = k + 1 := by simp
    rw [c] at hk ⊢
    have z : (0 : Rat) ≤ k := Rat.natCast_nonneg
    have e0 : 0 ≤ ε := by grind
    have ke := Rat.mul_nonneg z e0
    have a := Rat.mul_le_mul_of_nonneg_right (ih (by grind)) (show 0 ≤ 1 + d by grind)
    have b := Rat.mul_nonneg z (Rat.mul_nonneg (show 0 ≤ ε - d by grind) (show 0 ≤ ε + d by grind))
    have c1 := Rat.mul_nonneg (Rat.mul_nonneg ke ke) (show 0 ≤ ε - d by grind)
    have c2 := Rat.mul_nonneg (Rat.mul_nonneg ke e0) (show 0 ≤ 1 - k * ε by grind)
    have := sq_nn ε
    rw [Rat.pow_succ]
    grind
theorem atom_up {p q ε : Rat} {b : Nat} (hk : (b + 1 : Nat) * ε ≤ 1) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h1 : (1 - ε) * q ≤ p) (h2 : p ≤ (1 + ε) * q) :
    atom b p q ≤ (b + 1 : Nat) * p + (1 - (b + 1 : Nat) + (b + 1 : Nat) * (b + 1 : Nat) * (ε * ε)) * q := by
  by_cases z : q = 0
  · rw [z, Rat.mul_zero] at h2; rw [Rat.le_antisymm h2 p0, atom_zero, z]; grind
  obtain ⟨d, rfl⟩ : ∃ d, p = q * (1 + d) := ⟨p * q⁻¹ - 1, by grind⟩
  have q1 : 0 < q := Rat.lt_of_le_of_ne q0 (Ne.symm z)
  have e := atom_mul b q (1 + d) q 1
  rw [Rat.mul_one, atom_self, show atom b (1 + d) 1 = (1 + d) ^ (b + 1) by rw [atom, one_pow', Rat.div_def, inv_one', Rat.mul_one]] at e
  have k := Rat.mul_le_mul_of_nonneg_left (pow_up (d := d) (Rat.not_lt.1 fun c => by have := Rat.mul_pos q1 (show 0 < -ε - d by grind); grind)
    (Rat.not_lt.1 fun c => by have := Rat.mul_pos q1 (show 0 < d - ε by grind); grind) (b + 1) hk) q0
  rw [e]
  generalize (1 + d) ^ (b + 1) = w at *
  generalize ((b + 1 : Nat) : Rat) = n at *
  grind

variable {X G A B α : Type} [DecidableEq X] [DecidableEq G] {uA : List A} {uB : List B}
/-- One draw from laws of mass one that lie within 1 ± ε. -/
theorem one (hA : Full uA) {P Q : Dist A} {ε : Rat} {b : Nat} (he : ε ≤ 1 / 16) (hk : (b + 1 : Nat) * ε ≤ 1) (mP : P.mass = 1) (mQ : Q.mass = 1)
    (h1 : Skel.Dom (1 + ε) Q P) (h2 : Skel.Dom (1 + ε) P Q) : RenyiLe b P Q (1 + (b + 1 : Nat) * (b + 1 : Nat) * (ε * ε)) := by
  have h : ∀ x, (1 - ε) * Q.pmf x ≤ P.pmf x ∧ P.pmf x ≤ (1 + ε) * Q.pmf x := fun x =>
    ⟨Blk.lower he (by have := sq_nn ε; grind) (pmf_nonneg ..) (dom_iff.1 h1 x), dom_iff.1 h2 x⟩
  have s : ∀ d : Dist A, d.mass = 1 → Skel.lsum uA d.pmf = 1 := fun d md =>
    (Skel.lsum_congr fun z _ => (Rat.mul_one _).symm).trans ((E_eq_sum_pmf d hA.nodup (fun z _ => hA.all z) fun _ => 1).symm.trans md)
  refine (renyiLe_iff hA.nodup (fun x _ => hA.all x) fun x _ => hA.all x).2 ⟨fun x z => ?_, ?_⟩
  · have a := (h x).2
    rw [z, Rat.mul_zero] at a
    exact Rat.le_antisymm a (P.pmf_nonneg x)
  · refine Rat.le_trans (Skel.lsum_le fun x _ => atom_up hk (P.pmf_nonneg x) (Q.pmf_nonneg x) (h x).1 (h x).2) (le_of_eq' ?_)
    rw [Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_mul_left, s P mP, s Q mQ]
    grind
/-- A table whose entry at x is drawn from D x. -/
def lazyD (D : X → Dist A) : Step (Table X A) X A := fun τ x =>
  match look τ x with
  | some y => .pure (y, τ)
  | none => (D x).map fun y => (y, (x, y) :: τ)
theorem run_pv {D : X → Dist A} (m : ∀ x, (D x).mass = 1) (a₀ : A) {zs : List X} (hn : zs.Nodup) (g : α → Rat) (T : Prog X A α)
    (c : Br.PCov zs T) (τ : Table X A) :
    (T.run (lazyD D) τ).E (fun r => g r.1) = (prodF D (fun _ => a₀) zs).E fun h => Skel.Q.pv (Skel.Q.over τ h) g T := by
  induction T generalizing τ with
  | ret x => simp only [run, E_pure, Skel.Q.pv]; rw [E_const, prodF_mass _ m, Rat.one_mul]
  | coin d k ih =>
    simp only [run, E_bind, Skel.Q.pv]
    rw [E_comm (prodF D _ zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ
  | ask x k ih =>
    simp only [run, E_bind, Skel.Q.pv, lazyD]
    cases e : look τ x with
    | some y => simp only [E_pure, Br.over_some e]; exact ih y (c.2 y) τ
    | none =>
      rw [prodF_extract D _ hn c.1 a₀]
      simp only [E_map]
      refine E_congr _ fun y => ?_
      rw [ih y (c.2 y), prodF_extract D _ hn c.1 a₀]
      simp only [← Br.over_set e, setAt_setAt, Br.over_none e, setAt_self]
      rw [E_const, m, Rat.one_mul]
omit [DecidableEq X] in
theorem cov_mono {zs zs' : List X} (h : ∀ x ∈ zs, x ∈ zs') {T : Prog X A α} (c : Br.PCov zs T) : Br.PCov zs' T := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact ⟨h x c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
omit [DecidableEq X] in
theorem some_cov (hA : Full uA) (T : Prog X A α) : ∃ zs : List X, Br.PCov zs T := by
  induction T with
  | ret x => exact ⟨[], trivial⟩
  | ask x k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨x :: uA.flatMap f, List.mem_cons_self, fun y =>
      cov_mono (fun z hz => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨y, hA.all y, hz⟩)) (hf y)⟩
  | coin d k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨d.atoms.flatMap fun p => f p.1, fun b hb =>
      cov_mono (fun z hz => hb.elim fun w hw => List.mem_flatMap.2 ⟨(b, w), hw.1, hz⟩) (hf b)⟩
theorem groups (grp : X → G) (rd : X → B → A) (hA : Full uA) (hB : Full uB) (a₀ : A) (b₀ : B) (h : ∀ x, Blk.Apart grp rd uB x) {b : Nat} {R ε F : Rat}
    (hR : 1 ≤ R) (he : ε ≤ 1 / 16) (hk : (b + 1 : Nat) * ε ≤ 1) (hF : F ≤ 1 + ε) (hM : 1 + (b + 1 : Nat) * (b + 1 : Nat) * (ε * ε) ≤ R)
    (hd : ∀ x, Skel.Dom (1 + ε) ((unif uB).map (rd x)) (unif uA) ∧ Skel.Dom F (unif uA) ((unif uB).map (rd x)))
    (T : Prog X A α) {n : Nat} (hT : Budget (fun _ => 1) T n) {g : α → Rat} (hg : Test g) : (T.run (lazy uA) []).E (fun r => g r.1) ^ (b + 1) ≤
      R ^ n * ((onto (fun x => .ask (grp x) fun b => .ret (rd x b)) T).run (lazy uB) []).E (fun r => g r.1) ^ b := by
  obtain ⟨z₀, c₀⟩ := some_cov hA T
  obtain ⟨zs, hn, hs⟩ := exists_cover z₀
  have c := cov_mono hs c₀
  obtain ⟨gs, hgs, hz⟩ := exists_cover (zs.map grp)
  have hz : ∀ x ∈ zs, grp x ∈ gs := fun x m => hz _ (List.mem_map.2 ⟨x, m, rfl⟩)
  have m : ∀ x, ((unif uB).map (rd x)).mass = 1 := fun x => (PF.mass_map ..).trans (Br.unif_mass hB b₀)
  have k := (compose_renyi (b := b) hR (fun _ => 1) (stP := lazy uA) (stQ := lazyD fun x => (unif uB).map (rd x)) (fun τ x => by
    rw [Rat.pow_one]
    unfold lazy lazyD
    cases look τ x with
    | some y => exact (RenyiLe.refl b _).mono hR
    | none => exact ((one hA he hk (Br.unif_mass hA a₀) (m x) (hd x).1 ((hd x).2.mono hF)).mono hM).map _) T n hT []).preserve (g := fun r => g r.1) fun r => hg r.1
  rw [run_pv m a₀ hn g T c, Blk.regroup grp rd hB a₀ b₀ h hgs zs hn hz] at k
  rw [Br.run_pv hB b₀ hgs g _ (Blk.pcov_onto grp rd hz c) []]
  exact Rat.le_trans k (le_of_eq' (congrArg (fun x => R ^ n * x ^ b)
    (E_congr _ fun Ω => (Blk.pv_congr (fun x m => if_pos m) g c).trans (Blk.pv_onto grp rd Ω g _).symm)))
theorem root_le {x C e κ φ : Rat} {b : Nat} (h : x ^ (b + 1) ≤ C * e ^ b) (he : 0 ≤ e) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hC : C ≤ ((b : Rat) + 1) * κ ^ b * φ) : x ≤ κ * e + φ := by
  have u0 : 0 ≤ κ * e := Rat.mul_nonneg hκ he
  have s0 : 0 ≤ κ * e + φ := Rat.add_nonneg u0 hφ
  refine le_of_pow_le_pow b s0 (Rat.le_trans h ?_)
  have t := tangent (κ * e + φ) (κ * e) s0 u0 b
  have c := Rat.mul_le_mul_of_nonneg_right hC (Rat.pow_nonneg (n := b) he)
  have p : 0 ≤ (κ * e) ^ (b + 1) := Rat.pow_nonneg u0
  rw [Rat.pow_succ (κ * e) b, mul_pow' κ e b] at t p
  generalize (κ * e + φ) ^ (b + 1) = z at *
  generalize κ ^ b = k at *
  generalize e ^ b = w at *
  grind
theorem two_le {x w : Rat} {n : Nat} (x0 : 0 ≤ x) (z : n * x ≤ w) (y : w ≤ 1 / 2) : (1 + x) ^ n ≤ 2 :=
  Rat.le_trans (Blk.pow_near x0 n (by grind)) (by grind)
theorem last {p e : Rat} {n : Nat} (hn : n ≤ 2 ^ 256) (e0 : 0 ≤ e) (k : ∀ (b : Nat) (R : Rat), 1 ≤ R → (b + 1 : Nat) * (1 / 2 ^ 143 : Rat) ≤ 1 →
    1 + (b + 1 : Nat) * (b + 1 : Nat) * (1 / 2 ^ 143 * (1 / 2 ^ 143)) ≤ R → p ^ (b + 1) ≤ R ^ n * e ^ b) : p ≤ 21 / 20 * e + 1 / 2 ^ 299 :=
  root_le (b := 4096) (Rat.le_trans (k 4096 (1 + 1 / 2 ^ 261) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Rat.mul_le_mul_of_nonneg_right (two_le (by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hn) (by decide +kernel)) (by decide +kernel)) (Rat.pow_nonneg e0))) e0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Ren

theorem blocks_far [DecidableEq XQ] {α : Type} (T : Orc α) {n : Nat} (hn : n ≤ 2 ^ 256) (hT : T.Budget (fun _ => 1) n) {g : α → Rat} (hg : Test g) :
    (T.run (lazy (univ Y)) []).E (fun r => g r.1) ≤ 21 / 20 * runP (onto askP T) g + 1 / 2 ^ 299 :=
  Ren.last hn (E_nonneg _ fun r => (hg r.1).1) fun _ _ hR hk hM =>
    Ren.groups (uA := univ Y) (uB := univ Big) (fun z => (route z).1) (fun z => (route z).2) ⟨nodup_univ, mem_univ⟩ ⟨nodup_univ, mem_univ⟩
      (fun _ => 0) (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0) (fun x => let ⟨put, a, b, c⟩ := Blk.puts x; ⟨put, Blk.swap_E put a, b, c⟩)
      hR (by decide +kernel) hk (by decide +kernel) hM Blk.near T hT hg
/-- The factor for m queries. -/
def fac (m : Nat) : Rat := if m ≤ 2 ^ 256 then 21 / 20 else (1 + 1 / 2 ^ 125) ^ m
theorem factor_le {m : Nat} (hm : m ≤ 2 ^ 256) : fac m ≤ 21 / 20 := le_of_eq' (if_pos hm)
attribute [local irreducible] envLaw Orc.goodPads in
/-- The first two steps of each game: the tables of ExpandA and SampleInBall, then the oracle on Pt. -/
theorem env_pt {α : Type} (T : Orc α) {n : Nat} (hT : T.Budget (fun _ => 1) n) (g : α → Rat) (hg : Test g) {V : Env → Orc.Pad → Rat}
    (h : ∀ E pad, runP (onto (askE E pad) T) g ≤ V E pad) : (T.run (lazy (univ Y)) []).E (fun r => g r.1) ≤
      fac n * (envLaw.E fun E => Orc.goodPads.E fun pad => V E pad) + 1 / 2 ^ 278 := by
  have c0 : (0 : Rat) ≤ 1 / 2 ^ 279 := by decide +kernel
  have f0 : 0 ≤ fac n := by unfold fac; split; decide +kernel; exact Rat.pow_nonneg (by decide +kernel)
  rw [show (1 / 2 ^ 278 : Rat) = 1 / 2 ^ 279 + 1 / 2 ^ 279 by decide +kernel, ← Rat.add_assoc, ← E_mul_left]
  refine Rat.le_trans (Orc.env_le id (fun _ _ h => h) T g hg) (Rat.add_le_add_right.2 (Rat.le_trans (E_mono _ fun E => ?_)
    (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))))
  rw [← E_mul_left]
  refine Rat.le_trans (E_mono _ fun pad => ?_)
    (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (h E pad) f0))
  have b : Budget (fun _ => 1) (Orc.tr (Orc.answer id E pad) T) n := Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) hT
  rw [← Blk.onto_tr, fac]
  split
  · next c => exact Rat.le_trans (blocks_far _ c b hg) (Rat.add_le_add_left.2 (by decide +kernel))
  · exact Rat.le_trans (blocks_le _ _ b g fun a => (hg a).1) (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 c0))
end Threshold.Moulin
