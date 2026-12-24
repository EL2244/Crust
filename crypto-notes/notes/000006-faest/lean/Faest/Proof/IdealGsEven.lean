import Faest.Proof.IdealGsDefs
import Faest.Proof.IdealGsReps
import Faest.Proof.TreeMuIdeal
import Faest.Proof.MuPrpIdeal
import Faest.Proof.CSConv
import Faest.Proof.TreeMuValid
/-! The seeds of repetition 1 do not all cancel. -/
namespace Faest.Ideal.Gs
namespace Ev
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {iv : BitVec 128}

theorem prg_eq (C : Ctx) (k : C.Key) (iv t) {m : Nat} (hm : m ≤ 4096) :
    C.prg k iv t m = join m 0 ((pts iv t).map (C.E k)) := by
  unfold join prg joinBlocks
  congr 1
  refine xorNat_congr fun j hj => ?_
  have : j < 32 := by omega
  congr 2
  simp [pts, List.getD_eq_getElem?_getD, this]

theorem unif_pts (iv t) {m : Nat} (hm : m ≤ 4096) (G : BitVec m → Rat) :
    (mapList (fun _ => bits 128) (pts iv t) : Prog Sig.empty _).expect (fun l => G (join m 0 l)) = avg G := by
  have := si_one ((List.range 32).map fun j => (t, j)) m (by simp [nblk]; omega) G
  rwa [unifSet, mapList_const_map, ← mapList_const_map _ (ivAdd iv t)] at this

theorem mem_pts {t x} : x ∈ pts iv t ↔ ∃ j, j < 32 ∧ ivAdd iv t j = x := by simp [pts]

theorem pts_disj {t t' x} (ht : t < 2 ^ 32) (ht' : t' < 2 ^ 32) (h : x ∈ pts iv t) (h' : x ∈ pts iv t') : t = t' := by
  obtain ⟨j, hj, rfl⟩ := mem_pts.1 h
  obtain ⟨j', hj', e⟩ := mem_pts.1 h'
  exact (pi_ivAdd_inj iv ht (by omega) ht' (by omega) e.symm).1

theorem pts_nodup {t} (ht : t < 2 ^ 32) : (pts iv t).Nodup := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.nodup_range)
  intro a b ha hb hab e
  rw [List.mem_range] at ha hb
  exact hab (pi_ivAdd_inj iv ht (by omega) ht (by omega) e).2

def par (C : Ctx) (j : Nat) : Nat := (C.P.pos 1 j - 1) / 2

theorem pos_gap (hP : ParamsOK C.P) {j j'} (h : j < j') (hj : j' < C.P.N 1) : C.P.pos 1 j + 2 ≤ C.P.pos 1 j' := by
  have ht := hP.tau_ge
  unfold Params.pos
  split <;> split
  · have := Nat.mul_le_mul_left C.P.tau (show j + 1 ≤ j' from h)
    rw [Nat.mul_succ] at this; omega
  · rename_i h1 _
    have := Nat.mul_le_mul_left C.P.tau (show j + 1 ≤ 2 ^ (C.P.k - 1) from h1)
    rw [Nat.mul_succ] at this; omega
  · omega
  · rename_i h1 h2
    have a := Params.N_cases hP (show j < C.P.N 1 by omega) h1
    have b := Params.N_cases hP hj h2
    have := Nat.mul_le_mul_left C.P.tau1 (show j % 2 ^ (C.P.k - 1) + 1 ≤ j' % 2 ^ (C.P.k - 1) by omega)
    rw [Nat.mul_succ] at this; omega

def under (a b : Nat) : Bool := let k := (b + 1).log2 - 1; 2 ^ k * (a + 1) ≤ b + 1 && b + 1 < 2 ^ k * (a + 2)

theorem isAnc_of_range (a k : Nat) : ∀ b, 2 ^ k * (a + 1) ≤ b + 1 → b + 1 < 2 ^ k * (a + 2) → isAnc a b = true := by
  induction k with
  | zero => intro b h1 h2; rw [show b = a by omega]; exact isAnc_refl a
  | succ k ih =>
    intro b h1 h2
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h1 h2
    have := Nat.le_mul_of_pos_left (a + 1) (Nat.two_pow_pos k)
    exact isAnc_trans (ih ((b - 1) / 2) (by omega) (by omega)) (isAnc_parent_self b)

theorem isAnc_of_under {a b : Nat} (h : under a b = true) : isAnc a b = true := by
  simp only [under, Bool.and_eq_true, decide_eq_true_eq] at h
  exact isAnc_of_range a _ b h.1 h.2

structure Nums (C : Ctx) : Prop where
  ok : ParamsOK C.P
  even : C.P.L % 2 = 0
  L_le : C.P.L ≤ 2 ^ 16
  halves : ∀ a ∈ [1, 2], 16 ≤ (List.range (C.P.N 1)).countP fun j => under a (C.P.pos 1 j)
  N_le : C.P.N 1 ≤ 2 ^ 12
  num : (3 : Rat) / (2 ^ (C.P.lam - 32)) ^ 8 ≤ 1 / 2 ^ (2 * C.P.lam + 147)

theorem out_ge (h : Nums C) {α : Nat} (hα : 0 < α) : 16 ≤ (out C α 1).length := by
  have key {a a' : Nat} (ha : a ∈ [1, 2]) (h1 : isAnc a' α = true) (hd : depth a = depth a') (hne : a ≠ a') :
      16 ≤ (out C α 1).length := by
    rw [out, ← List.countP_eq_length_filter]
    refine Nat.le_trans (h.halves a ha) (List.countP_mono_left fun j _ hj => ?_)
    cases e : isAnc α (C.P.pos 1 j)
    · rfl
    · exact absurd (anc_eq_of_depth (isAnc_of_under hj) (isAnc_trans h1 e) hd) hne
  rcases isAnc_child (isAnc_zero α) (by omega) with h1 | h1
  · exact key (a := 2) (by simp) h1 (by decide) (by decide)
  · exact key (a := 1) (by simp) h1 (by decide) (by decide)

theorem mem_out {α j : Nat} (h : j ∈ out C α 1) : j < C.P.N 1 := List.mem_range.1 (List.mem_filter.1 h).1

theorem out_le (h : Nums C) (α : Nat) : (out C α 1).length ≤ 2 ^ 12 :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact h.N_le)

theorem par_range (h : Nums C) {j} (hj : j < C.P.N 1) :
    par C j < C.P.L - 1 ∧ C.P.L - 1 ≤ 2 * par C j + 1 ∧ 0 < C.P.pos 1 j ∧ C.P.pos 1 j < 2 * C.P.L - 1 := by
  have a := Params.pos_ge C.P 1 j
  have b := Params.pos_lt h.ok (show 1 < C.P.tau from h.ok.tau_ge) hj
  have c := Params.L_ge h.ok
  have d := h.ok.tau_ge
  have e := h.even
  unfold par; omega

def free (C : Ctx) : List Nat := (List.range (C.P.N 1)).map (par C)
def fixed (C : Ctx) : List Nat := (tweaks C).filter (· ∉ free C)
noncomputable def pairs (C : Ctx) (iv : BitVec 128) : List (C.Key × Block) :=
  (Enum.elems : List C.Key).flatMap fun k => ((fixed C).flatMap (pts iv)).map fun x => (k, x)

theorem mem_pairs {u : C.Key × Block} : u ∈ pairs C iv ↔ ∃ t ∈ fixed C, u.2 ∈ pts iv t := by
  simp only [pairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨k, -, x, hx, rfl⟩; exact hx
  · intro h; exact ⟨u.1, Enum.complete _, u.2, h, rfl⟩

theorem mem_free {t} : t ∈ free C ↔ ∃ j, j < C.P.N 1 ∧ par C j = t := by simp [free]

theorem tweak_lt (h : Nums C) {t} (ht : t ∈ tweaks C) : t < 2 ^ 32 := by
  have := h.L_le
  simp only [tweaks, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht <;> omega

theorem mem_tweaks {t} (ht : t ≤ C.P.L) : t ∈ tweaks C := List.mem_append_left _ (List.mem_range.2 (by omega))

def Same (C : Ctx) (iv : BitVec 128) (E E₀ : C.Ciph) : Prop := ∀ u ∈ pairs C iv, E.enc u.1 u.2 = E₀.enc u.1 u.2

variable {E E₀ : C.Ciph}

theorem prg_same (hs : Same C iv E E₀) {t} (ht : t ∈ fixed C) (k : C.Key) {m} (hm : m ≤ 4096) :
    (C.withE E).prg k iv t m = (C.withE E₀).prg k iv t m := by
  rw [prg_eq _ _ _ _ hm, prg_eq _ _ _ _ hm]
  congr 1
  exact List.map_congr_left fun x hx => hs (k, x) (mem_pairs.2 ⟨t, ht, hx⟩)

theorem seedOf_same (h : Nums C) (hs : Same C iv E E₀) : seedOf (C.withE E) iv = seedOf (C.withE E₀) iv := by
  funext k
  have hl := h.ok.lam_le
  have ht : 1 + C.P.L - 1 ∈ fixed C := List.mem_filter.2 ⟨mem_tweaks (by omega), by
    simp only [decide_eq_true_eq, mem_free]
    rintro ⟨j, hj, e⟩
    have := par_range h hj; omega⟩
  have := prg_same hs ht k (m := 4 * C.P.lam) (by omega)
  unfold seedOf leafCommit
  dsimp only
  split
  · rfl
  · exact congrArg (BitVec.extractLsb' 0 C.P.lam) this

theorem keys_same (h : Nums C) (hs : Same C iv E E₀) (r : C.Key) (β : Nat) (hβ : β < C.P.L - 1) :
    ((C.withE E).fullKeys iv r).getD β 0 = ((C.withE E₀).fullKeys iv r).getD β 0 := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    by_cases h0 : β = 0
    · subst h0
      exact (fullKeys_zero (C := C.withE E) h.ok iv r).trans (fullKeys_zero (C := C.withE E₀) h.ok iv r).symm
    · have hl := h.ok.lam_le
      have ht : (β - 1) / 2 ∈ fixed C := List.mem_filter.2 ⟨mem_tweaks (by omega), by
        simp only [decide_eq_true_eq, mem_free]
        rintro ⟨j, hj, e⟩
        have := par_range h hj; omega⟩
      rw [fullKeys_child (C := C.withE E) iv r (by omega) (show β < 2 * C.P.L - 1 by omega),
        fullKeys_child (C := C.withE E₀) iv r (by omega) (show β < 2 * C.P.L - 1 by omega), ih _ (by omega) (by omega)]
      exact congrArg (BitVec.extractLsb' _ C.P.lam) (prg_same hs ht _ (m := 2 * C.P.lam) (by omega))

def half (C : Ctx) (j : Nat) (l : List Block) : C.Key :=
  (join (2 * C.P.lam) 0 l).extractLsb' (if C.P.pos 1 j % 2 = 1 then 0 else C.P.lam) C.P.lam

theorem seeds_same (h : Nums C) (hs : Same C iv E E₀) (α : Nat) (r : C.Key) :
    seedsOut (C.withE E) iv α r = (out C α 1).map fun j => seedOf (C.withE E₀) iv
      (half C j ((pts iv (par C j)).map (E.enc (((C.withE E₀).fullKeys iv r).getD (par C j) 0)))) := by
  refine List.map_congr_left fun j hj => ?_
  have p := par_range h (mem_out hj)
  have hl := h.ok.lam_le
  rw [seedOf_same h hs]
  congr 1
  refine (fullKeys_child (C := C.withE E) iv r p.2.2.1 p.2.2.2).trans ?_
  rw [← keys_same h hs r _ p.1]
  exact congrArg (BitVec.extractLsb' _ C.P.lam) (prg_eq (C.withE E) _ iv _ (m := 2 * C.P.lam) (by omega))

theorem seed_prob {g : C.Key → C.Key} (hg : ∀ sd, (Enum.elems : List C.Key).countP (fun k => g k = sd) ≤ 128)
    (acc : List C.Key) (ha : acc.length ≤ 2 ^ 12) : avg (fun k => ind (g k ∈ acc)) ≤ 2 ^ 19 / 2 ^ C.P.lam := by
  have two : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have h1 := avg_ind_exists_le_mul acc (fun sd k => g k = sd) (ε := 128 / 2 ^ C.P.lam) fun sd _ => by
    have := avg_ind_countP fun k => decide (g k = sd)
    simp only [decide_eq_true_eq, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat] at this
    rw [this]
    exact div_le_div_right' (Rat.le_of_lt two) (Rat.natCast_le_natCast.2 (hg sd))
  refine Rat.le_trans (avg_mono fun k => ind_mono fun hk => ⟨_, hk, rfl⟩) (Rat.le_trans h1 ?_)
  have h2 : (acc.length : Rat) ≤ (2 ^ 12 : Nat) := Rat.natCast_le_natCast.2 ha
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.2 two))
  rw [show ((2 ^ 12 : Nat) : Rat) = 4096 by decide +kernel] at h3
  rw [show (2 : Rat) ^ 19 = 524288 by decide +kernel, Rat.div_def, Rat.div_def]
  grind

theorem pow_mono {z : Rat} (hz : 1 ≤ z) {a b : Nat} (h : a ≤ b) : z ^ a ≤ z ^ b := pi_pow_mono hz h

theorem pow_base {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans ha h)))

theorem moment_num {l N : Nat} (hl : 32 ≤ l) (hN : N ≤ 2 ^ 12) :
    (1 + ((2 : Rat) ^ (l - 32) - 1) * 2 * (2 ^ 19 / 2 ^ l)) ^ N ≤ 3 := by
  have e : (2 : Rat) ^ l = 2 ^ (l - 32) * 2 ^ 32 := by
    have : l = (l - 32) + 32 := by omega
    conv => lhs; rw [this]
    exact Lean.Grind.Semiring.pow_add _ _ _
  have z1 : (1 : Rat) ≤ 2 ^ (l - 32) := pi_one_le_pow (by decide) _
  rw [e]
  generalize (2 : Rat) ^ (l - 32) = z at *
  have i : 0 < z⁻¹ := Rat.inv_pos.2 (by grind)
  have x := Rat.mul_inv_cancel z (by grind)
  have e2 : (z - 1) * 2 * (2 ^ 19 / (z * 2 ^ 32)) = (1 - z⁻¹) / 4096 := by grind
  have z2 : z⁻¹ ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right z1 (Rat.le_of_lt i); grind
  rw [e2]
  refine Rat.le_trans (pow_base (b := 1 + 1 / 4096) (by grind) (by grind) N)
    (Rat.le_trans (pow_mono (by decide +kernel) hN) (by decide +kernel))

theorem even_le (h : Nums C) (iv) {α : Nat} (hα : 0 < α) (r : C.Key) :
    icm (fun E => ind (Even (C.withE E) iv α r)) ≤ 1 / 2 ^ (2 * C.P.lam + 147) := by
  refine Rat.le_trans ?_ h.num
  rw [← cexp_nil, ← cexp_const (WF.nil (κ := C.P.lam) (n := 128)) (3 / _)]
  refine cexp_fix WF.nil (pairs C iv) fun t E₀ hw h1 _ _ _ hs => ?_
  have hl := h.ok.lam_le
  have hl' := h.ok.lam_ge
  have z1 : (1 : Rat) ≤ 2 ^ (C.P.lam - 32) := pi_one_le_pow (by decide) _
  have z8 : (0 : Rat) < (2 ^ (C.P.lam - 32)) ^ 8 := Rat.pow_pos (by grind)
  have zi := Rat.le_of_lt (Rat.inv_pos.2 z8)
  rw [cexp_const hw]
  by_cases hh : ∃ sd, Heavy (C.withE E₀) iv sd
  · refine cexp_le hw fun E _ hE => ?_
    rw [ind_false fun hev => ?_]
    · rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) zi
    · obtain ⟨sd, hsd⟩ := hh
      refine hev.1 sd ?_
      unfold Heavy pre at *
      rw [seedOf_same h (hs E hE)]; exact hsd
  have hent : ∀ e ∈ t, ∃ w ∈ fixed C, e.x ∈ pts iv w := fun e he => mem_pairs.1 ((h1 e he).resolve_left nofun)
  have mom := reps_moment (P := allPts C iv) (m := 2 ^ 22) (by
      have : ∀ l : List Nat, (l.flatMap (pts iv)).length = 32 * l.length := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, pts, List.length_map,
            List.length_range, List.length_cons]; omega
      have := h.L_le
      simp only [allPts, *, tweaks, List.length_append, List.length_range, List.length_cons, List.length_nil]; omega)
    (by decide) (fun j => ((C.withE E₀).fullKeys iv r).getD (par C j) 0) (fun j => pts iv (par C j))
    (fun j l => seedOf (C.withE E₀) iv (half C j l)) (N := 2 ^ 12) (γ := 2) (p := 2 ^ 19 / 2 ^ C.P.lam) z1
    (by rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.pow_nonneg (by decide))
          (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))))
    (by decide) (out C α 1) (fun j hj => by
      have p := par_range h (mem_out hj)
      have := h.L_le
      refine ⟨pts_nodup (by omega), fun x hx => List.mem_flatMap.2 ⟨_, mem_tweaks (by omega), hx⟩, ?_, fun acc ha => ?_⟩
      · rw [show (pts iv (par C j)).length = 32 by simp [pts]]
        exact Rat.le_trans slack (by decide +kernel)
      · have := unif_pts iv (par C j) (m := 2 * C.P.lam) (by omega) fun x => ind (seedOf (C.withE E₀) iv
          (x.extractLsb' (if C.P.pos 1 j % 2 = 1 then 0 else C.P.lam) C.P.lam) ∈ acc)
        unfold half
        rw [this, Reg.extract _ C.P.lam (by split <;> omega) fun k => ind (seedOf (C.withE E₀) iv k ∈ acc)]
        refine seed_prob (C := C) (fun sd => ?_) acc ha
        have := Nat.le_of_not_lt fun h' => hh ⟨sd, h'⟩
        exact Nat.le_trans this (by unfold mult; split <;> omega))
    (List.Pairwise.imp_of_mem (fun {a b} ha hb hab x hx hx' => by
      have pa := par_range h (mem_out ha)
      have pb := par_range h (mem_out hb)
      have := h.L_le
      have e := pts_disj (by omega) (by omega) hx hx'
      have := pos_gap h.ok hab (mem_out hb)
      unfold par at e; omega) (List.pairwise_lt_range.filter _))
    hw (fun e he => by
      obtain ⟨w, hw, hx⟩ := hent e he
      exact List.mem_flatMap.2 ⟨w, (List.mem_filter.1 hw).1, hx⟩)
    (fun e he j hj hx' => by
      obtain ⟨w, hw, hx⟩ := hent e he
      have p := par_range h (mem_out hj)
      have := h.L_le
      have hw' := List.mem_filter.1 hw
      have e := pts_disj (tweak_lt h hw'.1) (by omega) hx hx'
      exact of_decide_eq_true hw'.2 (mem_free.2 ⟨j, mem_out hj, e.symm⟩))
    [] (by simpa using out_le h α)
  have m3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans mom (moment_num (by omega) (out_le h α))) zi
  rw [← cexp_mul_left] at m3
  rw [Rat.div_def, Rat.mul_comm]
  refine Rat.le_trans (cexp_mono fun E _ hE => ?_) m3
  refine ind_le_of (Rat.mul_nonneg zi (Rat.pow_nonneg (by grind))) fun hev => ?_
  have e := le_reps_of_even hev.2
  rw [seeds_same h (hs E hE), List.length_map] at e
  have := out_ge h hα
  have := Rat.mul_le_mul_of_nonneg_left (pow_mono z1 (Nat.le_of_mul_le_mul_left (a := 8) (c := 2)
    (Nat.le_trans this e) (by decide))) zi
  rwa [Rat.inv_mul_cancel _ (by grind)] at this

end Ev
variable (s : ParamSet) (T : Tables s.params) (b : Bool) (iv : BitVec 128)

theorem even_bound {α : Nat} (hα : 0 < α) (r : BitVec s.params.lam) :
    icm (fun E => ind (Even ((faest s T b).withE E) iv α r)) ≤ 1 / 2 ^ (2 * s.params.lam + 147) := by
  refine Ev.even_le (C := faest s T b) ?_ iv hα r
  have : s.params.L % 2 = 0 ∧ s.params.L ≤ 2 ^ 16 ∧ (∀ a ∈ [1, 2], 16 ≤ (List.range (s.params.N 1)).countP fun j => Ev.under a (s.params.pos 1 j)) ∧
      s.params.N 1 ≤ 2 ^ 12 ∧
      (3 : Rat) / (2 ^ (s.params.lam - 32)) ^ 8 ≤ 1 / 2 ^ (2 * s.params.lam + 147) := by
    cases s <;> decide +kernel
  exact ⟨s.paramsOK, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

end Faest.Ideal.Gs
