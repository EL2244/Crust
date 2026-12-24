import Aggregate.Inner.Proof.Program.Main
import Aggregate.Inner.Proof.TablesBase.Sound
open Aggregate.Iop.Inner.FrontProof

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Tables

open Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step Aggregate.Iop.Inner.Rm

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

section Fill
variable (M : Rm K) (t : Items K) (c : Tab K) (x : (π : Fin 2) → ℕ → F π) (k : Fin 2 → ℕ → ℕ → ℕ)

noncomputable def tauW (π : Fin 2) (ρ w : ℕ) : K :=
  wordOf M.β (coords π (x π ρ) (2 * w) + 2 ^ 32 * coords π (x π ρ) (2 * w + 1))

noncomputable def fill : Tab K := tabOf M (fun π g e w =>
  if g = 0 then tauW M x π e w
  else if g = 1 then wordOf M.β ((∑ u ∈ range 9, 2 ^ (40 * u) * k π e u) / 2 ^ (64 * w))
  else if g = 2 then (if e ∈ M.bm then tauW M x π (M.we + 4 * M.slotOf e) w else 0)
  else M.clearWord t π (8 * e + w)) c

variable {M t c x k} {π : Fin 2}

theorem kept_low (hM : M.Ok) {g w e : ℕ} (hg : g < 2) (hw : w < if g % 2 = 0 then 5 else 8)
    (he : e < 2 ^ M.lr) : (g, w, e / 2 ^ M.hc) ∈ M.kept := by
  refine (mem_kept _).2 ⟨⟨by omega, hw, div_lt M hM.sizes.2.2.1
    (he.trans_le (Nat.pow_le_pow_right two_pos hM.sizes.2.1))⟩, ?_⟩
  rw [if_pos hg]
  exact (Nat.div_mul_le_self _ _).trans_lt he

theorem c3_tau (hM : M.Ok) {ρ w : ℕ} (hρ : ρ < 2 ^ M.lr) (hw : w < 5) :
    M.c3 (fill M t c x k) π 0 ρ w = tauW M x π ρ w :=
  (c3_tabOf _ _ _ _ _ _ _).trans ((if_pos (kept_low hM two_pos hw hρ)).trans (if_pos rfl))

theorem tau_eq (hM : M.Ok) {ρ u : ℕ} (hρ : ρ < 2 ^ M.lr) (hu : u < 9) :
    M.tau (fill M t c x k) π ρ u = coords π (x π ρ) u := by
  have hl : ∀ v, coords π (x π ρ) v < 2 ^ 23 := fun v => (coords_lt π _ v).trans (prime_lt π)
  unfold Rm.tau
  rw [c3_tau hM hρ (by omega), tauW]
  have := limb_pair M.β (hl (2 * (u / 2))) (hl (2 * (u / 2) + 1))
  rcases Nat.mod_two_eq_zero_or_one u with e | e
  · rw [e]; exact this.1.trans (by rw [show 2 * (u / 2) = u by omega])
  · rw [e]; exact this.2.trans (by rw [show 2 * (u / 2) + 1 = u by omega])

theorem value_eq (hM : M.Ok) {ρ : ℕ} (hρ : ρ < 2 ^ M.lr) : M.value (fill M t c x k) π ρ = x π ρ :=
  (inF_congr π fun _ hu => tau_eq hM hρ hu).trans (inF_coords π _)

theorem kf_eq (hM : M.Ok) (hk : ∀ π ρ u, k π ρ u < 2 ^ M.KB) {ρ u : ℕ} (hρ : ρ < 2 ^ M.lr)
    (hu : u < 9) : M.kf (fill M t c x k) π ρ u = k π ρ u := by
  have h40 : M.KB ≤ 40 := hM.sizes.2.2.2.2.2.2.2.2.1
  have := field_get (k π ρ) (fun u => (hk π ρ u).trans_le (Nat.pow_le_pow_right two_pos h40)) hu
  rw [← Nat.mod_eq_of_lt (hk π ρ u), ← this, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h40),
    ← sum_testBit]
  refine sum_congr rfl fun e he => ?_
  have he' := mem_range.1 he
  have : M.c3 (fill M t c x k) π 1 ρ ((40 * u + e) / 64) =
      wordOf M.β ((∑ v ∈ range 9, 2 ^ (40 * v) * k π ρ v) / 2 ^ (64 * ((40 * u + e) / 64))) :=
    (c3_tabOf _ _ _ _ _ _ _).trans ((if_pos (kept_low hM one_lt_two
      (show (40 * u + e) / 64 < 8 by omega) hρ)).trans ((if_neg one_ne_zero).trans (if_pos rfl)))
  rw [this, wordNat_wordOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, decide_eq_true (Nat.mod_lt _ (by norm_num)), Bool.true_and,
    show (40 * u + e) % 64 + 64 * ((40 * u + e) / 64) = e + 40 * u by omega]

theorem cleared (hM : M.Ok) : Tabs.Cleared M t (fill M t c x k) π := by
  intro j hj
  refine (c3_tabOf _ _ _ _ _ _ _).trans ?_
  by_cases hk : (3, j % 8, j / 8 / 2 ^ M.hc) ∈ M.kept
  · rw [if_pos hk, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), Nat.div_add_mod]
  · rw [if_neg hk]
    have h2 : 2 ^ M.lclear ≤ 2 ^ M.le * 8 := by
      rw [show 8 = 2 ^ 3 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right two_pos hM.sizes.2.2.2.2.2.2.2.1
    have h1 : M.nclear ≤ j / 8 / 2 ^ M.hc * 2 ^ M.hc * 8 := by
      by_contra hn
      refine hk ((mem_kept _).2 ⟨⟨by norm_num, by simpa using Nat.mod_lt _ (by norm_num),
        div_lt M hM.sizes.2.2.1 (by omega)⟩, ?_⟩)
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      exact not_le.1 hn
    have h3 := Nat.div_mul_le_self (j / 8) (2 ^ M.hc)
    rw [Rm.clearWord, sum_eq_zero fun i hi => if_neg fun p => by
      have := (hM.places.1 i (mem_range.1 hi)).1; omega, List.sum_eq_zero, add_zero]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := hM.places.2.2 z hz
    exact if_neg (by omega)

theorem slot_lt (hC : M.Count) {e : ℕ} (he : e ∈ M.bm) : M.slotOf e < 2 ^ M.n := by
  have : (M.bm.filter (· < e)).card < M.bm.card :=
    card_lt_card (filter_ssubset.2 ⟨e, he, lt_irrefl _⟩)
  have h1 := hC.1
  have h2 := hC.2
  unfold Rm.slotOf
  omega

theorem we_lt (hM : M.Ok) {j : ℕ} (hj : j < 2 ^ M.n) : M.we + 4 * j + 3 < 2 ^ M.lr := by
  have := hM.blocks.1.2
  rw [pow_add] at this
  omega

theorem c3_ehat (hM : M.Ok) (hC : M.Count) {e w : ℕ} (he : e < 2 ^ M.n) (hw : w < 5) :
    M.c3 (fill M t c x k) π 2 e w =
      if e ∈ M.bm then M.c3 (fill M t c x k) π 0 (M.we + 4 * M.slotOf e) w else 0 := by
  have h1 := we_lt hM he
  have h2 : 2 ^ M.lr ≤ 2 ^ M.le := Nat.pow_le_pow_right two_pos hM.sizes.2.1
  have hk : (2, w, e / 2 ^ M.hc) ∈ M.kept := by
    refine (mem_kept _).2 ⟨⟨by norm_num, by simpa using hw, div_lt M hM.sizes.2.2.1 (by omega)⟩, ?_⟩
    rw [if_neg (by norm_num), if_pos rfl]
    exact (Nat.div_mul_le_self _ _).trans_lt he
  refine (c3_tabOf _ _ _ _ _ _ _).trans ((if_pos hk).trans ?_)
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
  split_ifs with hb
  · have := we_lt hM (slot_lt hC hb)
    rw [c3_tau hM (by omega) hw]
  · rfl

theorem ehat_fill (hM : M.Ok) (hC : M.Count) {e : ℕ} (he : e < 2 ^ M.n) :
    M.ehatValue (fill M t c x k) π e = if e ∈ M.bm then x π (M.we + 4 * M.slotOf e) else 0 := by
  unfold Rm.ehatValue readF
  split_ifs with hb
  · have := we_lt hM (slot_lt hC hb)
    refine Eq.trans ?_ (value_eq (t := t) (c := c) (x := x) (k := k) hM (by omega))
    refine sum_congr rfl fun u hu => ?_
    rw [c3_ehat hM hC he (by have := mem_range.1 hu; omega), if_pos hb]
    rfl
  · refine sum_eq_zero fun u hu => ?_
    rw [c3_ehat hM hC he (by have := mem_range.1 hu; omega), if_neg hb, FrontProof.limb_zero]
    simp

end Fill

def wt (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | f :: L => (if f.1 = x then 2 ^ f.2 else 0) + wt x L

theorem sum_wt (r : ℕ → ℕ) : ∀ L : List (ℕ × ℕ), (∀ f ∈ L, f.1 < 480) →
    (L.map fun f => 2 ^ f.2 * r f.1).sum = ∑ x ∈ range 480, wt x L * r x
  | [], _ => by simp [wt]
  | f :: L, h => by
    simp only [List.map_cons, List.sum_cons, wt, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_range, h f List.mem_cons_self, if_true]
    rw [sum_wt r L fun f hf => h f (List.mem_cons_of_mem _ hf)]

theorem wt_net : ∀ m < 28, (∀ x < 480, wt x (factors 1 m) ≤ wt x (factors 0 m)) ∧
    ∑ x ∈ range 480, (wt x (factors 0 m) - wt x (factors 1 m)) < 2 ^ 23 := by
  intro m hm
  interval_cases m <;> decide +kernel

theorem net_lt (r : ℕ → ℕ) {B m : ℕ} (hB : 0 < B) (h : ∀ x, r x ≤ B) (hm : m < 28) :
    ((factors 0 m).map fun f => 2 ^ f.2 * r f.1).sum -
      ((factors 1 m).map fun f => 2 ^ f.2 * r f.1).sum < 2 ^ 23 * B := by
  rw [sum_wt r _ (factors_col 0 two_pos m hm), sum_wt r _ (factors_col 1 one_lt_two m hm),
    ← sum_tsub_distrib _ fun x hx => Nat.mul_le_mul_right _ ((wt_net m hm).1 x (mem_range.1 hx))]
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_lt_of_le (wt_net m hm).2 le_rfl hB)
  rw [sum_mul]
  exact sum_le_sum fun x _ => by rw [← Nat.sub_mul]; exact Nat.mul_le_mul_left _ (h x)

theorem link_width {M : Rm K} {a b : Tab K} {π : Fin 2} (hM : M.Ok) {u : ℕ}
    (hτ : ∀ ρ < 2 ^ M.lr, M.tau b π ρ u ≤ prime π) {ρ : ℕ} (hρ : ρ < 64 * 28) :
    M.linkVec a b π 0 ρ u - M.linkVec a b π 1 ρ u < prime π * 2 ^ (M.n + 25) := by
  have hr : ∀ y, M.rootVec a b π y (ρ % 64) u ≤ 2 ^ M.n * (4 * prime π) := by
    intro y
    unfold Rm.rootVec
    split_ifs
    · refine (sum_le_card_nsmul _ _ (4 * prime π) fun j hj => ?_).trans (by simp)
      refine (sum_le_card_nsmul _ _ (prime π) fun h hh => ?_).trans (by simp)
      have := we_lt hM (mem_range.1 hj)
      have := mem_range.1 hh
      split_ifs
      · exact hτ _ (by omega)
      · exact Nat.zero_le _
    · refine (sum_le_card_nsmul _ _ (4 * prime π) fun j hj => ?_).trans (by simp)
      have := hM.blocks.2.1.2
      have := mem_range.1 hj
      split_ifs
      · exact (hτ _ (by omega)).trans (by omega)
      · exact Nat.zero_le _
  exact (net_lt _ (by have := prime_pos π; positivity) hr (show ρ / 64 < 28 by omega)).trans_eq
    (by ring)

namespace Tabs
variable (T : Tabs) (dp : ℕ → ℕ)

def depsOk (ρ : ℕ) : Bool :=
  (T.cells ρ).length ≤ 32 && (T.cells ρ).all fun c =>
    match T.cell c with
    | .prod a y d => (T.mult ≤ a ∧ a < T.mult + 2 ^ T.lm ∧ dp a < dp ρ) ∧
      ((d = 1 ∧ y % 16 = 0 ∧ y < 16 * 2 ^ T.lr ∧ dp (y / 16) < dp ρ) ∨
        (d = 1 ∧ y % 16 = 0 ∧ 32 * 2 ^ T.le ≤ y ∧ y < 32 * 2 ^ T.le + 16 * 2 ^ T.n ∧
          T.rankWE < dp ρ) ∨
        (48 * 2 ^ T.le ≤ y ∧ y + d * 8 < 48 * 2 ^ T.le + 2 * T.nclear))
    | .scal l => l.length ≤ 16 && l.all fun x => x.1 < 2 ^ T.lr ∧ dp x.1 < dp ρ ∧
      48 * 2 ^ T.le ≤ x.2 ∧ x.2 < 48 * 2 ^ T.le + 2 * T.nclear

def raw (ρ : ℕ) : X := v 0 ρ 0

variable {T dp} {β : Module.Basis (Fin 64) (ZMod 2) K} {bm : Finset ℕ} {s : ℕ} {π : Fin 2}

theorem rowX_congr (hM : (T.rm β bm s).Ok) {f g : ℕ → ℕ → ℕ → F π} {ρ : ℕ} (h : T.depsOk dp ρ = true)
    (h0 : ∀ a < 2 ^ T.lr, dp a < dp ρ → f 0 a 0 = g 0 a 0)
    (h5 : T.rankWE < dp ρ → ∀ e < 2 ^ T.n, f 5 e 0 = g 5 e 0) (h4 : f 4 0 0 = g 4 0 0)
    (h6 : ∀ i j, f 6 i j = g 6 i j) (h7 : ∀ i, f 7 i 0 = g 7 i 0) :
    den (val f) (T.rowX raw ρ) = den (val g) (T.rowX raw ρ) := by
  have hle : 2 ^ T.lr ≤ 2 ^ T.le := Nat.pow_le_pow_right two_pos hM.sizes.2.1
  have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.1.2
  have hn : T.we + 2 ^ (T.n + 2) ≤ 2 ^ T.lr := hM.blocks.1.2
  rw [pow_add] at hn
  have hl : ∀ i, den (val f) (T.limbX i) = den (val g) (T.limbX i) := fun i => by
    rw [limbX, strict_eq]
    split_ifs
    · rw [den_two, den_two]
    · rw [den_v, den_v, h7]
  rw [depsOk, Bool.and_eq_true] at h
  rw [rowX, if_pos (of_decide_eq_true h.1), den_sumL, den_sumL]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  have hc' := List.all_eq_true.1 h.2 c hc
  rw [cellX, strict_eq]
  split at hc' <;> rename_i e <;> rw [e] <;> simp only
  · rename_i a y d
    obtain ⟨p, q⟩ := of_decide_eq_true hc'
    rw [strict_eq, if_pos ⟨p.1, p.2.1⟩, den, den, raw, den_v, den_v, h0 a (by omega) p.2.2, src,
      strict_eq, strict_eq]
    refine congrArg _ ?_
    rcases q with q | q | q
    · rw [if_pos ⟨q.1, q.2.1, by omega⟩, raw, den_v, den_v, h0 _ (by omega) q.2.2.2]
    · rw [if_neg (by omega), if_pos ⟨q.1, q.2.1, q.2.2.1, by omega⟩, den_v, den_v,
        h5 q.2.2.2.2 _ (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos q]
      split_ifs
      · simp only [den_sumX, den, den_v, hl, h4]
      · rw [den_v, den_v, h6]
  · rename_i l
    rw [Bool.and_eq_true] at hc'
    have q := fun x hx => of_decide_eq_true (List.all_eq_true.1 hc'.2 x hx)
    rw [if_pos ⟨of_decide_eq_true hc'.1, List.all_eq_true.2 fun x hx => decide_eq_true (q x hx).1⟩,
      den_sumL, den_sumL]
    refine congrArg _ (List.map_congr_left fun x hx => ?_)
    rw [den, den, raw, den_v, den_v, h0 _ (q x hx).1 (q x hx).2.1, expo, strict_eq,
      if_pos (q x hx).2.2, hl]

theorem lt_same (hM : (T.rm β bm s).Ok) {ρ : ℕ} (h : T.depsOk dp ρ = true) {b b' : Tab K}
    (hb : ∀ g, g ≠ 1 → (T.rm β bm s).c3 b π g = (T.rm β bm s).c3 b' π g) : (T.rm β bm s).ltVec b π ρ = (T.rm β bm s).ltVec b' π ρ := by
  have hτ : (T.rm β bm s).tau b π = (T.rm β bm s).tau b' π := by funext a u; unfold Rm.tau; rw [hb 0 (by norm_num)]
  have hle : 2 ^ T.lr ≤ 2 ^ T.le := Nat.pow_le_pow_right two_pos hM.sizes.2.1
  have hp : 0 < 2 ^ T.le := by positivity
  have reg : ∀ y, y < 16 * 2 ^ T.le ∨ 32 * 2 ^ T.le ≤ y → y / 16 / 2 ^ T.le ≠ 1 := by
    intro y hy e
    have h1 := Nat.div_add_mod (y / 16) (2 ^ T.le)
    have h2 := Nat.mod_lt (y / 16) hp
    rw [e] at h1
    omega
  rw [depsOk, Bool.and_eq_true] at h
  funext u
  refine sum_congr rfl fun i hi => ?_
  split
  · rename_i c hc
    have hi' := mem_range.1 hi
    have hm : c ∈ T.cells ρ := by
      change (T.cells ((32 * ρ + i) / 32))[(32 * ρ + i) % 32]? = _ at hc
      rw [show (32 * ρ + i) / 32 = ρ by omega] at hc
      exact List.mem_of_getElem? hc
    have hc' := List.all_eq_true.1 h.2 c hm
    refine sum_congr rfl fun j hj => ?_
    split
    · rename_i x y hx hy
      have hj' := mem_range.1 hj
      have hy' : y / 16 / 2 ^ T.le ≠ 1 := by
        change alpha (T.cell ((16 * c + j) / 16)) ((16 * c + j) % 16) = _ at hy
        rw [show (16 * c + j) / 16 = c by omega, show (16 * c + j) % 16 = j by omega] at hy
        split at hc' <;> rename_i e <;> rw [e, alpha] at hy
        · rename_i a y' d
          split_ifs at hy with q
          obtain rfl := Option.some.inj hy
          rcases (of_decide_eq_true hc').2 with q | q | q
          · exact reg _ (by rw [q.1]; omega)
          · exact reg _ (by omega)
          · exact reg _ (by omega)
        · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
          rw [Bool.and_eq_true] at hc'
          have := of_decide_eq_true (List.all_eq_true.1 hc'.2 z (List.mem_of_getElem? hz))
          exact reg _ (by omega)
      have hn := (hM.ranges.2.2 _ _ hx).2
      unfold Rm.limbAt Rm.baseVec
      rw [hb _ (show y / 16 / 2 ^ (T.rm β bm s).le ≠ 1 from hy'), hτ]
      simp only
      split_ifs with p1 p2
      · rfl
      · exact absurd ⟨not_lt.1 p1, by rwa [pow_succ, mul_two] at p2⟩ hn
      all_goals rfl
    · rfl
  · rfl

variable (T β bm s) in
noncomputable def reads (t : Items K) (π : Fin 2) (x : ℕ → F π) (tag i j : ℕ) : F π :=
  match tag with
  | 0 => x i
  | 4 => AdjoinRoot.root _
  | 5 => if i ∈ bm then x (T.we + 4 * (T.rm β bm s).slotOf i) else 0
  | 6 => ∑ u ∈ range 9, half (T.rm β bm s) t π (i + j * u) * AdjoinRoot.root _ ^ u
  | 7 => half (T.rm β bm s) t π i
  | _ => 0

variable (T β bm s) in
noncomputable def passes (t : Items K) (π : Fin 2) (y : ℕ → F π) : ℕ → ℕ → F π
  | 0, _ => 0
  | k + 1, ρ => if ρ < 1792 then y ρ else if ρ = T.one then 1
      else den (val (T.reads β bm s t π (passes t π y k))) (T.rowX raw ρ)

theorem passes_stable (hM : (T.rm β bm s).Ok) (hC : (T.rm β bm s).Count) (hd : ∀ ρ < 2 ^ T.lr, T.depsOk dp ρ = true)
    (hw : ∀ j < 2 ^ T.n, dp (T.we + 4 * j) = T.rankWE) {t : Items K} {y : ℕ → F π} (d : ℕ) :
    ∀ ρ < 2 ^ T.lr, dp ρ < d → ∀ i j, d ≤ i → d ≤ j →
      T.passes β bm s t π y i ρ = T.passes β bm s t π y j ρ := by
  induction d with
  | zero => intro _ _ h; omega
  | succ d ih =>
    intro ρ hρ h i j hi hj
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [passes, passes, rowX_congr hM (hd ρ hρ)
      (f := T.reads β bm s t π (T.passes β bm s t π y i))
      (g := T.reads β bm s t π (T.passes β bm s t π y j))
      (fun a ha h' => ih a ha (by omega) i j (by omega) (by omega)) (fun h' e he => ?_) rfl
      (fun _ _ => rfl) fun _ => rfl]
    change (if e ∈ bm then _ else _) = if e ∈ bm then _ else _
    split_ifs with hb
    · have h1 : (T.rm β bm s).slotOf e < 2 ^ T.n := slot_lt hC hb
      have h2 : T.we + 4 * (T.rm β bm s).slotOf e + 3 < 2 ^ T.lr := we_lt hM h1
      exact ih _ (by omega) (by rw [hw _ h1]; omega) i j (by omega) (by omega)
    · rfl

theorem solves {l : Decode.InnerStmt} (hM : (T.rm β l.bm s).Ok) (h1 : β 0 = 1) (hP : T.Places)
    (hC : Count l T.n s) (hc : ∀ π : Fin 2, ∀ ρ < 2 ^ T.lr, T.Good π ρ)
    (hd : ∀ ρ < 2 ^ T.lr, T.depsOk dp ρ = true) (hw : ∀ j < 2 ^ T.n, dp (T.we + 4 * j) = T.rankWE)
    (hdp : ∀ ρ, dp ρ ≤ 100000)
    (hs : 6 ≤ T.n ∧ T.n ≤ T.hc ∧ T.hc ≤ T.n + 4 ∧ T.n + 2 ≤ T.hc ∧ T.n + 25 ≤ T.KB ∧ 35 ≤ T.KB)
    {g : Group} (hg : g.logMsg = T.hc + 1) : (T.rm β l.bm s).Solves l T.nq g := by
  intro t a c hc' hch
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := hs
  set M := T.rm β l.bm s with hMe
  let y : (π : Fin 2) → ℕ → F π := fun π ρ =>
    if ρ / 64 < 19 then (valsA β T.n π t).ls T.n (slots β T.n 7 a) (ρ / 64) (ρ % 64)
    else (valsB β T.n T.nq π t).lk T.n (fInt β T.n T.hc c π) (ρ % 64) (ρ / 64 - 19)
  let x : (π : Fin 2) → ℕ → F π := fun π => T.passes β l.bm s t π (y π) 100002
  have hlr : 2 ^ 11 ≤ 2 ^ T.lr := Nat.pow_le_pow_right two_pos hM.sizes.1
  have hi : 14 * 2 ^ (M.n + 4 - M.hc) ≤ 2 ^ (M.kappa - 1) := by
    have : 2 ^ (T.n + 4 - T.hc) ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos (by omega)
    change 14 * 2 ^ (T.n + 4 - T.hc) ≤ 2 ^ 6
    omega
  have ho : ∀ k, only M.ids₂ (fill M t c x k) = c := fun k => only_tabOf _ _ hi hc'
  have hst : ∀ k π, Steps M t (fill M t c x k) π := by
    refine fun k π => ⟨fun ρ hρ h28 => ?_, cleared hM⟩
    rw [value_eq hM hρ]
    change (if ρ < 1792 then _ else if ρ = T.one then _ else _) = _ + if ρ = T.one then 1 else 0
    rw [if_neg (by omega)]
    split_ifs with c1
    · rw [lt_none _ π (hM.bare.2 ρ (Or.inr c1)), inF_zero, zero_add]
    · have hl := (Bool.and_eq_true _ _ ▸ hd ρ hρ : _ ∧ _).1
      rw [add_zero, ← den_lt hM hP.2.2.2.1 (cleared hM) basic (ref := raw)
        (fun _ => den_v _ _ _ _) (of_decide_eq_true hl)]
      refine rowX_congr hM (hd ρ hρ) (fun a ha _ => ?_) (fun _ e he => ?_) rfl (fun _ _ => rfl)
        fun _ => rfl
      · exact (passes_stable hM hC hd hw 100001 a ha (Nat.lt_succ_of_le (hdp a)) _ _ le_rfl
          (Nat.le_succ _)).trans (value_eq (t := t) (c := c) (x := x) (k := k) (π := π) hM ha).symm
      · refine Eq.trans ?_ (ehat_fill (t := t) (c := c) (x := x) (k := k) (π := π) hM hC he).symm
        change (if e ∈ l.bm then _ else _) = if e ∈ l.bm then _ else _
        split_ifs with hb
        · have h2 : T.we + 4 * M.slotOf e + 3 < 2 ^ T.lr := we_lt hM (slot_lt (M := M) hC hb)
          exact passes_stable hM hC hd hw 100001 (T.we + 4 * M.slotOf e) (by omega) (Nat.lt_succ_of_le (hdp _)) _ _ le_rfl
            (Nat.le_succ _)
        · rfl
  have hy : ∀ k π, ∀ ρ < 1792, M.value (fill M t c x k) π ρ = y π ρ := fun k π ρ h =>
    (value_eq hM (show ρ < 2 ^ T.lr by omega)).trans (if_pos h)
  let b₀ := fill M t c x fun _ _ _ => 0
  let left : Fin 2 → ℕ → ℕ → ℕ := fun π ρ u => M.ltVec b₀ π ρ u + M.linkVec a b₀ π 0 ρ u +
    if ρ = M.one ∧ u = 0 then 1 else 0
  let k : Fin 2 → ℕ → ℕ → ℕ := fun π ρ u =>
    if u < 9 then (left π ρ u - M.linkVec a b₀ π 1 ρ u) / prime π else 0
  have hk : ∀ π ρ u, k π ρ u < 2 ^ M.KB := by
    intro π ρ u
    simp only [k, left]
    split_ifs with hu c1
    rotate_left 2
    · positivity
    all_goals
      refine Nat.div_lt_of_lt_mul ?_
      have a3 : 2 ^ 22 ≤ prime π := by fin_cases π <;> norm_num [prime]
      by_cases hl : ρ < 64 * 28
      · have a1 := link_width (a := a) (b := b₀) (π := π) hM (fun r hr =>
          (tau_eq hM hr hu).trans_le (coords_lt _ _ _).le) hl
        have a2 := Nat.mul_le_mul_left (prime π) (Nat.pow_le_pow_right two_pos h10)
        have a4 := hM.bare.1
        have a5 : M.ltVec b₀ π ρ u = 0 := congrFun (lt_none b₀ π (hM.bare.2 ρ (Or.inl hl))) u
        change M.linkVec a b₀ π 0 ρ u - M.linkVec a b₀ π 1 ρ u < prime π * 2 ^ (T.n + 25) at a1
        change _ < prime π * 2 ^ T.KB
        omega
      · have a1 := lt_le b₀ π hM ρ u
        have a2 := Nat.mul_le_mul a3 (Nat.pow_le_pow_right two_pos h11)
        have a4 : M.linkVec a b₀ π 0 ρ u = 0 := by
          simp only [Rm.linkVec, factors_none (show 28 ≤ ρ / 64 by omega), List.map_nil, List.sum_nil]
        have a5 (x y z w P : ℕ) (_ : x ≤ 2 ^ 56) (_ : 2 ^ 22 * 2 ^ 35 ≤ P) (_ : y = 0) (_ : w ≤ 1) :
            x + y + w - z < P := by omega
        exact a5 _ _ _ _ _ a1 a2 a4 (by omega)
  have hc3 : ∀ π g, g ≠ 1 → M.c3 (fill M t c x k) π g = M.c3 b₀ π g := by
    intro π g hg
    funext e w
    refine (c3_tabOf _ _ _ _ _ _ _).trans (Eq.trans ?_ (c3_tabOf _ _ _ _ _ _ _).symm)
    simp only [if_neg hg]
  refine ⟨fill M t c x k, on_tabOf _ _ hg hc', ho k, fun π =>
    ⟨fun ρ hρ u hu => ?_, fun ρ hρ u hu => ?_, cleared hM, fun e he w hw => c3_ehat hM hC he hw⟩⟩
  · obtain ⟨o1, o2, -⟩ := outputs hM h1 hP (hc π) (hst (fun _ _ _ => 0) π)
    have hτ : M.tau (fill M t c x k) π = M.tau b₀ π := by
      funext r v; unfold Rm.tau; rw [hc3 π 0 (by norm_num)]
    have f' : inF π (left π ρ) = inF π (M.tau b₀ π ρ) + inF π (M.linkVec a b₀ π 1 ρ) := by
      rw [inF_add, inF_add, inF_one]
      change _ = M.value b₀ π ρ + _
      by_cases hl : ρ < 1792
      · have a4 := hM.bare.1
        rw [lt_none b₀ π (hM.bare.2 ρ (Or.inl hl)), inF_zero, zero_add, if_neg (by omega), add_zero,
          hy _ π ρ hl]
        simp only [y]
        split_ifs with hm
        · have := ls_field (M := M) (a := a) (b := b₀) o1 hm (Nat.mod_lt ρ (by norm_num : 0 < 64))
          rwa [Nat.mod_add_div] at this
        · have := lk_field (M := M) (a := a) (b := b₀) h6 h7 h8 o2
            (show ρ / 64 - 19 < 9 by omega) (Nat.mod_lt ρ (by norm_num : 0 < 64))
          rwa [show ρ % 64 + 64 * (19 + (ρ / 64 - 19)) = ρ by omega, ho] at this
      · rw [link_none (by omega), link_none (by omega), add_zero, add_zero]
        exact ((hst _ π).1 ρ hρ (by omega)).symm
    rw [lt_same hM (hd ρ hρ) (hc3 π), link_congr h6 h7 h8 hτ ((ho k).trans (ho _).symm) two_pos,
      link_congr h6 h7 h8 hτ ((ho k).trans (ho _).symm) one_lt_two, kf_eq hM hk hρ hu, hτ,
      show k π ρ u = _ from if_pos hu]
    refine lift_row π f' hu ?_ ?_
    · rw [tau_eq hM hρ hu]; exact coords_lt _ _ _
    · exact (link_le b₀ π a ρ u).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · obtain ⟨o1, -, o3⟩ := outputs hM h1 hP (hc π) (hst k π)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hρ.1
    have hi4 : i < 4 := Nat.lt_of_add_lt_add_left hρ.2
    have hlt : M.ck + i < 2 ^ M.lr := hρ.2.trans_le hM.blocks.2.2.1.2
    obtain ⟨c1, c2, c3, c4⟩ := hch π
    have hz : den (val (T.sem β l.bm s t (fill M t c x k) π)) (T.defn 25 i 0) = 0 := by
      interval_cases i
      · exact (check2_iff hM hP.2.2.1).2 c2
      · refine (check3_iff hM hP.1 fun e he => ?_).2 c3
        rw [ehat_fill hM hC he, ValsA.ehat]
        change (if e ∈ l.bm then _ else _) = _
        split_ifs with hb
        · have h2 : M.slotOf e < 2 ^ T.n := slot_lt (M := M) hC hb
          have h3 : T.we + 4 * M.slotOf e + 3 < 2 ^ T.lr := we_lt hM h2
          have := o1 _ h2 0 (by norm_num)
          rw [add_zero, value_eq hM (show _ < 2 ^ T.lr by omega)] at this
          exact this.trans (mul_one _)
        · rfl
      · refine (check4_iff hM fun r hr e he => (hy k π _ (by omega)).trans ?_).2 c4
        simp only [y]
        rw [show (e + 64 * (19 + r)) / 64 = 19 + r by omega,
          show (e + 64 * (19 + r)) % 64 = e by omega, if_neg (by omega), Nat.add_sub_cancel_left]
        rfl
      · refine (check1_iff hM h1 hP.2.1 hC.2 fun m hm e he => (hy k π _ (by omega)).trans ?_).2 c1
        simp only [y]
        rw [show (e + 64 * m) / 64 = m by omega, show (e + 64 * m) % 64 = e by omega, if_pos hm]
        rfl
    rw [tau_eq hM hlt hu, ← value_eq (t := t) (c := c) (x := x) (k := k) hM hlt]
    exact (congrArg (coords π · u) ((o3 i hi4).symm.trans hz)).trans (coords_zero π hu)

end Tabs

end Aggregate.Iop.Inner.Tables
