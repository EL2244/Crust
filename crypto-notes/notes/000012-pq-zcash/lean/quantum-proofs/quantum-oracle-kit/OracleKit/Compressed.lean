import OracleKit.BadMass
/-! K4b to K4e. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]

variable (P : Prog X Y M C n T) (H' : X → Y) (Bad : C → DB X Y → Prop) {D : ℕ}
theorem cpr_view (E : C → St Y M n T → Prop) : P.cpr H' (fun l w _ => E l w) = 𝔼 H, P.pr H H' E := by
  unfold Prog.cpr Prog.pr Prog.leaves
  rw [← Prog.sum_expect]
  simp only [expect_const_zero]
  congr 1
  funext c
  rw [compressed_view, real, expect_eq_sum_div_card]; rfl
theorem nodes_zero : P.nodes (fun _ _ => 0) = 0 := by
  simpa [Prog.nodes] using Prog.sum_mul (f := fun _ _ => 0) (g := fun _ => 0) 0 P .start
theorem k4b (start : ¬ Bad default fun _ => none) (depth : P.Depth D) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ s ∈ range D, √(P.leak H' Bad s) + √(P.eta H' Bad) := by
  have := parts H' Bad (grp D) (Lies Bad fun c k _ => k < c.rounds) (lowPot H' 0) (fun γ c => by cases γ <;> simp [lowPot])
    (fun γ c o => γ.elim (gain H' Bad c o) fun s => if o.IsRound ∧ c.rounds = s then c.leak H' Bad o else 0)
    (fun γ c o => by cases γ; exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl])
    (fun c o q _ => by
      have t := stays_node H' c o (dn := fun c k => k < c.rounds) fun k e h => h.trans_le (by cases o <;> simp [Cfg.next])
      by_cases r : o.IsRound
      exacts [keeps_round H' Bad c o r t (q r) (fun _ => lt_irrefl _) fun e _ => by
          cases o <;> first | exact Nat.lt_succ_self _ | exact r.elim,
        keeps_other H' Bad c o r t D (fun _ => le_rfl) fun _ => ite_nonneg (leak_nonneg ..) le_rfl]) start P depth
  rw [grp, sum_insertNone, add_comm] at this
  simp only [lowPot, Option.elim, Pi.zero_apply, zero_mul, zero_add] at this
  exact this
/-- S5: a bound for single inputs is enough, at any depth and width. -/
theorem k4_single (start : ¬ Bad default fun _ => none) {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k)
    (one : ∀ l, ∀ k < T, ∀ x χ, Lk (Bad l) (block {x} χ) (fun Γ => ¬ Bad l Γ ∧ entries Γ ≤ k) √(a k)) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ k ∈ range T, √(a k) + √(P.eta H' Bad) := by
  have := parts H' Bad (grp T) (Lies Bad fun _ k j => k < j) (lowPot H' a)
    (fun γ c => by cases γ; exacts [le_rfl, mul_nonneg (a0 _) (wt_nonneg _ _)])
    (fun γ c o => γ.elim (gain H' Bad c o) 0) (fun γ c o => by cases γ; exacts [gain_nonneg .., le_rfl])
    (fun c o _ s => by
      by_cases r : o.IsRound
      · obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by cases o <;> first | exact ⟨_, rfl⟩ | exact r.elim
        exact keeps_seq H' Bad c inp s a0 (one _)
      · exact keeps_other H' Bad c o r (stays_cnt H' c o) T a0 fun _ => le_rfl) start P (P.all_true _)
  rw [grp, sum_insertNone, add_comm] at this
  simp only [lowPot, Option.elim, Pi.zero_apply, zero_add, nodes_zero, add_zero] at this
  refine this.trans (add_le_add (sum_le_sum fun k _ => Real.sqrt_le_sqrt (mul_le_of_le_one_right (a0 k) ?_)) le_rfl)
  rw [wt_eq]
  refine (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2).trans ?_
  rw [nm_sq, Fintype.sum_prod_type]
  refine amp_total (ψ := fun H => (Cfg.start : Cfg X Y M C n T).ψ H H') fun H => ?_
  rw [sum_eq_single (0, default, 0) (fun w _ ne => by simp [Cfg.start, ne]) (by simp)]
  simp [Cfg.start]
theorem k4c (start : ¬ Bad default fun _ => none) (δ : ℕ → ℝ) (δ0 : ∀ s, 0 ≤ δ s)
    (flip : ∀ s l Γ x, Γ x = none → entries Γ < s → s ≤ T → Thin (Flips (Bad l) Γ x) (δ s)) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ s ∈ Icc 1 T, √(6 * δ s) + √(P.eta H' Bad) := by
  have := k4_single P H' Bad start (a := fun k => 6 * δ (k + 1)) (fun k => by have := δ0 (k + 1); positivity)
    fun l k hk x χ => lk_off (Real.sqrt_nonneg _) fun Γ₀ v hv => by
      by_cases z : v = 0
      · rw [z, mulVec_zero, show cut (Bad l) 0 = 0 from funext fun _ => ite_self _, nm_zero, mul_zero]
      obtain ⟨Γ₁, ne⟩ := Function.ne_iff.1 z
      have := few_cells χ (A := {x}) (R := {x}) (E := Bad l) (Γ₀ := Γ₀) Subset.rfl (δ0 (k + 1))
        (fun Γ Γ' a b e => (show Γ = Γ' from funext fun y => by
          by_cases k : y ∈ ({x} : Finset X)
          exacts [e y k, (a y k).trans (b y k).symm]) ▸ id) (fun y hy Γ o => by
          obtain rfl := mem_singleton.1 hy
          have e : ∀ u, Function.update Γ y u = Function.update (Function.update Γ₁ y none) y u := fun u => funext fun x => by
            by_cases k : x = y
            · simp [k]
            · simp only [Function.update_of_ne k]
              exact (o x (by simpa using k)).trans ((hv Γ₁ ne).2 x (by simpa using k)).symm
          have := flip (k + 1) l (Function.update Γ₁ y none) y (by simp)
            (Nat.lt_succ_of_le (le_trans (card_le_card fun x => by
              by_cases k : x = y <;> simp [k]) (hv Γ₁ ne).1.2)) hk
          unfold Flips at this ⊢
          simpa only [e] using this) v fun Γ ne => ⟨(hv Γ ne).1.1, (hv Γ ne).2⟩
      rw [card_singleton, Nat.cast_one, one_pow, mul_one] at this
      exact this
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simpa only [add_comm 1, Nat.add_sub_cancel] using this
omit [Inhabited M] [Inhabited C] in
theorem leak_le {c : Cfg X Y M C n T} (small : c.Small) {s : ℝ} (s0 : 0 ≤ s) (inp : M → Fin n → Option X)
    (blk : ∀ A χ, Lk (Bad c.lab) (block A χ) (fun Γ => ¬ Bad c.lab Γ ∧ Room T A Γ) √(#A * s)) :
    c.leak H' Bad (.round inp) ≤ s * 𝔼 H, ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0 := by
  have f : wt (fun b => Bad c.lab b.2) (c.cstep H' (.round inp) false (cut (fun b => ¬ Bad c.lab b.2) (c.camp H'))) = 0 := by
    rw [cstep_refused, wt_eq, show cut (fun b : CSt X Y M n T => Bad c.lab b.2) _ = 0 from funext fun b =>
      by_contra fun ne => (on_cut (on_cut (cut_on (fun b : CSt X Y M n T => ¬ Bad c.lab b.2) _)) b ne).elim fun a b => b.2 a,
      nm_zero, zero_pow two_ne_zero]
  rw [Cfg.leak, Fintype.sum_bool, f, add_zero, cstep_round, wt_eq, ← post_cut, post_nm, wt_fst (Fits inp)]
  have h := hat_sq (fun k m _ => if k + wid (inp m) ≤ T then (wid (inp m) : ℝ) else 0) (c.camp H')
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun b : CSt X Y M n T => _ * ‖c.camp H' b‖ ^ 2)] at h
  simp only [← mul_sum] at h
  have e : 𝔼 H, ∑ w, (if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0)
      = ∑ w : St Y M n T, (if w.1 + wid (inp w.2.1) ≤ T then (wid (inp w.2.1) : ℝ) else 0) * ∑ Γ, ‖c.camp H' (w, Γ)‖ ^ 2 := by
    rw [expect_eq_sum_div_card, sum_comm, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [show ∑ Γ, ‖c.camp H' (w, Γ)‖ ^ 2 = _ from amp_view (c.ψ · H') w]
    by_cases k : Fits inp w
    · rw [if_pos (show w.1 + wid (inp w.2.1) ≤ T from k)]; simp [k, ← mul_sum, mul_div_assoc]
    · rw [if_neg (show ¬ w.1 + wid (inp w.2.1) ≤ T from k)]; simp [k]
  rw [e, ← h, mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases k : Fits inp w
  swap
  · rw [if_neg k, if_neg (show ¬ w.1 + wid (inp w.2.1) ≤ T from k), zero_mul, mul_zero]
  rw [if_pos k, if_pos (show w.1 + wid (inp w.2.1) ≤ T from k), ← nm_sq,
    show hat (cut (fun b => ¬ Bad c.lab b.2) (c.camp H')) = _ from lift_cut _ (¬ Bad c.lab ·) _]
  have a := ask_le c inp w.2.1
  refine (nm_sq_le (by positivity) (blk (c.ask inp w.2.1) (chars inp w) (cut (¬ Bad c.lab ·) fun Γ => hat (c.camp H') (w, Γ))
    (on_cut fun Γ ne => (onResp_ne ne).elim fun η z => ?_))).trans ?_
  · refine le_trans (add_le_add (le_trans (card_le_card fun x => ?_) (small H' _ z)) a) k
    simp only [mem_filter, mem_univ, true_and]; exact And.right
  · rw [← mul_assoc, mul_comm s]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast a) s0) (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2)
      (sq_nonneg _) (by positivity)
theorem k4d {ι : Type} [Fintype ι] {h : ℕ} (comp : X → ι) (cls : X → Fin h) (B : C → ι → DB X Y → Prop)
    (union : ∀ l Γ, Bad l Γ ↔ ∃ i, B l i Γ) (reads : ∀ l i, Reads (B l i) (comp · = i))
    (a : ι → Fin h → ℝ) (a0 : ∀ i j, 0 ≤ a i j) {s : ℝ} (s0 : 0 ≤ s) (le : ∀ i, ∑ j, a i j ≤ s)
    (blk : ∀ l i j (A : Finset X) χ, (∀ x ∈ A, comp x = i ∧ cls x = j) →
      Lk (B l i) (block A χ) (fun Γ => ¬ B l i Γ ∧ Room T A Γ) √(#A * a i j))
    (start : ¬ Bad default fun _ => none) (depth : P.Depth D) :
    ∑ s ∈ range D, √(P.leak H' Bad s) ≤ √(D * T * s) ∧
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ √(min D T * T * s) + √(P.eta H' Bad) := by
  have all : ∀ l A χ, Lk (Bad l) (block A χ) (fun Γ => ¬ Bad l Γ ∧ Room T A Γ) √(#A * s) := fun l A χ => by
    rw [show Bad l = fun Γ => ∃ i, B l i Γ from funext fun Γ => propext (union l Γ)]
    exact classes χ comp cls (B l) (reads l) a a0 s0 le (blk l)
  have sum : ∑ r ∈ range D, P.leak H' Bad r ≤ T * s := by
    have := Prog.sum_le (q := fun _ _ => True) (g := fun _ => ∑ r ∈ range D, 0) (g' := fun _ => s * 𝔼 _ : X → Y, 0)
      (f := fun c o => ∑ r ∈ range D, if o.IsRound ∧ c.rounds = r then c.leak H' Bad o else 0)
      (f' := fun (c : Cfg X Y M C n T) (o : Op X Y M C n T) => s * 𝔼 H : X → Y, match o with
        | .round inp => ∑ w : St Y M n T, if Fits inp w then (wid (inp w.2.1) : ℝ) * ‖c.ψ H H' w‖ ^ 2 else 0
        | _ => 0) Cfg.Small (fun _ => 0) (fun c o e _ h => h.next o e) (fun _ _ => by simp) (fun c o _ h => by
          simp only [sum_const_zero, add_zero]
          cases o
          case round inp =>
            refine le_trans ?_ (leak_le H' Bad h s0 inp (all _))
            simp only [Op.IsRound, true_and, sum_ite_eq]
            split_ifs
            exacts [le_rfl, leak_nonneg ..]
          all_goals simp [Op.IsRound]) P _ (P.all_true _) small_start
    rw [Prog.sum_sum, Prog.sum_mul, Prog.sum_expect, add_zero, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (expect_le univ_nonempty fun H _ => P.budget H H') s0)
  have first : ∑ r ∈ range D, √(P.leak H' Bad r) ≤ √(D * T * s) := by
    refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [card_range, mul_assoc, sum_congr rfl fun r _ => Real.sq_sqrt (show 0 ≤ P.leak H' Bad r from
      Prog.sum_nonneg (fun c o => ite_nonneg (leak_nonneg ..) le_rfl) (fun _ => le_rfl) _ _)]
    exact mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg _)
  refine ⟨first, ?_⟩
  rcases le_total D T with k | k
  · rw [min_eq_left k]; exact (k4b P H' Bad start depth).trans (add_le_add first le_rfl)
  · rw [min_eq_right k, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have := k4_single P H' Bad start (a := fun _ => s) (fun _ => s0) fun l k hk x χ => by
      have := (all l {x} χ).mono (P := Bad l) (Q := fun Γ => ¬ Bad l Γ ∧ entries Γ ≤ k) (fun _ _ _ _ a => a) fun Γ a =>
        ⟨a.1, le_trans (add_le_add (le_trans (card_le_card fun x => by
          simp only [mem_filter, mem_univ, true_and]; exact And.right) a.2) (card_singleton x).le) hk⟩
      simpa using this
    simpa using this
theorem sum_sqrt_le : ∀ T : ℕ, ∑ k ∈ range T, √(k : ℝ) ≤ 2 / 3 * √T ^ 3
  | 0 => by simp
  | T + 1 => by
    rw [sum_range_succ]
    have a := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)
    have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (T + 1))
    have c : √(T : ℝ) ≤ √((T + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by simp)
    have d := Real.sqrt_nonneg (T : ℝ)
    have := sum_sqrt_le T
    push_cast at *
    generalize √(T : ℝ) = x at *
    generalize √((T : ℝ) + 1) = y at *
    have e : x = x * (y ^ 2 - x ^ 2) := by rw [a, b]; ring
    nlinarith [mul_nonneg (sq_nonneg (y - x)) (show 0 ≤ 2 * y + x by linarith)]
omit [Inhabited M] [Inhabited C] in
theorem collide_flip {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop) {s : ℕ}
    {Γ : DB X Y} {x : X} (hx : Γ x = none) (lt : entries Γ < s) : Thin (Flips (Collide dig R) Γ x) ((s - 1 : ℕ) * p) := by
  have sub : univ.filter (Flips (Collide dig R) Γ x) ⊆ (univ.filter fun x' => Γ x' ≠ none).biUnion
      fun x' => univ.filter fun y => dig y = dig ((Γ x').getD 0) := fun y hy => by
    have hy := (mem_filter.1 hy).2
    rw [Flips, show Function.update Γ x none = Γ from hx ▸ Function.update_eq_self x Γ] at hy
    by_contra k
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and] at k
    refine hy ⟨fun ⟨a, b, u, v, ne, r, ha, hb, e⟩ => ?_, fun ⟨a, b, u, v, ne, r, ha, hb, e⟩ => ⟨a, b, u, v, ne, r, ?_, ?_, e⟩⟩
    · by_cases ax : a = x
      · subst ax
        rw [Function.update_of_ne ne.symm] at hb
        exact (k b (by simp [hb]) (by simp_all)).elim
      rw [Function.update_of_ne ax] at ha
      by_cases bx : b = x
      · subst bx
        exact (k a (by simp [ha]) (by simp_all)).elim
      · exact ⟨a, b, u, v, ne, r, ha, by rwa [Function.update_of_ne bx] at hb, e⟩
    · rwa [Function.update_of_ne fun e => by simp [e, hx] at ha]
    · rwa [Function.update_of_ne fun e => by simp [e, hx] at hb]
  have a := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at a
  refine a.trans ((sum_le_card_nsmul _ _ (p * Fintype.card Y) fun x' _ => by
    have := flat (dig ((Γ x').getD 0)); unfold Thin at this; convert this).trans ?_)
  rw [nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt lt) (by positivity)
theorem collision_bound {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop) (depth : P.Depth D) :
    P.cpr H' (fun _ _ => Collide dig R) ≤ min (12 * D * T ^ 2 * p) (8 / 3 * T ^ 3 * p) := by
  have st : ¬ Collide dig R fun _ : X => (none : Option Y) := fun ⟨_, _, _, _, _, _, k, _⟩ => nomatch k
  have e0 : P.eta H' (fun _ => Collide dig R) = 0 := by
    rw [← nodes_zero P, Prog.eta]; congr 1; funext c o
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun k => k.2.elim fun _ a => k.1 a.2
  have c0 : 0 ≤ P.cpr H' fun _ _ => Collide dig R :=
    Prog.sum_nonneg (fun _ _ => le_rfl) (fun c => by rw [wt_camp]; exact wt_nonneg _ _) _ _
  refine le_min ?_ ?_
  · have := (k4d P H' (fun _ => Collide dig R) (ι := Unit) (h := 1) (fun _ => ()) (fun _ => 0) (fun _ _ => Collide dig R)
      (fun _ _ => by simp) (fun _ _ Γ Γ' k => (funext fun x => k x rfl : Γ = Γ') ▸ id) (fun _ _ => 12 * T * p)
      (fun _ _ => by positivity) (s := 12 * T * p) (by positivity) (fun _ => by simp)
      (fun _ _ _ A χ _ => collisions χ flat p0 R T) st depth).2
    rw [e0, Real.sqrt_zero, add_zero, Real.sqrt_le_sqrt_iff (by positivity)] at this
    refine this.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).2 (min_le_left D T)) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring))
  · have := k4c P H' (fun _ => Collide dig R) st (fun s => (s - 1 : ℕ) * p) (fun _ => by positivity) fun s _ Γ x hx lt _ =>
      collide_flip flat p0 R hx lt
    rw [e0, Real.sqrt_zero, add_zero, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at this
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_left_comm (6 : ℝ), Real.sqrt_mul (Nat.cast_nonneg _), ← sum_mul] at this
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (this.trans (mul_le_mul_of_nonneg_right (sum_sqrt_le T) (Real.sqrt_nonneg _))) 2
    rw [Real.sq_sqrt c0, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 3 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)] at this
    linarith
omit [Inhabited M] [Inhabited C] in
theorem k4e {W : Type} [Fintype W] (ψ : (X → Y) → W → ℂ) (log : W → Finset (X × Y)) {l : ℕ} (size : ∀ w, #(log w) ≤ l)
    (logged : ∀ H w, ψ H w ≠ 0 → ∀ q ∈ log w, H q.1 = q.2) (E : W → Prop) :
    compressed ψ (fun w Γ => E w ∧ ∃ q ∈ log w, Γ q.1 ≠ some q.2)
      ≤ 2 * l / Fintype.card Y * compressed ψ fun w _ => E w := by
  refine le_trans (sum_le_sum fun w _ => ?_) (mul_sum ..).ge
  by_cases e : E w
  swap
  · simp [e]
  have k0 : (0 : ℝ) ≤ 2 / Fintype.card Y := by positivity
  have lk : Lk (fun Γ : DB X Y => ∃ q ∈ log w, Γ q.1 ≠ some q.2) (bat univ fun _ => swap)
      (fun Γ => ∀ q ∈ log w, Γ q.1 = some q.2) √(∑ _q ∈ log w, 2 / (Fintype.card Y : ℝ)) :=
    Lk.union (log w) (Pi := fun q Γ => Γ q.1 ≠ some q.2) (fun _ _ => k0) (fun _ _ _ _ k => k) fun q hq =>
      (lk_bat_one (fun _ _ => swap_con) (mem_univ q.1) (Real.sqrt_nonneg _) (swap_keep q.2)).mono
        (fun _ _ _ _ k => k) fun _ k => k q hq
  have b := nm_sq_le (sum_nonneg fun _ _ => k0) (lk (emb fun H => ψ H w) fun Γ k q hq => by
    obtain ⟨H, rfl, z⟩ := emb_ne k
    exact congrArg some (logged H w z q hq))
  rw [show (bat univ fun _ => swap : Matrix (DB X Y) (DB X Y) ℂ) = tens fun _ => swap by simp [bat], ← amp_eq,
    ← nm_swap (emb _), ← amp_eq, cut_sq, nm_sq, sum_const, nsmul_eq_mul] at b
  simp only [e, true_and, if_true]
  refine (le_of_eq (by convert rfl)).trans (b.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [mul_comm 2, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size w) k0
omit [Inhabited M] [Inhabited C] in
/-- K4e for calls that read part of a cell: call i finds the value at x i in a set of density q i. -/
theorem k4e_part {W ι : Type} [Fintype W] (ψ : (X → Y) → W → ℂ) (log : W → Finset ι) (x : ι → X) (J : ι → Y → Prop) (q : ι → ℝ)
    (thin : ∀ i, Thin (J i) (q i)) {b : ℝ} (size : ∀ w, ∑ i ∈ log w, q i ≤ b)
    (logged : ∀ H w, ψ H w ≠ 0 → ∀ i ∈ log w, J i (H (x i))) (E : W → Prop) :
    compressed ψ (fun w Γ => E w ∧ ∃ i ∈ log w, ¬ In (J i) (Γ (x i))) ≤ 2 * b * compressed ψ fun w _ => E w := by
  refine le_trans (sum_le_sum fun w _ => ?_) (mul_sum ..).ge
  by_cases e : E w
  swap
  · simp [e]
  have k0 : ∀ i, (0 : ℝ) ≤ 2 * q i := fun i => by have := (thin i).nonneg; positivity
  have lk : Lk (fun Γ : DB X Y => ∃ i ∈ log w, ¬ In (J i) (Γ (x i))) (bat univ fun _ => swap)
      (fun Γ => ∀ i ∈ log w, In (J i) (Γ (x i))) √(∑ i ∈ log w, 2 * q i) :=
    Lk.union (log w) (Pi := fun i Γ => ¬ In (J i) (Γ (x i))) (fun i _ => k0 i) (fun _ _ _ _ k => k) fun i hi =>
      (lk_bat_one (fun _ _ => swap_con) (mem_univ (x i)) (Real.sqrt_nonneg _)
        (swap_adj (Y := Y) ▸ (swap_enter (thin i)).adj (Real.sqrt_nonneg _))).mono (fun _ _ _ _ k => k) fun _ k => k i hi
  have c := nm_sq_le (sum_nonneg fun i _ => k0 i) (lk (emb fun H => ψ H w) fun Γ k i hi => by
    obtain ⟨H, rfl, z⟩ := emb_ne k
    exact ⟨_, rfl, logged H w z i hi⟩)
  rw [show (bat univ fun _ => swap : Matrix (DB X Y) (DB X Y) ℂ) = tens fun _ => swap by simp [bat], ← amp_eq,
    ← nm_swap (emb _), ← amp_eq, cut_sq, nm_sq, ← mul_sum] at c
  simp only [e, true_and, if_true]
  exact (le_of_eq (by convert rfl)).trans (c.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (size w) zero_le_two) (sum_nonneg fun _ _ => sq_nonneg _)))

end OracleKit
