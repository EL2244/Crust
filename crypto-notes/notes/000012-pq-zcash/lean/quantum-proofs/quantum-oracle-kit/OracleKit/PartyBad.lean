import OracleKit.PartyDefs
import OracleKit.Budgets
import OracleKit.Hiding
/-! S4 with K4c for the attacker and K4d for the challenger. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

theorem Prog.All.inv {q : Cfg X Y M C n T → Op X Y M C n T → Prop} {R : Cfg X Y M C n T → Prop}
    (keep : ∀ c o e, q c o → R c → R (c.next o e)) :
    ∀ {P : Prog X Y M C n T} {c}, P.All q c → R c → P.All (fun c o => q c o ∧ R c) c
  | .stop, _, _, _ => trivial
  | .step _ _, _, a, r => ⟨⟨a.1, r⟩, fun e => Prog.All.inv keep (a.2 e) (keep _ _ e a.1 r)⟩

variable (H' : X → Y) (Bad : C → DB X Y → Prop) (c : Cfg X Y M C n T) (o : Op X Y M C n T)
theorem kraus_adds {O : X → Y} {e : o.Out} {v : St Y M n T → ℂ} {k d : ℕ} (h : On (fun w => k ≤ w.1) v)
    (hd : ∀ m, d ≤ o.adds e m) : On (fun w => k + d ≤ w.1) (o.kraus O H' e v) := by
  intro w z
  have a := hd w.2.1
  have b := kraus_cnt O H' o e h w z
  cases o with
  | round inp =>
    cases e
    · simp only [Op.adds] at a; omega
    · have := query_on (p := fun j _ => k ≤ j) h w z
      simp only [Op.adds] at a; omega
  | _ => simp only [Op.adds] at a; omega
theorem cstep_adds (e : o.Out) {v : CSt X Y M n T → ℂ} {k d : ℕ} (h : On (fun b => k ≤ b.1.1) v) (hd : ∀ m, d ≤ o.adds e m) :
    On (fun b => k + d ≤ b.1.1) (c.cstep H' o e v) :=
  on_allS (P := fun w => k + d ≤ w.1) fun b ne => kraus_adds H' o (v := fun w => allS v (w, b.2))
    (fun w a => on_allS (P := fun w => k ≤ w.1) h (w, b.2) a) hd b.1 ne
theorem low_stays {A : CSt X Y M n T → Prop} {A' : o.Out → CSt X Y M n T → Prop}
    (t : ∀ e v, On (¬ A ·) v → On (¬ A' e ·) (c.cstep H' o e v)) :
    ∑ e, wt (A' e) ((c.next o e).camp H') ≤ wt A (c.camp H') := by
  simp only [wt_eq, camp_next]
  refine le_trans (sum_le_sum fun e _ => pow_le_pow_left₀ (nm_nonneg _) ?_ 2) (cstep_iso c H' o _).le
  conv_lhs => rw [← cut_split A (c.camp H'), cstep_add, cut_add]
  rw [show cut (A' e) (c.cstep H' o e (cut (¬ A ·) (c.camp H'))) = 0 from funext fun b => by_contra fun ne =>
    (on_cut (t e _ (cut_on _ _)) b ne).elim fun a b => b a, add_zero]
  exact cut_le _ _
theorem Keeps.pot {ι : Type} {I : Finset ι} {L Φ Φ' cost} (k : Keeps H' Bad I L Φ cost c o) (z : ∀ γ c, Φ γ c = 0)
    (h : ∀ γ, ∑ e, Φ' γ (c.next o e) ≤ Φ' γ c) : Keeps H' Bad I L Φ' cost c o := by
  obtain ⟨V, y, a, b⟩ := k
  refine ⟨V, y, a, fun γ m v hv => ⟨(b γ m v hv).1, ?_⟩⟩
  have := (b γ m v hv).2
  simp only [z, sum_const_zero] at this
  linarith [h γ]
omit [AddCommGroup Y] [Fintype M] in
theorem camp_ne {b} (h : c.camp H' b ≠ 0) : ∃ H, c.ψ H H' b.1 ≠ 0 := by_contra fun n => h (by
  push Not at n
  simp [Cfg.camp, amp, n])

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T)
theorem counted_inputs {who : Cfg X Y M C n T → Prop} {cnt : Cfg X Y M C n T → ℕ} {t l : ℕ} (h : P.Counts who cnt t l)
    (H : X → Y) : P.asked (¬ who ·) H H' ≤ l := by
  have := Prog.sum_le (f := fun (c : Cfg X Y M C n T) (o : Op X Y M C n T) => match o with
    | .round inp => if ¬ who c then ∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0 else 0
    | _ => 0) (f' := fun _ _ => 0) (g := fun _ => 0) (g' := fun _ => 0) (fun c => ∀ w, c.ψ H H' w ≠ 0 → cnt c ≤ l)
    (fun c => ((l : ℝ) - cnt c) * nm (c.ψ H H') ^ 2) (fun _ _ e q _ w z => (q e H H' w z).2.1)
    (fun c r => by
      by_cases z : c.ψ H H' = 0
      · simp [z, nm_zero]
      · obtain ⟨w, z⟩ := Function.ne_iff.1 z
        rw [zero_add]; exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast r w z)) (sq_nonneg _))
    (fun c o q _ => ?_) P .start h.2 fun _ _ => h.1 ▸ Nat.zero_le _
  · rw [show P.sum (fun _ _ => 0) (fun _ => 0) .start = 0 from nodes_zero P, h.1, show nm ((Cfg.start : Cfg X Y M C n T).ψ H H') ^ 2 = 1 from (Prog.stop.mass_from H H' _).symm.trans
      (by simpa [Prog.pr, Prog.leaves, wt, nm_sq] using (Prog.stop : Prog X Y M C n T).pr_true H H')] at this
    simp only [zero_add, Nat.cast_zero, sub_zero, mul_one] at this
    exact le_trans (Prog.sum_mono (fun c o => by by_cases m : who c <;> cases o <;> simp [m]) (fun _ => le_rfl) _ _) this
  have iso : ∑ e, nm ((c.next o e).ψ H H') ^ 2 = nm (c.ψ H H') ^ 2 := kraus_iso _ _ o _
  have each : ∀ e m, ((l : ℝ) - cnt (c.next o e)) * nm ((c.next o e).ψ H H') ^ 2
      = (l - cnt c - (if who c then 0 else o.adds e m : ℕ)) * nm ((c.next o e).ψ H H') ^ 2 := fun e m => by
    by_cases z : (c.next o e).ψ H H' = 0
    · simp [z, nm_zero]
    · obtain ⟨w, z⟩ := Function.ne_iff.1 z
      rw [(q e H H' w z).1 m]; push_cast; ring
  simp only [fun e => each e default]
  cases o with
  | round inp =>
    by_cases m : who c
    · simp only [m, if_true, Nat.cast_zero, sub_zero, ← mul_sum, iso, not_true, if_false, le_refl]
    have := query_sq (merge c.rel H' H) inp (fun _ => 1) (fun _ _ _ _ => rfl) (c.ψ H H')
    simp only [one_mul, dite_eq_ite, ← nm_sq] at this
    have e : (∑ w, if Fits inp w then wid (inp w.2.1) * ‖c.ψ H H' w‖ ^ 2 else 0)
        = wid (inp default) * nm ((c.next (.round inp) true).ψ H H') ^ 2 := by
      by_cases z : (c.next (.round inp) true).ψ H H' = 0
      · rw [show query _ inp _ = 0 from z, nm_zero, zero_pow two_ne_zero] at this
        rw [z, nm_zero, zero_pow two_ne_zero, mul_zero]
        refine sum_eq_zero fun w _ => ?_
        have := (sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> positivity).1 this.symm w (mem_univ w)
        split_ifs at this ⊢ <;> simp [this]
      obtain ⟨w, z⟩ := Function.ne_iff.1 z
      have k1 : ∀ a, cnt (c.next (.round inp) true) = cnt c + wid (inp a) := fun a => by
        simpa [m, Op.adds] using (q true H H' w z).1 a
      rw [show nm ((c.next (.round inp) true).ψ H H') ^ 2 = _ from this, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [show wid (inp w.2.1) = wid (inp default) by have := k1 w.2.1; have := k1 default; omega]
      split_ifs <;> simp
    rw [Fintype.sum_bool] at iso ⊢
    simp only [m, not_false_iff, if_true, if_false, e, Op.adds, ← iso]
    push_cast; linarith
  | _ => simp only [Op.adds, ite_self, Nat.cast_zero, sub_zero, ← mul_sum, iso, le_refl]

theorem k4_mixed (mine : Cfg X Y M C n T → Prop) {cnt rC : Cfg X Y M C n T → ℕ} {TA DC l : ℕ} {s : ℝ}
    (counts : P.Counts mine cnt TA l) (numC : P.Numbers (¬ mine ·) rC DC) (δ : ℕ → ℝ) (δ0 : ∀ k, 0 ≤ δ k)
    (flip : ∀ k a Γ x, Γ x = none → entries Γ < k + l → k ≤ TA → Thin (Flips (Bad a) Γ x) (δ k)) (s0 : 0 ≤ s)
    (blk : ∀ a A χ, Lk (Bad a) (block A χ) (fun Γ => ¬ Bad a Γ ∧ Room T A Γ) √(#A * s))
    (start : ¬ Bad default fun _ => none) :
    √(P.cpr H' fun a _ Γ => Bad a Γ) ≤ ∑ k ∈ Icc 1 TA, √(6 * δ k) + √(DC * l * s) + √(P.eta H' Bad) := by
  let dn : Cfg X Y M C n T → ℕ → ℕ → Prop := fun c k j => c.camp H' ≠ 0 → if k < TA then k + cnt c < j else k < TA + rC c
  let Φ : Option ℕ → Cfg X Y M C n T → ℝ := fun γ c => γ.elim 0 fun k =>
    if k < TA then 6 * δ (k + 1) * wt (fun b => (b.1.1 : ℕ) ≤ k + cnt c) (c.camp H') else 0
  have a0 : ∀ k, 0 ≤ 6 * δ k := fun k => by have := δ0 k; positivity
  have all := Prog.All.inv (R := fun c => ∀ H w, c.ψ H H' w ≠ 0 → cnt c ≤ l ∧ cnt c ≤ w.1 ∧ w.1 ≤ cnt c + TA)
    (fun c o e q r H w z => ⟨(q.1 e H H' w z).2.1, by
      have := kraus_adds H' o (d := cnt (c.next o e) - cnt c) (fun w z => (r H w z).2.1)
        (fun m => by have := (q.1 e H H' w z).1 m; split_ifs at this <;> omega) w z
      have := (q.1 e H H' w z).1 default
      omega, (q.1 e H H' w z).2.2⟩) (Prog.All.and counts.2 numC) fun H w z => by
        obtain rfl : w = (0, default, 0) := by_contra fun k => z (if_neg k)
        simp [counts.1]
  have := parts H' Bad (grp (TA + DC)) (Lies Bad dn) Φ
    (fun γ c => by cases γ; exacts [le_rfl, ite_nonneg (mul_nonneg (a0 _) (wt_nonneg _ _)) le_rfl])
    (fun γ c o => γ.elim (gain H' Bad c o) fun k => if o.IsRound ∧ (if mine c then TA + DC else TA + rC c) = k
      then c.leak H' Bad o else 0)
    (fun γ c o => by cases γ; exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl])
    (fun c o q sm => ?_) start P all
  · rw [grp, sum_insertNone, add_comm, sum_range_add] at this
    simp only [Φ, Option.elim, zero_add] at this
    refine this.trans (add_le_add (add_le_add ?_ (le_trans (sum_le_sum fun k hk => le_of_eq ?_)
      (party_le P H' Bad s0 blk (¬ mine ·) rC DC (expect_le univ_nonempty fun H _ => counted_inputs H' P counts H)))) le_rfl)
    · rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine sum_le_sum fun k hk => Real.sqrt_le_sqrt ?_
      have lt := mem_range.1 hk
      rw [if_pos lt, add_comm 1, show (P.nodes fun c o => if o.IsRound ∧ (if mine c then TA + DC else TA + rC c) = k
        then c.leak H' Bad o else 0) = 0 from (congrArg P.nodes (funext₂ fun c o => if_neg fun a => by
          have := a.2; split_ifs at this <;> omega)).trans (nodes_zero P), add_zero]
      refine mul_le_of_le_one_right (a0 _) ?_
      rw [wt_eq]
      refine (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2).trans ?_
      rw [nm_sq, Fintype.sum_prod_type]
      refine amp_total (ψ := fun H => (Cfg.start : Cfg X Y M C n T).ψ H H') fun H => ?_
      rw [sum_eq_single (0, default, 0) (fun w _ ne => by simp [Cfg.start, ne]) (by simp)]
      simp [Cfg.start]
    · have := mem_range.1 hk
      rw [if_neg (by omega), zero_add]
      congr 2
      funext c o
      refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
      by_cases m : mine c <;> simp only [m, if_true, if_false, and_true, not_true, and_false, false_and, not_false_iff, iff_false, not_and]
      · intro _; omega
      · exact and_congr_right fun _ => by omega
  obtain ⟨⟨q', nC⟩, sup'⟩ := q
  have dead : ∀ γ (c : Cfg X Y M C n T), c.camp H' = 0 → Φ γ c = 0 := fun γ c z => by cases γ <;> simp [Φ, z, wt]
  by_cases live : c.camp H' = 0
  · have nz : ∀ e, (c.next o e).camp H' = 0 := fun e => by
      rw [camp_next, live]; simpa using cstep_add c H' o e 0 0
    refine ⟨fun _ => 0, fun _ _ => 0, fun e => by rw [nz]; funext b; simp [cut], fun γ _ v _ =>
      ⟨fun e _ z => absurd (by simp) z, ?_⟩⟩
    have : 0 ≤ γ.elim (gain H' Bad c o) fun k => if o.IsRound ∧ (if mine c then TA + DC else TA + rC c) = k
        then c.leak H' Bad o else 0 := by cases γ; exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl]
    simp only [dead _ _ (nz _), dead _ _ live, AddMonoidHom.zero_apply, add_zero, nm_zero]
    simpa using add_nonneg (sq_nonneg (nm v)) this
  have le : cnt c ≤ l := (Function.ne_iff.1 live).elim fun b ne => (camp_ne H' c ne).elim fun H z => (sup' H _ z).1
  have sup := fun H w z => (sup' H w z).2
  have q : ∀ e, (c.next o e).camp H' ≠ 0 → ∀ m, cnt (c.next o e) = cnt c + if mine c then 0 else o.adds e m := fun e ne =>
    (Function.ne_iff.1 ne).elim fun b ne => (camp_ne H' _ ne).elim fun H z => (q' e H H' _ z).1
  have up : ∀ k e v, (c.next o e).camp H' ≠ 0 → On (fun b : CSt X Y M n T => k + cnt c < b.1.1) v →
      On (fun b : CSt X Y M n T => k + cnt (c.next o e) < b.1.1) (c.cstep H' o e v) := fun k e v al hv b ne => by
    have := cstep_adds H' c o e (k := k + cnt c + 1) (d := cnt (c.next o e) - cnt c) hv
      (fun m => by have := q e al m; split_ifs at this <;> omega) b ne
    have := q e al default
    omega
  have t : Stays H' c o dn := fun k e v hv b ne al => by
    by_cases lt : k < TA
    · simp only [dn, lt, if_true] at hv ⊢; exact up k e v al (fun b z => hv b z live) b ne
    · simp only [dn, lt, if_false] at hv ⊢
      exact stays_node H' c o (dn := fun c k => k < TA + rC c) (fun k e h => by have := nC.1 e; omega) k e v
        (fun b z => hv b z live) b ne
  have dΦ : ∀ γ, ∑ e, Φ γ (c.next o e) ≤ Φ γ c := fun γ => by
    cases γ with
    | none => simp [Φ]
    | some k =>
      simp only [Φ, Option.elim]
      split_ifs
      · rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun e _ => ?_) (low_stays H' c o
          (A' := fun e b => (c.next o e).camp H' ≠ 0 ∧ (b.1.1 : ℕ) ≤ k + cnt (c.next o e)) fun e v hv b ne k' =>
            not_le.2 (up k e v k'.1 (fun b z => not_le.1 (hv b z)) b ne) k'.2)) (a0 _)
        by_cases z : (c.next o e).camp H' = 0
        exacts [by simp [z, wt], wt_mono (fun _ k => ⟨z, k⟩) _]
      · simp
  have z0 : ∀ γ (c : Cfg X Y M C n T), lowPot H' 0 γ c = 0 := fun γ c => by cases γ <;> simp [lowPot]
  by_cases r : o.IsRound
  swap
  · exact (keeps_other H' Bad c o r t _ (a := 0) (fun _ => le_rfl) fun _ => ite_nonneg (leak_nonneg ..) le_rfl).pot H' Bad c o z0 dΦ
  by_cases m : mine c
  swap
  · have a := nC.2 r m
    refine (keeps_round H' Bad c o r t ?_ (fun _ => ?_) fun e _ => ?_).pot H' Bad c o z0 dΦ
    all_goals simp only [dn, m, if_false, Nat.not_lt.2 (Nat.le_add_right TA _)]
    exacts [by omega, fun k => lt_irrefl _ (k live), fun _ => Nat.add_lt_add_left (a.2 e) _]
  obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by cases o <;> first | exact ⟨_, rfl⟩ | exact r.elim
  have same : ∀ e, (c.next (.round inp) e).camp H' ≠ 0 → cnt (c.next (.round inp) e) = cnt c := fun e al => by
    simpa [m] using q e al default
  let a : ℕ → ℝ := fun j => if j - cnt c < TA then 6 * δ (j - cnt c + 1) else 1
  have a1 : ∀ j, 0 ≤ a j := fun j => ite_nonneg (a0 _) zero_le_one
  obtain ⟨V, z, h1, h2⟩ := keeps_seq H' Bad c inp sm a1 fun j _ x χ => by
    simp only [a]
    split_ifs with lt
    · refine flip_one χ (δ0 _) fun Γ k => ?_
      have := flip (j - cnt c + 1) c.lab (Function.update Γ x none) x (by simp)
        (lt_of_le_of_lt (card_le_card (t := univ.filter fun y => Γ y ≠ none) fun y => by by_cases k : y = x <;> simp [k])
          (by change entries Γ < _; omega)) lt
      unfold Flips at this ⊢
      simpa only [Function.update_idem] using this
    · rw [Real.sqrt_one]; exact (block_con χ _).lk
  have g0 : gain H' Bad c (.round inp) = 0 := sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun k => nomatch k.2
  have zz : ∀ γ ∈ grp T, lowPot H' a γ c ≤ ∑ e, lowPot H' a γ (c.next (.round inp) e) → ∀ e, z e γ = 0 := fun γ hγ le e => by
    have := (h2 γ hγ 0 fun _ k => absurd rfl k).2
    simp only [map_zero, zero_add, nm_zero] at this
    have c0 : γ.elim (gain H' Bad c (.round inp)) (0 : ℕ → ℝ) = 0 := by cases γ; exacts [g0, rfl]
    have s : ∑ e, nm (z e γ) ^ 2 = 0 := le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s e (mem_univ e)
    rw [nm_sq] at this
    exact funext fun b => by simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this b (mem_univ b)
  have zn := zz none (by simp [grp]) (by simp [lowPot])
  have zo : ∀ j < T, j < cnt c ∨ cnt c + TA ≤ j → ∀ e, z e (some j) = 0 := fun j lt out => zz _ (by simpa [grp] using lt) (by
    simp only [lowPot, Option.elim, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (a1 j)
    rcases out with out | out
    · refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) (sum_nonneg fun _ _ => wt_nonneg _ _)
      split_ifs with k
      · rw [show c.camp H' b = 0 from by_contra fun ne => (camp_ne H' c ne).elim fun H z => by have := (sup H _ z).1; omega]; simp
      · rfl
    · simp only [wt_eq]
      rw [sum_congr rfl fun e _ => by rw [cut_of_on fun b ne => (camp_ne H' _ ne).elim fun H z =>
        (q' e H H' _ z).2.2.trans (same e (Function.ne_iff.2 ⟨b, ne⟩) ▸ out)]]
      simp only [camp_next]
      exact (pow_le_pow_left₀ (nm_nonneg _) (cut_le _ (c.camp H')) 2).trans_eq (cstep_iso c H' (.round inp) _).symm)
  have base : ∀ v : CSt X Y M n T → ℂ, On (fun b => Bad c.lab b.2) v → (∀ e, On (fun b : CSt X Y M n T => Bad c.lab b.2) (V e v)) ∧
      ∑ e : Bool, nm (V e v) ^ 2 ≤ nm v ^ 2 :=
    fun v hv => by
      have := h2 none (by simp [grp]) v fun b ne => ⟨hv b ne, nofun⟩
      simp only [zn, add_zero, lowPot, Option.elim, sum_const_zero, g0] at this
      exact ⟨fun e b ne => (this.1 e b ne).1, this.2⟩
  refine ⟨V, fun e γ => γ.elim 0 fun k => if k < TA ∧ k + cnt c < T then z e (some (k + cnt c)) else 0, fun e => ?_,
    fun γ hγ v hv => ?_⟩
  · rw [h1, grp, grp, sum_insertNone, sum_insertNone, zn]
    simp only [Option.elim]
    congr 2
    rw [← sum_filter, ← sum_subset (filter_subset (fun j => cnt c ≤ j ∧ j < cnt c + TA) _) fun j hj n =>
      zo j (mem_range.1 hj) (by simp only [mem_filter, hj, true_and] at n; omega) e]
    refine (sum_bij' (fun k _ => k + cnt c) (fun j _ => j - cnt c) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
      simp only [mem_filter, mem_range] <;> intros <;> omega
  have b := base v fun b ne => (hv b ne).1
  have c0 : 0 ≤ γ.elim (gain H' Bad c (.round inp)) fun k => if (Op.round inp : Op X Y M C n T).IsRound ∧
      (if mine c then TA + DC else TA + rC c) = k then c.leak H' Bad (.round inp) else 0 := by
    cases γ; exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl]
  have plain : (∀ e, On (Lies Bad dn (c.next (.round inp) e) γ) (V e v)) → (∀ e, On (Lies Bad dn (c.next (.round inp) e) γ) (V e v + 0)) ∧
      ∑ e, nm (V e v + 0) ^ 2 + ∑ e, Φ γ (c.next (.round inp) e) ≤ nm v ^ 2 + Φ γ c + _ := fun k =>
    ⟨by simpa using k, by simp only [add_zero]; exact (add_le_add b.2 (dΦ γ)).trans (le_add_of_nonneg_right c0)⟩
  cases γ with
  | none => exact plain fun e x ne => ⟨b.1 e x ne, nofun⟩
  | some k =>
    by_cases i : k < TA ∧ k + cnt c < T
    · simp only [Option.elim, if_pos i] at c0 ⊢
      have := h2 (some (k + cnt c)) (by simpa [grp] using i.2) v fun x ne =>
        ⟨(hv x ne).1, fun j e => by obtain rfl := Option.some.inj e; simpa [dn, i.1] using (hv x ne).2 k rfl live⟩
      refine ⟨fun e x ne => ⟨(this.1 e x ne).1, fun j e' => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj e'
        intro al
        simpa [i.1, same e al] using (this.1 e x ne).2 _ rfl
      · have := this.2
        simp only [lowPot, Option.elim, a, Nat.add_sub_cancel, i.1, if_true, Pi.zero_apply, add_zero] at this
        have sm : ∀ e, wt (fun b => (b.1.1 : ℕ) ≤ k + cnt (c.next (.round inp) e)) ((c.next (.round inp) e).camp H')
            = wt (fun b => (b.1.1 : ℕ) ≤ k + cnt c) ((c.next (.round inp) e).camp H') := fun e => by
          by_cases z : (c.next (.round inp) e).camp H' = 0
          exacts [by simp [z, wt], by rw [same e z]]
        simp only [Φ, Option.elim, i.1, if_true, sm]
        exact this.trans (le_add_of_nonneg_right c0)
    · simp only [Option.elim, if_neg i] at plain ⊢
      refine plain fun e x ne => ⟨b.1 e x ne, fun j e' => ?_⟩
      obtain rfl := Option.some.inj e'
      obtain ⟨x', ne'⟩ : ∃ x', v x' ≠ 0 := by_contra fun n => ne (by
        rw [show v = 0 from funext fun x => by_contra fun z => n ⟨x, z⟩, map_zero]; rfl)
      have := (hv x' ne').2 k rfl live
      have := x'.1.1.is_le
      have := nC.1 e
      intro _
      split_ifs at * <;> omega

/-- The first D rounds are the attacker's, and each later round has one input. -/
theorem two_parties {D l : ℕ} (depth : P.Depth (D + l)) (room : D * n + l ≤ T)
    (one : P.All (fun c o => ∀ inp, o = .round inp → D ≤ c.rounds → ∀ m, wid (inp m) = 1) .start) :
    P.Numbers (·.rounds < D) (·.rounds) D ∧ P.Numbers (¬ ·.rounds < D) (·.rounds - D) l ∧
    P.Counts (·.rounds < D) (·.rounds - D) (D * n) l := by
  have rd : ∀ (c : Cfg X Y M C n T) (o : Op X Y M C n T) e, (c.next o e).rounds = c.rounds + if o.IsRound then 1 else 0 :=
    fun c o e => by cases o <;> simp [Cfg.next, Op.IsRound]
  refine ⟨Prog.All.mono (fun c o _ => ⟨fun e => by dsimp only; rw [rd]; omega, fun r m => ⟨m, fun e => by dsimp only; rw [rd, if_pos r]; omega⟩⟩) depth,
    Prog.All.mono (fun c o d => ⟨fun e => by dsimp only; rw [rd]; omega, fun r m => ⟨by have := d r; dsimp only at m ⊢; omega, fun e => by
      dsimp only at m ⊢; rw [rd, if_pos r]; omega⟩⟩) depth, Nat.zero_sub _, ?_⟩
  let R : Cfg X Y M C n T → Prop := fun c => c.rounds ≤ D + l ∧
    ∀ H H' w, c.ψ H H' w ≠ 0 → w.1 ≤ min c.rounds D * n + (c.rounds - D)
  have wn : ∀ i : Fin n → Option X, wid i ≤ n := fun i => (card_le_univ _).trans_eq (Fintype.card_fin n)
  have key : ∀ (c : Cfg X Y M C n T) (o : Op X Y M C n T) e, (o.IsRound → c.rounds < D + l) ∧
      (∀ inp, o = .round inp → D ≤ c.rounds → ∀ m, wid (inp m) = 1) → R c → R (c.next o e) := fun c o e q r => by
    by_cases k : o.IsRound
    · obtain ⟨inp, rfl⟩ : ∃ inp, o = .round inp := by cases o <;> first | exact ⟨_, rfl⟩ | exact k.elim
      refine ⟨q.1 k, fun H H' w z => ?_⟩
      have b : w.1 ≤ min c.rounds D * n + (c.rounds - D) + wid (inp w.2.1) := by
        cases e
        · simp only [Cfg.next, Op.kraus] at z
          exact ((On.cut (r.2 H H') w z).1).trans (Nat.le_add_right _ _)
        · have := query_on (p := fun j _ => j ≤ min c.rounds D * n + (c.rounds - D)) (r.2 H H') w z
          omega
      change _ ≤ min (c.rounds + 1) D * n + (c.rounds + 1 - D)
      by_cases lt : c.rounds < D
      · rw [min_eq_left lt.le] at b
        rw [min_eq_left lt, add_mul]
        have := wn (inp w.2.1); omega
      · rw [min_eq_right (not_lt.1 lt), q.2 inp rfl (not_lt.1 lt)] at b
        rw [min_eq_right (by omega)]; omega
    · refine ⟨by rw [rd, if_neg k]; exact r.1, fun H H' w z => ?_⟩
      rw [rd, if_neg k, add_zero]
      cases o with
      | act V _ => obtain ⟨u, -, a⟩ := exists_ne_zero_of_sum_ne_zero z; exact r.2 H H' (w.1, u) (right_ne_zero_of_mul a)
      | round => exact (k trivial).elim
      | read => simp only [Cfg.next, Op.kraus] at z; exact (On.cut (r.2 H H') w z).1
      | coin => exact r.2 H H' w (right_ne_zero_of_mul z)
      | call a => simp only [Cfg.next, Op.kraus] at z; split_ifs at z; exacts [r.2 H H' w z, absurd rfl z]
      | _ => exact r.2 H H' w z
  refine Prog.All.mono (fun c o q e H H' w z => ?_) (Prog.All.inv key (Prog.All.and depth one) ⟨Nat.zero_le _, fun _ _ w z => by
    obtain rfl : w = (0, default, 0) := by_contra fun k => z (if_neg k)
    simp⟩)
  have r := key c o e q.1 q.2
  have b := r.2 H H' w z
  have := Nat.mul_le_mul_right n (min_le_right (c.next o e).rounds D)
  refine ⟨fun m => ?_, by have := r.1; dsimp only; omega, by dsimp only; omega⟩
  dsimp only
  rw [rd]
  cases o with
  | round inp =>
    have d := q.1.1 trivial
    rw [if_pos (show (Op.round inp : Op X Y M C n T).IsRound from trivial)]
    by_cases lt : c.rounds < D
    · rw [if_pos lt]; omega
    rw [if_neg lt]
    have w1 := q.1.2 inp rfl (not_lt.1 lt)
    cases e
    · simp only [Cfg.next, Op.kraus] at z
      have a := On.cut (q.2.2 H H') w z
      have := a.1
      rw [min_eq_right (not_lt.1 lt)] at this
      exact (a.2 (by rw [Fits, w1]; omega)).elim
    · simp only [Op.adds, w1]; omega
  | _ => simp [Op.IsRound, Op.adds]

theorem mixed_collisions {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop)
    (mine : Cfg X Y M C n T → Prop) {cnt rC : Cfg X Y M C n T → ℕ} {TA DC l : ℕ}
    (counts : P.Counts mine cnt TA l) (numC : P.Numbers (¬ mine ·) rC DC) :
    √(P.cpr H' fun _ _ => Collide dig R) ≤ TA * √(6 * ((TA + l) * p)) + √(DC * l * (12 * T * p)) := by
  have e0 : P.eta H' (fun _ => Collide dig R) = 0 := by
    rw [← nodes_zero P, Prog.eta]; congr 1; funext c o
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun k => k.2.elim fun _ a => k.1 a.2
  have := k4_mixed H' (fun _ => Collide dig R) P mine counts numC (fun _ => (TA + l) * p) (fun _ => by positivity)
    (fun k _ Γ x hx lt le => le_trans (collide_flip flat p0 R hx lt) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + l - 1 ≤ TA + l)) p0) (Nat.cast_nonneg _)))
    (by positivity) (fun _ A χ => collisions χ flat p0 R T) fun ⟨_, _, _, _, _, _, k, _⟩ => nomatch k
  simpa [e0] using this

end OracleKit
