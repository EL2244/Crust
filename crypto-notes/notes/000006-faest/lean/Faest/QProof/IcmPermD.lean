import Faest.QProof.IcmPermDefs
import Faest.QProof.IcmMuD
/-! Few slots share a block. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx
open Mu (psi add psi_nonneg psi_step psi_one_step)
open MuD hiding step run_le draws_fst out_draw out_draws
attribute [local irreducible] permStep lazyPerm

section
variable {ρ B : Rat} {m : Block → Nat} {β : Type}

theorem G_ge (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (r j s : Nat) :
    G ρ B m r (j + 1) + s * ((if j = 0 then 1 else ρ) * G ρ B m r j) ≤ G ρ B m (r + s) (j + 1) := by
  induction s with
  | zero => rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
  | succ s a =>
    have b := Rat.mul_le_mul_of_nonneg_left (G_mono (m := m) hρ hB (Nat.le_add_right r s) j) (coef hρ j)
    have e : G ρ B m (r + (s + 1)) (j + 1) =
      G ρ B m (r + s) (j + 1) + (if j = 0 then 1 else ρ) * G ρ B m (r + s) j := rfl
    rw [e]; push_cast; grind

theorem G_steps {p : Prog Sig.empty β} {L : β → List Block} (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (s : Nat)
    (hl : All (fun a => ((L a).length : Rat) ≤ s * B) p) (hv : ∀ v, p.expect (fun a => ind (v ∈ L a)) ≤ s * ρ) :
    ∀ r j, p.expect (fun a => G ρ B (add m (L a)) r j) ≤ G ρ B m (r + s) j
  | r, 0 => by simp only [G_zero, expect_const]; exact Rat.le_refl
  | 0, 1 => by
    have a := psi_one_step (m := m) hl
    have b := G_ge (m := m) hρ hB 0 0 s
    simp only [G, ite_true, Rat.one_mul] at b ⊢; exact Rat.le_trans a b
  | 0, j + 2 => by
    have a := psi_step (m := m) hv (j + 1)
    have b := G_ge (m := m) hρ hB 0 (j + 1) s
    simp only [G, Nat.succ_ne_zero, ite_false, ← Rat.mul_assoc] at b ⊢; exact Rat.le_trans a b
  | r + 1, j + 1 => by
    have a := G_steps hρ hB s hl hv r (j + 1)
    have b := Rat.mul_le_mul_of_nonneg_left (G_steps hρ hB s hl hv r j) (coef hρ j)
    have e : G ρ B m (r + s + 1) (j + 1) = G ρ B m (r + s) (j + 1) + (if j = 0 then 1 else ρ) * G ρ B m (r + s) j := rfl
    have e' (a) : G ρ B (add m (L a)) (r + 1) (j + 1) =
      G ρ B (add m (L a)) r (j + 1) + (if j = 0 then 1 else ρ) * G ρ B (add m (L a)) r j := rfl
    simp only [e', expect_add, expect_mul_left]
    rw [Nat.add_right_comm, e]; grind
end

theorem pairs_fst (used xs) : All (fun l => l.map (·.1) = xs) (pairsP used xs) := by
  induction xs generalizing used with
  | nil => rfl
  | cons x xs ih => exact all_bind.2 (all_of_forall (fun y => All.bind (ih _) fun l hl => by simp [hl]) _)

theorem pairs_nodup (used xs : List Block) (h : used.length + xs.length ≤ 2 ^ 128) :
    All (fun l => (l.map (·.2)).Nodup ∧ ∀ y ∈ l.map (·.2), y ∉ used) (pairsP used xs) := by
  induction xs generalizing used with
  | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | cons x xs ih =>
    rw [List.length_cons] at h
    refine (all_permStep (by omega)).bind fun y hy => (ih (y :: used) (by rw [List.length_cons]; omega)).bind fun l hl => ?_
    refine ⟨List.nodup_cons.2 ⟨fun e => hl.2 y e List.mem_cons_self, hl.1⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact fun e => hl.2 z hz (List.mem_cons_of_mem _ e)

theorem pairs_sim (xs : List Block) (hx : xs.Nodup) (t : List (Block × Block)) (ht : ∀ x ∈ xs, t.lookup x = none)
    (f : List Block → Rat) : (pairsP (t.map (·.2)) xs).expect (fun l => f (l.map (·.2))) =
      ((mapList (ask (S := PrpSig)) xs).simulate lazyPerm t).expect fun r => f r.1 := by
  induction xs generalizing t f with
  | nil => rfl
  | cons x xs ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hx
    have e : (mapList (ask (S := PrpSig)) (x :: xs)).simulate lazyPerm t = (lazyPerm x t).bind fun r =>
        ((mapList (ask (S := PrpSig)) xs).bind fun bs => .pure (r.1 :: bs)).simulate lazyPerm r.2 := rfl
    rw [e, lazyPerm_fresh (ht x List.mem_cons_self)]
    simp only [pairsP, expect_bind, expect_pure, simulate_bind, simulate_pure, List.map_cons]
    refine congrArg _ (funext fun y => ?_)
    exact ih h2 ((x, y) :: t) (fun w hw => by
      rw [List.lookup_cons, beq_false_of_ne fun e : w = x => h1 (e ▸ hw)]; exact ht w (List.mem_cons_of_mem _ hw))
      fun l => f (y :: l)

theorem pairs_perm {xs : List Block} (hx : xs.Nodup) (f : List Block → Rat) :
    (pairsP [] xs).expect (fun l => f (l.map (·.2))) = (drawPerm xs).expect f := by
  rw [drawPerm, expect_bind]; exact pairs_sim xs hx [] (fun _ _ => rfl) f

theorem draws_fst {γ : Type} (f : γ → List Block) (ts : List γ) :
    All (fun ls => ls.flatten.map (·.1) = (ts.map f).flatten) (mapList (fun t => pairsP [] (f t)) ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [mapList]
    exact (pairs_fst _ _).bind fun l hl => ih.bind fun ls hls => by
      simp only [all_pure, List.flatten_cons, List.map_append, List.map_cons, hl, hls]

theorem cOut_append (s l : Slots) (h : (l.map (·.2)).Nodup) : cOut (s ++ l) = add (cOut s) (l.map (·.2)) := by
  funext z
  simp only [cOut, add, List.countP_append]
  congr 1
  rw [← h.count, List.count, List.countP_map]
  congr 1

theorem out_draw (j r) {xs : List Block} (hx : xs.Nodup) (hl : xs.length ≤ 2 ^ 128) (s : Slots) :
    (pairsP [] xs).expect (fun l => G (1 / 2 ^ 128) 1 (cOut (s ++ l)) r j) ≤ G (1 / 2 ^ 128) 1 (cOut s) (r + xs.length) j := by
  rw [expect_congr_on (pairs_nodup [] xs (by rw [List.length_nil, Nat.zero_add]; exact hl)) fun l h => by rw [cOut_append s l h.1]]
  refine G_steps (B := 1) (L := fun l : Slots => l.map (·.2)) rho_nonneg (by decide) xs.length
    ((pairs_fst [] xs).mono fun l h => by rw [← h]; simp) (fun v => ?_) r j
  rw [pairs_perm hx fun ys => ind (v ∈ ys), Rat.div_def, Rat.one_mul, ← Rat.div_def]
  exact (drawPerm_ok xs hx).2 v

theorem out_draws {γ : Type} (f : γ → List Block) (j) (ts : List γ)
    (h : ∀ t ∈ ts, (f t).Nodup ∧ (f t).length ≤ 2 ^ 128) (r) (s : Slots) :
    (mapList (fun t => pairsP [] (f t)) ts).expect (fun ls => G (1 / 2 ^ 128) 1 (cOut (s ++ ls.flatten)) r j) ≤
      G (1 / 2 ^ 128) 1 (cOut s) (r + (ts.map f).flatten.length) j := by
  induction ts generalizing s with
  | nil => simp only [mapList, expect_pure, List.flatten_nil, List.append_nil]; exact Rat.le_refl
  | cons t ts ih =>
    have h0 := h t List.mem_cons_self
    simp only [mapList, expect_bind, expect_pure, List.flatten_cons, ← List.append_assoc]
    refine Rat.le_trans (expect_mono _ fun l => ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (s ++ l))
      (Rat.le_trans (out_draw j _ h0.1 h0.2 s) (Std.le_of_eq ?_))
    congr 1; simp only [List.map_cons, List.flatten_cons, List.length_append]; omega

variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem step (hs : Spread C K H) (hb : b ≤ 2 ^ 128) {mu sets} (h1 : C.badNew n (.new mu sets) = false) (h2 : C.longNew b (.new mu sets) = false)
    (j s r) : (hHist C H (.new mu sets) s).expect (fun o => Pot b K j o.2 r) ≤ Pot b K j s (r + 1) := by
  simp only [badNew, longNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
  obtain ⟨⟨-, h3⟩, h4⟩ := h1
  have nd (iv) : (sets.map (ins iv)).flatten.Nodup := by
    rw [ins_flatten]
    refine List.pairwise_map.2 (h3.imp_of_mem fun ha hb ne e => ne ?_)
    have := pi_ivAdd_inj iv (h4 _ ha).1 (h4 _ ha).2 (h4 _ hb).1 (h4 _ hb).2 e
    exact Prod.ext this.1 this.2
  have len (iv) : (sets.map (ins iv)).flatten.length ≤ b := by rw [ins_flatten, List.length_map]; exact h2
  have each (iv) : ∀ t ∈ sets, (ins iv t).Nodup ∧ (ins iv t).length ≤ 2 ^ 128 := fun t ht =>
    have s := List.sublist_flatten_of_mem (List.mem_map_of_mem (f := ins iv) ht)
    ⟨(nd iv).sublist s, Nat.le_trans s.length_le (Nat.le_trans (len iv) hb)⟩
  have a := G_step (p := bits 128) (L := fun p => (sets.map (ins (ivOf C H p mu))).flatten) (m := cIn s.flatten)
    (B := b) (rin_nonneg (b := b) (K := K)) (all_of_forall (fun p => Rat.natCast_le_natCast.2 (len _)) _) (fun v => by
      rw [expect_bits]
      refine Rat.le_trans (avg_mono fun p => ind_mono (q := ∃ tj ∈ sets.flatten, ivAdd (ivOf C H p mu) tj.1 tj.2 = v)
        fun e => List.mem_map.1 (ins_flatten _ _ ▸ e)) (Rat.le_trans (avg_ind_exists_le_mul _ _ fun tj _ => ?_)
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h2) K_nonneg))
      obtain ⟨w, hw⟩ := surj_of_inj (f := fun iv => ivAdd iv tj.1 tj.2) (fun _ _ => Link.ivAdd_left_inj) v
      exact Rat.le_trans (avg_mono fun p => ind_mono fun e => Link.ivAdd_left_inj (e.trans hw.symm)) (hs mu w)) r j
  show ((bits 128).bind fun p => (mapList (fun t => pairsP [] (ins (ivOf C H p mu) t)) sets).bind fun ls =>
    .pure ((p, ls.map fun l => l.map (·.2)), s ++ ls)).expect (fun o => Pot b K j o.2 r) ≤ _
  simp only [expect_bind, expect_pure, Pot, expect_add, List.flatten_append]
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans (expect_mono _ fun p => ?_) a)) (Rat.add_le_add_left.2
    (expect_le _ fun p => Rat.le_trans (out_draws _ j sets (each _) _ _) (G_mono rho_nonneg (by decide) ?_ j)))
  · refine expect_le_on (draws_fst _ sets) fun ls hl => ?_
    rw [cIn_append _ _ (hl ▸ nd _), hl]; exact Rat.le_refl
  · have := len (ivOf C H p mu)
    rw [Nat.add_mul]; omega

theorem run_le (hs : Spread C K H) (hb : b ≤ 2 ^ 128) (m) (Gc Gq : Orc Hist C.P.lam 128) (B : C.QAdv C.MuSig d Bool) :
    ∀ r s ψ, B.Asks C.isNew r → B.Asks (C.badNew n) 0 → B.Asks (C.longNew b) 0 →
      runC H (hHist C H) Gc Gq B s ψ (fun _ s χ => ind (Big m s) * qnorm χ) ≤ Pot b K (m + 1) s r * qnorm ψ := by
  have P0 := @Pot_nonneg b K (m + 1)
  induction B with
  | pure a => exact fun r s ψ _ _ _ => Rat.mul_le_mul_of_nonneg_right (big_le r) (H3.qn_nonneg _)
  | unif j k ih => exact fun r s ψ a b c => avg_le fun i => ih i r s ψ (a i) (b i) (c i)
  | gate U hU k ih =>
    exact fun r s ψ a b c => Rat.le_trans (ih r s _ a b c) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (P0 _ _))
  | measure f k ih =>
    intro r s ψ a b c
    have x := ih true r s (cut f true ψ) (a _) (b _) (c _)
    have y := ih false r s (cut f false ψ) (a _) (b _) (c _)
    rw [← H3.qn_cut f ψ, Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.2 x) (Rat.add_le_add_left.2 y)
  | qquery x put hk k ih =>
    intro r s ψ a b c
    have t := QProg.touches_false x
    have a := (QProg.atMost_qquery.1 a).2
    have b := (QProg.atMost_qquery.1 b).2
    have c := (QProg.atMost_qquery.1 c).2
    simp only [t, Bool.false_eq_true, ite_false] at a b c
    rw [← H3.qn_put hk H ψ]
    exact ih r s _ a b c
  | query q k ih =>
    intro r s ψ a b c
    cases q with
    | call z => exact ih _ r s ψ (a _) (b _) (c _)
    | super u => rw [← qn_sup u (Gq s) ψ]; exact ih _ r s _ (a _) (b _) (c _)
    | ask q =>
      cases q with
      | ro q => exact ih _ r s ψ (a _) (b _) (c _)
      | new mu sets =>
        have ⟨a1, a2⟩ : 1 ≤ r ∧ ∀ o, (k o).Asks C.isNew (r - 1) := a
        have ⟨b1, b2⟩ := QProg.atMost_query.1 b
        have ⟨c1, c2⟩ := QProg.atMost_query.1 c
        simp only [Nat.zero_sub, ite_self] at b2 c2
        have e1 : C.badNew n (.new mu sets) = false := Bool.eq_false_iff.2 fun e => absurd (b1 e) (by decide)
        have e2 : C.longNew _ (.new mu sets) = false := Bool.eq_false_iff.2 fun e => absurd (c1 e) (by decide)
        refine Rat.le_trans (expect_mono _ fun o => ih o.1 (r - 1) o.2 ψ (a2 _) (b2 _) (c2 _)) ?_
        have := step hs hb e1 e2 (m + 1) s (r - 1)
        rw [show r - 1 + 1 = r by omega] at this
        simp only [Rat.mul_comm _ (qnorm ψ), expect_mul_left]
        exact Rat.mul_le_mul_of_nonneg_left this (H3.qn_nonneg _)

theorem permD (h : Hyp C H B p c qs n b K) (m : Nat) (Gc Gq : Orc Hist C.P.lam 128) :
    runC H (hHist C H) Gc Gq B [] (qinit d) (fun _ s χ => ind (Big m s) * qnorm χ) ≤
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  refine Rat.le_trans (run_le h.spread (Nat.le_trans h.b_le (Nat.pow_le_pow_right (by decide) (by decide))) m Gc Gq B qs [] _ h.new h.good h.short) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left qn_qinit (Pot_nonneg _ _ _)) ?_)
  have a := G_init_le (rin_nonneg (b := b) (K := K)) (Rat.natCast_nonneg (a := b)) qs m
  have c := G_init_le (B := 1) rho_nonneg (by decide) (qs * b) m
  have qb : (0 : Rat) ≤ ((qs * b : Nat) : Rat) := Rat.natCast_nonneg
  have k1 : ((1 : Nat) : Rat) ≤ K := Rat.natCast_le_natCast.2 h.K_pos
  have z := Rat.mul_nonneg qb rho_nonneg
  have e : ((qs * b : Nat) : Rat) * (1 / 2 ^ 128) ≤ K * qs * b / 2 ^ 128 := by
    have := Rat.mul_le_mul_of_nonneg_right k1 z
    generalize (2 : Rat) ^ 128 = N at *
    push_cast at this ⊢; grind
  have f := div_le_div_right' (Rat.le_of_lt (fact_pos' (m + 1)))
    (Rat.mul_le_mul_of_nonneg_left (pow_mono z e m) (c := 1 * ((qs * b : Nat) : Rat)) (by rw [Rat.one_mul]; exact qb))
  have c := Rat.le_trans c f
  rw [show (qs : Rat) * (b * (K / 2 ^ 128)) = K * qs * b / 2 ^ 128 by generalize (2 : Rat) ^ 128 = N; grind] at a
  rw [Rat.mul_one]
  refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 c)) (Std.le_of_eq ?_)
  generalize (K * qs * b / 2 ^ 128 : Rat) ^ m = t
  push_cast; grind

end Faest.QI.Perm
