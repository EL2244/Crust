import Faest.QProof.IcmMuDefs
import Faest.Proof.IdealMult
import Faest.Proof.IdealLink
/-! A2: few slots share a block. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx
namespace MuD
open Mu (psi add psi_nonneg psi_step psi_one_step psi_zero ch_le_psi)
open Mult (ch ch_zero ch_pos)

/-- `G r j` bounds the expected number of `j`-subsets on one block after `r` more steps. -/
noncomputable def G (ρ B : Rat) (m : Block → Nat) : Nat → Nat → Rat
  | _, 0 => B
  | 0, j + 1 => psi (j + 1) m
  | r + 1, j + 1 => G ρ B m r (j + 1) + (if j = 0 then 1 else ρ) * G ρ B m r j

variable {ρ B : Rat} {m : Block → Nat} {β : Type}

theorem G_zero (r) : G ρ B m r 0 = B := by cases r <;> rfl

theorem coef (hρ : 0 ≤ ρ) (j : Nat) : 0 ≤ (if j = 0 then 1 else ρ : Rat) := by
  split
  · decide
  · exact hρ

theorem G_nonneg (hρ : 0 ≤ ρ) (hB : 0 ≤ B) : ∀ r j, 0 ≤ G ρ B m r j
  | r, 0 => by rw [G_zero]; exact hB
  | 0, _ + 1 => psi_nonneg _ _
  | r + 1, j + 1 => Rat.add_nonneg (G_nonneg hρ hB r _) (Rat.mul_nonneg (coef hρ j) (G_nonneg hρ hB r j))

theorem G_succ (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (r) : ∀ j, G ρ B m r j ≤ G ρ B m (r + 1) j
  | 0 => by rw [G_zero, G_zero]; exact Rat.le_refl
  | j + 1 => by
    have := Rat.mul_nonneg (coef hρ j) (G_nonneg (m := m) hρ hB r j)
    simp only [G]; grind

theorem G_mono (hρ : 0 ≤ ρ) (hB : 0 ≤ B) {r r'} (h : r ≤ r') (j) : G ρ B m r j ≤ G ρ B m r' j := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans ih (G_succ hρ hB _ j)

theorem G_step {p : Prog Sig.empty β} {L : β → List Block} (hρ : 0 ≤ ρ)
    (hl : All (fun a => ((L a).length : Rat) ≤ B) p) (hv : ∀ v, p.expect (fun a => ind (v ∈ L a)) ≤ ρ) :
    ∀ r j, p.expect (fun a => G ρ B (add m (L a)) r j) ≤ G ρ B m (r + 1) j
  | r, 0 => by simp only [G_zero, expect_const]; exact Rat.le_refl
  | 0, 1 => by
    have := psi_one_step (m := m) hl
    simp only [G, ite_true, Rat.one_mul]; exact this
  | 0, j + 2 => by
    have := psi_step (m := m) hv (j + 1)
    simp only [G, Nat.succ_ne_zero, ite_false]; exact this
  | r + 1, j + 1 => by
    have a := G_step hρ hl hv r (j + 1)
    have b := Rat.mul_le_mul_of_nonneg_left (G_step hρ hl hv r j) (coef hρ j)
    have e : G ρ B m (r + 1 + 1) (j + 1) = G ρ B m (r + 1) (j + 1) + (if j = 0 then 1 else ρ) * G ρ B m (r + 1) j := rfl
    have e' (a) : G ρ B (add m (L a)) (r + 1) (j + 1) =
      G ρ B (add m (L a)) r (j + 1) + (if j = 0 then 1 else ρ) * G ρ B (add m (L a)) r j := rfl
    simp only [e', expect_add, expect_mul_left]
    rw [e]; grind

theorem G_init : ∀ r j, G ρ B (fun _ => 0) r (j + 1) = B * ρ ^ j * ch r (j + 1)
  | 0, j => by simp [G, psi_zero, ch]
  | r + 1, 0 => by
    have := G_init r 0
    simp only [G, G_zero, ite_true, ch, ch_zero] at this ⊢
    rw [this]; push_cast; grind
  | r + 1, j + 1 => by
    have a := G_init r (j + 1)
    have b := G_init r j
    have e : G ρ B (fun _ => 0) (r + 1) (j + 1 + 1) =
      G ρ B (fun _ => 0) r (j + 1 + 1) + ρ * G ρ B (fun _ => 0) r (j + 1) := rfl
    rw [e, a, b]; simp only [ch, Rat.pow_succ]; push_cast; grind

theorem fact_pos' (k : Nat) : (0 : Rat) < fact k := Rat.natCast_pos.2 (fact_pos k)

theorem ch_le : ∀ r k : Nat, (ch r k : Rat) * fact k ≤ (r : Rat) ^ k
  | r, 0 => by rw [ch_zero]; simp [fact]
  | 0, k + 1 => by simp [ch, Rat.pow_succ]
  | r + 1, k + 1 => by
    have a := ch_le r (k + 1)
    have b := Rat.mul_le_mul_of_nonneg_left (ch_le r k) (c := (k : Rat) + 1)
      (Rat.add_nonneg Rat.natCast_nonneg (by decide))
    have c := pow_add_ge (y := r) (ρ := 1) Rat.natCast_nonneg (by decide) k
    simp only [ch, fact] at a ⊢
    push_cast at a ⊢
    grind

theorem mul_pow' (x y : Rat) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by simp
  | k + 1 => by simp only [Rat.pow_succ, mul_pow' x y k]; grind

theorem G_init_le (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (r j : Nat) :
    G ρ B (fun _ => 0) r (j + 1) ≤ B * r * (r * ρ) ^ j / fact (j + 1) := by
  have h := Rat.mul_le_mul_of_nonneg_left (ch_le r (j + 1)) (Rat.mul_nonneg hB (Rat.pow_nonneg (n := j) hρ))
  have hp := fact_pos' (j + 1)
  have := div_le_div_right' (Rat.le_of_lt hp) h
  rw [G_init, mul_pow']
  rw [← Rat.mul_assoc, Rat.mul_div_cancel (by grind), Rat.pow_succ] at this
  refine Rat.le_trans this (Std.le_of_eq ?_)
  congr 1; grind

abbrev Slots := List (Block × Block)
def cIn (l : Slots) : Block → Nat := fun z => l.countP (·.1 = z)
def cOut (l : Slots) : Block → Nat := fun z => l.countP (·.2 = z)

def draw (xs : List Block) : Prog Sig.empty Slots := mapList (fun x => (bits 128).bind fun y => .pure (x, y)) xs

theorem draw_fst (xs) : All (fun l => l.map (·.1) = xs) (draw xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [draw, mapList, bind_assoc', pure_bind']
    exact all_bind.2 (all_of_forall (fun y => All.bind ih fun l hl => by simp [hl]) _)

theorem draws_fst {γ : Type} (f : γ → List Block) (ts : List γ) :
    All (fun ls => ls.flatten.map (·.1) = (ts.map f).flatten) (mapList (fun t => draw (f t)) ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [mapList]
    exact (draw_fst _).bind fun l hl => ih.bind fun ls hls => by
      simp only [all_pure, List.flatten_cons, List.map_append, List.map_cons, hl, hls]

theorem cIn_append (s l : Slots) (h : (l.map (·.1)).Nodup) : cIn (s ++ l) = add (cIn s) (l.map (·.1)) := by
  funext z
  simp only [cIn, add, List.countP_append]
  congr 1
  rw [← h.count, List.count, List.countP_map]
  congr 1

theorem cOut_snoc (s : Slots) (x y) : cOut (s ++ [(x, y)]) = add (cOut s) [y] := by
  funext z; simp [cOut, add, List.countP_append, List.countP_cons, eq_comm]

theorem rho_nonneg : (0 : Rat) ≤ 1 / 2 ^ 128 := by decide +kernel

theorem out_draw (j r) (xs) (s : Slots) : (draw xs).expect (fun l => G (1 / 2 ^ 128) 1 (cOut (s ++ l)) r j) ≤
    G (1 / 2 ^ 128) 1 (cOut s) (r + xs.length) j := by
  induction xs generalizing s with
  | nil => simp only [draw, mapList, expect_pure, List.append_nil]; exact Rat.le_refl
  | cons x xs ih =>
    simp only [draw, mapList, bind_assoc', pure_bind', expect_bind, expect_pure]
    refine Rat.le_trans (expect_mono _ fun y => ?_) (G_step (p := bits 128) (L := fun y => [y]) (m := cOut s) rho_nonneg
      (all_of_forall (fun _ => Rat.le_refl) _) (fun v => ?_) (r + xs.length) j)
    · have := ih (s ++ [(x, y)])
      rw [cOut_snoc] at this
      simpa only [List.append_assoc, List.singleton_append, draw] using this
    · rw [expect_bits, avg_congr (g := fun a => ind (a = v)) fun a => ind_congr (by simp [eq_comm]), avg_ind_eq,
        card_bitVec, Rat.natCast_pow]
      exact Rat.le_refl

theorem out_draws {γ : Type} (f : γ → List Block) (j) (ts : List γ) (r) (s : Slots) :
    (mapList (fun t => draw (f t)) ts).expect (fun ls => G (1 / 2 ^ 128) 1 (cOut (s ++ ls.flatten)) r j) ≤
      G (1 / 2 ^ 128) 1 (cOut s) (r + (ts.map f).flatten.length) j := by
  induction ts generalizing s with
  | nil => simp only [mapList, expect_pure, List.flatten_nil, List.append_nil]; exact Rat.le_refl
  | cons t ts ih =>
    simp only [mapList, expect_bind, expect_pure, List.flatten_cons, ← List.append_assoc]
    refine Rat.le_trans (expect_mono _ fun l => ih (s ++ l)) (Rat.le_trans (out_draw j _ _ s) (Std.le_of_eq ?_))
    congr 1; simp only [List.map_cons, List.flatten_cons, List.length_append]; omega

variable {C : Ctx} {H : Fn C.P.M} {d n b K : Nat}

noncomputable def Pot (b K j : Nat) (s : Hist) (r : Nat) : Rat :=
  G (b * (K / 2 ^ 128)) b (cIn s.flatten) r j + G (1 / 2 ^ 128) 1 (cOut s.flatten) (r * b) j

theorem K_nonneg : (0 : Rat) ≤ (K : Rat) / 2 ^ 128 := by
  rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)

theorem rin_nonneg : (0 : Rat) ≤ b * ((K : Rat) / 2 ^ 128) := Rat.mul_nonneg Rat.natCast_nonneg K_nonneg

theorem Pot_nonneg (j s r) : 0 ≤ Pot b K j s r :=
  Rat.add_nonneg (G_nonneg rin_nonneg Rat.natCast_nonneg _ _) (G_nonneg rho_nonneg (by decide) _ _)

theorem big_le {m s} (r) : ind (Big m s) ≤ Pot b K (m + 1) s r := by
  refine ind_le_of (Pot_nonneg _ _ _) fun ⟨z, hz⟩ => ?_
  have a := G_mono (m := cIn s.flatten) (rin_nonneg (b := b) (K := K)) (Rat.natCast_nonneg (a := b)) (Nat.zero_le r) (m + 1)
  have c := G_mono (m := cOut s.flatten) (B := 1) rho_nonneg (by decide) (Nat.zero_le (r * b)) (m + 1)
  have a0 := psi_nonneg (m + 1) (cIn s.flatten)
  have c0 := psi_nonneg (m + 1) (cOut s.flatten)
  have a1 := ch_le_psi (m + 1) (cIn s.flatten) z
  have c1 := ch_le_psi (m + 1) (cOut s.flatten) z
  simp only [G] at a c
  unfold Pot
  rcases hz with hz | hz
  · have : ((1 : Nat) : Rat) ≤ ch (cIn s.flatten z) (m + 1) := Rat.natCast_le_natCast.2 (ch_pos hz)
    generalize G _ _ _ _ _ = u at *; generalize G _ _ _ _ _ = v at *
    generalize psi (m + 1) (cIn s.flatten) = x at *; generalize psi (m + 1) (cOut s.flatten) = y at *
    push_cast at this; grind
  · have : ((1 : Nat) : Rat) ≤ ch (cOut s.flatten z) (m + 1) := Rat.natCast_le_natCast.2 (ch_pos hz)
    generalize G _ _ _ _ _ = u at *; generalize G _ _ _ _ _ = v at *
    generalize psi (m + 1) (cIn s.flatten) = x at *; generalize psi (m + 1) (cOut s.flatten) = y at *
    push_cast at this; grind

theorem ins_flatten (iv) (sets : List (List (Nat × Nat))) :
    (sets.map (ins iv)).flatten = sets.flatten.map fun tj => ivAdd iv tj.1 tj.2 := by
  rw [List.map_flatten]; rfl

theorem step (hs : Spread C K H) {mu sets} (h1 : C.badNew n (.new mu sets) = false) (h2 : C.longNew b (.new mu sets) = false)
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
  have a := G_step (p := bits 128) (L := fun p => (sets.map (ins (ivOf C H p mu))).flatten) (m := cIn s.flatten)
    (B := b) (rin_nonneg (b := b) (K := K)) (all_of_forall (fun p => Rat.natCast_le_natCast.2 (len _)) _) (fun v => by
      rw [expect_bits]
      refine Rat.le_trans (avg_mono fun p => ind_mono (q := ∃ tj ∈ sets.flatten, ivAdd (ivOf C H p mu) tj.1 tj.2 = v)
        fun e => List.mem_map.1 (ins_flatten _ _ ▸ e)) (Rat.le_trans (avg_ind_exists_le_mul _ _ fun tj _ => ?_)
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h2) K_nonneg))
      obtain ⟨w, hw⟩ := surj_of_inj (f := fun iv => ivAdd iv tj.1 tj.2) (fun _ _ => Link.ivAdd_left_inj) v
      exact Rat.le_trans (avg_mono fun p => ind_mono fun e => Link.ivAdd_left_inj (e.trans hw.symm)) (hs mu w)) r j
  show ((bits 128).bind fun p => (mapList (fun t => draw (ins (ivOf C H p mu) t)) sets).bind fun ls =>
    .pure ((p, ls.map fun l => l.map (·.2)), s ++ ls)).expect (fun o => Pot b K j o.2 r) ≤ _
  simp only [expect_bind, expect_pure, Pot, expect_add, List.flatten_append]
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans (expect_mono _ fun p => ?_) a)) (Rat.add_le_add_left.2
    (expect_le _ fun p => Rat.le_trans (out_draws _ j sets _ _) (G_mono rho_nonneg (by decide) ?_ j)))
  · refine expect_le_on (draws_fst _ sets) fun ls hl => ?_
    rw [cIn_append _ _ (hl ▸ nd _), hl]; exact Rat.le_refl
  · have := len (ivOf C H p mu)
    rw [Nat.add_mul]; omega

theorem run_le (hs : Spread C K H) (m) (Gc Gq : Orc Hist C.P.lam 128) (B : C.QAdv C.MuSig d Bool) :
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
        have := step hs e1 e2 (m + 1) s (r - 1)
        rw [show r - 1 + 1 = r by omega] at this
        simp only [Rat.mul_comm _ (qnorm ψ), expect_mul_left]
        exact Rat.mul_le_mul_of_nonneg_left this (H3.qn_nonneg _)

theorem pow_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : ∀ k : Nat, x ^ k ≤ y ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul' (pow_mono hx h k) h hx (Rat.pow_nonneg (Rat.le_trans hx h))

end MuD
open MuD
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem muD (h : MuHyp C H B p c qs n b K) (m : Nat) (hm : 1 ≤ m) (Gc Gq : Orc Hist C.P.lam 128) :
    runC H (hHist C H) Gc Gq B [] (qinit d) (fun _ s χ => ind (Big m s) * qnorm χ) ≤
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  have _ := hm
  refine Rat.le_trans (run_le h.spread m Gc Gq B qs [] _ h.new h.good h.short) (Rat.le_trans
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

end Faest.QI
