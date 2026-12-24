import Faest.QProof.IcmTreeDefs
import Faest.QProof.IcmMuD
/-! A2*: few slots are expected to share a block. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
namespace D
open MuD
open Mu (psi add psi_nonneg ch_le_psi)
open Mult (ch ch_zero ch_pos)
variable {κ b K : Nat} {β ι : Type}

theorem all_exists {α : Type} {P : α → Prop} {p : Prog Sig.empty α} (h : All P p) : ∃ a, P a := by
  induction p with
  | pure a => exact ⟨a, h⟩
  | unif n k ih => exact ih 0 (h 0)
  | query q => exact nomatch q

def prs (cs : List (Chal κ)) : Slots := (slots cs).map (·.2)

theorem prs_cons (c : Chal κ) (cs) : prs (c :: cs) = prs cs ++ c.ins.zip c.outs := by
  simp [prs, slots, Function.comp_def]

theorem prs_fst {cs : List (Chal κ)} (h : ∀ c ∈ cs, c.outs.length = c.ins.length) :
    ((prs cs).map (·.1)).Perm (cs.flatMap (·.ins)) := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih =>
    rw [prs_cons, List.map_append, List.flatMap_cons,
      List.map_fst_zip (Nat.le_of_eq (h c List.mem_cons_self).symm)]
    exact List.perm_append_comm.trans ((ih fun c m => h c (List.mem_cons_of_mem _ m)).append_left _)

theorem unif_draw (xs : List Block) (f : Slots → Rat) : (drawUnif xs).expect (fun ys => f (xs.zip ys)) = (draw xs).expect f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [drawUnif, draw, mapList, expect_bind, expect_pure, List.zip_cons_cons] at ih ⊢
    congr 1; funext y; exact ih fun l => f ((x, y) :: l)

theorem grows (P : Prog (ChalSig κ) β) (cs) :
    All (fun r => (cs.flatMap (·.ins)).length ≤ (r.2.flatMap (·.ins)).length) (P.simulate (logged drawUnif) cs) := by
  induction P generalizing cs with
  | pure a => exact Nat.le_refl _
  | unif n k ih => exact fun i => ih i cs
  | query q k ih =>
    simp only [simulate_query, Ideal.logged, bind_assoc', pure_bind']
    exact all_bind.2 (all_of_forall (fun ys => (ih ys _).mono fun r e => by
      simp only [List.flatMap_cons, List.length_append] at e; omega) _)

theorem out_call (j r) (pre : Slots) (P : Prog (ChalSig κ) β) (cs n)
    (h : All (fun r => (r.2.flatMap (·.ins)).length ≤ (cs.flatMap (·.ins)).length + n) (P.simulate (logged drawUnif) cs)) :
    (P.simulate (logged drawUnif) cs).expect (fun o => G (1 / 2 ^ 128) 1 (cOut (pre ++ prs o.2)) r j) ≤
      G (1 / 2 ^ 128) 1 (cOut (pre ++ prs cs)) (r + n) j := by
  induction P generalizing cs n with
  | pure a => exact G_mono rho_nonneg (by decide) (Nat.le_add_right _ _) j
  | unif t k ih => rw [simulate_unif, expect_unif]; exact avg_le fun i => ih i cs n (h i)
  | query q k ih =>
    simp only [simulate_query, Ideal.logged, bind_assoc', pure_bind'] at h ⊢
    have h := all_bind.1 h
    have hq : q.2.length ≤ n := by
      obtain ⟨ys, e⟩ := all_exists h
      obtain ⟨o, e1, e2⟩ := all_exists (e.and (grows _ _))
      simp only [List.flatMap_cons, List.length_append] at e2; omega
    rw [expect_bind]
    refine Rat.le_trans (expect_mono_on h fun ys e => ih ys _ (n - q.2.length) (e.mono fun o e => by
      simp only [List.flatMap_cons, List.length_append]; omega)) ?_
    simp only [prs_cons, ← List.append_assoc]
    rw [unif_draw q.2 fun l => G (1 / 2 ^ 128) 1 (cOut (pre ++ prs cs ++ l)) (r + (n - q.2.length)) j]
    refine Rat.le_trans (out_draw j _ _ _) (Std.le_of_eq ?_)
    congr 1; omega

theorem call_step {P : Prog (ChalSig κ) β} (h : CallOK P b K) (j r) (pre : Slots) :
    (U P).expect (fun o => Pot b K j [pre ++ prs o.2] r) ≤ Pot b K j [pre] (r + 1) := by
  simp only [Pot, expect_add, List.flatten_cons, List.flatten_nil, List.append_nil]
  have a := G_step (p := U P) (L := fun o => o.2.flatMap (·.ins)) (m := cIn pre) (B := b) (rin_nonneg (b := b) (K := K))
    (h.size.mono fun o e => Rat.natCast_le_natCast.2 e.2.1) h.spread r j
  have c := out_call j (r * b) pre P [] b (h.size.mono fun o e => by simpa using e.2.1)
  rw [show prs ([] : List (Chal κ)) = [] from rfl, List.append_nil, ← Nat.succ_mul] at c
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans (expect_mono_on h.size fun o e => Std.le_of_eq ?_) a))
    (Rat.add_le_add_left.2 c)
  have p := prs_fst e.2.2
  rw [cIn_append _ _ (p.nodup_iff.2 e.1)]
  congr 1; funext z; simp only [add, p.mem_iff]

variable {M : Nat} {γ : Type}

theorem draws_snoc (φ : ι → β → Fin (M + 1) → γ) (a : ι × β) (s : List (ι × β)) (N) (h : s.length < N) (f : List γ → Rat) :
    (draws M N).expect (fun v => f (fill φ (s ++ [a]) v)) =
      (draws M N).expect fun v => avg fun w => f (fill φ s v ++ [φ a.1 a.2 w]) := by
  induction s generalizing N f with
  | nil =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by simp at h; omega⟩
    simp [draws, fill, expect_unif, expect_bind]
  | cons x s ih =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by simp at h; omega⟩
    simp only [draws, expect_unif, expect_bind, expect_pure]
    exact avg_congr fun w => ih N (by simpa using h) fun l => f (φ x.1 x.2 w :: l)

theorem le_ch (m) : ∀ n, n ≤ m + ch n (m + 1)
  | 0 => Nat.zero_le _
  | n + 1 => by
    have := le_ch m n
    simp only [ch]
    by_cases e : m ≤ n
    · have := ch_pos e; omega
    · omega

noncomputable def W (φ : ι → β → Fin (M + 1) → List (Chal κ)) (b K j N : Nat) (s : List (ι × β)) (r : Nat) : Rat :=
  (draws M N).expect fun v => Pot b K j [(fill φ s v).flatMap prs] r

variable {φ : ι → β → Fin (M + 1) → List (Chal κ)}

theorem W_nonneg {j N s r} : 0 ≤ W φ b K j N s r := expect_nonneg _ fun _ => Pot_nonneg ..

theorem count_le (m r) (l : Slots) (z) :
    (cIn l z : Rat) ≤ m + Pot b K (m + 1) [l] r ∧ (cOut l z : Rat) ≤ m + Pot b K (m + 1) [l] r := by
  have a := G_mono (m := cIn l) (rin_nonneg (b := b) (K := K)) (Rat.natCast_nonneg (a := b)) (Nat.zero_le r) (m + 1)
  have c := G_mono (m := cOut l) (B := 1) rho_nonneg (by decide) (Nat.zero_le (r * b)) (m + 1)
  have a0 := psi_nonneg (m + 1) (cIn l)
  have c0 := psi_nonneg (m + 1) (cOut l)
  have a1 := ch_le_psi (m + 1) (cIn l) z
  have c1 := ch_le_psi (m + 1) (cOut l) z
  have a2 := Rat.natCast_le_natCast.2 (le_ch m (cIn l z))
  have c2 := Rat.natCast_le_natCast.2 (le_ch m (cOut l z))
  simp only [G] at a c
  simp only [Pot, List.flatten_cons, List.flatten_nil, List.append_nil]
  generalize G _ _ _ _ _ = u at *; generalize G _ _ _ _ _ = v at *
  generalize psi (m + 1) (cIn l) = x at *; generalize psi (m + 1) (cOut l) = y at *
  push_cast at a2 c2; grind

theorem big_le {m N s} (r) : ind (Big φ m N s) ≤ W φ b K (m + 1) N s r := by
  refine ind_le_of W_nonneg fun ⟨z, hz⟩ => ?_
  have e (v) : (fill φ s v).flatMap prs = ((fill φ s v).flatMap slots).map (·.2) := by rw [List.map_flatMap]; rfl
  have a := expect_mono (draws M N) fun v => (count_le (b := b) (K := K) m r ((fill φ s v).flatMap prs) z).1
  have c := expect_mono (draws M N) fun v => (count_le (b := b) (K := K) m r ((fill φ s v).flatMap prs) z).2
  rw [expect_add, expect_const] at a c
  unfold W
  generalize (draws M N).expect (fun v => Pot b K (m + 1) [(fill φ s v).flatMap prs] r) = x at *
  simp only [e, cIn, cOut, List.countP_map, Function.comp_def] at a c
  rcases hz with hz | hz <;> grind

theorem step {p : ι → Prog (ChalSig κ) β} (hφ : Cond (fun q => U (p q)) φ) {q} (h : CallOK (p q) b K) {N s}
    (hs : s.length < N) (j r) : (U (p q)).expect (fun o => W φ b K j N (s ++ [(q, o.1)]) r) ≤ W φ b K j N s (r + 1) := by
  unfold W
  simp only [draws_snoc φ _ s N hs fun l => Pot b K j [l.flatMap prs] r]
  rw [expect_comm]
  refine expect_mono _ fun v => Rat.le_trans (Std.le_of_eq ?_) (call_step h j r ((fill φ s v).flatMap prs))
  rw [hφ q fun o => Pot b K j [(fill φ s v).flatMap prs ++ prs o.2] r]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

theorem run_le {φ : _ → _ → Fin (M + 1) → _} (hφ : Cond (fun q => U (tcall C H q)) φ)
    (ok : ∀ mu δ, C.isWideTree (.tree mu δ) = false → CallOK (tcall C H (mu, δ)) b K) (m N)
    (Gc Gq : Orc (THist C) C.P.lam 128) (B : C.QAdv C.TreeSig d Bool) :
    ∀ r s ψ, B.Asks C.isTree r → B.Asks C.isWideTree 0 → s.length + r ≤ N →
      runC H (hV C H) Gc Gq B s ψ (fun _ s χ => ind (Big φ m N s) * qnorm χ) ≤ W φ b K (m + 1) N s r * qnorm ψ := by
  induction B with
  | pure a => intro r s ψ _ _ _; exact Rat.mul_le_mul_of_nonneg_right (big_le r) (qnorm_nonneg ψ)
  | unif u k ih => intro r s ψ h1 h2 h3; exact avg_le fun i => ih i r s ψ (h1 i) (h2 i) h3
  | gate U hU k ih =>
    intro r s ψ h1 h2 h3
    exact Rat.le_trans (ih r s _ h1 h2 h3) (Rat.mul_le_mul_of_nonneg_left (hU ψ) W_nonneg)
  | measure f k ih =>
    intro r s ψ h1 h2 h3
    have a := ih true r s (cut f true ψ) (h1 _) (h2 _) h3
    have c := ih false r s (cut f false ψ) (h1 _) (h2 _) h3
    simp only [runC]
    rw [← H3.qn_cut f ψ]; grind
  | qquery x put hk k ih =>
    intro r s ψ h1 h2 h3
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h1 h2
    have := ih r s (fun w => ψ (put (H (x w)) w)) h1 h2 h3
    rwa [H3.qn_put hk] at this
  | query q k ih =>
    intro r s ψ h1 h2 h3
    cases q with
    | call c => exact ih _ r s ψ (h1 _) (h2 _) h3
    | super u => have := ih () r s (sup u (Gq s) ψ) (h1 _) (h2 _) h3; rwa [qn_sup] at this
    | ask q =>
      cases q with
      | ro q => exact ih _ r s ψ (h1 _) (h2 _) h3
      | tree mu δ =>
        obtain ⟨hq, b0⟩ : 1 ≤ r ∧ ∀ a, (k a).Asks C.isTree (r - 1) := h1
        obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
        have hw : C.isWideTree (.tree mu δ) = false ∧ ∀ a, (k a).Asks C.isWideTree 0 := by
          unfold QProg.Asks QProg.AtMost at h2
          cases e : C.isWideTree (.tree mu δ) <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at h2
          · exact ⟨rfl, h2⟩
          · omega
        simp only [runC, hV, expect_bind, expect_pure]
        refine Rat.le_trans (expect_mono _ fun o => ih o.1 r _ ψ (b0 _) (hw.2 _) (by simp; omega)) ?_
        simp only [Rat.mul_comm _ (qnorm ψ), expect_mul_left]
        exact Rat.mul_le_mul_of_nonneg_left (step hφ (ok mu δ hw.1) (by omega) _ r) (qnorm_nonneg ψ)

end D
open MuD
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.TreeSig d Bool} {p c qs b K : Nat}

theorem treeD (h : Hyp C H B p c qs b K) {M} {φ : _ → _ → Fin (M + 1) → _} (hφ : Cond (fun q => U (tcall C H q)) φ)
    (m : Nat) (hm : 1 ≤ m) (Gc Gq : Orc (THist C) C.P.lam 128) :
    runC H (hV C H) Gc Gq B [] (qinit d) (fun _ s χ => ind (Big φ m qs s) * qnorm χ) ≤
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  have _ := hm
  refine Rat.le_trans (D.run_le hφ h.ok m qs Gc Gq B qs [] _ h.tree h.narrow (by simp)) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left qn_qinit D.W_nonneg) ?_)
  have w : D.W φ b K (m + 1) qs [] qs = Pot b K (m + 1) [] qs := by
    simp only [D.W, fill, List.zip_nil_left, List.map_nil, List.flatMap_nil, expect_const]; rfl
  rw [w]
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

end Faest.QI.Tr
