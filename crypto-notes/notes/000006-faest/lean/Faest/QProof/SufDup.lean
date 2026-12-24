import Faest.QProof.SufDefsQ
import Faest.QProof.Run
import Faest.QProof.QAtMost
import Faest.Proof.SoundStep
import Faest.Proof.SimBadBody
/-! Programmed points of `H₂¹` and `H₂²` rarely repeat. -/
namespace Faest
open Prog Ctx
namespace SD

theorem potential {m d : Nat} {S : Sig} {α σ : Type} (H : Fn m) {h : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)} {ov}
    {p : S.Q → Bool} {I : Nat → σ → Prop} {Φ : σ → Rat} {ρ : Rat} (hρ : 0 ≤ ρ) (hΦ : ∀ s, 0 ≤ Φ s)
    (hI : ∀ q s n, (p q → 1 ≤ n) → I n s → All (fun r => I (if p q then n - 1 else n) r.2) (h q s))
    (hs : ∀ q s n, I n s → (h q s).ev H (fun r => Φ r.2) ≤ Φ s + if p q then ρ else 0)
    (A : QProg S m d α) {n : Nat} (hA : A.AtMost p (fun _ => false) n) (s : σ) (hs0 : I n s) (ψ : QState d) :
    (A.simulate h ov s).runK H ψ (fun r χ => Φ r.2 * qnorm χ) ≤ (Φ s + n * ρ) * qnorm ψ := by
  have nn : ∀ (s) (n : Nat), 0 ≤ Φ s + n * ρ := fun s n =>
    Rat.add_nonneg (hΦ s) (Rat.mul_nonneg Rat.natCast_nonneg hρ)
  induction A generalizing n s ψ with
  | pure a =>
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hρ; show Φ s ≤ _; grind
  | unif j k ih => exact avg_le fun i => ih i (hA i) s hs0 ψ
  | query q k ih =>
    rw [QProg.atMost_query] at hA
    rw [runK_sim_query]
    refine Rat.le_trans (ev_mono_on (hI q s n hA.1 hs0) fun r hr => ih r.1 (hA.2 r.1) r.2 hr ψ) ?_
    rw [ev_mul_right, ev_add, ev_const]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)
    have := hs q s n hs0
    by_cases e : p q
    · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hA.1 e; omega⟩
      simp only [e, ite_true, Nat.add_sub_cancel] at this ⊢
      push_cast; grind
    · simp only [e] at this ⊢; grind
  | gate U hU k ih =>
    exact Rat.le_trans (ih hA s hs0 _) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (nn s n))
  | measure b k ih =>
    have h1 := ih true (hA true) s hs0 (cut b true ψ)
    have h2 := ih false (hA false) s hs0 (cut b false ψ)
    rw [runK_sim_measure, ← qnorm_cut b ψ]; grind
  | qquery x put hk k ih =>
    rw [QProg.atMost_qquery, QProg.touches_false] at hA
    rw [runK_sim_qquery, ← qnorm_put hk (ovr (ov s) H) ψ]
    exact ih hA.2 s hs0 _

variable {C : Ctx}

theorem avg_hitC (hP : ParamsOK C.P) (L : List Query) :
    avg (fun c => ind (SimBad.HitC (C := C) L c)) ≤ L.length * (1 / 2 ^ C.P.ell) := by
  refine avg_ind_exists_le_mul L _ fun q _ => Rat.le_trans (avg_ind_le_of_unique ?_) ?_
  · rintro a b ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩; exact Ctx.z1_c_eq (h.symm.trans h')
  · have := SimBad.one_div_le (a := 2 ^ C.P.ell) (b := card (Vector (BitVec C.P.ell) (C.P.tau - 1)))
      (Nat.two_pow_pos _) (by
        rw [card_vector, card_bitVec]
        have := hP.tau_ge
        exact Nat.le_self_pow (by omega) _)
    simpa [Rat.natCast_pow] using this

theorem ev_body (H : Fn C.P.M) (pk : PK C.P) (mu δ ch1 ch2) (g : Vector (BitVec C.P.ell) (C.P.tau - 1) → Rat) :
    (C.qSimBody pk mu δ ch1 ch2).ev H (fun r => g r.1.c) ≤ avg g := by
  unfold qSimBody
  simp only [bind_eq, pure_eq, ev_bind]
  refine ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ?_
  rw [ev_vec_bits]
  refine avg_mono fun p => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ =>
    ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => ev_le _ _ fun _ => Rat.le_refl

abbrev hnd (C : Ctx) (pk : PK C.P) := C.qSimOracles (ask (S := C.O)) (C.override fun _ => false) pk
    (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2))

def I (qs n : Nat) (st : QSt C) : Prop := count .H21 st.prog + n ≤ qs ∧ count .H22 st.prog + n ≤ qs
noncomputable def Phi (st : QSt C) : Rat := ind (C.dupProg st = true)

theorem q3_tag {ch2 : C.Ch2} {a : List C.K} {l : List (C.Ans × Nat)} {e : Query × C.Ans}
    (h : e ∈ l.map fun x => ((⟨.H23, C.z3 ch2 a (BitVec.ofNat 32 x.2)⟩ : Query), x.1)) : e.1.tag = .H23 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl

theorem inv (qs : Nat) (pk : PK C.P) (q) (st : QSt C) (n) (h1 : WQ.isSign q → 1 ≤ n) (h : I qs n st) :
    All (fun r => I qs (if WQ.isSign q then n - 1 else n) r.2) (hnd C pk q st) := by
  cases q with
  | ro q => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | sign msg =>
    have := h1 rfl
    have e : hnd C pk (.sign msg) st = C.qSign (ask (S := C.O)) (C.override fun _ => false) pk
      (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) msg st := rfl
    rw [e, ite_eq_left (show WQ.isSign (.sign msg) = true from rfl)]
    unfold qSign
    generalize 2 ^ 32 = N
    simp only [bind_eq, pure_eq]
    refine all_bind.2 (all_of_forall (fun mu => all_bind.2 (all_of_forall (fun a1 =>
      all_bind.2 (all_of_forall (fun a2 => all_bind.2 (all_of_forall (fun a3 =>
      all_bind.2 (all_of_forall (fun p => all_bind.2 (all_of_forall (fun tg => ?_) _)) _)) _)) _)) _)) _)
    have z : ∀ t : Tag, t ≠ .H23 → ∀ (ch2 : C.Ch2) a (l : List (C.Ans × Nat)), count t (l.map fun x =>
        ((⟨.H23, C.z3 ch2 a (BitVec.ofNat 32 x.2)⟩ : Query), x.1)) = 0 := fun t ht _ _ _ =>
      List.countP_eq_zero.2 fun e he => by simp [q3_tag he, Ne.symm ht]
    have z1 := z .H21 (by decide)
    have z2 := z .H22 (by decide)
    unfold I count at *
    simp only [all_pure, List.cons_append, List.countP_cons, List.countP_append, z1, z2]
    simp; omega

theorem step (hP : ParamsOK C.P) (qs : Nat) (H : Fn C.P.M) (pk : PK C.P) (q) (st : QSt C) (n) (h : I qs n st) :
    (hnd C pk q st).ev H (fun r => Phi r.2) ≤ Phi st +
      if WQ.isSign q then (qs : Rat) / 2 ^ C.P.ell + qs / 2 ^ (8 * C.P.lam + 64) else 0 := by
  cases q with
  | ro q =>
    refine Rat.le_trans ?_ (show Phi st ≤ _ by simp [WQ.isSign])
    exact (ev_bind ..) ▸ ev_le _ _ fun _ => Rat.le_refl
  | sign msg =>
    have e : hnd C pk (.sign msg) st = C.qSign (ask (S := C.O)) (C.override fun _ => false) pk
      (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) msg st := rfl
    rw [e, ite_eq_left (show WQ.isSign (.sign msg) = true from rfl)]
    unfold qSign
    generalize 2 ^ 32 = N
    simp only [bind_eq, pure_eq, pure_bind']
    let L := (st.prog.filter fun e => e.1.tag = .H21).map (·.1)
    have hL : (L.length : Rat) * (1 / 2 ^ C.P.ell) ≤ qs / 2 ^ C.P.ell := by
      have : L.length ≤ qs := by
        have := h.1; rw [count_eq_length_filter] at this; simp only [L, List.length_map]; omega
      have := div_le_div_right' (c := 2 ^ C.P.ell) (Rat.le_of_lt (Rat.pow_pos (by decide)))
        (Rat.natCast_le_natCast.2 this)
      simpa [Rat.div_def] using this
    have h2 := hitPre_bound (m := C.P.M) (n := 8 * C.P.lam + 64) (Nat.le_refl _) .H22 st.prog
    have h3 := div_le_div_right' (c := 2 ^ (8 * C.P.lam + 64)) (Rat.le_of_lt (Rat.pow_pos (by decide)))
        (Rat.natCast_le_natCast.2 (show count .H22 st.prog ≤ qs by have := h.2; omega))
    rw [ev_bind]; refine ev_le _ _ fun mu => ?_
    rw [ev_bind, ev_bits]
    refine Rat.le_trans (avg_mono (g := fun a1 => (Phi st + qs / 2 ^ C.P.ell) +
      ind (HitPre .H22 (8 * C.P.lam + 64) a1 st.prog)) fun a1 => ?_) (by rw [avg_add, avg_const]; grind)
    rw [ev_bind]; refine ev_le _ _ fun _ => ?_
    rw [ev_bind]; refine ev_le _ _ fun _ => ?_
    rw [ev_bind]
    refine Rat.le_trans (ev_mono _ _ (g := fun r => (Phi st + ind (HitPre .H22 (8 * C.P.lam + 64) a1 st.prog))
      + ind (SimBad.HitC (C := C) L r.1.c)) fun r => ?_) ?_
    · refine Rat.le_trans (ind_mono (q := (C.dupProg st = true ∨ HitPre .H22 (8 * C.P.lam + 64) a1 st.prog) ∨
        SimBad.HitC (C := C) L r.1.c) ?_) (Rat.le_trans (ind_or_le ..) (Rat.add_le_add_right.2 (ind_or_le ..)))
      intro hd
      apply Classical.byContradiction; intro hn
      simp only [not_or] at hn
      obtain ⟨⟨n1, n2⟩, n3⟩ := hn
      unfold dupProg at hd n1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hd n1
      apply hd
      rw [List.cons_append, List.cons_append, List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp),
        List.filter_append, List.filter_eq_nil_iff.2 fun e he => by simp [q3_tag he], List.nil_append]
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_filter, not_or]
      refine ⟨⟨by simp, ?_⟩, ?_, n1⟩
      · rintro ⟨e, ⟨he, -⟩, k⟩
        exact n3 ⟨e.1, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [k]⟩, rfl⟩, _, _, _, _, by rw [k]⟩
      · rintro ⟨e, ⟨he, -⟩, k⟩
        refine n2 ⟨e, he, by rw [k], ?_⟩
        rw [k]; simp [z2, List.append_assoc]
    · rw [Ctx.ev_qrun]
      refine Rat.le_trans (ev_body _ pk mu _ _ _ fun c => (Phi st + ind (HitPre .H22 (8 * C.P.lam + 64) a1 st.prog))
        + ind (SimBad.HitC (C := C) L c)) ?_
      have := avg_hitC hP L
      rw [avg_add, avg_const]; grind

end SD

variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {pk : PK C.P} {B : QProg C.WSig C.P.M d (Bits × Bits)}

theorem suf_dup (hC : C.OK) (hB : C.QBnd B q qs) :
    probQROM ((C.simState pk B).bind fun r => .pure (C.dupProg r.2)) ≤
      (qs * qs : Nat) / 2 ^ C.P.ell + (qs * qs : Nat) / 2 ^ (8 * C.P.lam + 64) := by
  obtain ⟨N, hN⟩ := probQROM_large ((C.simState pk B).bind fun r => .pure (C.dupProg r.2))
  obtain ⟨L, -, hL⟩ := exists_covers N
  rw [hN L hL]
  refine Es_le fun H => ?_
  have nn : ∀ n, (0 : Rat) ≤ qs / 2 ^ n := fun n => step_div_nn Rat.natCast_nonneg (step_two_pow_pos n)
  have r0 := Rat.add_nonneg (nn C.P.ell) (nn (8 * C.P.lam + 64))
  have := SD.potential H (Φ := SD.Phi) (ov := C.override fun _ => false) r0 (fun _ => ind_nonneg _) (SD.inv qs pk)
    (SD.step hC.params qs H pk) B hB.2 {} ⟨by simp [count], by simp [count]⟩ (qinit d)
  have e : SD.Phi ({} : QSt C) = 0 := ind_false (by simp [dupProg])
  rw [e] at this
  have i := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) (Rat.mul_nonneg (Rat.natCast_nonneg (a := qs)) r0)
  rw [run_bind]
  have e2 : (fun (a : (Bits × Bits) × QSt C) (χ : QState d) =>
      (QProg.pure (C.dupProg a.2) : QProg C.O C.P.M d Bool).run H χ b2r) = fun r χ => SD.Phi r.2 * qnorm χ := by
    funext a χ; show b2r _ * _ = _; rw [b2r_eq]; rfl
  rw [e2]
  refine Rat.le_trans this ?_
  push_cast
  simp only [Rat.div_def] at *
  grind

end Faest
