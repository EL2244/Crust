import Faest.Proof.SimBadQuiet
import Faest.Proof.ProbFat
import Faest.Proof.Encode
import Faest.Proof.BitsLin
/-! The simulator's transcript: `c` is uniform, and its masks rarely clash with earlier ones. -/
namespace Faest
open Prog
namespace SimBad
variable {C : Ctx}

abbrev D4 (C : Ctx) := BitVec 128 × C.Mu
def enc4 (C : Ctx) (x : D4 C) : Query := ⟨.H4, C.zH4 x.1 x.2⟩
theorem enc4_inj (x y : D4 C) (h : enc4 C x = enc4 C y) : x = y := by
  have := Ctx.zH4_inj (congrArg Query.inp h); exact Prod.ext this.1 this.2

/-- Some IV has more than `λ` preimages under `H₄(· ‖ μ)`. -/
def Fat (H : D4 C → C.Ans) : Prop :=
  ∃ mu v, C.P.lam + 1 ≤ (Enum.elems : List (BitVec 128)).countP fun p => (H (p, mu)).setWidth 128 = v

theorem fact_eq (n : Nat) : Faest.fact n = Ctx.fact n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Faest.fact, Ctx.fact, ih]

theorem le_M (hP : Ctx.ParamsOK C.P) : 128 ≤ C.P.M := by have := hP.lam_ge; unfold Params.M; omega

theorem avg_fat (hP : Ctx.ParamsOK C.P) :
    avg (fun H : D4 C → C.Ans => ind (Fat H)) ≤ 2 ^ (2 * C.P.lam + 128) / (Ctx.fact (C.P.lam + 1) : Rat) := by
  have h1 : ∀ x ∈ (Enum.elems : List (C.Mu × BitVec 128)),
      avg (fun H : D4 C → C.Ans => ind (C.P.lam + 1 ≤ (Enum.elems : List (BitVec 128)).countP
        fun p => (H (p, x.1)).setWidth 128 = x.2)) ≤ 1 / (Ctx.fact (C.P.lam + 1) : Rat) := by
    intro x _
    have := avg_ind_count_ge (D := D4 C) (B := C.Ans) (fun b => decide (b.setWidth 128 = x.2))
      (ρ := 1 / 2 ^ 128) (by grind) (by simp [avg_ind_setWidth_eq (le_M hP)])
      ((Enum.elems : List (BitVec 128)).map fun p => (p, x.1))
      (nodup_map_of_inj Enum.nodup fun a b h => (Prod.mk.inj h).1) (C.P.lam + 1)
    have hl : (((Enum.elems : List (BitVec 128)).map fun p => (p, x.1)).length : Rat) * (1 / 2 ^ 128) = 1 := by
      have : (Enum.elems : List (BitVec 128)).length = 2 ^ 128 := card_bitVec 128
      rw [List.length_map, this]; simp; grind
    have h1p : ∀ n : Nat, (1 : Rat) ^ n = 1 := fun n => by
      induction n with
      | zero => exact Rat.pow_zero _
      | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [hl, h1p, fact_eq] at this
    simpa [List.countP_map, Function.comp_def] using this
  have h2 := avg_ind_exists_le_mul _ _ h1
  have hl : (Enum.elems : List (C.Mu × BitVec 128)).length = 2 ^ (2 * C.P.lam + 128) := by
    have := card_prod (α := C.Mu) (β := BitVec 128)
    rw [card_bitVec, card_bitVec, ← Nat.pow_add] at this; exact this
  rw [hl] at h2
  refine Rat.le_trans (avg_mono fun H => ind_mono ?_) (Rat.le_trans h2 ?_)
  · rintro ⟨mu, v, h⟩; exact ⟨(mu, v), Enum.complete _, h⟩
  · simp [Rat.natCast_pow, Rat.div_def]

theorem avg_iv (H : D4 C → C.Ans) (mu : C.Mu) (v : BitVec 128) :
    avg (fun p => ind (¬Fat H ∧ (H (p, mu)).setWidth 128 = v)) ≤ C.P.lam / 2 ^ 128 := by
  by_cases h : Fat H
  · simp only [h, not_true, false_and, ind_false not_false, avg_zero]
    have : (0 : Rat) ≤ C.P.lam := Rat.natCast_nonneg
    have := div_le_div_right' (c := 2 ^ 128) (by grind) this
    simpa [Rat.div_def] using this
  · have h1 := avg_ind_countP fun p : BitVec 128 => decide ((H (p, mu)).setWidth 128 = v)
    simp only [decide_eq_true_eq, card_bitVec] at h1
    simp only [h, not_false_eq_true, true_and, h1, Rat.natCast_pow]
    refine div_le_div_right' (by grind) (Rat.natCast_le_natCast.2 ?_)
    exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h' => h ⟨mu, v, h'⟩)

/-- The oracle part of `simBody`. -/
def tail (C : Ctx) (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key)
    (coms : Vector C.Com C.P.tau) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cmult : Vector (BitVec C.P.nmult) 10) : Prog C.O (BitVec 128 × Ctx.Recon C) :=
  (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
    (C.reconstruct iv uh δ coms nodes c cmult).bind fun rc => .pure (iv, rc)

def masksOf (t : Ctx.Transcript C) : Ctx.Masks C := ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩

theorem wUnif_gf {m n : Nat} : WUnif (m := m) ((bits n).bind fun x => .pure (⟨x⟩ : GF n)) := by
  intro c f
  rw [wp_bind, wp_bits]
  exact Reg.gf_mk fun a => f (a, c)

theorem wp_simBody_le (pk mu δ ch1 ch2) (c0 : Cache C.P.M) {f}
    (g : Vector (BitVec C.P.ell) (C.P.tau - 1) → BitVec C.P.ell → (BitVec 128 × Ctx.Recon C) × Cache C.P.M → Rat)
    (hfg : ∀ (t : Ctx.Transcript C) (rc : Ctx.Recon C) c', t.labels = rc.labels → f (t, c') ≤ g t.c t.d ((t.iv, rc), c')) :
    wp (C.simBody pk mu δ ch1 ch2) c0 f ≤
      avg fun ivpre => avg fun nodes : Vector C.Key (C.revealed δ).length => avg fun coms => avg fun c =>
        avg fun cmult => avg fun d => wp (tail C mu δ ivpre nodes.toList coms c cmult) c0 (g c d) := by
  unfold Ctx.simBody
  simp only [bind_eq, pure_eq]
  rw [wp_bind, wp_bits]; refine avg_mono fun ivpre => ?_
  rw [wp_bind, (wUnif_bits _).vec]; refine avg_mono fun nodes => ?_
  rw [wp_bind, (wUnif_bits _).vec]; refine avg_mono fun coms => ?_
  rw [wp_bind, (wUnif_bits _).vec]; refine avg_mono fun c => ?_
  rw [wp_bind, (wUnif_bits _).vec]; refine avg_mono fun cmult => ?_
  rw [wp_bind, wp_bits]; refine avg_mono fun d => ?_
  rw [wp_bind, wUnif_gf.vec]; refine avg_le fun a => ?_
  rw [wp_bind, wUnif_gf.vec]; refine avg_le fun ut => ?_
  unfold tail
  simp only [wp_bind, wp_pure]
  refine wp_mono _ _ fun r1 => wp_mono _ _ fun r2 => wp_mono _ _ fun r3 => ?_
  exact hfg _ r3.1 _ rfl

theorem quiet_simBody (pk mu δ ch1 ch2) : Quiet (C.simBody pk mu δ ch1 ch2) := by
  unfold Ctx.simBody
  simp only [bind_eq, pure_eq]
  refine zero_bind (atMost_bits _ _) fun _ => zero_bind (zero_vec (atMost_bits _ _) _) fun _ =>
    zero_bind (zero_vec (atMost_bits _ _) _) fun _ => zero_bind (zero_vec (atMost_bits _ _) _) fun _ =>
    zero_bind (zero_vec (atMost_bits _ _) _) fun _ => zero_bind (atMost_bits _ _) fun _ =>
    zero_bind (zero_vec ((atMost_bits _ _).map _) _) fun _ =>
    zero_bind (zero_vec ((atMost_bits _ _).map _) _) fun _ =>
    zero_bind (zero_hash rfl _) fun _ => zero_bind (zero_uhash (fun _ h => h) _) fun _ =>
    zero_bind (zero_reconstruct (fun _ h => h) _ _ _ _ _ _ _) fun _ => trivial

/-- `c` occurs in one of the listed `H₂¹` inputs. -/
def HitC (L : List Query) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) : Prop :=
  ∃ q ∈ L, ∃ mu com cm p, q.inp = C.z1 mu com c cm p

theorem one_div_le {a b : Nat} (ha : 0 < a) (h : a ≤ b) : (1 : Rat) / b ≤ 1 / a := by
  have h1 : (0 : Rat) < a := Rat.natCast_pos.2 ha
  have h2 : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h
  have h3 : (0 : Rat) < b := by grind
  have h4 : (0 : Rat) < (a : Rat)⁻¹ := Rat.inv_pos.2 h1
  have h5 : (0 : Rat) < (b : Rat)⁻¹ := Rat.inv_pos.2 h3
  have h6 : (a : Rat) * ((a : Rat)⁻¹ * (b : Rat)⁻¹) ≤ b * ((a : Rat)⁻¹ * (b : Rat)⁻¹) :=
    Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.mul_pos h4 h5))
  have e1 : (a : Rat) * ((a : Rat)⁻¹ * (b : Rat)⁻¹) = 1 / b := by grind
  have e2 : (b : Rat) * ((a : Rat)⁻¹ * (b : Rat)⁻¹) = 1 / a := by grind
  rwa [e1, e2] at h6

theorem body_c (hP : Ctx.ParamsOK C.P) (pk mu δ ch1 ch2 c0) (L : List Query) :
    wp (C.simBody pk mu δ ch1 ch2) c0 (fun r => ind (HitC L r.1.c)) ≤ L.length * (1 / 2 ^ C.P.ell) := by
  refine Rat.le_trans (wp_simBody_le pk mu δ ch1 ch2 c0 (fun c _ _ => ind (HitC L c))
    fun _ _ _ _ => Rat.le_refl) ?_
  simp only [wp_const, avg_const]
  refine avg_ind_exists_le_mul L _ fun q _ => Rat.le_trans (avg_ind_le_of_unique ?_) ?_
  · rintro a b ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩; exact Ctx.z1_c_eq (h.symm.trans h')
  · have := one_div_le (a := 2 ^ C.P.ell) (b := card (Vector (BitVec C.P.ell) (C.P.tau - 1)))
      (Nat.two_pow_pos _) (by
        rw [card_vector, card_bitVec]
        have := hP.tau_ge
        exact Nat.le_self_pow (by omega) _)
    simpa [Rat.natCast_pow] using this

theorem all_tail (mu δ ivpre nodes coms c cmult c0) :
    All (fun r => r.1.2.labels.length = C.P.nmult ∧
      ∃ a, r.2.lookup (enc4 C (ivpre, mu)) = some a ∧ r.1.1 = a.setWidth 128)
      (run (tail C mu δ ivpre nodes coms c cmult) c0) := by
  unfold tail Ctx.hash
  rw [all_run_bind, all_run_bind]
  have key : ∀ (a : C.Ans) (c1 : Cache C.P.M), c1.lookup (enc4 C (ivpre, mu)) = some a →
      All (fun r => r.1.2.labels.length = C.P.nmult ∧
        ∃ a, r.2.lookup (enc4 C (ivpre, mu)) = some a ∧ r.1.1 = a.setWidth 128)
      (run ((C.uhash (a.setWidth 128)).bind fun uh =>
        (C.reconstruct (a.setWidth 128) uh δ coms nodes c cmult).bind fun rc => .pure (a.setWidth 128, rc)) c1) := by
    intro a c1 h1
    have hA : All (fun r : BitVec 128 × Ctx.Recon C => r.2.labels.length = C.P.nmult ∧ r.1 = a.setWidth 128)
        ((C.uhash (a.setWidth 128)).bind fun uh =>
        (C.reconstruct (a.setWidth 128) uh δ coms nodes c cmult).bind fun rc => .pure (a.setWidth 128, rc)) := by
      refine all_bind.2 (all_of_forall (fun uh => ?_) _)
      unfold Ctx.reconstruct
      simp only [bind_eq, pure_eq]
      refine all_bind.2 (all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => ?_) _)) _))
      exact ⟨by simp [Ctx.labels], rfl⟩
    exact ((hA.simulate _ c1).and (run_suffix _ c1)).mono fun r hr => ⟨hr.1.1, a, hr.2.2 _ _ h1, hr.1.2⟩
  exact all_run_ask (fun a h => key a _ h) fun _ a => key a _ (lookup_cons_self _ _ _)

theorem avg_clash (hP : Ctx.ParamsOK C.P) (iv : BitVec 128) (labels : List C.Key)
    (hl : labels.length = C.P.nmult) (m : Ctx.Masks C) :
    avg (fun d : BitVec C.P.ell => ind (Ctx.Masks.clash C ⟨iv, labels.map (· ^^^ d.setWidth _)⟩ m = true))
      ≤ ind (iv = m.iv) * (C.P.nmult / 2 ^ C.P.lam) := by
  by_cases h : iv = m.iv
  · rw [ind_true h, Rat.one_mul]
    have h0 := avg_ind_setWidth_mem hP.ell_ge ((labels.zip m.vals).map fun v => v.1 ^^^ v.2)
    refine Rat.le_trans (avg_mono fun d => ind_mono fun hc => ?_)
      (Rat.le_trans h0 (div_le_div_right' ?_ (Rat.natCast_le_natCast.2 ?_)))
    · simp only [Ctx.Masks.clash, Bool.and_eq_true, List.any_eq_true, List.zip_map_left, List.mem_map,
        beq_iff_eq] at hc ⊢
      obtain ⟨_, _, ⟨v, hv, rfl⟩, he⟩ := hc
      refine ⟨v, hv, ?_⟩
      simp only [Prod.map, id] at he
      rw [← he, bv_xor_cancel_left]
    · exact Rat.le_of_lt (Rat.pow_pos (by decide))
    · simp [hl]; omega
  · rw [ind_false h, Rat.zero_mul, ← avg_zero (α := BitVec C.P.ell)]
    exact avg_mono fun d => by rw [ind_false (by simp [Ctx.Masks.clash, h])]; exact Rat.le_refl

theorem body_clash (hP : Ctx.ParamsOK C.P) (pk mu δ ch1 ch2 c0) (ms : List (Ctx.Masks C)) :
    wp (C.simBody pk mu δ ch1 ch2) c0 (fun r => avgFun (enc4 C) r.2 fun H =>
      ind (¬Fat H ∧ ∃ m ∈ ms, (masksOf r.1).clash C m = true))
      ≤ ms.length * (C.P.lam / 2 ^ 128 * (C.P.nmult / 2 ^ C.P.lam)) := by
  refine Rat.le_trans (wp_simBody_le pk mu δ ch1 ch2 c0 (fun _ d r => avgFun (enc4 C) r.2 fun H =>
      ind (¬Fat H ∧ ∃ m ∈ ms, Ctx.Masks.clash C ⟨r.1.1, r.1.2.labels.map (· ^^^ d.setWidth _)⟩ m = true))
    fun t rc c' h => by simp only [masksOf, h]; exact Rat.le_refl) ?_
  refine Rat.le_trans (avg_mono (g := fun ivpre => avgFun (enc4 C) c0 fun H => lsum ms fun m =>
    ind (¬Fat H ∧ (H (ivpre, mu)).setWidth 128 = m.iv) * (C.P.nmult / 2 ^ C.P.lam)) fun ivpre => ?_) ?_
  · refine avg_le fun nodes => avg_le fun coms => avg_le fun c => avg_le fun cmult => ?_
    rw [← wp_avg_comm, ← wp_avgFun_const enc4_inj (tail C mu δ ivpre nodes.toList coms c cmult) c0]
    refine wp_mono_on (all_tail _ _ _ _ _ _ _ _) fun r ⟨hl, a, ha, hiv⟩ => ?_
    rw [← avgFun_avg_comm]
    refine avgFun_mono fun H hH => ?_
    rw [hH _ _ ha, ← hiv]
    by_cases hf : Fat H
    · simp [hf, ind_false not_false, lsum_zero]
    · simp only [hf, not_false_eq_true, true_and]
      exact Rat.le_trans (avg_ind_exists_le _ _) (lsum_mono fun m _ => avg_clash hP _ _ hl m)
  · rw [← avgFun_avg_comm]
    refine avgFun_le fun H _ => ?_
    rw [avg_lsum]
    refine lsum_le_length_mul fun m _ => ?_
    rw [avg_mul_right]
    refine Rat.mul_le_mul_of_nonneg_right (avg_iv H mu m.iv) ?_
    have := div_le_div_right' (c := 2 ^ C.P.lam) (Rat.le_of_lt (Rat.pow_pos (by decide)))
      (Rat.natCast_nonneg (a := C.P.nmult))
    simpa [Rat.div_def] using this

end SimBad
end Faest
