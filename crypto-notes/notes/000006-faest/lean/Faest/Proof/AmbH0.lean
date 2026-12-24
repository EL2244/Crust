import Faest.Proof.Events
import Faest.Proof.ProbSim
import Faest.Proof.ProbFun
import Faest.Proof.GFField
import Faest.Proof.Bits
/-! Ambiguous leaf commitments for FAEST (not EM): a statistical bound. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

private theorem ratLeOfEq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

/-- Keys `r`, `r'` collide at vector `i` with different seeds. -/
def Clash (C : Ctx) (iv : BitVec 128) (i : Nat) (r r' : C.Key) (uh : BitVec (3 * C.P.lam)) : Prop :=
  (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
    (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1

def BadU (C : Ctx) (iv : BitVec 128) (a : C.Ans) : Prop :=
  ∃ i, i < C.P.tau ∧ ∃ r r' : C.Key, C.Clash iv i r r' (a.setWidth _)

theorem setWidth_inj {m n : Nat} (h : m ≤ n) {a b : BitVec m} (e : a.setWidth n = b.setWidth n) : a = b := by
  apply bv_ext; intro i hi
  have := congrArg (·.getLsbD i) e
  simpa [BitVec.getLsbD_setWidth, show i < n by omega] using this

theorem clash_unique (hC : C.OK) (hem : C.P.em = false) (iv i r r') (u u' : BitVec (3 * C.P.lam))
    (h : C.Clash iv i r r' u) (h' : C.Clash iv i r r' u') : u = u' := by
  have hF := hC.field3 hem
  have hn : 3 * C.P.lam ≤ C.P.ncom := by simp [Params.ncom, hem]
  simp only [Clash, leafCommit, hem, Bool.false_eq_true, ite_false] at h h'
  have e1 := GF.ext (setWidth_inj hn h.1)
  have e2 := GF.ext (setWidth_inj hn h'.1)
  have hne := h.2
  generalize (C.prg r' iv (i + C.P.L - 1) (4 * C.P.lam)) = s' at *
  generalize (C.prg r iv (i + C.P.L - 1) (4 * C.P.lam)) = s at *
  have hd : (⟨(s'.extractLsb' 0 C.P.lam).setWidth (3 * C.P.lam)⟩ : GF _)
      + ⟨(s.extractLsb' 0 C.P.lam).setWidth (3 * C.P.lam)⟩ ≠ 0 := fun e =>
    hne (setWidth_inj (by omega) (congrArg GF.val (GF.add_eq_zero_iff.1 e)))
  have : (⟨u⟩ : GF (3 * C.P.lam)) = ⟨u'⟩ := GF.mul_left_cancel hd (by grind)
  exact congrArg GF.val this

theorem card_bv (n : Nat) : card (BitVec n) = 2 ^ n := by simp [card, Enum.elems]

theorem lsum_lt_half (n : Nat) :
    lsum (Enum.elems : List (BitVec n × BitVec n)) (fun p => ind (p.1.toNat < p.2.toNat))
      ≤ 2 ^ (2 * n) / 2 := by
  have h1 := avg_inj (fun p : BitVec n × BitVec n => (p.2, p.1)) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1) (fun p => ind (p.1.toNat < p.2.toNat))
  have h2 : avg (fun p : BitVec n × BitVec n =>
      ind (p.2.toNat < p.1.toNat) + ind (p.1.toNat < p.2.toNat)) ≤ 1 := avg_le fun p => by
    by_cases h : p.1.toNat < p.2.toNat
    · rw [ind_true h, ind_false (by omega)]; grind
    · rw [ind_false h]; have := ind_le_one (p.2.toNat < p.1.toNat); grind
  rw [avg_add, h1] at h2
  have hc : (card (BitVec n × BitVec n) : Rat) = 2 ^ (2 * n) := by
    rw [card_prod, card_bv, ← Nat.pow_add, Rat.natCast_pow]; congr 1; omega
  have hp : (0 : Rat) < 2 ^ (2 * n) := Rat.pow_pos (by decide)
  simp only [avg, hc] at h2
  generalize lsum _ _ = S at *
  generalize (2 : Rat) ^ (2 * n) = N at *
  have : S = S / N * N := by grind
  rw [this]
  have := Rat.mul_le_mul_of_nonneg_right (show S / N ≤ 1 / 2 by grind) (Rat.le_of_lt hp)
  grind

theorem badU_avg (hC : C.OK) (hem : C.P.em = false) (iv : BitVec 128) :
    avg (fun a => ind (C.BadU iv a)) ≤ (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) := by
  have hM : 3 * C.P.lam ≤ C.P.M := by unfold Params.M; omega
  have one : ∀ i, avg (fun a : C.Ans => ind (∃ p ∈ (Enum.elems : List (C.Key × C.Key)),
      p.1.toNat < p.2.toNat ∧ C.Clash iv i p.1 p.2 (a.setWidth _))) ≤ 1 / 2 ^ (C.P.lam + 1) := by
    intro i
    refine Rat.le_trans (avg_ind_exists_le _ _) ?_
    refine Rat.le_trans (lsum_mono (g := fun p : C.Key × C.Key =>
      ind (p.1.toNat < p.2.toNat) * (1 / 2 ^ (3 * C.P.lam))) fun p _ => ?_) ?_
    · simp only [ind_and]
      rw [avg_mul_left]
      apply Rat.mul_le_mul_of_nonneg_left _ (ind_nonneg _)
      rw [Reg.setWidth hM fun u => ind (C.Clash iv i p.1 p.2 u)]
      have := avg_ind_le_of_unique (clash_unique hC hem iv i p.1 p.2)
      rwa [card_bv, Rat.natCast_pow] at this
    · rw [lsum_mul_right]
      have hp (k : Nat) : (0 : Rat) < 2 ^ k := Rat.pow_pos (by decide)
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (lsum_lt_half _)
        (Rat.le_of_lt (by have := hp (3 * C.P.lam); rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.2 this))) ?_
      have e : (2 : Rat) ^ (3 * C.P.lam) = 2 ^ (2 * C.P.lam) * 2 ^ C.P.lam := by
        rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
      rw [e, Rat.pow_succ]
      have := hp (2 * C.P.lam); have := hp C.P.lam
      apply ratLeOfEq; grind
  have := avg_ind_exists_le_mul (List.range C.P.tau) _ fun i _ => one i
  refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (Rat.le_trans this (ratLeOfEq (by simp; grind)))
  rintro ⟨i, hi, r, r', h⟩
  refine ⟨i, List.mem_range.2 hi, ?_⟩
  rcases Nat.lt_trichotomy r.toNat r'.toNat with hl | hl | hl
  · exact ⟨(r, r'), Enum.complete _, hl, h⟩
  · rw [BitVec.eq_of_toNat_eq hl] at h; exact (h.2 rfl).elim
  · exact ⟨(r', r), Enum.complete _, hl, h.1.symm, h.2.symm⟩

theorem ambH0_queries (hC : C.OK) (hem : C.P.em = false) {α : Type} {p : Prog C.O α} {h}
    (hp : C.QB p h) :
    wp p [] (fun r => ind (C.AmbH0 r.2)) ≤ h .H0 * ((C.P.tau : Rat) / 2 ^ (C.P.lam + 1)) := by
  have h0 : (0 : Rat) ≤ (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) :=
    Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (badU_avg hC hem 0)
  have := potential_ro' [.H0] (by simp) (fun c => ind (C.AmbH0 c)) h
    (fun _ => (C.P.tau : Rat) / 2 ^ (C.P.lam + 1)) (fun _ => h0) (fun c q _ _ _ _ => by
      by_cases hq : ∃ iv : BitVec 128, q = ⟨.H0, toBits iv⟩
      · obtain ⟨iv, rfl⟩ := hq
        refine Rat.le_trans (avg_mono (g := fun a => ind (C.AmbH0 c) + ind (C.BadU iv a)) fun a =>
          Rat.le_trans (ind_mono ?_) (ind_or_le _ _)) ?_
        · rintro ⟨iv', a', hm, hb⟩
          rcases List.mem_cons.1 hm with e | hm
          · simp only [Prod.mk.injEq, Query.mk.injEq, true_and] at e
            obtain ⟨e1, rfl⟩ := e
            rw [toBits_injective e1] at hb
            exact .inr hb
          · exact .inl ⟨iv', a', hm, hb⟩
        · rw [avg_add, avg_const]
          have := badU_avg hC hem iv
          simp only [List.mem_singleton, ite_true]; grind
      · refine Rat.le_trans (avg_le (c := ind (C.AmbH0 c)) fun a => ind_mono ?_) (by split <;> grind)
        rintro ⟨iv', a', hm, hb⟩
        rcases List.mem_cons.1 hm with e | hm
        · exact (hq ⟨iv', (congrArg Prod.fst e).symm⟩).elim
        · exact ⟨iv', a', hm, hb⟩)
    (p := p) (n := h) (fun t _ => hp t) (c := []) (by simp [KeysNodup]) (by simp [count])
  rw [ind_false (p := C.AmbH0 []) (by rintro ⟨_, _, hm, _⟩; simp at hm)] at this
  simpa [lsum] using this

theorem ambH0_all (hC : C.OK) (hem : C.P.em = false) {α : Type} (p : Prog C.O α) :
    wp p [] (fun r => ind (C.AmbH0 r.2))
      ≤ ((2 ^ 128 : Nat) : Rat) * ((C.P.tau : Rat) / 2 ^ (C.P.lam + 1)) := by
  let enc : BitVec 128 → Query := fun iv => ⟨.H0, toBits iv⟩
  have hi : ∀ x y, enc x = enc y → x = y := fun x y e => toBits_injective (congrArg Query.inp e)
  let f : (BitVec 128 → C.Ans) → Rat := fun H => ind (∃ iv ∈ (Enum.elems : List (BitVec 128)), C.BadU iv (H iv))
  refine Rat.le_trans (wp_mono_on (g := fun r => avgFun enc r.2 f)
    (run_keysNodup p (c := []) (by simp [KeysNodup])) fun r hr => ?_) ?_
  · refine le_avgFun fun H hH => ind_mono ?_
    rintro ⟨iv, a, hm, hb⟩
    refine ⟨iv, Enum.complete _, ?_⟩
    rw [hH iv a (hr.lookup_of_mem hm)]; exact hb
  · rw [wp_avgFun_const hi, avgFun_nil, ← card_bv 128]
    refine avg_ind_exists_le_mul _ _ fun iv _ => ?_
    rw [avg_upd iv]
    simp only [upd_same]
    rw [avg_const]
    exact badU_avg hC hem iv

theorem ambH0_bound (hC : C.OK) (hem : C.P.em = false) {α : Type} {p : Prog C.O α} {h} (hp : C.QB p h) :
    wp p [] (fun r => ind (C.AmbH0 r.2))
      ≤ (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1) := by
  have h1 := ambH0_queries hC hem hp
  have h2 := ambH0_all hC hem p
  rw [Rat.natCast_mul]
  generalize (2 ^ 128 : Nat) = N at *
  rcases Nat.le_total (h .H0) N with hl | hl
  · rw [Nat.min_eq_left hl]; refine Rat.le_trans h1 (ratLeOfEq (by grind))
  · rw [Nat.min_eq_right hl]; refine Rat.le_trans h2 (ratLeOfEq (by grind))

end Ctx
end Faest
