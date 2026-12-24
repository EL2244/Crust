import Faest.Proof.SoundClaim2a
import Faest.Proof.GFField
namespace Faest
open Classical

theorem rat_inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, Rat.inv_zero]; exact Rat.le_refl
  · exact Rat.le_of_lt (Rat.inv_pos.2 (by grind))

theorem sum_inv_class {α β : Type} [DecidableEq β] (l : List α) (p : α → Prop) (f : α → β) (L : List β)
    (hL : ∀ a, f a ∈ L) :
    lsum l (fun a => ind (p a) * (1 / ((l.filter fun a' => decide (p a' ∧ f a' = f a)).length : Rat)))
      ≤ L.length := by
  let cnt : β → Rat := fun b => ((l.filter fun a' => decide (p a' ∧ f a' = b)).length : Rat)
  have hc : ∀ b, 0 ≤ 1 / cnt b := fun b => by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_nonneg Rat.natCast_nonneg
  have h1 : lsum l (fun a => ind (p a) * (1 / cnt (f a))) ≤
      lsum l fun a => lsum L fun b => ind (p a ∧ f a = b) * (1 / cnt b) := by
    apply lsum_mono; intro a _
    have := le_lsum_of_mem (f := fun b => ind (p a ∧ f a = b) * (1 / cnt b))
      (fun b _ => Rat.mul_nonneg (ind_nonneg _) (hc b)) (hL a)
    simpa using this
  refine Rat.le_trans h1 ?_
  rw [lsum_comm]
  have h2 : ∀ b ∈ L, lsum l (fun a => ind (p a ∧ f a = b) * (1 / cnt b)) ≤ 1 := by
    intro b _
    rw [lsum_mul_right]
    have : lsum l (fun a => ind (p a ∧ f a = b)) = cnt b := by
      have := lsum_ind_eq_countP l (fun a => decide (p a ∧ f a = b))
      simp only [decide_eq_true_eq] at this
      rw [this, List.countP_eq_length_filter]
    rw [this]
    by_cases h0 : cnt b = 0
    · rw [h0, Rat.zero_mul]; decide
    · rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ h0]; exact Rat.le_refl
  have := lsum_le_length_mul h2
  rwa [Rat.mul_one] at this

theorem claim2_arith (n w : Nat) (hn : 1 ≤ n) :
    (n : Rat) * (1 / ((n * 2 ^ w : Nat) : Rat)) ^ 4 ≤ 1 / 2 ^ (4 * w) := by
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  have hp : (0 : Rat) < 2 ^ w := Rat.pow_pos (by decide)
  have e : (2 : Rat) ^ (4 * w) = (2 ^ w) ^ 4 := by
    rw [show 4 * w = w + w + w + w by omega, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
      Lean.Grind.Semiring.pow_add]; grind
  rw [e]; push_cast
  generalize (2 : Rat) ^ w = t at hp
  generalize (n : Rat) = m at hn'
  have hm0 : m ≠ 0 := by grind
  have ht0 : t ≠ 0 := by grind
  have hi : 0 ≤ m⁻¹ := rat_inv_nonneg (by grind)
  have hi1 : m⁻¹ ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_left hn' hi
    rwa [Rat.mul_one, Rat.inv_mul_cancel _ hm0] at this
  have hti : 0 ≤ 1 / t ^ 4 := by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_nonneg (Rat.pow_nonneg (by grind))
  have e2 : m * (1 / (m * t)) ^ 4 = (m⁻¹ * m⁻¹ * m⁻¹) * (1 / t ^ 4) := by grind
  have h2 : m⁻¹ * m⁻¹ ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_left hi1 hi; grind
  have h3 : m⁻¹ * m⁻¹ * m⁻¹ ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_right h2 hi; grind
  rw [e2]
  have := Rat.mul_le_mul_of_nonneg_right h3 hti
  rwa [Rat.one_mul] at this

namespace Ctx
variable {C : Ctx}

theorem gate_prob {β : Type} (mask : BitVec C.P.nmult) (L : List β) (hL : L.Nodup) (hne : L ≠ [])
    (ψ : β → C.K) (hi : ∀ a b, ψ a = ψ b → a = b)
    (him : ∀ b ∈ L, ∃ g, matVec C.T.Wgate (g &&& mask) = (ψ b).val) (v) :
    avg (fun g : BitVec C.P.nmult => ind (matVec C.T.Wgate (g &&& mask) = v)) ≤ 1 / L.length := by
  have := avg_ind_hom_le (fun g : BitVec C.P.nmult => matVec C.T.Wgate (g &&& mask))
    (fun a b => by
      rw [← matVec_xor]; congr 1
      exact bv_ext fun i _ => by simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right])
    (L.map fun b => (ψ b).val) (nodup_map_of_inj hL fun a b h => hi a b (GF.ext h)) (by simpa using hne)
    (fun y hy => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact him b hb) v
  rwa [List.length_map] at this

/-- Keep the blocks whose offset is not `o`. -/
def Fam.res (F : Fam C) (o : C.Key) (δ : C.Chal) : C.Chal :=
  C.concatBlocks fun i => if F.o i ≠ o then C.idx δ i else 0

theorem idx_res (hP : ParamsOK C.P) (F : Fam C) (o δ) {i} (hi : i < C.P.tau) :
    C.idx (F.res o δ) i = if F.o i ≠ o then C.idx δ i else 0 :=
  idx_concatBlocks_of_lt hP hi (by split; exact idx_lt _ _; exact Params.N_pos _ _)

theorem equiv_iff (hP : ParamsOK C.P) (F : Fam C) (o δ δ') :
    C.Equiv F o δ δ' ↔ F.res o δ' = F.res o δ := by
  constructor
  · intro h; apply chal_ext hP; intro i hi
    rw [idx_res hP F o _ hi, idx_res hP F o _ hi]; split
    · exact (h i hi ‹_›).symm
    · rfl
  · intro h i hi hne
    have := congrArg (fun a => C.idx a i) h
    simp only [idx_res hP F o _ hi, ite_eq_left hne] at this; exact this.symm

noncomputable def Fam.resL (F : Fam C) (o : C.Key) : List C.Chal :=
  Enum.elems.filter fun a => decide (∀ i, i < C.P.tau → F.o i = o → C.idx a i = 0)

theorem res_mem (hP : ParamsOK C.P) (F : Fam C) (o δ) : F.res o δ ∈ F.resL o := by
  simp only [Fam.resL, List.mem_filter, Enum.complete, true_and, decide_eq_true_eq]
  intro i hi h; rw [idx_res hP F o _ hi, ite_eq_right (by simpa using h)]

theorem length_flatMap_prod {α β : Type} (l : List α) (m : List β) :
    (l.flatMap fun a => m.map fun b => (a, b)).length = l.length * m.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons,
      Nat.succ_mul]; omega

theorem xor_cancel_left' {n : Nat} {a b c : BitVec n} (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (a ^^^ ·) h
  simpa [← BitVec.xor_assoc] using this

theorem claim2_term (hC : C.OK) (pk) (c : Cache C.P.M) {F : Fam C} (hR : F.R.length = C.P.tau)
    (y : Msg2 C) (x : Msg3 C) (o : C.Key) (δ : C.Chal) (hz : C.InZ pk c F y.d o δ) :
    avgFun C.enc5 c (fun H => ind (C.Acc pk (F.resp H) y x δ)) ≤
      1 / (((Enum.elems : List C.Chal).filter fun δ' =>
        decide (C.InU pk c F y.d δ' ∧ F.res o δ' = F.res o δ)).length : Rat) *
      (1 / (((F.resL o).length * 2 ^ C.P.w : Nat) : Rat)) ^ 4 := by
  have hP := hC.params
  have hT := hC.tables
  have := hC.field
  obtain ⟨hv, hU, δ1, hne, hU1, he1⟩ := hz
  let cl := (Enum.elems : List C.Chal).filter fun δ' =>
    decide (C.InU pk c F y.d δ' ∧ F.res o δ' = F.res o δ)
  have mem_cl : ∀ δ', δ' ∈ cl ↔ C.InU pk c F y.d δ' ∧ C.Equiv F o δ δ' := fun δ' => by
    simp [cl, Enum.complete, equiv_iff hP]
  let mask : BitVec C.P.nmult :=
    bvOfFn _ fun e => decide (∃ δ' ∈ cl, (C.gamma (δ ^^^ δ')).getLsbD e = true)
  have hsub : ∀ δ' ∈ cl, ∀ g : BitVec C.P.nmult,
      (C.gamma (δ ^^^ δ') &&& g) &&& mask = C.gamma (δ ^^^ δ') &&& g := by
    intro δ' h g; apply bv_ext; intro e he
    simp only [BitVec.getLsbD_and, mask, getLsbD_bvOfFn, he, decide_true, Bool.true_and]
    by_cases hg : (C.gamma (δ ^^^ δ')).getLsbD e = true
    · rw [decide_eq_true ⟨δ', h, hg⟩, Bool.and_true]
    · simp [hg]
  have hvan : ∀ δ' ∈ cl, ∀ i, i < C.P.tau → F.o i ≠ o → C.idx (δ ^^^ δ') i = 0 := by
    intro δ' h i hi hn
    rw [idx_xor, ((mem_cl δ').1 h).2 i hi hn, Nat.xor_self]
  have hδ : δ ∈ cl := (mem_cl δ).2 ⟨hU, fun _ _ _ => rfl⟩
  have hδ1 : δ1 ∈ cl := (mem_cl δ1).2 ⟨hU1, he1⟩
  have inv_nn : ∀ n : Nat, (0 : Rat) ≤ 1 / (n : Rat) := fun n => by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_nonneg Rat.natCast_nonneg
  apply acc_prob hC pk c F y x δ mask _ (inv_nn _) (inv_nn _)
  · -- at least as many values as elements of the class
    have hb : C.Phi 0#_ (1#C.P.w) ≠ 0 := fun h => by
      have h2 := (Phi_inj hP hT (h.trans Phi_zero.symm)).2
      have h3 := congrArg (fun b : BitVec C.P.w => b.getLsbD 0) h2
      have := hP.w_pos
      simp at h3; omega
    refine gate_prob mask cl (Enum.nodup.filter _) (List.ne_nil_of_mem hδ)
      (fun δ' => C.Phi 0#_ (1#C.P.w) * C.delta (δ ^^^ δ'))
      (fun a b h => xor_cancel_left' (delta_inj hP hT (GF.mul_left_cancel hb h))) fun δ' h => ?_
    refine ⟨C.gamma (δ ^^^ δ') &&& C.fvec (C.Phi 0#_ (1#C.P.w)), ?_⟩
    rw [hsub δ' h, rank hP hT _ fun i _ => .inl (idx_zero' i)]
  · -- at least `n_J · 2^w` values
    have hs : C.delta (δ ^^^ δ1) ≠ 0 := fun h => by
      have h2 := delta_inj hP hT (h.trans delta_zero.symm)
      exact hne (xor_cancel_left' (h2.trans (BitVec.xor_self (x := δ)).symm))
    have := gate_prob mask ((F.resL o).flatMap fun a => (Enum.elems : List (BitVec C.P.w)).map fun b => (a, b))
      (nodup_flatMap_of (Enum.nodup.filter _)
        (fun a => nodup_map_of_inj Enum.nodup fun _ _ h => (Prod.mk.inj h).2)
        (by intro a b z ha hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
            obtain ⟨_, _, h⟩ := List.mem_map.1 hb
            exact (Prod.mk.inj h).1.symm))
      (List.ne_nil_of_mem (a := (F.res o δ, 0)) (List.mem_flatMap.2
        ⟨_, res_mem hP F o δ, List.mem_map.2 ⟨0, Enum.complete _, rfl⟩⟩))
      (fun p => C.Phi p.1 p.2 * C.delta (δ ^^^ δ1))
      (fun a b h => by
        have := Phi_inj hP hT (GF.mul_right_cancel hs h); exact Prod.ext this.1 this.2)
      (fun p hp => by
        obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
        simp only [Fam.resL, List.mem_filter, decide_eq_true_eq] at ha
        refine ⟨C.gamma (δ ^^^ δ1) &&& C.fvec (C.Phi a b), ?_⟩
        rw [hsub δ1 hδ1, rank hP hT b fun i hi => by
          by_cases h : F.o i = o
          · exact .inl (ha.2 i hi h)
          · exact .inr (hvan δ1 hδ1 i hi h)])
    rw [length_flatMap_prod] at this
    have e : (Enum.elems : List (BitVec C.P.w)).length = 2 ^ C.P.w := card_bitVec _
    rwa [e] at this
  · intro e he hm
    simp only [mask, getLsbD_bvOfFn, he, decide_true, Bool.true_and, decide_eq_true_eq] at hm
    obtain ⟨δ', h, hg⟩ := hm
    have ⟨hU', he'⟩ := (mem_cl δ').1 h
    rw [lookup_eq_none_iff']; intro a ha
    have h1 := hU'.2 e _ a he ha
    have h2 : F.lab δ' e = F.lab δ e ^^^ o := by
      have := labels_class hP hR F.c (δ := δ) (δ' := δ') (o := o) he' he
      rwa [ite_eq_left hg] at this
    rw [h2, BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, hv] at h1
    exact Bool.noConfusion h1

theorem claim2 (hC : C.OK) (pk) (c : Cache C.P.M) {F : Fam C} (hR : F.R.length = C.P.tau)
    (y : Msg2 C) (x : Msg3 C) (o : C.Key) :
    lsum (Enum.elems : List C.Chal) (fun δ => avgFun C.enc5 c fun H =>
      ind (C.InZ pk c F y.d o δ ∧ C.Acc pk (F.resp H) y x δ)) ≤ 1 / 2 ^ (4 * C.P.w) := by
  have hP := hC.params
  let r : Rat := (1 / (((F.resL o).length * 2 ^ C.P.w : Nat) : Rat)) ^ 4
  have inv_nn : ∀ n : Nat, (0 : Rat) ≤ 1 / (n : Rat) := fun n => by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_nonneg Rat.natCast_nonneg
  have hr : 0 ≤ r := Rat.pow_nonneg (inv_nn _)
  have h1 := sum_inv_class (Enum.elems : List C.Chal) (C.InU pk c F y.d) (F.res o) (F.resL o)
    (res_mem hP F o)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 hr
  rw [← lsum_mul_right] at h2
  refine Rat.le_trans (lsum_mono fun δ _ => ?_) (Rat.le_trans h2 (claim2_arith _ _
    (List.length_pos_of_mem (res_mem hP F o 0))))
  by_cases hz : C.InZ pk c F y.d o δ
  · simp only [hz, true_and]
    rw [ind_true hz.2.1, Rat.one_mul]
    exact claim2_term hC pk c hR y x o δ hz
  · apply avgFun_le; intro H _
    rw [ind_false fun h => hz h.1]
    exact Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) (inv_nn _)) hr

end Ctx
end Faest
