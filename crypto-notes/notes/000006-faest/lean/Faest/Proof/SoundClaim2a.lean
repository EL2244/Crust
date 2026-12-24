import Faest.Proof.SoundDefs
import Faest.Proof.VoleT3
namespace Faest

/-- Subtypes of finite types. -/
@[instance_reducible]
noncomputable def enumSub {α : Type} [Enum α] (p : α → Prop) : Enum {a // p a} :=
  open Classical in
  ⟨Enum.elems.filterMap fun a => if h : p a then some ⟨a, h⟩ else none,
    List.Pairwise.filterMap (R := (· ≠ ·)) _ (fun a a' hne b hb b' hb' e => by
      split at hb <;> split at hb' <;> simp at hb hb'
      subst hb hb'; exact hne (congrArg Subtype.val e)) Enum.nodup,
    fun a => List.mem_filterMap.2 ⟨a.1, Enum.complete _, by simp [a.2]⟩⟩

theorem avg_tri {ι β : Type} [Enum ι] [Enum β] [Nonempty β] (x : ι) {p q : (ι → β) → Prop} {ρ : Rat}
    (hq : ∀ g b, q (upd g x b) → q g) (hp : ∀ g, avg (fun b => ind (p (upd g x b))) ≤ ρ) :
    avg (fun g => ind (p g ∧ q g)) ≤ ρ * avg fun g => ind (q g) := by
  rw [avg_upd x, ← avg_mul_left]
  refine avg_mono fun g => ?_
  by_cases h : q g
  · rw [ind_true h, Rat.mul_one]
    exact Rat.le_trans (avg_mono fun b => ind_mono fun h => h.1) (hp g)
  · rw [ind_false h, Rat.mul_zero]
    exact avg_le fun b => by rw [ind_false fun h' => h (hq g b h'.2)]; exact Rat.le_refl

theorem avg_ind_le_of_fiber {β γ : Type} [Enum β] [Nonempty β] {p : β → Prop} (φ : β → γ) {r : Rat}
    (hr : 0 ≤ r) (h : ∀ v, avg (fun b => ind (φ b = v)) ≤ r) (hp : ∀ b b', p b → p b' → φ b = φ b') :
    avg (fun b => ind (p b)) ≤ r := by
  by_cases he : ∃ b, p b
  · obtain ⟨b0, h0⟩ := he
    exact Rat.le_trans (avg_mono fun b => ind_mono fun hb => hp b b0 hb h0) (h _)
  · exact avg_le fun b => by rw [ind_false fun h' => he ⟨b, h'⟩]; exact hr

/-- Bit `m` of each of `n` strings. -/
def transp {n M k : Nat} (w : Fin n → BitVec M) (m : Fin k) : BitVec n :=
  bvOfFn n fun e => if h : e < n then (w ⟨e, h⟩).getLsbD m else false

theorem Reg.transp {n M k : Nat} (hk : k ≤ M) : Reg (transp (n := n) (M := M) (k := k)) := by
  have h1 : Reg (fun (w : Fin n → BitVec M) (e : Fin n) (m : Fin k) => (w e).getLsbD m) :=
    Reg.funMap (f := fun _ (x : BitVec M) (m : Fin k) => x.getLsbD m) fun _ =>
      Reg.selectBits (fun m : Fin k => m.val) (fun m => by have := m.isLt; omega) fun _ _ h => Fin.ext h
  have h2 : Reg (fun (b : Fin n → Fin k → Bool) (m : Fin k) =>
      bvOfFn n fun e => if h : e < n then b ⟨e, h⟩ m else false) :=
    Reg.of_bij (fun a b h => by
      funext e m
      have := congrArg (fun f => (f m).getLsbD e) h
      simpa [getLsbD_bvOfFn, e.isLt] using this)
    fun g => ⟨fun e m => (g m).getLsbD e, by
      funext m; apply bv_ext; intro e he; simp [he]⟩
  exact h2.comp h1

namespace Ctx
variable {C : Ctx}

/-- Mask shares as a function of the free gate bits. -/
def qbOf (base : Fin 10 → C.K) (φ : BitVec C.P.nmult → C.Key) (g : Fin 10 → BitVec C.P.nmult) :
    Vector C.K 10 := Vector.ofFn fun m => base m + ⟨φ (g m)⟩

theorem qbOf_upd_ne (base φ) (g : Fin 10 → BitVec C.P.nmult) (x : Fin 10) (b) {i : Nat} (hi : i < 10)
    (h : i ≠ x.val) : (qbOf (C := C) base φ (upd g x b))[i] = (qbOf base φ g)[i] := by
  simp only [qbOf, Vector.getElem_ofFn]; rw [upd_ne _ _ fun e => h (congrArg Fin.val e)]

theorem qbOf_upd_self (base φ) (g : Fin 10 → BitVec C.P.nmult) (i : Nat) (hi : i < 10) (b) :
    (qbOf (C := C) base φ (upd g ⟨i, hi⟩ b))[i] = base ⟨i, hi⟩ + ⟨φ b⟩ := by
  simp [qbOf, upd]

theorem gf_add_cancel {a b c : C.K} (h : a + b = a + c) : b = c := by
  have : a + (a + b) = a + (a + c) := by rw [h]
  rwa [← GF.add_assoc, ← GF.add_assoc, GF.add_self, GF.zero_add, GF.zero_add] at this

theorem acc_core (pk) (Q : Vector C.K C.P.ell) (y : Msg2 C) (x : Msg3 C) (Δ : C.K) (base φ)
    (T : Fin 4 → C.K) {r0 r1 : Rat} (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (h0 : ∀ v, avg (fun g : BitVec C.P.nmult => ind (φ g = v)) ≤ r0)
    (h1 : ∀ v, avg (fun g : BitVec C.P.nmult => ind (φ g = v)) ≤ r1) (n : Nat) (hn : n ≤ 4) :
    avg (fun g => ind ((∀ j (h : j < 4), j < n → (C.voleHash y.ch1 Q (qbOf base φ g))[j] = T ⟨j, h⟩) ∧
      C.owfVerify pk y.d Q (qbOf base φ g) x.ch2 Δ x.a = x.a0)) ≤ r0 * r1 ^ n := by
  induction n with
  | zero =>
    have := avg_tri (0 : Fin 10) (q := fun _ => True) (ρ := r0)
      (p := fun g => C.owfVerify pk y.d Q (qbOf base φ g) x.ch2 Δ x.a = x.a0) (fun _ _ _ => trivial)
      fun g => avg_ind_le_of_fiber φ hr0 h0 fun b b' hb hb' => by
        have := owfVerify_mask0_inj pk y.d Q (q := qbOf base φ (upd g 0 b)) (q' := qbOf base φ (upd g 0 b'))
          (fun i hi h1 => by
            rw [qbOf_upd_ne _ _ _ _ _ _ (by simp; omega), qbOf_upd_ne _ _ _ _ _ _ (by simp; omega)])
          x.ch2 Δ x.a (hb.trans hb'.symm)
        rw [show (0 : Fin 10) = ⟨0, by omega⟩ from rfl, qbOf_upd_self, qbOf_upd_self] at this
        exact congrArg GF.val (gf_add_cancel this)
    simp only [ind_true trivial, avg_const, and_true] at this
    refine Rat.le_trans (avg_mono fun g => ind_mono fun h => h.2) ?_
    simpa using this
  | succ n ih =>
    have hn4 : n < 4 := by omega
    have := avg_tri (⟨6 + n, by omega⟩ : Fin 10) (ρ := r1)
      (p := fun g => (C.voleHash y.ch1 Q (qbOf base φ g))[n] = T ⟨n, hn4⟩)
      (q := fun g => (∀ j (h : j < 4), j < n → (C.voleHash y.ch1 Q (qbOf base φ g))[j] = T ⟨j, h⟩) ∧
        C.owfVerify pk y.d Q (qbOf base φ g) x.ch2 Δ x.a = x.a0)
      (fun g b h => by
        have e : ∀ i (hi : i < 6), (qbOf base φ (upd g ⟨6 + n, by omega⟩ b))[i] = (qbOf base φ g)[i] :=
          fun i hi => qbOf_upd_ne _ _ _ _ _ _ (by simp; omega)
        refine ⟨fun j hj hjn => ?_, by rw [← owfVerify_congr_mask pk y.d Q (q := qbOf base φ (upd g ⟨6 + n, by omega⟩ b)) e]; exact h.2⟩
        have := C.voleHash_last4 y.ch1 Q (m := qbOf base φ (upd g ⟨6 + n, by omega⟩ b))
          (m' := qbOf base φ g) e j hj
        rw [qbOf_upd_ne _ _ _ _ _ _ (by simp; omega), h.1 j hj hjn, GF.add_comm (T _),
          GF.add_comm (C.voleHash _ _ _)[j]] at this
        exact (gf_add_cancel this).symm)
      fun g => avg_ind_le_of_fiber φ hr1 h1 fun b b' hb hb' => by
        have := C.voleHash_last4 y.ch1 Q (m := qbOf base φ (upd g ⟨6 + n, by omega⟩ b))
          (m' := qbOf base φ (upd g ⟨6 + n, by omega⟩ b')) (fun i hi => by
            rw [qbOf_upd_ne _ _ _ _ _ _ (by simp; omega), qbOf_upd_ne _ _ _ _ _ _ (by simp; omega)]) n hn4
        rw [hb, hb', qbOf_upd_self, qbOf_upd_self] at this
        exact congrArg GF.val (gf_add_cancel (gf_add_cancel this))
    refine Rat.le_trans (avg_mono fun g => ind_mono fun h =>
      ⟨h.1 n hn4 (by omega), fun j hj hjn => h.1 j hj (by omega), h.2⟩) (Rat.le_trans this ?_)
    have := Rat.mul_le_mul_of_nonneg_left (ih (by omega)) hr1
    rw [Rat.pow_succ]; grind

/-- Changing `H` at the gate points in `mask` to the values `w`. -/
theorem resp_qbar (F : Fam C) (δ : C.Chal) (mask : BitVec C.P.nmult) (H H' : C.F5)
    (w : Fin C.P.nmult → C.Ans)
    (h : ∀ e (he : e < C.P.nmult), H' (F.iv, BitVec.ofNat 32 e, F.lab δ e) =
      if mask.getLsbD e then w ⟨e, he⟩ else H (F.iv, BitVec.ofNat 32 e, F.lab δ e)) :
    (F.resp H' δ).qbar = qbOf (fun m => (C.maskShares (F.Y δ) fun m =>
      (C.gateRow ((C.labels (F.Y δ)).zipIdx.map fun le => C.h5val H F.iv le.2 le.1) m &&& ~~~mask) ^^^
        (C.gamma δ &&& F.cmult.getD m 0))[m]) (fun g => matVec C.T.Wgate (g &&& mask)) (transp w) := by
  apply Vector.ext; intro m hm
  unfold Fam.resp verifierMasks qbOf
  simp only [Vector.getElem_ofFn, Fin.getElem_fin]
  rw [maskShares_get _ _ hm, maskShares_get _ _ hm]
  apply GF.ext
  simp only [GF.val_add]
  rw [BitVec.xor_assoc, ← matVec_xor]
  refine congrArg (fun z => _ ^^^ matVec C.T.Wgate z) ?_
  apply bv_ext; intro e he
  have hl : e < (C.labels (F.Y δ)).length := by rw [labels_length]; exact he
  have := h e he
  unfold Fam.lab at this
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, dite_true, transp,
    getLsbD_bvOfFn, he, decide_true, Bool.true_and, getLsbD_gateRow _ _ he,
    getD_zipIdx_map _ _ _ hl 0, h5val, this]
  cases mask.getLsbD e <;> simp [hm, Bool.xor_comm]

theorem acc_imp {pk} {ρ : C.Chal → Recon C} {y : Msg2 C} {x : Msg3 C} {δ} (h : C.Acc pk ρ y x δ) :
    (∀ j (hj : j < 4), j < 4 → (C.voleHash y.ch1 (ρ δ).Q (ρ δ).qbar)[j] = y.D[j] + C.delta δ * y.ut[j]) ∧
      C.owfVerify pk y.d (ρ δ).Q (ρ δ).qbar x.ch2 (C.delta δ) x.a = x.a0 := by
  refine ⟨fun j hj _ => ?_, h.2⟩
  have := h.1
  unfold InA at this
  rw [← this, dTilde_getElem _ _ _ _ _ hj, GF.add_assoc, GF.add_self, GF.add_zero]

private theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem resp_Q (F : Fam C) (H : C.F5) (δ : C.Chal) : (F.resp H δ).Q = C.liftRows (F.Y δ) := rfl

theorem acc_prob (hC : C.OK) (pk) (c : Cache C.P.M) (F : Fam C) (y : Msg2 C) (x : Msg3 C) (δ : C.Chal)
    (mask : BitVec C.P.nmult)
    (hun : ∀ e, e < C.P.nmult → mask.getLsbD e = true →
      c.lookup ⟨.H5, C.h5Input F.iv e (F.lab δ e)⟩ = none)
    {r0 r1 : Rat} (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (h0 : ∀ v, avg (fun g : BitVec C.P.nmult => ind (matVec C.T.Wgate (g &&& mask) = v)) ≤ r0)
    (h1 : ∀ v, avg (fun g : BitVec C.P.nmult => ind (matVec C.T.Wgate (g &&& mask) = v)) ≤ r1) :
    avgFun C.enc5 c (fun H => ind (C.Acc pk (F.resp H) y x δ)) ≤ r0 * r1 ^ 4 := by
  have hlt := hC.params.nmult_lt
  letI : Enum {e : Fin C.P.nmult // mask.getLsbD e = true} := enumSub _
  obtain ⟨pt, hp⟩ : ∃ pt : {e : Fin C.P.nmult // mask.getLsbD e = true} → C.D5,
    ∀ e, pt e = (F.iv, BitVec.ofNat 32 e.1.val, F.lab δ e.1.val) := ⟨_, fun _ => rfl⟩
  have hpt : ∀ i j, pt i = pt j → i = j := fun i j h => by
    rw [hp, hp] at h
    have := ofNat32_inj (Nat.lt_trans i.1.isLt hlt) (Nat.lt_trans j.1.isLt hlt) (congrArg (·.2.1) h)
    exact Subtype.ext (Fin.ext this)
  rw [avgFun_updOn (pt := pt) hpt fun i => by rw [hp]; exact hun _ i.1.isLt i.2]
  refine avgFun_le fun H _ => ?_
  have e1 := Reg.restrict (β := C.Ans)
    (pt := fun i : {e : Fin C.P.nmult // mask.getLsbD e = true} => i.1) (fun _ _ h => Subtype.ext h)
    fun v => ind (C.Acc pk (F.resp (updOn H pt v)) y x δ)
  refine Rat.le_trans (rat_le_of_eq e1.symm) ?_
  have hM : 10 ≤ C.P.M := by unfold Params.M; omega
  have core := acc_core pk (C.liftRows (F.Y δ)) y x (C.delta δ)
    (fun m => (C.maskShares (F.Y δ) fun m =>
      (C.gateRow ((C.labels (F.Y δ)).zipIdx.map fun le => C.h5val H F.iv le.2 le.1) m &&& ~~~mask) ^^^
        (C.gamma δ &&& F.cmult.getD m 0))[m]) (fun g => matVec C.T.Wgate (g &&& mask))
    (fun j => y.D[j.val] + C.delta δ * y.ut[j.val]) hr0 hr1 h0 h1 4 (Nat.le_refl _)
  refine Rat.le_trans ?_ (Rat.le_trans (rat_le_of_eq (Reg.transp hM _)) core)
  refine avg_mono fun w => ind_mono fun h => ?_
  have h := acc_imp h
  rw [resp_Q, resp_qbar F δ mask H _ w] at h
  · exact h
  · intro e he
    cases hme : mask.getLsbD e
    · rw [updOn_ne]
      · rfl
      · intro i h
        rw [hp] at h
        have := ofNat32_inj (Nat.lt_trans i.1.isLt hlt) (Nat.lt_trans he hlt) (congrArg (·.2.1) h)
        have h2 := i.2; rw [this, hme] at h2; cases h2
    · have := updOn_pt H hpt (fun i => w i.1) ⟨⟨e, he⟩, hme⟩
      rw [hp] at this
      exact this

end Ctx
end Faest
