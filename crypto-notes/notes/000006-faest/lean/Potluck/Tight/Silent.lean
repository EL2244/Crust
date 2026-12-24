import Potluck.Tight.Defs
import Faest.Proof.VoleTables
import Faest.Proof.HashLin
/-! Silent offsets, and the entropy of a decoy. -/
namespace Faest.Tight
open Ctx
variable {C : Ctx}

namespace Silent
variable {n : Nat}

def Linear (f : BitVec n → Bool) : Prop := ∀ a b, f (a ^^^ b) = (f a ^^ f b)

theorem Linear.zero {f : BitVec n → Bool} (h : Linear f) : f 0#n = false := by simpa using h 0 0

theorem Linear.matVec {f : BitVec n → Bool} (h : Linear f) (G : Vector (BitVec n) n) (x) :
    f (matVec G x) = parity n fun j => x.getLsbD j && f (G.getD j 0) := by
  have e (g : Nat → BitVec n) (k) : f (bvSum k g) = parity k fun j => f (g j) := by
    induction k with
    | zero => exact h.zero
    | succ k ih => rw [bvSum_succ, h, ih, parity_succ]
  rw [matVec_eq_bvSum, e]
  exact parity_congr fun j _ => by cases x.getLsbD j <;> simp [h.zero]

def step (G : Vector (BitVec n) n) (f : BitVec n → Bool) : Vector (BitVec n) n :=
  match G.toList.find? f with
  | none => G
  | some v => G.map fun g => if f g then g ^^^ v else g

theorem step_spec {f : BitVec n → Bool} (h : Linear f) (G) : ∃ z, ∀ x, f (matVec (step G f) x) = false ∧
    (matVec (step G f) x = matVec G x ∨ matVec (step G f) x = matVec G (x ^^^ z)) := by
  unfold step
  cases e : G.toList.find? f with
  | none =>
    refine ⟨0, fun x => ⟨?_, .inl rfl⟩⟩
    rw [h.matVec]
    refine parity_false fun j hj => ?_
    have := List.find?_eq_none.1 e G[j] (by simp)
    rw [vec_getD_eq _ _ hj]; simp_all
  | some v =>
    have hv := List.find?_some e
    obtain ⟨k, hk, ek⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 (List.mem_of_find?_eq_some e))
    refine ⟨.twoPow n k, fun x => ?_⟩
    have m : matVec (G.map fun g => if f g then g ^^^ v else g) x = matVec G x ^^^ if f (matVec G x) then v else 0 := by
      rw [h.matVec, ← bvSum_ite, matVec_eq_bvSum, matVec_eq_bvSum, ← bvSum_xor]
      refine bvSum_congr fun j hj => ?_
      rw [vec_getD_eq _ _ hj, vec_getD_eq _ _ hj, Vector.getElem_map]
      cases x.getLsbD j <;> cases f G[j] <;> simp
    dsimp only
    rw [m, matVec_xor, matVec_twoPow _ hk, vec_getD_eq _ _ hk, ek, h]
    cases f (matVec G x) <;> simp [hv, h.zero]

theorem fold_spec {fs : List (BitVec n → Bool)} (h : ∀ f ∈ fs, Linear f) (G x) :
    (∃ y, matVec (fs.foldl step G) x = matVec G y) ∧ ∀ f ∈ fs, f (matVec (fs.foldl step G) x) = false := by
  induction fs generalizing G with
  | nil => exact ⟨⟨x, rfl⟩, nofun⟩
  | cons f fs ih =>
    obtain ⟨⟨y, e⟩, r⟩ := ih (fun g hg => h g (.tail _ hg)) (step G f)
    obtain ⟨z, hz⟩ := step_spec (h f (.head _)) G
    refine ⟨(hz y).2.elim (⟨_, e.trans ·⟩) (⟨_, e.trans ·⟩), List.forall_mem_cons.2 ⟨?_, r⟩⟩
    rw [List.foldl_cons, e]; exact (hz y).1

/-- Each linear condition at most doubles the probability of an event. -/
theorem fold_rare {fs : List (BitVec n → Bool)} (h : ∀ f ∈ fs, Linear f) (R : BitVec n → Prop) (G) :
    (avg fun x => ind (R (matVec (fs.foldl step G) x))) ≤ 2 ^ fs.length * avg fun x => ind (R (matVec G x)) := by
  induction fs generalizing G with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨z, hz⟩ := step_spec (h f (.head _)) G
    rw [List.length_cons, Rat.pow_succ, Rat.mul_assoc]
    refine Rat.le_trans (ih (fun g hg => h g (.tail _ hg)) (step G f)) (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg (by decide)))
    have a := avg_ind_or_le (fun x => R (matVec G x)) fun x => R (matVec G (x ^^^ z))
    rw [Reg.xor_right z fun x => ind (R (matVec G x))] at a
    rw [show ∀ t : Rat, 2 * t = t + t by clear ih hz a; grind]
    exact Rat.le_trans (avg_mono fun x => ind_mono fun r => (hz x).2.imp (· ▸ r) (· ▸ r)) a

theorem matVec_id (x : BitVec n) : matVec (.ofFn fun i : Fin n => BitVec.twoPow n i) x = x := by
  rw [matVec_eq_bvSum]
  exact (bvSum_congr fun j hj => by rw [getD_ofFn _ _ hj]).trans (eq_bvSum_twoPow x).symm

theorem kernel_eq (fs : List (BitVec n → Bool)) : kernel fs = fs.foldl step (.ofFn fun i => .twoPow n i) := rfl

theorem bitsK_add {k} (a b : List (GF k)) (h : a.length = b.length) (t) :
    (bitsK (List.zipWith (· + ·) a b)).getD t false = ((bitsK a).getD t false ^^ (bitsK b).getD t false) := by
  have e (x : GF k) (l t) : (bitsK (x :: l)).getD t false = if t < k then x.val.getLsbD t else (bitsK l).getD (t - k) false := by
    rw [bitsK_cons, ← toBits_getD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, toBits_length]; split <;> rfl
  induction a generalizing b t with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b =>
      rw [List.zipWith_cons_cons, e, e, e]; split
      · exact BitVec.getLsbD_xor
      · exact ih b (Nat.succ.inj h) _

theorem phi_add (G : Good C) (s a b) (m) (hm : m < 10) : (phi C s (a ^^^ b))[m] = (phi C s a)[m] + (phi C s b)[m] := by
  simp only [phi, Vector.getElem_ofFn]
  rw [← GF.mk_xor, ← matVec_xor, ← concatBlocks_xor]
  refine congrArg (fun x => GF.mk (matVec _ x)) (concatBlocks_congr G.ok.params fun i hi => ?_)
  rw [← pmod_xor (Mi_ne G.ok.tables hi), ← clmul_xor_right, piece, extractLsb'_xor', idx_xor]; rfl

def noise (ch1 : C.Ans) (s : C.Chal) (ξ : Offset C) := C.voleHash (ch1.setWidth _) (.replicate _ 0) (phi C s ξ)

def forms (ch1 : C.Ans) (s : C.Chal) : List (Offset C → Bool) :=
  (List.range (4 * C.P.lam)).map fun t ξ => (bitsK (noise ch1 s ξ).toList).getD t false

theorem silent_eq (ch1 s x) : silent C ch1 s x = matVec (kernel (forms ch1 s)) x := rfl

theorem noise_add (G : Good C) (ch1 : C.Ans) (s a b) : noise ch1 s (a ^^^ b) = .zipWith (· + ·) (noise ch1 s a) (noise ch1 s b) := by
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_zipWith, ← GF.one_mul (noise ch1 s b)[j]]
  exact C.voleHash_add_smul _ 1 (fun i h => by rw [Vector.getElem_replicate, GF.one_mul, GF.add_zero])
    (fun i h => by rw [phi_add G, GF.one_mul]) j hj

theorem forms_linear (G : Good C) (ch1 : C.Ans) (s) : ∀ f ∈ forms ch1 s, Linear f := by
  refine List.forall_mem_map.2 fun t _ a b => ?_
  rw [noise_add G, Vector.toList_zipWith, bitsK_add _ _ (by simp only [Vector.length_toList])]

theorem count_bits (hP : ParamsOK C.P) (s : C.Chal) (k) : (List.range (C.P.lo k)).countP (fun j => C.idx s (C.P.blk j) ≠ 0) =
    ((List.range k).map fun i => if C.idx s i = 0 then 0 else C.P.d i).sum := by
  induction k with
  | zero => rw [Params.lo_zero]; rfl
  | succ k ih =>
    rw [Params.lo_succ hP, List.range_add, List.countP_append, ih, List.range_succ, List.map_append, List.sum_append_nat,
      List.countP_map, List.countP_congr (q := fun _ => C.idx s k ≠ 0) fun j hj => by
        simp only [Function.comp, Params.blk_lo_add hP (List.mem_range.1 hj)]]
    by_cases h : C.idx s k = 0 <;> simp [h]

theorem blocks_rare (hP : ParamsOK C.P) (s y : C.Chal) :
    (avg fun x => ind (∀ i < C.P.tau, C.idx s i ≠ 0 → C.idx x i = C.idx y i)) ≤
      (1 / 2) ^ ((List.range C.P.tau).map fun i => if C.idx s i = 0 then 0 else C.P.d i).sum := by
  have r : (List.finRange C.P.nD).map Fin.val = List.range C.P.nD := List.ext_getElem (by simp) (by simp)
  rw [← count_bits hP, Params.lo_tau hP, ← r, List.countP_map, List.countP_eq_length_filter]
  refine Rat.le_trans ?_ (avg_ind_forall_le (p := fun (j : Fin C.P.nD) b => b = y.getLsbD j) (by decide +kernel) _
    ((List.nodup_finRange _).filter _) fun j _ => by rw [avg_ind_eq]; decide +kernel)
  rw [← Reg.bvToFun]
  refine avg_mono fun x => ind_mono fun h j hj => ?_
  dsimp only
  rw [getLsbD_eq_idx hP x, getLsbD_eq_idx hP y, h _ (Params.blk_lt hP j.isLt) (of_decide_eq_true (List.mem_filter.1 hj).2)]

theorem phi_inj (G : Good C) {s a b} (e : phi C s a = phi C s b) (m : Fin 10) (i) (hi : i < C.P.tau) (hs : C.idx s i ≠ 0) :
    piece C a m i = piece C b m i := by
  have h : (phi C s a)[m.val] = (phi C s b)[m.val] := by rw [e]
  simp only [phi, Vector.getElem_ofFn, GF.mk.injEq] at h
  have h := congrArg (C.idx · i) (G.wtree _ _ h)
  have hT := G.ok.tables
  simp only [idx_concatBlocks G.ok.params _ hi, Nat.mod_eq_of_lt (pmod_Mi_lt hT hi _)] at h
  refine xor_eq_zero_iff.1 ((G.irred i hi _ (idx_lt s i) _ (Nat.xor_lt_two_pow (idx_lt _ i) (idx_lt _ i)) ?_).resolve_left hs)
  rw [clmul_xor_right, pmod_xor (Mi_ne hT hi)]; exact xor_eq_zero_iff.2 h

theorem pow_add' (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem pow_mul' (x : Rat) (a b : Nat) : (x ^ a) ^ b = x ^ (a * b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Rat.pow_succ, ih, Nat.mul_succ, pow_add']

theorem half_pow (a : Nat) : (2 : Rat) ^ a * (1 / 2) ^ a = 1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Rat.pow_succ, Rat.pow_succ]; generalize (2 : Rat) ^ a = x, (1 / 2 : Rat) ^ a = y at *; grind

theorem half_le {a b : Nat} (h : a ≤ b) : (1 / 2 : Rat) ^ b ≤ (1 / 2) ^ a := by
  induction h with
  | refl => exact Rat.le_refl
  | @step b _ ih =>
    have : 0 ≤ (1 / 2 : Rat) ^ b := Rat.pow_nonneg (by decide +kernel)
    rw [Rat.pow_succ]; generalize (1 / 2 : Rat) ^ b = x, (1 / 2 : Rat) ^ a = y at *; grind

theorem phi_rare (G : Good C) {s} (hs : far C s = true) (b) :
    (avg fun a => ind (phi C s a = phi C s b)) ≤ (1 / 2) ^ (4 * C.P.lam + 2 * C.P.lam) := by
  have h := avg_ind_forall_le (Rat.pow_nonneg (by decide +kernel)) _ (List.nodup_finRange 10)
    fun m _ => blocks_rare G.ok.params s (b.extractLsb' (m.val * C.P.nD) _)
  rw [← Reg.fst.comp (Reg.chunks (m := 10 * C.P.nD) 10 C.P.nD 0 (Nat.le_refl _)), pow_mul', List.length_finRange] at h
  have hs := of_decide_eq_true hs
  exact Rat.le_trans (Rat.le_trans (avg_mono fun a => ind_mono fun e m _ => phi_inj G e m) h) (half_le (by omega))

end Silent
open Silent

theorem silent_spec (G : Good C) (ch1 s x) :
    C.voleHash (BitVec.setWidth _ ch1) (.replicate _ 0) (phi C s (silent C ch1 s x)) = .replicate _ 0 := by
  have z : noise ch1 s 0#_ = .replicate _ 0 := by
    have := noise_add G ch1 s 0 0
    rw [BitVec.xor_self] at this; rw [this]
    exact Vector.ext fun j hj => by rw [Vector.getElem_zipWith, GF.add_self, Vector.getElem_replicate]
  show noise ch1 s (silent C ch1 s x) = _
  rw [← z]
  refine Vector.toList_inj.1 (bitsK_inj (by simp only [Vector.length_toList])
    (List.ext_getElem (by simp only [bitsK_length, Vector.length_toList]) fun t h1 h2 => ?_))
  have m : _ ∈ forms ch1 s := List.mem_map_of_mem (a := t) (List.mem_range.2 (by rwa [bitsK_length, Vector.length_toList] at h1))
  have e := ((fold_spec (forms_linear G ch1 s) (.ofFn fun i => .twoPow _ i) x).2 _ m).trans (forms_linear G ch1 s _ m).zero.symm
  rw [← kernel_eq, ← silent_eq] at e
  rw [List.getElem_eq_getD false, List.getElem_eq_getD false]; exact e

theorem decoy_rare (G : Good C) (ch1) {s} (hs : far C s = true) (a a') :
    (avg fun x => ind (decoyOf C s (silent C ch1 s x) a = a')) ≤ 1 / 2 ^ (2 * C.P.lam) := by
  have p : (0 : Rat) < 2 ^ (2 * C.P.lam) := Rat.pow_pos (by decide)
  refine (Classical.em (∃ y, decoyOf C s (silent C ch1 s y) a = a')).elim (fun ⟨y, hy⟩ => ?_)
    fun h => avg_le fun x => by rw [ind_false fun e => h ⟨x, e⟩]; exact Rat.le_of_lt (one_div_pos p)
  have h := fold_rare (forms_linear G ch1 s) (phi C s · = phi C s (silent C ch1 s y)) (.ofFn fun i => .twoPow _ i)
  simp only [matVec_id, ← kernel_eq, ← silent_eq] at h
  have h := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (phi_rare G hs _) (Rat.pow_nonneg (by decide)))
  rw [forms, List.length_map, List.length_range, pow_add', ← Rat.mul_assoc, half_pow, Rat.one_mul] at h
  rw [Rat.div_def, Rat.one_mul, Rat.inv_eq_of_mul_eq_one (half_pow _)]
  refine Rat.le_trans (avg_mono fun x => ind_mono fun e => ?_) h
  refine C.voleHash_mask_inj _ _ (fun i hi => ?_) ((silent_spec G ch1 s x).trans (silent_spec G ch1 s y).symm)
  have e := congrArg (fun v : Vector C.K 7 => (v[i]'(by omega)).val) (e.trans hy.symm)
  simp only [decoyOf, Vector.getElem_ofFn, ite_eq_right (show i ≠ 6 by omega), GF.val_add, BitVec.xor_right_inj,
    vec_getD_eq _ i (show i < 10 by omega)] at e
  exact GF.ext e

end Faest.Tight
