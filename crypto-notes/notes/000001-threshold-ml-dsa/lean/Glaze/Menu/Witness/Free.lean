import Glaze.Menu.Proof.Free

/-! # Free places at the numbers of proofs/glaze-menu.md, and controls -/

noncomputable section

namespace Glaze.Menu.Witness

open Common

/-- The prime of 44 bits. -/
def P : ℕ := Samples.P
/-- The prime of 132 bits. -/
def Q : ℕ := Samples.Q

theorem two_le_P : 2 ≤ P := by norm_num [P]
theorem two_le_Q : 2 ≤ Q := by norm_num [Q]
instance : NeZero P := ⟨by have := two_le_P; omega⟩
instance : NeZero Q := ⟨by have := two_le_Q; omega⟩

section
variable {Q₂ n : ℕ} [NeZero Q₂] (p ce : Fin n → ℕ) [∀ k, NeZero (p k)] (free : Fin n → Bool)

/-- The left side of `FreeClaim` (b), with no further draw and with all numbers `cm` as the view. -/
def real (σ : Picks Q₂ p) : PMF (FreeValues p free × (Fin n → ℤ)) := do
  let u ← unif (Fin n → ZMod Q₂)
  pure (fun k => value p ce free σ u k, cm p ce free σ u)

/-- The right side. -/
def ideal (Q₂ : ℕ) : PMF (FreeValues p free × (Fin n → ℤ)) := do
  let w ← unif (FreeValues p free)
  let c ← each n fun k => interval 0 ((if free k then ce k else Q₂) - 1)
  pure (w, c)

omit [∀ k, NeZero (p k)] in
theorem mem_real (σ : Picks Q₂ p) (x : FreeValues p free × (Fin n → ℤ)) :
    x ∈ (real p ce free σ).support ↔ ∃ u, x = (fun k : {k // free k} => value p ce free σ u k, cm p ce free σ u) := by
  simp [real, PMF.monad_map_eq_map, eq_comm]

theorem mem_ideal (Q₂ : ℕ) (x : FreeValues p free × (Fin n → ℤ)) :
    x ∈ (ideal p ce free Q₂).support ↔ ∀ k, 0 ≤ x.2 k ∧ x.2 k ≤ ((if free k then ce k else Q₂) - 1 : ℕ) := by
  have e : ideal p ce free Q₂ = (unif (FreeValues p free)).bind fun w =>
      (each n fun k => interval 0 ((if free k then ce k else Q₂) - 1)).map (w, ·) := rfl
  rw [e, each_interval]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
  constructor
  · rintro ⟨w, c, ⟨y, rfl⟩, rfl⟩ k
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (Nat.lt_succ_iff.1 (y k).2)⟩
  · intro h
    refine ⟨x.1, x.2, ⟨fun k => ⟨(x.2 k).toNat, ?_⟩, funext fun k => Int.toNat_of_nonneg (h k).1⟩, rfl⟩
    have := h k
    omega

end

/-- Three places: a free one at `P`, a free one at `Q`, and a picked one at `P`. -/
def moduli : Fin 3 → ℕ := fun k => if k = 1 then Q else P
/-- The numbers `ce` of these places. -/
def cofactors : Fin 3 → ℕ := fun k => if k = 1 then P else Q
instance (k : Fin 3) : NeZero (moduli k) := by unfold moduli; split_ifs <;> infer_instance

/-- The pick at the third place is the value of the first. -/
def copyFirst : Picks (P * Q) moduli := fun k u => if k = 2 then -((u 0).val / Q : ℕ) else 0

/-- The premises hold at `Q₂ = P Q` for a pick that copies an earlier free value, and so does the claim. -/
theorem free_met : (∀ k, moduli k * cofactors k = P * Q) ∧ Earlier moduli copyFirst ∧
    (∀ u, (value moduli cofactors (· ≠ 2) copyFirst u 2).val = (value moduli cofactors (· ≠ 2) copyFirst u 0).val) ∧
    real moduli cofactors (· ≠ 2) copyFirst = ideal moduli cofactors (· ≠ 2) (P * Q) := by
  have h : ∀ k, moduli k * cofactors k = P * Q := fun k => by unfold moduli cofactors; split_ifs <;> ring
  have hσ : Earlier moduli copyFirst := fun k u u' e => by
    unfold copyFirst
    split_ifs with hk
    · rw [e 0 (by rw [hk]; decide)]
    · rfl
  exact ⟨h, hσ, fun u => rfl, law h hσ⟩

/-- A free place at `P`. -/
def freeAtP : Place := ⟨P, Q, none⟩
/-- The second place of a run that follows the first value: free if this value is 0, and else picked. -/
def afterValue (w : ZMod P) : Place := if w = 0 then freeAtP else ⟨P, Q, some 0⟩

/-- Control: places that follow a value meet the premise of `StepClaim`, and there the second `cm` depends on the first
value. It stays under `Q` whenever this value is 0, which occurs, and it can reach `Q` otherwise. -/
theorem followsValue : (∀ w, (afterValue w).p * (afterValue w).ce = P * Q) ∧
    (∀ u u' : ZMod (P * Q), freeAtP.value u = 0 → (afterValue (freeAtP.value u)).cm u' < Q) ∧
    (∃ u : ZMod (P * Q), freeAtP.value u = 0) ∧
    ∃ u u' : ZMod (P * Q), Q ≤ (afterValue (freeAtP.value u)).cm u' := by
  have hQ : 0 < Q := NeZero.pos Q
  have hP := two_le_P
  have hv : ((Q : ℕ) : ZMod (P * Q)).val = Q := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
  refine ⟨fun w => by unfold afterValue; split_ifs <;> rfl, fun u u' h => ?_, ⟨0, ?_⟩, Q, Q, ?_⟩
  · rw [show afterValue (freeAtP.value u) = freeAtP from if_pos h, Place.cm_free (Q₂ := P * Q) freeAtP rfl rfl]
    exact_mod_cast Nat.mod_lt _ hQ
  · show -((((0 : ZMod (P * Q)).val / Q : ℕ) : ZMod P)) = 0
    simp
  · have h1 : freeAtP.value ((Q : ℕ) : ZMod (P * Q)) ≠ 0 := by
      show -(((((Q : ℕ) : ZMod (P * Q)).val / Q : ℕ) : ZMod P)) ≠ 0
      have : Fact (1 < P) := ⟨hP⟩
      rw [hv, Nat.div_self hQ]
      simp
    rw [show afterValue (freeAtP.value ((Q : ℕ) : ZMod (P * Q))) = ⟨P, Q, some 0⟩ from if_neg h1]
    show (Q : ℤ) ≤ (((Q : ℕ) : ZMod (P * Q)) + Q * (0 : ZMod P).val).val
    rw [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, hv]

/-- Places that follow the last `cm`, with picks that copy the last value. -/
def afterSample (x : ℤ × ℤ) : Place := if x.1 % 2 = 0 then freeAtP else ⟨Q, P, some x.2⟩

/-- The premises of `UntilClaim` hold for places whose kind follows the shown part and whose picks follow the kept part. -/
theorem unread_met : freeAtP.p * freeAtP.ce = P * Q ∧ freeAtP.pick = none ∧
    (∀ x, (afterSample x).p * (afterSample x).ce = P * Q) ∧
    (∀ s h h', (afterSample (s, h)).ce = (afterSample (s, h')).ce ∧
      (afterSample (s, h)).pick.isNone = (afterSample (s, h')).pick.isNone) ∧
    (afterSample (0, 0)).pick.isNone ≠ (afterSample (1, 0)).pick.isNone ∧
    ∀ u : ZMod (P * Q), ((afterSample (1, 0)).value u).val ≠ ((afterSample (1, 1)).value u).val := by
  refine ⟨rfl, rfl, fun x => ?_, fun s h h' => ?_, by decide, fun u => ?_⟩
  · unfold afterSample; split_ifs
    · rfl
    · exact mul_comm _ _
  · by_cases hs : s % 2 = 0
    · rw [afterSample, afterSample, if_pos hs, if_pos hs]; exact ⟨rfl, rfl⟩
    · rw [afterSample, afterSample, if_neg hs, if_neg hs]; exact ⟨rfl, rfl⟩
  · have : Fact (1 < Q) := ⟨two_le_Q⟩
    show (((0 : ℤ) : ZMod Q)).val ≠ (((1 : ℤ) : ZMod Q)).val
    simp [ZMod.val_one]

/-- `UntilClaim` with its last premise left out. -/
def UntilLoose : Prop :=
  ∀ (Q₂ : ℕ) [NeZero Q₂] (S H : Type) (place : S × H → Place) (first : S → ℤ → PMF S) (shown : S → Option ℤ × ℤ → PMF S)
    (kept : S × H → ℤ × ℤ → H)
    (π : Place) (x : S × H) (n : ℕ), π.p * π.ce = Q₂ → π.pick = none → (∀ x, (place x).p * (place x).ce = Q₂) →
    let next := fun (x : S × H) (d : ℤ × ℤ) =>
      (·, kept x d) <$> shown x.1 (if (place x).pick.isNone then some d.1 else none, d.2)
    let after := fun d : ℤ × ℤ => Prod.fst <$> (((·, kept x d) <$> first x.1 d.2) >>= run place next (Place.real Q₂) n)
    (do let d ← π.real Q₂; pure (d.1, ← after d)) =
      (do let w ← interval 0 (π.p - 1); let d ← π.real Q₂; pure (w, ← after d) : PMF (ℤ × S))

/-- Control: `UntilClaim` fails if the kind of a place may follow the kept part. -/
theorem loose_false : ¬ UntilLoose := by
  intro h
  let fr : Place := ⟨2, 1, none⟩
  let pl (x : ℤ × ℤ) : Place := if x.2 = 0 then fr else ⟨2, 1, some 0⟩
  have hp : ∀ x, (pl x).p * (pl x).ce = 2 := fun x => by simp only [pl]; split_ifs <;> rfl
  have e := h 2 ℤ ℤ pl (fun _ c => pure c) (fun _ y => pure y.2) (fun _ d => d.1) fr (0, 0) 1 rfl rfl hp
  have e' : ((unif (ZMod 2)).bind fun u => (unif (ZMod 2)).bind fun u' =>
        PMF.pure (((fr.value u).val : ℤ), (pl (fr.cm u, (fr.value u).val)).cm u')) =
      ((interval 0 1).bind fun w => (unif (ZMod 2)).bind fun u => (unif (ZMod 2)).bind fun u' =>
        PMF.pure (w, (pl (fr.cm u, (fr.value u).val)).cm u')) := by
    simpa [run, Place.real, bind, pure, Functor.map, PMF.map, PMF.bind_bind, fr] using e
  have hs := congrArg (fun q : PMF (ℤ × ℤ) => ((0 : ℤ), (1 : ℤ)) ∈ q.support) e'
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, eq_iff_iff] at hs
  have hr := hs.2 ⟨0, by rw [interval_eq, PMF.support_map]; exact ⟨0, by simp [unif], rfl⟩, 1, by simp [unif], 1,
    by simp [unif], by decide⟩
  obtain ⟨u, -, u', -, hh⟩ := hr
  revert u u'
  decide

/-- A pick at the second place that reads its own mask: the first value less the quotient of the own mask. -/
def readsOwn : Picks (P * Q) fun _ : Fin 2 => P := fun _ u => -((u 0).val / Q : ℕ) - ((u 1).val / Q : ℕ)

theorem readsOwn_shows (u : Fin 2 → ZMod (P * Q)) : cm (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 1 / Q =
    (value (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 0).val := by
  have hQ : 0 < Q := NeZero.pos Q
  set w : ZMod P := -((u 0).val / Q : ℕ) with hw
  have v0 : value (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 0 = w := rfl
  have v1 : value (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 1 = w - ((u 1).val / Q : ℕ) := rfl
  have hm : (w - ((u 1).val / Q : ℕ)).val + (u 1).val / Q ≡ w.val [MOD P] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel])
  have h0 : ((Q * ((w - ((u 1).val / Q : ℕ)).val + (u 1).val / Q) : ℕ) : ZMod (P * Q)) = (Q * w.val : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (by have := hm.mul_left' Q; rwa [mul_comm Q P] at this)
  have hu : u 1 = (Q : ZMod (P * Q)) * ((u 1).val / Q : ℕ) + ((u 1).val % Q : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have e : (u 1 + Q * (w - ((u 1).val / Q : ℕ)).val : ZMod (P * Q)) = ((u 1).val % Q + Q * w.val : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_add] at h0
    rw [Nat.cast_add]
    linear_combination hu + h0
  have hlt : (u 1).val % Q + Q * w.val < P * Q := by
    have h1 := Nat.mod_lt (u 1).val hQ
    have h2 : w.val + 1 ≤ P := w.val_lt
    nlinarith
  rw [cm, v0, v1, e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← Int.natCast_div, Nat.add_mul_div_left _ _ hQ,
    Nat.div_eq_of_lt (Nat.mod_lt _ hQ), zero_add]

/-- Control: if a pick may read the mask of its own place, its number `cm` can show an earlier free value. -/
theorem ownMask : (∀ u, cm (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 1 / Q =
      (value (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 0).val) ∧
    real (fun _ => P) (fun _ => Q) (· = 0) readsOwn ≠ ideal (fun _ => P) (fun _ => Q) (· = 0) (P * Q) := by
  refine ⟨readsOwn_shows, fun e => ?_⟩
  have hx : ((fun _ => 1, fun _ => 0) : FreeValues (fun _ : Fin 2 => P) (· = 0) × (Fin 2 → ℤ)) ∈
      (ideal (fun _ => P) (fun _ => Q) (· = 0) (P * Q)).support :=
    (mem_ideal ..).2 fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩
  rw [← e, mem_real] at hx
  obtain ⟨u, hu⟩ := hx
  have h1 : (1 : ZMod P) = value (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 0 :=
    congrFun (congrArg Prod.fst hu) ⟨0, rfl⟩
  have h2 : (0 : ℤ) = cm (fun _ => P) (fun _ => Q) (· = 0) readsOwn u 1 := congrFun (congrArg Prod.snd hu) 1
  have hs := readsOwn_shows u
  have : Fact (1 < P) := ⟨two_le_P⟩
  rw [← h1, ← h2, ZMod.val_one] at hs
  simp at hs

/-- Control: if one mask serves a free place and a place with the picked value 0, the second number shows the free value. -/
theorem sameMask (y : ZMod (P * Q)) :
    value (fun _ : Fin 2 => P) (fun _ => Q) (· = 0) 0 (fun _ => y) 0 =
      -((cm (fun _ : Fin 2 => P) (fun _ => Q) (· = 0) 0 (fun _ => y) 1).toNat / Q : ℕ) := by
  have : cm (fun _ : Fin 2 => P) (fun _ => Q) (· = 0) 0 (fun _ => y) 1 = y.val := by simp [cm, value]
  rw [this, Int.toNat_natCast]
  rfl

/-- Control: modulo `P Q + 1`, which `P` does not divide, both parts of the claim fail at one free place. -/
theorem notDividing :
    (∃ u : Fin 1 → ZMod (P * Q + 1), cm (fun _ => P) (fun _ => Q) (fun _ => true) 0 u 0 ≠ ((u 0).val % Q : ℕ)) ∧
    real (Q₂ := P * Q + 1) (fun _ : Fin 1 => P) (fun _ => Q) (fun _ => true) 0 ≠
      ideal (fun _ => P) (fun _ => Q) (fun _ => true) (P * Q + 1) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hv : ((P * Q : ℕ) : ZMod (P * Q + 1)).val = P * Q := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  have hc : cm (fun _ : Fin 1 => P) (fun _ => Q) (fun _ => true) 0 (fun _ => ((P * Q : ℕ) : ZMod (P * Q + 1))) 0 =
      (P * Q : ℕ) := by
    rw [cm, value, if_pos rfl, hv, Nat.mul_div_cancel _ hQ, ZMod.natCast_self, neg_zero, ZMod.val_zero, Nat.cast_zero,
      mul_zero, add_zero, hv]
  have hP := two_le_P
  refine ⟨⟨fun _ => (P * Q : ℕ), ?_⟩, fun e => ?_⟩
  · rw [hc, hv, Nat.mul_mod_left]
    exact_mod_cast (Nat.mul_pos (by omega) hQ).ne'
  · have hx := (mem_real (Q₂ := P * Q + 1) (fun _ : Fin 1 => P) (fun _ => Q) (fun _ => true) 0 _).2
      ⟨fun _ => (P * Q : ℕ), rfl⟩
    rw [e, mem_ideal] at hx
    have h2 := hc.symm.le.trans (hx 0).2
    rw [if_pos rfl, Int.ofNat_le] at h2
    have : Q - 1 < P * Q := by nlinarith [Nat.sub_le Q 1]
    omega

end Glaze.Menu.Witness

end
