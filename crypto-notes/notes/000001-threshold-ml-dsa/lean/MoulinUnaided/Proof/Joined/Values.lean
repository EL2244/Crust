import MoulinUnaided.Proof.Joined.Linear
import MoulinUnaided.Proof.Box.KeyingGram
import Common.Tools.Mean
/-! # The values of the engine's rows have the distributions of `Prep` -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Moulin Finset Classical Function
variable {ι : Type}
attribute [local irreducible] basis coords

theorem sum_basis (x : Fin 3 → Fp) : ∑ a, basis a * el (x a) = coords.symm x := by
  rw [show coords.symm x = basis.equivFun.symm x by unfold coords; rfl, Module.Basis.equivFun_symm_apply]
  exact sum_congr rfl fun a _ => by rw [mul_comm, ← Algebra.smul_def]
theorem tags_plus (t v : ι → Fp) (α : F) : tags ((Box.Row.blank t).plus v α) = (α, fun k => v k • α) := by
  rw [Box.Row.blank_plus]
  refine Prod.ext (coords.symm_apply_apply α) (funext fun k => ?_)
  show coords.symm (fun l => coords α l * (v k - t k)) + t k • coords.symm (coords α) = _
  rw [show (fun l => coords α l * (v k - t k)) = (v k - t k) • coords α from funext fun l => mul_comm _ _, map_smul,
    LinearEquiv.symm_apply_apply, ← add_smul, sub_add_cancel]
theorem values_plus (t v : ι → Fp) (α : F) : values true ((Box.Row.blank t).plus v α) = v := by
  funext k; rw [Box.Row.blank_plus]
  show (v - t) k + (if true = true then t k else 0) = v k
  rw [if_pos rfl, Pi.sub_apply, sub_add_cancel]
/-- The nine values of a key row as three elements. -/
def joinVals (v : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → Fp) : Fin 3 → F :=
  ![coords.symm fun a => v (.inl (.inr a)), coords.symm fun a => v (.inr a), coords.symm fun a => v (.inl (.inl a))]
theorem keyRow_plus (t v) (α : F) : keyRow true ((Box.Row.blank t).plus v α) = Held.whole α (joinVals v) := by
  have e (x : Fin 3 → Fp) : ∑ a, basis a * (α * el (x a)) = α * coords.symm x := by
    rw [← sum_basis, Finset.mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp only [keyRow, held_plus, Held.whole, sum_basis, e, joinVals]
  refine congrArg (fun z : Fin 3 → F => (α, _, z)) (funext fun i => ?_)
  fin_cases i <;> rfl
theorem joinVals_rowed (k : Box.Auth Fp) (b : Fin 982) : joinVals (k.rowed b) = keyRowValues (auth k) b := by
  funext i; fin_cases i
  · simp only [joinVals, Box.Auth.rowed, Box.tagged, keyRowValues, auth, Sum.elim_inl, Sum.elim_inr]
    show coords.symm (coords (Moulin.Proof.elem k.tk * Moulin.Proof.elem (k.v b)) - k.tg b) = _
    rw [map_sub, LinearEquiv.symm_apply_apply]; rfl
  · rfl
  · rfl
theorem extend_eq (a : F) (x : Fp) : Moulin.extend a x = Box.ext (coords a) x := by
  simp only [Moulin.extend, Box.ext, smul_eq_mul, Box.spot, Moulin.point]

/-! ## The key vector -/
theorem values_auth (k : Box.Auth Fp) (i : Fin 2944) : KeyVec.values (auth k).1 i = k.v.at i := by
  have h : i.val / 3 < 982 := by omega
  rw [KeyVec.values, ungroup, dif_pos h, Box.KeyVec.at, Box.nth, dif_pos h]
  exact congrFun (coords.apply_symm_apply _) _
theorem s1_auth (k : Box.Auth Fp) : KeyVec.s1 (auth k).1 = k.v.s.1 := funext fun _ => values_auth ..
theorem s2_auth (k : Box.Auth Fp) : KeyVec.s2 (auth k).1 = k.v.s.2 := funext fun _ => values_auth ..
theorem gamma_auth (k : Box.Auth Fp) : KeyVec.gamma (auth k).1 = k.v.gm := funext fun _ => values_auth ..
theorem modP_pair (k : Box.Auth Fp) : Proof.modP (KeyVec.pair (auth k).1) = k.v.s := by
  rw [KeyVec.pair, s1_auth, s2_auth]
  exact Prod.ext (funext fun i => ZMod.coe_valMinAbs (k.v.s.1 i)) (funext fun i => ZMod.coe_valMinAbs (k.v.s.2 i))
theorem paired_eq (a b : ℤ) (x s : Pair) : Proof.paired a b x s = paired a b x s := rfl

/-! ## An attempt -/
theorem ones_eq : ∀ k x, ones x k = Proof.Nonce.pop x k
  | 0, _ => rfl
  | k + 1, x => by rw [ones, Proof.Nonce.pop, ones_eq k]
theorem nonce_eq (b : Block) (j : Fin 4) : Proof.slice (Proof.Block.nonce b) j = b.nonce j := by
  have e (r c : Fin 11264) : Proof.Nonce.Hd r c = mixer r c := by rw [mixer, Proof.Nonce.Hd, ones_eq]; rfl
  have : Proof.Block.nonce b = b.mixed := funext fun g => by simp only [Proof.Block.nonce, Block.mixed, e]; rfl
  rw [this, Block.nonce]
  generalize b.mixed = x
  rfl
theorem noise_eq (u : Coin) : Proof.Coin.gn u = u.E := rfl
theorem coefficients_elim (a : Vec 5 Fp) (b : Vec 6 Fp) (c : Fin 256 → Fp) (d : Fin 128 ⊕ Unit → Fp) :
    coefficients (Sum.elim (Sum.elim a b) (Sum.elim c d)) =
      Sum.elim (Sum.elim (Proof.intts a) (Proof.intts b)) (Sum.elim (Proof.intt c) d) := rfl
theorem coefficients_tested (x : Vec 5 Fp × Vec 6 Fp) (u : Fin 256 → Fp) (g : Fin 128 → Fp) (z : Fp) :
    coefficients (Box.tested x (Proof.ntt u) g z) = Sum.elim (Sum.elim x.1 x.2) (Sum.elim u (Sum.elim g fun _ => z)) := by
  rw [Box.tested, coefficients_elim, Box.Alg.intts_ntts, Box.Alg.intts_ntts, Box.Alg.intt_ntt]
theorem test_eq (k : Size) (m : Box.Auth Fp) (y : Try) :
    coefficients (Box.gateOn (rowOf k) m.v y.x y.E y.r) = y.test k.row (auth m).1 := by
  have h := Box.pairs k.row.g₁ k.row.g₂ y.x (KeyVec.pair (auth m).1)
  rw [modP_pair, Int.cast_natCast, Int.cast_natCast, paired_eq] at h
  have e : (rowOf k).sc1 = k.row.g₁ := by cases k <;> rfl
  have e₂ : (rowOf k).sc2 = k.row.g₂ := by cases k <;> rfl
  rw [Box.gateOn, e, e₂, h, coefficients_tested, Try.test, gamma_auth, cross]
  rfl
theorem attempt_plus (k : Size) (t₁ t₂) (t₃ : Fin 256 → Fin 3 → Fp) (t₄ : Fin 429 → Unit → Fp) (m : Box.Auth Fp) (x E r e) (mw : Fin 256 → Fin 3 → Fp) (n : Box.Keys) :
    let y : Try := ⟨x, E, r, e, fun i => mw ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
      (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)⟩
    attempt true (Box.Attempt.plus ⟨.blank t₁, .blank t₂, fun g => .blank (t₃ g), fun j => .blank (t₄ j)⟩ (rowOf k) m.v x E r mw n) =
      (Moulin.total (y.carried k.row (auth m).1) y.Δ, y.test k.row (auth m).1, y.mw) := by
  intro y
  have te := test_eq k m y
  refine Prod.ext (Prod.ext (funext fun ρ => ?_) (Prod.ext ?_ (funext fun j => ?_))) (Prod.ext ?_ (funext fun j => ?_))
  · cases ρ with
    | digit g =>
      refine (tags_plus ..).trans (Prod.ext rfl (funext fun (b : Fin 3) => congrArg (· • _) ?_))
      exact congrArg₂ mw (Fin.ext (show g.val = (3 * g.val + b.val) / 3 by omega)) (Fin.ext (show b.val = (3 * g.val + b.val) % 3 by omega))
    | cell => exact tags_plus ..
    | test =>
      show ((tags _).1, coefficients (tags _).2) = (n.1, fun i => y.test k.row (auth m).1 i • n.1)
      rw [Box.Attempt.plus, tags_plus, coefficients_smul, ← te]
  · show coords.symm (fun l => values true _ ()) = n.2.2.2.2
    simp only [Box.Attempt.plus, Box.covers, values_plus, Fin.val_castLE, Box.ext_at_spot, LinearEquiv.symm_apply_apply]
  · show ((tags _).1, (tags _).2 ()) = (n.2.2.2.1 j, Moulin.extend n.2.2.2.2 (point j) • n.2.2.2.1 j)
    simp only [Box.Attempt.plus, Box.covers, tags_plus, extend_eq]; rfl
  · exact (congrArg coefficients (values_plus ..)).trans te
  · exact congrFun (values_plus ..) _

/-! ## A batch -/
open MoulinUnaided.Layout in
theorem batch_row (k : Size) (sh : Lab → Fp) (nb : ℕ) (d : Box.Free) :
    batchConv true ((batchFrom sh (0 : Layout.Out → Fp) nb).plus (rowOf k) d) =
      trimB (fun a => ((batchFrom sh (0 : Layout.Out → Fp) nb).attempts a).isSome) ((freeBatch d).total k.row) := by
  refine Prod.ext (congrArg auth (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => zero_add _))
    (Prod.ext (funext fun b => (keyRow_plus ..).trans (congrArg _ (joinVals_rowed ..))) (funext fun a => ?_))
  simp only [batchConv, trimB, Box.Batch.plus, batchFrom]
  by_cases h : a.1.val < nb
  · simp only [if_pos h]
    cases takenBy sh a
    · rfl
    · rw [nonce_eq, noise_eq]
      exact attempt_plus k _ _ _ _ d.1 _ _ _ 0 _ _
  · simp only [if_neg h]; rfl

/-! ## Key generation and resharing -/
/-- Three values a row, in one list. -/
def flat {n m : ℕ} (h : m = 3 * n) : (Fin n → Fin 3 → Fp) ≃ (Fin m → Fp) where
  toFun x i := x ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩
  invFun y g b := y ⟨3 * g + b, by omega⟩
  left_inv x := funext₂ fun g b =>
    congrArg₂ x (Fin.ext (show (3 * g.val + b.val) / 3 = g by omega)) (Fin.ext (show (3 * g.val + b.val) % 3 = b by omega))
  right_inv y := funext fun i => congrArg y (Fin.ext (Nat.div_add_mod i 3))
theorem flat_at {n m : ℕ} (h : m = 3 * n) (x : Fin n → Fin 3 → Fp) (g : Fin n) (b : Fin 3) (h') : flat h x ⟨3 * g + b, h'⟩ = x g b :=
  congrFun₂ ((flat h).left_inv x) g b
open MoulinUnaided.Layout
variable (sh : Lab → Fp) (mb : Fin 7 → Fin 3 → Fp) (ω : Fin 4 → Fin 3 → Fp) (α : Fin 7 → F) (α' : Fin 4 → F)
theorem move_row (M : Auth) (κ δ β β' w s) : let m := (moveFrom sh (0 : Layout.Out → Fp)).plus (KeyVec.s1 M.1) mb ω α α'
    let x := Keying.total ⟨M, flat rfl mb, flat rfl ω, κ, (δ, α, α', β, β'), w⟩ s
    (fun g => held true (m.tie g)) = x.2.2.1 ∧ (fun g => held true (m.ω g)) = x.2.2.2.1 :=
  ⟨funext fun g => (held_plus ..).trans (congrArg _ (funext fun
      | .inl _ => rfl
      | .inr a => congrArg el (flat_at rfl mb g a _).symm)),
    funext fun g => (held_plus ..).trans (congrArg _ (funext fun a => congrArg el (flat_at rfl ω g a _).symm))⟩
theorem entry_row (k : Box.Auth Fp) (β : Fin 982 → F) : let e := (entryFrom sh (0 : Layout.Out → Fp)).plus k β
    auth e.k = auth k ∧ (fun b => keyRow true (e.key b)) = fun b => Held.whole (β b) (keyRowValues (auth k) b) :=
  ⟨congrArg auth (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => zero_add _),
    funext fun _ => (keyRow_plus ..).trans (congrArg _ (joinVals_rowed ..))⟩
theorem gram_eq (s : Pair) : Proof.gram' Proof.Class.c128.row s = paired 1 16 s s := funext (Box.gram'_paired .c128 s)
theorem bits_eq (s : Pair) : Proof.bits Proof.Class.c128.row s = testBits s := by
  rw [Proof.bits, gram_eq]; rfl
theorem tee_row (M mb ω δ α α' w) (s : Pair) (κ : QuotientMask) (β : F) (β' : Fin 256 × Fin 2 → F) :
    let y := (teeFrom sh (0 : Layout.Out → Fp)).plus Proof.Class.c128.row s κ β β'
    let x := Keying.total ⟨M, mb, ω, κ, (δ, α, α', β, β'), w⟩ s
    (held true y.bits, fun g => held true (y.tz g)) = x.2.2.2.2 := by
  refine Prod.ext ((held_plus ..).trans (congrArg _ (funext fun i => ?_)))
    (funext fun g => (held_plus ..).trans (congrArg _ (funext fun | .inl _ | .inr _ => rfl)))
  rw [bits_eq]
  fin_cases i <;> rfl
theorem plain_eq (s : Pair) (b : Fin 982) : coords.symm (Box.plain Proof.Class.c128.row s b) = keyVec s b := by
  refine congrArg coords.symm (funext fun a => ?_)
  simp only [Box.plain, Box.KeyVec.of, Box.nth, keyValues, gram_eq, gammaOf]
  split_ifs <;> first | rfl | omega
theorem auth_whole (s : Pair) (tk : Fin 3 → Fp) : auth (Box.whole Proof.Class.c128.row s tk) = authOf s (coords.symm tk) :=
  Prod.ext (funext (plain_eq s)) (Prod.ext rfl (funext fun b =>
    (coords.symm_apply_apply _).trans (congrArg (coords.symm tk * ·) (plain_eq s b))))
theorem s1_authOf (s : Pair) (χ : F) : KeyVec.s1 (authOf s χ).1 = (Proof.modP s).1 := by
  funext i
  have h : i.val / 3 < 982 := by omega
  have e : 3 * (i.val / 3) + i.val % 3 = i.val := Nat.div_add_mod _ 3
  simp only [KeyVec.s1, KeyVec.values, ungroup, dif_pos h, authOf, keyVec, group, LinearEquiv.apply_symm_apply, keyValues, e]
  rw [dif_pos (by omega), dif_pos i.2]; rfl
end MoulinUnaided.Joined
