import LowerBounds.Trapdoor.Mldsa.Statement
import LowerBounds.Trapdoor.Middle.Main
import LowerBounds.Trapdoor.Wrap.Main
import LowerBounds.Trapdoor.Proof.Entropy
import Fips204.Proof.Derived.Values
import Common.Tools.Verify
/-! # The signer's outputs verify and fit 3,309 bytes -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa
open Classical Function Common Middle
open scoped ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ)

/-- The digest of a message under a key. -/
def mu (sk : (Rho × Mat) × Pair) (m : Bytes) : Bytes :=
  take 64 (H (take 64 (H (PK.of sk.1 (image sk.1.2 sk.2)).encode) ++ m))
theorem sign_eq (sk : (Rho × Mat) × Pair) (m : Bytes) : (mldsa H expandA full L).sign sk m = firstSome
    (.draw (boxInt 5 (-524287) 1048575) fun y => .ret (outcome H sk.1.2 sk.2 (mu H sk m) (modq y))) L :=
  congrArg (firstSome · L) (attempt_eq H sk.1.2 sk.2 (mu H sk m))
/-- A signature is the outcome of some attempt. -/
theorem outcome_of_mem {sk : (Rho × Mat) × Pair} {m : Bytes} {s : Sig}
    (h : some s ∈ (distr ((mldsa H expandA full L).sign sk m)).support) :
    ∃ y, outcome H sk.1.2 sk.2 (mu H sk m) y = some s := by
  by_contra c
  refine h (le_antisymm ?_ zero_le)
  rw [sign_eq]
  refine (firstSome_le _ s L).trans (le_of_eq ?_)
  rw [distr_draw, bind_apply_ex, mul_eq_zero]
  refine .inr ((congrArg (ex _) (funext fun y => ?_)).trans (ex_const _ 0))
  rw [distr_ret, PMF.pure_apply, if_neg fun e => c ⟨_, e.symm⟩]
theorem outcome_shape {A : Mat} {s : Pair} {μ : Bytes} {y : Vec 5 Fq} {σ : Sig} (h : outcome H A s μ y = some σ) :
    Fips204.Derived.Valid σ := by
  unfold outcome at h
  dsimp only at h
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  rw [← Option.some.inj h]
  unfold Fips204.Derived.Valid
  dsimp only
  exact And.intro (length_take48 _) (And.intro (And.left c) (And.right (And.right (And.right c))))
theorem spelled_bytes {sk : (Rho × Mat) × Pair} {m : Bytes} {s : Sig}
    (h : some s ∈ (distr ((mldsa H expandA full L).sign sk m)).support) : spelled (bytes s) = s := by
  obtain ⟨y, hy⟩ := outcome_of_mem H expandA full L h
  have v := outcome_shape H hy
  have l := (Fips204.Derived.decode_of_valid v).1
  have : List.ofFn (bytes s) = Fips204.encodeSig s := List.ext_getElem (by rw [List.length_ofFn, l]) fun i h1 h2 => by
    rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
  rw [spelled, this, Fips204.Derived.decode_encode v]

theorem mem_keygen {k : (mldsa H expandA full L).PK × (mldsa H expandA full L).SK}
    (h : k ∈ (distr (mldsa H expandA full L).keygen).support) : ∃ rho, ∃ s ∈ Stock.key.support,
      k = (((rho, expandA rho), shown full (image (expandA rho) s)), (rho, expandA rho), s) := by
  have e : (mldsa H expandA full L).keygen = .draw (unif Rho) fun rho => .draw Stock.key fun s =>
      .ret (((rho, expandA rho), shown full (image (expandA rho) s)), (rho, expandA rho), s) := rfl
  rw [e, distr_draw, PMF.mem_support_bind_iff] at h
  obtain ⟨rho, -, h⟩ := h
  rw [distr_draw, PMF.mem_support_bind_iff] at h
  obtain ⟨s, hs, h⟩ := h
  rw [distr_ret, PMF.mem_support_pure_iff] at h
  exact ⟨rho, s, hs, h⟩
theorem verify_eq (k : (mldsa H expandA full L).PK) (m : Bytes) (s : Sig) : (mldsa H expandA full L).verify k m s =
    .ret ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (take 64 (H (take 64 (H (PK.of k.1 k.2).encode) ++ m)) ++
      w1Encode (w1At (.of k.1 k.2) s (H s.ct))))) ∧ weight s.h ≤ 55) := rfl
/-- Under an honest key each output verifies. -/
theorem valid_of_mem {k : (mldsa H expandA full L).PK × (mldsa H expandA full L).SK}
    (hk : k ∈ (distr (mldsa H expandA full L).keygen).support) {m : Bytes} {σ : Sig}
    (h : some σ ∈ (distr ((mldsa H expandA full L).sign k.2 m)).support) : Valid (mldsa H expandA full L) k.1 m σ := by
  obtain ⟨rho, s, hs, rfl⟩ := mem_keygen H expandA full L hk
  obtain ⟨y, hy⟩ := outcome_of_mem H expandA full L h
  have e : PK.of (rho, expandA rho) (shown full (image (expandA rho) s)) = .of (rho, expandA rho) (image (expandA rho) s) := by
    cases full
    · simp only [shown, PK.of, Bool.false_eq_true, if_false, high_scaleUp]
    · rfl
  unfold outcome at hy
  dsimp only at hy
  obtain ⟨c, hy⟩ := Option.ite_none_right_eq_some.1 hy
  obtain rfl := Option.some.inj hy
  have w := Stock.w1At_attempt (rho, expandA rho) (Stock.key_short hs).2 y _ (take 48 (H (mu H ((rho, expandA rho), s) m ++
    w1Encode (highBits ((expandA rho).app y))))) c.2.1
  refine (congrArg (fun p => distr p True) (verify_eq H expandA full L _ m _)).trans ?_
  rw [distr_ret, PMF.pure_apply, if_pos]
  dsimp only at w ⊢
  rw [e, w]
  exact (eq_true (And.intro (And.intro c.1 rfl) c.2.2.2)).symm

theorem signs_claim : SignsClaim := fun H expandA full L η h k hk m => by
  refine ⟨?_, fun s hs => valid_of_mem H expandA full L hk hs⟩
  obtain ⟨rho, s, hs, rfl⟩ := mem_keygen H expandA full L hk
  exact h rho s hs m

/-- The layout with a salt. -/
def room {X Pf : Type} (m : ℕ) (e : Pf ≃ Str (3309 + m)) (code : X → Bytes) (hc : Injective code) :
    Room (mldsa H expandA full L) X Pf (Str m) where
  split π := (fun i => e π (Fin.natAdd 3309 i), spelled fun i => e π (Fin.castAdd m i))
  join r s := e.symm (Fin.append (bytes s) r)
  fits sk msg r s h := by
    simp only [Equiv.apply_symm_apply, Fin.append_right, Fin.append_left]
    exact congrArg (Prod.mk _) (spelled_bytes H expandA full L h)
  enc t := List.ofFn t.2 ++ code t.1
  enc_injective := fun ⟨x, r⟩ ⟨x', r'⟩ h => by
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact Prod.ext (hc h2) (List.ofFn_injective h1)
/-- The layout with no salt. -/
def bare {X Pf : Type} (m : ℕ) (e : Pf ≃ Str (3309 + m)) (code : X → Bytes) (hc : Injective code) :
    Room (mldsa H expandA full L) X Pf Unit where
  split π := ((), spelled fun i => e π (Fin.castAdd m i))
  join _ s := e.symm (Fin.append (bytes s) fun _ => 0)
  fits sk msg r s h := by
    simp only [Equiv.apply_symm_apply, Fin.append_left]
    exact congrArg (Prod.mk _) (spelled_bytes H expandA full L h)
  enc t := code t.1
  enc_injective := fun _ _ h => Prod.ext (hc h) rfl
theorem room_claim : RoomClaim := fun H expandA full L _ _ m e code hc =>
  ⟨⟨room H expandA full L m e code hc, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨bare H expandA full L m e code hc⟩⟩

theorem card_str (m : ℕ) : Fintype.card (Str m) = 2 ^ (8 * m + 26472 - 26472) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel, pow_mul]; rfl
theorem middle_claim : MiddleClaim := by
  intro H expandA full L X P M ι _ m V₁ ρ₁ V₂ ρ₂ S lang D₁ D₂ G D q b η δ J hη ht hδ he hJ hq hp hh hb
  have := Middle.bits (8 * m + 26472) b _ _ J (by omega) hJ (card_str m) hb
    (Middle.bound V₁ ρ₁ V₂ ρ₂ S lang D₁ D₂ G D q η δ J (signs_claim _ _ _ _ _ hη) ht hδ he hJ hq hp hh)
  push_cast at this; linarith
theorem wrap_claim : WrapClaim := by
  intro H expandA full L X P Reg ι _ m V ρ S _ lang D₁ G D q b L₀ η δ J hη ht hδ he hJ hq hp hh hb hr
  have hr' : (Fintype.card Reg : ℝ) ≤ 2 ^ L₀ := by exact_mod_cast hr
  have := Wrap.bits (8 * m + 26472) b L₀ _ _ J (by omega) hJ (card_str m) hb
    ((Wrap.bound V ρ S lang D₁ G D q η δ J (signs_claim _ _ _ _ _ hη) ht hδ he hJ hq hp hh).trans (by gcongr))
  push_cast at this; linarith

end LowerBounds.Trapdoor.Mldsa
