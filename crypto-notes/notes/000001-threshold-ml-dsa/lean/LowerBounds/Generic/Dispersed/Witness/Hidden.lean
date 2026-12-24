import LowerBounds.Generic.Dispersed.Proof.Hidden
/-! # Controls for Lemma 3

With one party in the form for any `T`, the wrap key is the token of this party. It is fixed once that token is known. At
`T = 1` the known token covers a signing set. At `T = 2`, above the number of parties, no set is covered. In both cases the
conclusion of `Hidden` fails. -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Function Common LowerBounds.Exact

/-- The conclusion of `Hidden`. -/
def Uniform {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) (known : Fin ω.N → Finset (Fin ω.N) → Prop)
    (fixed : Fin ω.N → Finset (Fin ω.N) → Key F) : Prop :=
  (unif (Key F × (Fin ω.N → Finset (Fin ω.N) → Key F))).map (fun (w, t) =>
    let tk := fun A i => if known i A then fixed i A else t i A
    (ω.wrapKey w (tk ∅), fun A : {A // ω.Names A} => ω.helper w (tk A) A)) = unif _

theorem hidden_iff : Hidden ↔ ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ω : Wrap S F), ω.Sized →
    ∀ known fixed, ¬ ω.Covers known → Uniform ω known fixed := Iff.rfl

/-- If all tokens are known in the form for any `T`, the wrap key is not uniform. -/
theorem all_known {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) (h : ω.named = false)
    (fixed : Fin ω.N → Finset (Fin ω.N) → Key F) : ¬ Uniform ω (fun _ _ => True) fixed := fun e => by
  have mem : ∀ x, x ∈ (unif (Key F × ({A // ω.Names A} → Fin ω.extra → Key F))).support := fun x => by simp
  have one : ∀ wk : Key F, ω.phi (fixed · ∅) 0 = wk := fun wk => by
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ mem (wk, 0))
    simpa [Wrap.wrapKey, h] using congrArg Prod.fst ha
  exact zero_ne_one (congrFun ((one 0).symm.trans (one 1)) 0)

/-- The values of a wrap with other sizes, in the form for any `T`. -/
def resized {S : Signer} {F : Type} (ω : Wrap S F) (N T : ℕ) : Wrap S F :=
  ⟨N, T, false, ω.byte, ω.coins, ω.encode, ω.formed, fun k _ => k, fun k _ => k, ω.stream⟩

/-- Control: at `N = T = 1` the sizes fit, the one known token covers a signing set, and the wrap key is not uniform. -/
theorem covered {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) (h : ω.byte 0 = 0) (fixed) :
    (resized ω 1 1).Sized ∧ (resized ω 1 1).Covers (fun _ _ => True) ∧ ¬ Uniform (resized ω 1 1) (fun _ _ => True) fixed :=
  ⟨⟨le_rfl, by show 1 ≤ 255; omega, h⟩, ⟨univ, (Finset.card_fin 1).ge, fun _ _ => trivial⟩, all_known _ rfl fixed⟩

/-- Control: at `N = 1` and `T = 2` no set is covered, and the wrap key is not uniform. So `Hidden` needs `T ≤ N`. -/
theorem above {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) (fixed) :
    ¬ (resized ω 1 2).Covers (fun _ _ => True) ∧ ¬ Uniform (resized ω 1 2) (fun _ _ => True) fixed :=
  ⟨fun ⟨A, hA, _⟩ => by
    have : 2 ≤ 1 := hA.trans ((card_le_univ A).trans (Fintype.card_fin 1).le)
    omega, all_known _ rfl fixed⟩

instance : Fintype (GaloisField 2 8) := Fintype.ofFinite _
/-- Some wrap at ML-DSA-65 names the zero of the field with 256 elements by the byte 0. -/
theorem some_wrap : ∃ ω : Wrap (standard Fips204.real Fips204.Bound.least) (GaloisField 2 8), ω.byte 0 = 0 := by
  let e : GaloisField 2 8 ≃ Fin 256 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]; norm_num)
  let byte := e.trans (Equiv.swap (e 0) 0)
  exact ⟨⟨0, 0, false, byte, Equiv.arrowCongr (Equiv.refl _) byte, fun _ => 0, Formatted, fun k _ => k, fun k _ => k, fun _ _ => 0⟩,
    Equiv.swap_apply_left _ _⟩

/-- Control: `Hidden` is false without its premise on the known places. -/
theorem covers_needed : ¬ ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ω : Wrap S F), ω.Sized →
    ∀ known fixed, Uniform ω known fixed := fun h =>
  let ⟨ω, h0⟩ := some_wrap
  (covered ω h0 0).2.2 (h _ _ _ (covered ω h0 0).1 _ _)
/-- Control: `Hidden` is false without `T ≤ N`. -/
theorem threshold_needed : ¬ ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ω : Wrap S F), ω.N ≤ 255 → ω.byte 0 = 0 →
    ∀ known fixed, ¬ ω.Covers known → Uniform ω known fixed := fun h =>
  let ⟨ω, h0⟩ := some_wrap
  (above ω 0).2 (h _ _ (resized ω 1 2) (by show 1 ≤ 255; omega) h0 _ _ (above ω 0).1)

end LowerBounds.Generic.Dispersed.Witness
