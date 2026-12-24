import Witness.Claims.First
import Witness.Claims.Names
import Witness.Claims.Seeds
import Witness.Claims.KemContracts
import Proof.Twin.KemSame
import Proof.Twin.DsaSame
import TCB.Routine
/-! # Controls on the forms on lists, carried over to the contracts under the claims -/
namespace PQ.Lifted
open Standards.Fips203 (ML_KEM_512 ML_KEM_768 ML_KEM_1024)
open Standards.Fips204 (ML_DSA_44 ML_DSA_65 ML_DSA_87)

section
open NistP.Edge
open Spec.Keccak (real)
variable {t f : String} {Q : Program} {X : Outside} {Λ : Leak} {μ ν : Meaning}

theorem served {api api' : Perm → String → Meaning → Prop} (h : Matches api api') (s : Served (api real) Q X Λ) : Served (api' real) Q X Λ := fun f ν a g l =>
  let ⟨μ, a, e⟩ := h real f ν a; e.serves (e.sig ▸ l) (s f μ a g (e.sig ▸ l))

theorem callable (e : ν.Covers μ) : Leaving.Callable Q μ → Leaving.Callable Q ν
  | ⟨g, m, args, ins, l, ⟨a, b, c, d, p⟩, k⟩ => ⟨g, m, args, ins, e.sig ▸ l, ⟨a, b, c, d, (e.on g (e.sig ▸ l) ins (Top.sizes_of b d) p).1⟩, k⟩

/-- Each function has a contract with a valid call. -/
theorem kem_callable {K} (h : Served (MlKem.api K t) Q X Λ) (a : Kem.api (Twin.Kem.lower K) t f μ) : ∃ ν, MlKem.api K t f ν ∧ Leaving.Callable Q ν :=
  let ⟨ν, b, e⟩ := Twin.Kem.lowered K t real f μ a; ⟨ν, b, callable e (Leaving.kem_callable (served (Twin.Kem.lowered K t) h) a)⟩

theorem dsa_callable {K} (h : Served (MlDsa.api K t) Q X Λ) : ∃ K', ∀ f μ, Dsa.api K' t f μ → ∃ ν, MlDsa.api K t f ν ∧ Leaving.Callable Q ν :=
  let ⟨K', k⟩ := Twin.Dsa.keys_down K
  ⟨K', fun f μ a => let ⟨ν, b, e⟩ := (Twin.Dsa.matching k t).2 real f μ a
    ⟨ν, b, callable e (Leaving.dsa_callable (served (Twin.Dsa.matching k t).2 h) a)⟩⟩
end

variable [Perm]

theorem contract {K K' Is T f} (h : f ∈ Covered.names T) : ∃ μ, MlKem.api K T f μ ∨ MlDsa.api K' T f μ ∨ Sha3.api Is T f μ := by
  obtain ⟨L, k⟩ := Twin.Dsa.keys_down K'
  obtain ⟨μ, a | a | a⟩ := Covered.contract (K := Twin.Kem.lower K) (K' := L) (Is := Is) h
  · exact let ⟨ν, b, _⟩ := Twin.Kem.lowered K T _ f μ a; ⟨ν, .inl b⟩
  · exact let ⟨ν, b, _⟩ := (Twin.Dsa.matching k T).2 _ f μ a; ⟨ν, .inr (.inl b)⟩
  · exact ⟨μ, .inr (.inr a)⟩

theorem kem_shapes {K} : ∀ e ∈ [(ML_KEM_512, 2, 800, 1632, 768), (ML_KEM_768, 3, 1184, 2400, 1088), (ML_KEM_1024, 4, 1568, 3168, 1568)],
    let (P, k, ek, dk, ct) := e
    let (a, b) := (576 * k * (k + 1) + 64, 576 * k * (k + 1) + 1024 * k + 128)
    (MlKem.functions P K).map Covered.shape = [[(ek, 1), (dk, 1), (64, 1)], [(ct, 1), (32, 1), (ek, 1), (32, 1)], [(32, 1), (ct, 1), (dk, 1)],
      [(a, 64), (ek, 1)], [(b, 64), (dk, 1)], [(ek, 1), (b, 64), (64, 1)], [(ct, 1), (32, 1), (a, 64), (32, 1)], [(32, 1), (ct, 1), (b, 64)]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

theorem dsa_shapes {K} : ∀ e ∈ [(ML_DSA_44, 4, 4, 1312, 2560, 2420), (ML_DSA_65, 6, 5, 1952, 4032, 3309), (ML_DSA_87, 8, 7, 2592, 4896, 4627)],
    let (P, k, l, pk, sk, σ) := e
    let (a, b) := (128 + 1024 * k * l + 832 * (k + l) + 1664 * k, 128 + 1024 * k * l + 1664 * k)
    let text := [(0, 1), (0, 0), (0, 1), (0, 0)]
    (MlDsa.functions P K).map Covered.shape = [[(pk, 1), (sk, 1), (32, 1)], [(σ, 1), (sk, 1)] ++ text ++ [(32, 1)], [(σ, 1), (sk, 1), (64, 1), (32, 1)],
      [(pk, 1), (σ, 1)] ++ text, [(pk, 1), (σ, 1), (64, 1)], [(a, 64), (sk, 1)], [(pk, 1), (a, 64), (32, 1)],
      [(σ, 1), (a, 64)] ++ text ++ [(32, 1)], [(σ, 1), (a, 64), (64, 1), (32, 1)], [(b, 64), (pk, 1)], [(b, 64), (σ, 1)] ++ text,
      [(b, 64), (σ, 1), (64, 1)]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

/-- On inputs of the right sizes the contract fixes the result. -/
theorem determined {μ ν : Meaning} (e : μ.Equiv ν) (d : μ.Determined) (i o o') (l : i.map (·.length) = ν.sig.inSizes) (p : ν.pre i)
    (a : o.map (·.length) = ν.sig.outSizes) (b : o'.map (·.length) = ν.sig.outSizes) (h : ν.post i o) : ¬ν.fails i ∧ (ν.post i o' → o = o') := by
  rw [e.sig] at l a b
  obtain ⟨x, y⟩ := e.on _ (like_refl _) i l
  obtain ⟨-, z, w⟩ := y p
  have := d i o o' (x.2 p) a b ((w o a).2 h)
  exact ⟨fun f => this.1 (z.2 f), fun h' => this.2 ((w o' b).2 h')⟩

theorem kem_determined (P) : ∀ ν ∈ [MlKem.keygen P, MlKem.encaps P, MlKem.decaps P], ∀ i o o', i.map (·.length) = ν.sig.inSizes → ν.pre i →
    o.map (·.length) = ν.sig.outSizes → o'.map (·.length) = ν.sig.outSizes → ν.post i o → ¬ν.fails i ∧ (ν.post i o' → o = o') := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨determined Twin.Kem.keygen_same Kem.Tight.keygen_determined, determined Twin.Kem.encaps_same Kem.Tight.encaps_determined,
    determined Twin.Kem.decaps_same Kem.Tight.decaps_determined⟩

omit [Perm]

theorem kem_keygen {P t o K} : ∀ s ∈ ["512", "768", "1024"], o < 64 →
    Tells.Tells P ("fastpq_mlkem" ++ s ++ "_" ++ "keygen" ++ "_" ++ t) 2 o → ¬Tells.Claimed P fun _ : Perm => MlKem.api K t := fun s hs ho h c => by
  obtain ⟨s, m, rfl⟩ := List.mem_map.1 (show s ∈ [("512", Spec.Kem.p512), ("768", Spec.Kem.p768), ("1024", Spec.Kem.p1024)].map (·.1) from hs)
  exact Tells.kem_keygen s m ho h (c.imp fun _ h => ⟨h.1, h.2.matches (Twin.Kem.lowered K t)⟩)

/-! ## Definitions that the shared notes have as well -/

theorem little : Spec.Keccak.little = Standards.natOfBytesLE := rfl
theorem byte : Spec.Byte = Standards.Byte := rfl

/-- The registers that routines keep are those of the calling conventions; MXCSR may be fixed to its value in calls instead. -/
theorem saved (g : Sig) : ∀ l, l ∈ g.saved ++ g.fixed ++ (if !g.a64 && g.mx then [Isa.Core.Loc.mxcsr] else []) ↔
    l ∈ if g.a64 then Isa.A64.calleeSaved else Isa.calleeSaved := by
  have same {a b : List Nat} (h : (a.all b.contains && b.all a.contains) = true) (l) : l ∈ a ↔ l ∈ b := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h; exact ⟨h.1 l, h.2 l⟩
  simp only [Sig.saved, Sig.fixed]
  cases g.a64 <;> cases g.mx <;> exact same (by decide)

end PQ.Lifted
