import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Spec.Uc.QMixInside
import Sylvanite.Spec.Math.Uc.QFWhole
import Sylvanite.Spec.Math.Uc.QMixPassCopy
/-!
The engine for Sylvanite, over the typed oracle of the foreign hop (Spec/Math/Uc/QFInst.lean). Foreign
strings are raised to typed queries; the keyed hashes of the simulator for honest keys go to a copy.
-/
namespace Sylvanite.Final.Uc.QF
open Quantum Bridge Foreign Wrap Nizk
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  (c : ClientCfg P E) (k : KeyCfg P)

abbrev KH := (C.suite (Nz C c k)).HQ
abbrev KR : KH C c k → Type := (C.suite (Nz C c k)).HR
/-- The typed oracle with the copy, and its classical calls with loads. -/
abbrev ZZ := Z C c k (KH C c k)
abbrev RZZ : ZZ C c k → Type := RZ C c k (KH C c k) (KR C c k)
abbrev CC := ZZ C c k ⊕ FQ Digest Bytes
abbrev RCC : CC C c k → Type := SumR (RZZ C c k) (FR (C.suite (Nz C c k)).ClientKey)
abbrev Q₂' := QPrf.Q₂ C (Nz C c k)
abbrev R₂' : Q₂' C c k → Type := QPrf.R₂ C (Nz C c k)
instance (x : CC C c k) : Nonempty (RCC C c k x) := by
  rcases x with x | _ | _ <;> infer_instance

/-- Where an outer call is read. -/
noncomputable def outer : (q : Q₂' C c k) → Σ x, RZZ C c k x ≃ R₂' C c k q
  | .inl q => if QPrf.keyed q then ⟨.inr q, .refl _⟩ else ⟨.inl (.inl q), .refl _⟩
  | .inr q => ⟨.inl (.inr q), .refl _⟩

variable {C c k} (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R)

/-- The keyed hash that a string encodes. -/
noncomputable def keyedOf (b : Bytes) : Option (Σ q : KH C c k, β.I (.inl (.inl q))) :=
  match β.dec b with
  | some ⟨.inl (.inl q), i⟩ => if QPrf.keyed q then some ⟨q, i⟩ else none
  | _ => none

/-- Both oracles of the engine from the typed one and a side table. -/
noncomputable def joint : Local (RT (RB Bytes Block) (R₂' C c k)) (RZZ C c k) β.SideR where
  Φ H T
    | .inl b => (keyedOf β b).elim (T (.inr b)) fun x =>
        (β.split (.inl (.inl x.1))).symm (H (.inl (.inl x.1)), T (.inl (.inl (.inl x.1)))) x.2
    | .inr q => (outer C c k q).2 (H _)
  link
    | .inl b => (keyedOf β b).elim (ask (R := SumR (RZZ C c k) β.SideR) (.inr (.inr b))) fun x =>
        ask (R := SumR (RZZ C c k) β.SideR) (.inl (.inl (.inl x.1))) >>= fun r =>
        (fun t => (β.split (.inl (.inl x.1))).symm (r, t) x.2) <$>
          ask (R := SumR (RZZ C c k) β.SideR) (.inr (.inl (.inl (.inl x.1))))
    | .inr q => (outer C c k q).2 <$> ask (R := SumR (RZZ C c k) β.SideR) (.inl _)
  link_eval H T := by
    rintro (b | q)
    · cases h : keyedOf β b <;> simp [h, joinH, PMF.pure_map]
    · simp [joinH, PMF.pure_map]
  link_cost := by
    rintro (b | q)
    · dsimp only; cases keyedOf β b
      · exact (Cost.ask _).mono (Nat.zero_le _)
      · exact (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).map _
    · exact (Cost.ask _).map _
  src
    | .inl b => (keyedOf β b).map fun x => .inl (.inl x.1)
    | .inr q => some (outer C c k q).1
  side
    | .inl b => {(keyedOf β b).elim (.inr b) fun x => .inl (.inl (.inl x.1))}
    | .inr _ => ∅
  dep := by
    rintro (b | q) H H' T T' h h'
    · cases e : keyedOf β b with
      | none => simpa [e] using h'
      | some x =>
        have := h' (.inl (.inl (.inl x.1))) (by simp [e])
        simp [e, h (.inl (.inl x.1)) (by simp [e]), this]
    · simp [h _ rfl]

variable {S : Scheme Bytes (RB Bytes Block) ℕ} (K : Kit S Digest) {M : Reg Bytes}
  (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) (blank : Digest)

/-- The engine on the two oracles. -/
noncomputable abbrev engine₀ := opened (RCC C c k) K X blank (fgn β) fun pk => .inr (.load (cut pk))

open Classical in
/-- The engine. -/
noncomputable def engine : Open (RB Bytes Block) Digest (RZZ C c k) (RCC C c k) M ℕ :=
  (engine₀ β K X blank).comp (((joint β).phys (openReg X).left id
    fun q => ask (R := RCC C c k) (.inl q)).beside (YQ Bytes) (YR (RB Bytes Block) Digest))

end Sylvanite.Final.Uc.QF
