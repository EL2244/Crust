import Frm.ArrMutKept
import Frm.ArrMutMac
import Frm.ArrMutTags
namespace Frm.Arr.Mut
open Skel Comp Lean.Grind

/-- **Each counterexample fails one condition.** It meets Rest and all conditions of Secure but the negated one; MACs of length 0
meet Secure, and all of Rest but λ > 0. -/
theorem one_condition (lam q : Nat) :
    (fewArr.Rest ∧ fewArr.Opens ∧ ¬ fewArr.f ≤ fewArr.deg) ∧
    (lateFew.Rest ∧ lateFew.Opens ∧ lateFew.Count lateFew.T ∧ ¬ lateFew.f ≤ lateFew.deg) ∧
    (quorumFew.Rest ∧ quorumFew.deg + quorumFew.f + 1 ≤ 2 ∧ quorumFew.Count 2 ∧ ¬ quorumFew.f ≤ quorumFew.deg) ∧
    ((macFew (lam + 1) q).Rest ∧ (macFew (lam + 1) q).Opens ∧ ¬ (macFew (lam + 1) q).f ≤ (macFew (lam + 1) q).deg) ∧
    (sumFew.Rest ∧ Arr.Secure { sumFew with f := 0 } ∧ ¬ sumFew.f ≤ sumFew.deg) ∧
    (gateFew.Rest ∧ Arr.Secure { gateFew with f := 0 } ∧ ¬ gateFew.f ≤ gateFew.deg) ∧
    (tagsArr.Rest ∧ tagsArr.f ≤ tagsArr.deg ∧ ¬ tagsArr.deg + tagsArr.f + 1 ≤ tagsArr.T) ∧
    (thinQ.Rest ∧ thinQ.f ≤ thinQ.deg ∧ thinQ.Count 2 ∧ ¬ thinQ.deg + thinQ.f + 1 ≤ 2) ∧
    (wide.Rest ∧ wide.f ≤ wide.deg ∧ wide.Opens ∧ ¬ wide.Count wide.T) ∧
    (reset.Rest ∧ reset.f ≤ reset.deg ∧ reset.Opens ∧ Arr.Count { reset with e := 0 } reset.T ∧ ¬ reset.Count reset.T) ∧
    (wideQ.Rest ∧ wideQ.f ≤ wideQ.deg ∧ wideQ.deg + wideQ.f + 1 ≤ 3 ∧ ¬ wideQ.Count 3) ∧
    ((macArr true (lam + 1) q 1).Rest ∧ ¬ (macArr true (lam + 1) q 1).Secure ∧ (macArr true (lam + 1) q 2).valid = true) ∧
    ((macArr false 1 q 2).Rest ∧ ¬ (macArr false 1 q 2).Secure ∧ (macArr true 1 q 2).valid = true) ∧
    ((macArr true 0 q 2).Secure ∧ ¬ (macArr true 0 q 2).Rest ∧ (macArr true 1 q 2).valid = true) ∧
    (sumOpen.valid = false ∧ Arr.valid { sumOpen with cls := { sumOpen.cls with finiteValues := true } } = true) ∧
    (gateOpen.valid = false ∧ Arr.valid { gateOpen with cls := { gateOpen.cls with finiteValues := true } } = true) ∧
    (gateBare.valid = false ∧ Arr.valid { gateBare with cls := { gateBare.cls with masked := true } } = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, rfl⟩, ⟨?_, ?_, rfl⟩, ⟨?_, ?_, rfl⟩, by decide, by decide, by decide⟩ <;>
    simp [Arr.Rest, Arr.Secure, Arr.Opens, Arr.Count, onceCls, sumFew, gateFew, macArr]

section
variable {K Pb In Sl X O HX HY A C : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O}
/-- **A configuration that meets Secure is not broken** beyond its error, for any program and source. -/
theorem secure_unbroken {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY} {S : Src (Fin a.N) Pb X A C} {G c} (hs : a.Secure)
    (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) (h : Breaks a w E Γ uY S G c) : c ≤ err a E 0 :=
  h.2 _ _ (arrangement_of_secure hs h.1 (Realizes.refl _) G hG)
/-- Sets of one and one corrupt party, for conditional release and for quorums of three. -/
def gateOne : Arr := ⟨⟨true, false, true, false, true, false⟩, .gated, .covers, 3, 1, 1, 1, 0, 3, false⟩
def quorumOne : Arr := ⟨⟨true, false, false, false, false, false⟩, .quorum 3, .quorumTags, 3, 1, 1, 1, 0, 3, false⟩
/-- **Secure alone does not give each allowed set an honest member.** Without 2g + 1 ≤ T, or without T' ≤ T, the ideal execution
may accept each input with no approval. -/
theorem secure_unapproved (m : In) :
    (gateOne.Secure ∧ (target gateOne ⟨[(2 : Fin 3)], [], Nat.le_refl 1, Nat.zero_le _⟩).Signed true [] m) ∧
    (quorumOne.Secure ∧ (target quorumOne ⟨[(2 : Fin 3)], [], Nat.le_refl 1, Nat.zero_le _⟩).Signed true [] m) :=
  have nd : [(2 : Fin 3)].Nodup := by decide
  ⟨⟨by simp [Arr.Secure, gateOne], [(2 : Fin 3)], ⟨nd, Nat.le_refl 1⟩, fun _ k c => absurd (((cor_iff _ _).2 k).symm.trans c) nofun⟩,
    by simp [Arr.Secure, Arr.Count, quorumOne], [(2 : Fin 3)], .inl ⟨nd, Nat.le_refl 1⟩,
    fun _ k c => absurd (((cor_iff _ _).2 k).symm.trans c) nofun⟩
end

variable {F : Type} [Field F] {u : List F}
/-- Masks in a finite field, with steps of the given kinds. -/
theorem gate_exists (hu : Lists u) (a : Arr) (pad : Dist F) (kind : Nat → Sum.Kind) :
    ∃ G : @Gate a F Unit Unit F F _ selfMod selfMod pad, @Gate.kind _ _ _ _ _ _ _ selfMod selfMod _ G = kind :=
  letI : Mod F F := selfMod
  let ⟨⟨_, h⟩, _⟩ := gate_lists hu.2 hu.2 2 1
  let G := finGate (In := Unit) (X := F) a kind pad h fun _ => List.finRange a.N
  ⟨@Gate.mk a F Unit Unit F F _ _ _ pad kind pad G.U G.M G.mod G.D G.mass G.V G.bil (fun _ => 1) G.set, rfl⟩
/-- **The counterexamples have settings** over each finite field with more elements than parties: one in which keys, coins and
pads have mass 1, one with pads 0 if the values are marked neither finite nor a vector space, and masks for steps of any kinds. -/
theorem settings (hu : Lists u) (a : Arr) (hN : a.N < u.length) :
    letI : Mod F F := selfMod
    (∃ E : Env a F F F, E.Total) ∧ (a.cls.vectorSpace = false → a.cls.finiteValues = false → ∃ E : Env a F F F, E.pad = .pure 0) ∧
      ∀ pad kind, ∃ G : Gate a F Unit Unit F F pad, G.kind = kind :=
  letI : Mod F F := selfMod
  ⟨let ⟨E, h, _⟩ := env_exists (X := F) (O := F) a hu hN hu hu 0 0; ⟨E, h⟩,
    fun v f => let ⟨pt, h0, h1⟩ := points hu hN; ⟨openEnv a v f pt h0 h1, rfl⟩, gate_exists hu a⟩

end Frm.Arr.Mut
