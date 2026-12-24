import Rep3.Spec.ForestLayers
import Rep3.Circuit.Aff
import Faest.Proof.CSConv
/-! Everything between the S-boxes is affine. -/
namespace Faest.Rep3.Trees
variable {X : Type} {R : Quads X} {n : Nat}

theorem aff_sboxAffine {x : X → B8} (h : Aff R x) : Aff R fun s => sboxAffine (x s) := by
  have := h.val
  unfold sboxAffine; apply Aff.toField; aff

attribute [local irreducible] keyExpansion sboxAffine

theorem aff_bytesOf {x : X → BitVec n} (h : Aff R x) : Aff R fun s => bytesOf (x s) := Aff.tab fun _ _ => (h.extractLsb' _ _).toField
theorem aff_ofBytes {l : X → List B8} (h : Aff R l) : Aff R fun s => ofBytes n (l s) :=
  Aff.of_bits fun _ _ => (((h.getD _ _).val.getLsbD _).cand _).congr fun _ => getLsbD_ofBytes ..

structure AffAes (R : Quads X) (A : X → Aes) : Prop where
  secret : Aff R fun s => (A s).secret
  key : ∃ x, ∀ s, (A s).publicKey = x
  inverse : ∀ c, Aff R fun s => (A s).inverse c

namespace AffAes
variable {A : X → Aes} (h : AffAes R A)
include h

theorem scheduled (n) : Aff R fun s => (A s).scheduled n := by
  induction n using Nat.strongRecOn with | _ n ih =>
  refine Aff.congr ?_ fun s => Aes.scheduled.eq_def (A s) n
  exact .ite (fun _ => h.secret.getD _ _) fun _ => (ih _ (by omega)).add
    (.ite (fun _ => (aff_sboxAffine (h.inverse _)).add (.const _)) fun _ => ih _ (by omega))

theorem keyByte (n) : Aff R fun s => (A s).keyByte n := by
  obtain ⟨x, e⟩ := h.key
  cases x <;> simp only [Aes.keyByte, e, Option.elim]
  · exact h.scheduled n
  · exact .const _

theorem sub (r p b) : Aff R fun s => (A s).sub r p b := aff_sboxAffine (h.inverse _)

theorem input (c) : Aff R fun s => (A s).input c := by
  rcases c with _ | _ | ⟨_ | _, _, _⟩ <;> simp only [Aes.input]
  · exact h.inverse _
  · exact h.keyByte _
  · exact (Aff.const _).add (h.secret.getD _ _)
  · exact (((((h.sub ..).smul _).add ((h.sub ..).smul _)).add (h.sub ..)).add (h.sub ..)).add (h.keyByte _)

theorem output (b p) : Aff R fun s => (A s).output b p := (h.sub ..).add (h.keyByte _)
theorem prg (iv t m) : Aff R fun s => (A s).prg iv t m := Aff.bvOfFn fun _ _ => (h.output ..).val.getLsbD _
end AffAes

theorem aff_load {size} {k : X → BitVec n} {root : Nat → X → BitVec n} (hk : Aff R k) (hr : ∀ j, j < size → Aff R (root j)) :
    Aff R fun s => load size (k s) (root · s) := .pi fun c => by
  unfold load; split
  · exact (aff_bytesOf hk).getD _ _
  · exact .ite (fun h => (aff_bytesOf (hr _ h)).getD _ _) fun _ => .const _
  · exact .const _

section
variable {C : Ctx} (W : Wiring C) {v : X → Bytes} (hv : Aff R v)
include hv

theorem aff_under (job) {k : X → BitVec n} (hk : Aff R k) : AffAes R fun s => under (v s) job (k s) :=
  ⟨aff_bytesOf hk, ⟨none, fun _ => rfl⟩, fun _ => hv.app _⟩
theorem aff_given (job) : Aff R fun s => givenKey n (v s) job := aff_ofBytes (.tab fun _ _ => hv.app _)

theorem aff_node (j α) : Aff R fun s => W.node (v s) j α := by
  induction α using Nat.strongRecOn with | _ α ih =>
  refine Aff.congr ?_ fun s => Wiring.node.eq_def W (v s) j α
  exact .ite (fun _ => aff_given hv _) fun _ => ((aff_under hv _ (ih _ (by omega))).prg ..).extractLsb' _ _

theorem aff_drawn (j i l m) : Aff R fun s => W.drawn (v s) j i l m := (aff_under hv _ (aff_node W hv ..)).prg ..

theorem aff_aes (job) : AffAes R fun s => W.aes (v s) job := by
  cases job <;> simp only [Wiring.aes]
  · exact ⟨aff_bytesOf (aff_given hv _), ⟨_, fun _ => rfl⟩, fun _ => hv.app _⟩
  · exact aff_under hv _ (aff_node W hv ..)
  · exact aff_under hv _ (aff_node W hv ..)
  · exact aff_under hv _ ((aff_drawn W hv ..).extractLsb' _ _)

theorem aff_image : Aff R fun s => W.image (v s) :=
  have h := aff_aes W hv .owf
  aff_ofBytes (.tab fun _ _ => (h.output ..).add (.ite (fun _ => h.secret.getD _ _) fun _ => .const _))

theorem aff_witness : Aff R fun s => W.witness (v s) :=
  have h := aff_aes W hv .owf
  aff_ofBytes (.append (.append h.secret (.ite (fun _ => .const _) fun _ => .flatMapOver fun _ _ => .tab fun _ _ => h.keyByte _))
    (.flatMapOver fun _ _ => .tab fun _ _ => h.sub ..))

theorem aff_commitment (uh j i l) : Aff R fun s => W.commitment (v s) uh j i l :=
  have h := aff_drawn W hv j i l
  .ite (fun _ => h _) fun _ => (((((h _).extractLsb' _ _).setWidth _).toField.muls _).add ((h _).extractLsb' _ _).toField).val.setWidth _

theorem aff_stream (j i l) : Aff R fun s => W.stream (v s) j i l := (aff_aes W hv _).prg ..
theorem aff_uhi (j) : Aff R fun s => W.uhi (v s) j := (aff_aes W hv _).prg ..
end

theorem layer_affine {C : Ctx} (W : Wiring C) (n) : (W.layer n).Affine :=
  .of_aff fun c => .ite (fun _ => (aff_aes W .id c.1).input c.2) fun _ => Aff.id.app c

end Faest.Rep3.Trees
