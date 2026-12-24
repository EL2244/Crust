import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Moulin.Proof.Chain.GateInst
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open MoulinMajority.Byte (pack_length)
variable [X : MoulinMajority.Rust.Ext]

def vecOne {T : Type} (a : T) : alloc.vec.Vec T := alloc.slice.Slice.into_vec (Array.make 1#usize [a]).to_slice
omit X in
theorem ok_self {α : Type} {m : Result α} (h : m ⦃ _ => True ⦄) : m ⦃ a => m = ok a ⦄ := by
  obtain ⟨a, e, -⟩ := spec_imp_exists h
  rw [e]
  exact (spec_ok _).2 rfl
omit X in
theorem field_new_total {N : Usize} (r : wire.Route) (e : Array wire.Vector N) : wire.Field.new r e ⦃ _ => True ⦄ := by
  unfold wire.Field.new
  exact spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l _ =>
    spec_mono (field_of_spec _ _) fun _ _ => trivial
omit X in
theorem summed_total (a b : Usize) : moved.summed (Array.make 2#usize [a, b]) ⦃ _ => True ⦄ := by
  unfold moved.summed
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨i1, hi1⟩
  step as ⟨v1, hv1⟩
  refine spec_bind (field_new_total _ _) fun f _ => ?_
  step*

omit X in
theorem meets_bind_pair {T₁ T L γ β : Type} {X : Tables} {line : L → Line} {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop}
    {R₁ : T₁ → L → γ → Prop} {R : T → L → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)} {F : T₁ → L → Aeneas.Std.Result (T × L)}
    {p : Prg γ} {f : γ → Prg β} {l : Line} (h₁ : Meets X line kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (F t L₁) (f a) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', F t L₁ = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (do let (t, L₁) ← c₁; F t L₁) (p >>= f) l R := by
  have e : (fun x : T₁ × L => match x with | (t, L₁) => F t L₁) = fun x => F x.1 x.2 := by funext x; rcases x; rfl
  have e' : (do let (t, L₁) ← c₁; F t L₁) = c₁ >>= fun x => F x.1 x.2 := by rw [← e]; rfl
  rw [e']
  exact meets_bind h₁ hok herr

omit X in
theorem tab_p_of_read {r : List field.Fp} {n : ℕ} {v : Vals} (hg : ∀ a ∈ r, FpOk a)
    (he : r.map fpOf = (Bits.wordsOf false n v).map (Nat.cast : ℕ → Moulin.Fp)) : Check.Tab Check.IsP r n fun k => (v k).1 := by
  have hl : r.length = n := by simpa [Bits.wordsOf] using congrArg List.length he
  refine ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have := congrArg (·[i]?) he
  simp [Bits.wordsOf, hi, hl ▸ hi] at this
  simpa using this
omit X in
theorem tab_q_of_read {r : List field.Fq} {n : ℕ} {v : Vals} (hg : ∀ a ∈ r, FqOk a)
    (he : r.map fqOf = (Bits.wordsOf true n v).map (Nat.cast : ℕ → Fq)) : Check.Tab Check.IsQ r n fun k => (v k).2 := by
  have hl : r.length = n := by simpa [Bits.wordsOf] using congrArg List.length he
  refine ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have := congrArg (·[i]?) he
  simp [Bits.wordsOf, hi, hl ▸ hi] at this
  simpa using this

end Refine.MoulinMajorityFull
