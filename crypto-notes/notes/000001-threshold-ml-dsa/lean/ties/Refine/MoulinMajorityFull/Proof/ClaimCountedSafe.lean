import Refine.MoulinMajorityFull.Proof.ClaimFedOn
import MoulinMajority.Proof.Combined.WatchSteps
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MoulinMajority.ByteMove MoulinMajority.Linking
open Common (Layer onBelow)
variable {G : Setup} {Q T α : Type} {R : Q → Type}

theorem mem_cast_uniform [Fintype T] [Nonempty T] {γ : Type} {p : PMF γ} (hT : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T))
    (x : T) : cast hT.choose.symm x ∈ p.support := by
  have hp := hT.choose_spec
  generalize hT.choose = e at hp ⊢
  subst e
  rw [eq_of_heq hp, cast_eq]
  simp [PMF.support_uniformOfFintype]

theorem calls_popFeed [Fintype T] [Nonempty T] (c : Q → Bool) :
    ∀ (p : Prog Q R α) (l : List T) (n : ℕ), Law.Calls c p n → Law.Calls c (popFeed T p l) n := by
  intro p
  induction p with
  | ret a => intro l n _; trivial
  | ask x k ih => intro l n h; exact ⟨h.1, fun r => ih r l _ (h.2 r)⟩
  | draw p k ih =>
    intro l n h
    unfold popFeed
    split_ifs with hT
    · split
      · exact ih _ _ n (h _ (mem_cast_uniform hT _))
      · exact fun b hb => ih b [] n (h b hb)
    · exact fun b hb => ih b l n (h b hb)

variable (k : Kit G)
theorem safeFed_steps : ((safeFed k).comp (kemGame k)).Steps Sec.isOra sides (fun _ => True) 8 :=
  ⟨fun _ => Law.calls_iff.1 (Law.calls_mono (calls_add (a := 0) (b := 0) (calls_right_all (ByteMove.calls_none ((kemGame k).first _)))
      fun _ => trivial) (by omega)),
    fun x s _ _ => Law.calls_iff.1 (Law.calls_map.2 (ringed_calls k
      (Law.calls_map.2 (calls_popFeed _ _ s.1.2 8 (KemSeed.safe_calls k s.1.1 x))) s.2)), fun _ _ _ => trivial⟩
theorem safeFed_profile : ((safeFed k).comp (kemGame k)).Profile Sec.isOra (fun _ => false) fun _ => 1 := by
  intro x s hx
  cases x with
  | ask f => exact ⟨.ask (.inr (.inl f)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [Sec.isOra])
end Refine.MoulinMajorityFull
