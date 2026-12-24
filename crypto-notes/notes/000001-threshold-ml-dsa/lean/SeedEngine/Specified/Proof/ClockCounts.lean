import SeedEngine.Specified.Proof.ClockBase
import SeedEngine.Specified.Proof.RealCountsLayer
/-! The environment behind the first part of the layer keeps to the counts. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed.Proof
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type} {X : G.Profile} {I : Intake G} {C : Finset G.Sets}
  {F : S.short.Fn}

theorem clockLayer_calls {o : S.Act → Bool} {o' : ClockCall S → Bool}
    (hh : ∀ z, o' (.inl (.run (.hash z))) → (∀ z, o (.run (.hash z))) ∧ ∀ z, o (.hash z))
    (ha : ∀ i n p y, o' (.inl (.run (.aside i n p y))) = false)
    (hr : ∀ i n e e' y, o' (.inl (.run (.reply i n e y))) = o' (.inl (.run (.reply i n e' y))))
    (hc : ∀ c, o' (.inl (.run c)) → o (.run c)) (hd : ∀ i z, o' (.inl (.run (.draw i))) → o (.draw i z))
    (hf : ∀ k, o' (.inl (.fix k)) = false) (hx : ∀ a x, o' (.inl (.read a x)) = false)
    (ht : ∀ i n u, o' (.inr (i, n, u)) → o (.clock i n u))
    (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (c : S.Act) (s : G.Desk × Shelf Y × Option S.short.Named) :
    (hopsLayer X I C F d c s).Calls o' (o c).toNat := by
  have hash {β : Type} {p : Prog G.Hash (Hash.Ans G) β} (h : p.Calls (fun _ => true) 1) {b : Bool}
      (hb : ∀ z, o' (.inl (.run (.hash z))) → b) :
      (p.via fun z => (call (R := ClockAns S) (.inl (.run (.hash z))) : ClockHolder S _)).Calls o' b.toNat :=
    (Prog.Calls.via (k := b.toNat) (fun z => (Prog.Calls.call _).mono ((realLe (hb z)).trans (mul_one _).ge)) h).mono (mul_one _).le
  have step (c : G.Call) : ((intake X I c s.1).via fun c => (call (R := ClockAns S) (.inl (.run c)) : ClockHolder S _)).Calls o'
      (o' (.inl (.run c))).toNat := calls_via_one (o := fun c => o' (.inl (.run c))) (fun c => .call _) (realIntake_calls ha hr c s.1)
  cases c with
  | run c =>
    cases c with
    | fix k => trivial
    | draw i => trivial
    | hash z => exact .map (hash (realShelve_one d (realExpand_unpaged z) _) fun z' h => (hh z' h).1 z)
    | _ => exact .map ((step _).mono (realLe (hc _)))
  | draw i z => exact .map ((step _).mono (realLe (hd i z)))
  | fix k => exact .map (.call_zero (hf _) _)
  | read a x => exact .ite (.map (.call_zero (hx a x) _)) trivial
  | hash z => exact .map (hash (realShelve_one d (.call_one _) _) fun z' h => (hh z' h).2 z)
  | clock i n u => exact .map ((Prog.Calls.call _).mono (realLe (ht i n u)))

theorem clockLayered_calls {o : S.Act → Bool} {o' : ClockCall S → Bool} {ω : Lots Y}
    (h : ∀ c s, (hopsLayer X I C F ω.1 c s).Calls o' (o c).toNat) {A : S.Holder α} {n : ℕ} (hA : A.Calls o n) :
    (hopsLayered X I C F ω A).Calls o' n :=
  .map ((Prog.Calls.serve (k := 1) (fun c s => (h c s).mono (one_mul _).ge) hA _).mono (one_mul _).le)

theorem clockCounts : ClockCounts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hN, hp, hm⟩ =>
  ⟨clockLayered_calls (clockLayer_calls (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ h => Bool.or_eq_true_iff.2 (.inl h)) (fun _ _ h => by cases h) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => by cases h) _)
      (hN.1.or hp),
    clockLayered_calls (clockLayer_calls (fun _ h => by cases h) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => id)
      (fun _ _ => id) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => by cases h) _) hN.2.1,
    clockLayered_calls (clockLayer_calls (fun _ h => by cases h) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => id)
      (fun _ _ h => by cases h) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) _) hm⟩

end SeedEngine.Specified.Proof
