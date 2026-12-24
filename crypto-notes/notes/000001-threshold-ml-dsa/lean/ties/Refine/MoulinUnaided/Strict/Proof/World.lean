import Refine.MoulinUnaided.Strict.Proof.Steps
import Refine.MoulinUnaided.Strict.Proof.Network
import Refine.MoulinUnaided.Active.Proof
/-! # The store hands each party, once, values that the code takes -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools)
open EngineWire (Limits)
open JoinedWhole (Want)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ}

def Stocked (b : Prep) : Prop := ∀ sid x, b.named sid = some x → (∀ c ∈ x.1.receivers, Sized c) ∧ ∃ f, b.drawn sid = some f ∧ ∀ i, Suits (f i)
theorem sized_of {bad} {t : Task} (h : t.Fit bad) : ∀ c ∈ t.receivers, Sized c := by
  cases t with
  | keygen c => rintro _ ⟨⟩; exact ⟨h.2.1, h.2.2.1⟩
  | reshare => rintro _ ⟨⟩; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | batch => rintro _ ⟨⟩
theorem around_sure (x) (w : Store Z C R) (h : Stocked w.1.1) (pre : enters x) :
    Sure (.free (γ := Unit)) (fun r _ => gave x r.1 ∧ Stocked r.2.1.1 ∧ r.2.1.1.fetched = w.1.1.fetched) (around Q Z C R x w) () := by
  rcases x with (⟨_ | _ | _ | _⟩ | ⟨_ | _, _ | _⟩) | ⟨b, l⟩ | ⟨v, e⟩
  · exact .ask trivial fun _ _ _ => .ret ⟨trivial, h, rfl⟩
  iterate 3 exact .ret ⟨trivial, h, rfl⟩
  · exact .ite (fun _ => .draw fun _ _ => .ret ⟨trivial, h, rfl⟩) fun _ => .ret ⟨trivial, h, rfl⟩
  iterate 3 exact .ret ⟨trivial, h, rfl⟩
  · refine .draw fun z hz => .ret ⟨?_, h, rfl⟩
    rintro rfl rfl
    rw [Engine.Dist.pmf_wide] at hz
    exact Active.takes.2.1 z hz
  · refine .ite (fun k => .draw fun f hf => .ret ⟨trivial, fun sid x hx => ?_, ?_⟩) fun _ => .ret ⟨trivial, h, rfl⟩
    · have some := k.2
      dsimp only at hx ⊢
      unfold Prep.name at hx some
      dsimp only at hx some
      split_ifs at hx some with ok
      swap; · rw [k.1] at some; cases some
      dsimp only at hx
      by_cases es : sid = v.sid
      · subst es
        rw [update_self] at hx ⊢
        cases hx
        refine ⟨sized_of ok.2.1, f, rfl, fun i => ?_⟩
        have := Active.takes.1 Z C R v _ f hf i
        refine ⟨this.1, this.2.2 fun j l => ?_⟩
        show ((ite _ _ _ : Engine.Low → ℤ) l).natAbs ≤ _
        split_ifs
        exacts [pre j l, Nat.zero_le _]
      · rw [update_of_ne es] at hx ⊢
        exact h sid x hx
    · show (Prep.name ..).fetched = _
      unfold Prep.name
      dsimp only
      split_ifs <;> rfl

def Whole (z : (heard Q T L n).Shared) : Prop := AllFine z.1.2.2.2.1.runs ∧ Stocked z.2.1.1
abbrev taken (z : (heard Q T L n).Shared) : Taken := z.2.1.1.fetched
def wanted (i : ℕ) (U : Taken) : (y : Want Q T.engine) → y.Ans Q T.engine → Taken → Prop
  | .fetch sid t new, r, U' => Gave i sid t new U r U'
  | .live .., _, U' | .crs, _, U' | .engine _, _, U' => U' = U
theorem wanted_grows {i U U'} {y : Want Q T.engine} {r} (h : wanted i U y r U') : U ⊆ U' := by
  cases y
  exacts [Gave.grows h, h.ge, h.ge, h.ge]
theorem free_via {O O' α : Type} {RO : O → Type} {RO' : O' → Type} {P : α → Unit → Prop} {p : Prog O RO α} (e : Sure .free P p ())
    (v : (x : O) → Prog O' RO' (RO x)) : Sure .free P (p.via v) () := e.via fun x _ _ => Same.free (v x)
theorem ideal_sure (bad c y) (z : (heard Q T L n).Shared) (h : Whole z) :
    Sure (.free (γ := Unit)) (fun r _ => Whole r.2 ∧ wanted (c.getD 0) (taken z) y r.1 (taken r.2)) ((heard Q T L n).ideal bad c y z) () := by
  cases y with
  | live => exact .ret ⟨h, rfl⟩
  | crs => exact .ret ⟨h, rfl⟩
  | fetch sid t new =>
    refine Same.map (P := fun (r : Option Fetched × Prep × Pair) _ => Stocked r.2.1 ∧ Gave (c.getD 0) sid t new (taken z) r.1 r.2.1.fetched)
      (free_via ?_ _) fun _ _ k => ⟨⟨h.1, k.1⟩, k.2⟩
    cases c with
    | none => exact .ret ⟨h.2, .inl ⟨rfl, rfl⟩⟩
    | some i =>
      show Sure _ _ ((Prep.may _ bad i sid t new).elim _ _) _
      cases hm : Prep.may z.2.1.1 bad i sid t new with
      | none => exact .ret ⟨h.2, .inl ⟨rfl, rfl⟩⟩
      | some N =>
        obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.1 hm
        have ok : x.1 = t ∧ ¬ bad i ∧ (i, sid, new) ∉ z.2.1.1.fetched ∧ _ := by_contra fun k => by rw [if_neg k] at hm; cases hm
        obtain ⟨hc, f, hf, fit⟩ := h.2 sid x hx
        dsimp only [Option.elim]
        rw [hf]
        refine .ret ⟨fun s y hy => ?_, .inr ⟨f i, rfl, fit i, ok.1 ▸ hc, ok.2.2.1, rfl⟩⟩
        refine ⟨(h.2 s y hy).1, ?_⟩
        show ∃ g, update z.2.1.1.drawn sid (some f) s = some g ∧ _
        rw [← hf, update_eq_self]
        exact (h.2 s y hy).2
  | engine y =>
    refine .ite (fun _ => .ret ⟨h, rfl⟩) fun _ => ?_
    refine ((lines_sure _ _ T.wider L y z.1.2 h.1).serve (S' := .free) (L := fun _ (w : Store Z C R) _ => Stocked w.1.1 ∧ w.1.1.fetched = taken z) ?_
      ⟨h.2, rfl⟩).map fun _ _ ⟨_, a, b⟩ => ⟨⟨a, b.1⟩, b.2⟩
    rintro (x | x) _ w ⟨⟩ k pre
    · exact (free_via (around_sure x w k.1 pre) _).mono fun _ _ e => ⟨(), e.1, e.2.1, e.2.2.trans k.2⟩
    · exact .ask trivial fun _ _ _ => .ret ⟨(), trivial, k⟩
end Refine.MoulinUnaided.Strict
