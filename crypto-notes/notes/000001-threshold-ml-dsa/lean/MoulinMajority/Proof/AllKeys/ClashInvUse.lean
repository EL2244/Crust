import MoulinMajority.Proof.AllKeys.ClashPlant
import MoulinMajority.Proof.AllKeys.ClashVal
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open scoped ENNReal
variable (C : Caps) (g : (z : Ora) → z.Ans)

def LeavesL {β : Type} (P : β × Hop.Seen Ora.Ans → Prop) (p : X β) (L : Hop.Seen Ora.Ans) : Prop :=
  ∀ r ∈ (fixed g (p.serve (logger Up.watched) L)).support, P r
variable {g}
theorem leavesL_pure {β : Type} {P : β × Hop.Seen Ora.Ans → Prop} (a : β) (L : Hop.Seen Ora.Ans) (h : P (a, L)) :
    LeavesL g P (pure a) L := fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem leavesL_bind {β γ : Type} {P : γ × Hop.Seen Ora.Ans → Prop} {Q : β × Hop.Seen Ora.Ans → Prop} {p : X β}
    {f : β → X γ} {L : Hop.Seen Ora.Ans} (hp : LeavesL g Q p L) (hf : ∀ r, Q r → LeavesL g P (f r.1) r.2) :
    LeavesL g P (p >>= f) L := by
  intro r hr
  rw [Up.serve_bind, fixed_bind] at hr
  obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact hf a (hp a ha) r hr
theorem leavesL_map {β γ : Type} {P : γ × Hop.Seen Ora.Ans → Prop} {p : X β} {f : β → γ} {L : Hop.Seen Ora.Ans}
    (hp : LeavesL g (fun r => P (f r.1, r.2)) p L) : LeavesL g P (f <$> p) L := by
  rw [map_eq_bind_pure_comp]
  exact leavesL_bind hp fun r h => leavesL_pure _ _ h
theorem leavesL_log {β : Type} (p : X β) {L : Hop.Seen Ora.Ans} (hL : Consistent g L) :
    LeavesL g (fun r => Consistent g r.2 ∧ L ⊆ r.2) p L := fun r hr =>
  let ⟨c, s, _⟩ := serve_log g p L hL r hr; ⟨c, s⟩
theorem leavesL_and {β : Type} {P Q : β × Hop.Seen Ora.Ans → Prop} {p : X β} {L : Hop.Seen Ora.Ans}
    (h : LeavesL g P p L) (h' : LeavesL g Q p L) : LeavesL g (fun r => P r ∧ Q r) p L := fun r hr => ⟨h r hr, h' r hr⟩
theorem leavesL_imp {β : Type} {P Q : β × Hop.Seen Ora.Ans → Prop} {p : X β} {L : Hop.Seen Ora.Ans}
    (h : LeavesL g P p L) (h' : ∀ r, P r → Q r) : LeavesL g Q p L := fun r hr => h' r (h r hr)

def trAt (g : (z : Ora) → z.Ans) (pk : PK) : Bytes := take 64 (g (.h pk.encode))
def muAt (g : (z : Ora) → z.Ans) (pk : PK) (m : Bytes) : Bytes := take 64 (g (.h (trAt g pk ++ m)))
theorem leavesL_digest {P : Bytes × Hop.Seen Ora.Ans → Prop} (pk : PK) (m : Bytes) (L : Hop.Seen Ora.Ans)
    (h : P (muAt g pk m, ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ :: L)) :
    LeavesL g P (digest (fun y => (call (Ora.h y) : X Out)) pk m) L := by
  intro r hr
  have e : fixed g (Prog.serve (logger Up.watched) (digest (fun y => (call (Ora.h y) : X Out)) pk m) L) =
      PMF.pure (muAt g pk m, ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ :: L) := rfl
  rw [e] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  exact h

theorem consistent_cons {L : Hop.Seen Ora.Ans} (hL : Consistent g L) (z : Ora) : Consistent g (⟨z, g z⟩ :: L) := by
  rintro a (_ | ⟨_, ha⟩)
  · rfl
  · exact hL a ha
def NextLog (g : (z : Ora) → z.Ans) (m : Bytes) (k k' : KeyState) (L' : Hop.Seen Ora.Ans) : Prop :=
  k'.live = k.live ∧ ∀ mu ∈ k'.tries.mus, mu ∈ k.tries.mus ∨ ∃ z ∈ k.live,
    (∃ o, (⟨.h z.1.encode, o⟩ : (z : Ora) × z.Ans) ∈ L') ∧ (∃ o, (⟨.h (trAt g z.1 ++ m), o⟩ : (z : Ora) × z.Ans) ∈ L') ∧
      mu = muAt g z.1 m
theorem stepP_next1 (ω₀ : Option Omega) (qm₀ : Option Moulin.Proof.Quotient) (no : ℕ) (i : Fin 4) (m : Bytes) (W : Vec 6 Fq) (k : KeyState)
    (L : Hop.Seen Ora.Ans) (hL : Consistent g L) :
    LeavesL g (fun r => Consistent g r.2 ∧ L ⊆ r.2 ∧ ∀ a ∈ r.1, NextLog g m k a.2 r.2)
      (stepP C ω₀ qm₀ (.use (.commit no i m W)) k) L := by
  simp only [stepP, step]
  split
  · rename_i pk T hk
    refine leavesL_map ?_
    simp only [use]
    split
    · split_ifs
      · refine leavesL_bind (Q := fun r => r = (muAt g pk m, ⟨.h (trAt g pk ++ m), g _⟩ :: ⟨.h pk.encode, g _⟩ :: L))
          (leavesL_digest pk m L rfl) fun r hr => ?_
        subst hr
        refine leavesL_bind (leavesL_log _ (consistent_cons (consistent_cons hL _) _)) fun r' hr' => leavesL_pure _ _ ?_
        refine ⟨hr'.1, fun a ha => hr'.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), fun a ha => ?_⟩
        obtain rfl := (Option.some_inj.1 ha).symm
        refine ⟨rfl, fun mu hmu => ?_⟩
        rcases List.mem_cons.1 hmu with e | hmu
        · refine .inr ⟨(pk, T), hk, ?_, ?_, ?_⟩
          rotate_left 2
          · dsimp only at e
            exact e
          · exact ⟨g (.h pk.encode), hr'.2 (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · exact ⟨g (.h (trAt g pk ++ m)), hr'.2 List.mem_cons_self⟩
        · exact .inl hmu
      · exact leavesL_pure _ _ ⟨hL, fun _ h => h, nofun⟩
    · exact leavesL_pure _ _ ⟨hL, fun _ h => h, nofun⟩
  · exact leavesL_pure _ _ ⟨hL, fun _ h => h, nofun⟩
end MoulinMajority.AllKeys
