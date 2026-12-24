import Graupel.Proof.Resharing.OutReal
import Graupel.Reshare.Last.Statement
open Common.Hop
/-! # The test of the last tags: two logs that differ in replies alone -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F F' : Prims E L kem.CT} {w : Log (scheme F)} {w' : Log (scheme F')}

structure Twin (w : Log (scheme F)) (w' : Log (scheme F')) : Prop where
  pub : w.pub = w'.pub
  corrupt : w.Corrupt = w'.Corrupt
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
  blocks : blocks w = blocks w'
  requests : requests w = requests w'
namespace Twin
variable (h : Twin w w')
include h
theorem symm : Twin w' w := ⟨h.pub.symm, h.corrupt.symm, h.started.symm, h.noted.symm, h.blocks.symm, h.requests.symm⟩
theorem add (i r x o o' n) : Twin (w.add (.step i r x o n)) (w'.add (.step i r x o' n)) := by
  refine ⟨h.pub, funext fun j => ?_, funext₃ fun j a t => ?_, funext₃ fun j a y => ?_, ?_, ?_⟩
  · have := congrFun h.corrupt j
    simpa [Log.Corrupt, Log.add] using this
  · have one {F : Prims E L kem.CT} {w : Log (scheme F)} {o} : (w.add (.step i r x o n)).Started j a t ↔
        (j = i ∧ a = r ∧ .inl t = x) ∨ w.Started j a t :=
      ⟨fun ⟨_, _, m⟩ => (List.mem_cons.1 m).imp (fun e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun m => ⟨_, _, m⟩,
        by rintro (⟨rfl, rfl, rfl⟩ | u); exacts [⟨_, _, List.mem_cons_self ..⟩, started_add u]⟩
    rw [one, one, h.started]
  · have one {F : Prims E L kem.CT} {w : Log (scheme F)} {o} : (w.add (.step i r x o n)).Noted j a y ↔
        (j = i ∧ a = r ∧ y ∈ n) ∨ w.Noted j a y :=
      ⟨fun ⟨_, _, _, m, u⟩ => (List.mem_cons.1 m).imp (fun e => by cases e; exact ⟨rfl, rfl, u⟩) fun m => ⟨_, _, _, m, u⟩,
        by rintro (⟨rfl, rfl, u⟩ | u); exacts [⟨_, _, _, List.mem_cons_self .., u⟩, noted_add u]⟩
    rw [one, one, h.noted]
  · refine congrArg₂ (· + ·) ?_ h.blocks
    rcases x with (_ | _ | _ | _ | ((_ | _) | _)) | _ <;> rfl
  · refine congrArg₂ (· + ·) ?_ h.requests
    rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem allowed {i r x} : Allowed F w i r x ↔ Allowed F' w' i r x := by
  have a := h.add i r x (Sum.inr Reply.refused) (Sum.inr Reply.refused) []
  have b : attempts (w.add (.step i r x (Sum.inr Reply.refused) [])) = attempts (w'.add (.step i r x (Sum.inr Reply.refused) [])) := by
    unfold attempts; rw [a.started]
  unfold Allowed
  rw [h.corrupt, h.started]
  exact and_congr_right' (and_congr_left' (by simp only [model]; rw [a.blocks, a.requests, b]))
theorem honest {g c} : (model F).Honest w g c ↔ (model F').Honest w' g c := by rw [honest_iff, honest_iff, h.corrupt]
theorem enough {g} {P P' : Seat L → Prop} (e : ∀ c, P c → P' c) (u : (model F).Enough w g P) : (model F').Enough w' g P' :=
  le_trans u (Finset.card_le_card fun c m => by
    simp only [Finset.mem_filter] at m ⊢
    exact ⟨m.1, m.2.imp (e c) (mt h.honest.2)⟩)
theorem agreed {g new} (u : (model F).Agreed w true g new) : (model F').Agreed w' true g new :=
  let ⟨aux, u⟩ := u; ⟨aux, h.enough (fun _ ⟨i, a, run, b⟩ => ⟨i, a, run, h.started ▸ b⟩) u⟩
theorem reach {g₀ g} (u : (model F).Reach w true g₀ g) : (model F').Reach w' true g₀ g := by
  induction u with
  | first => exact .first
  | next _ a ih => exact .next ih (h.agreed a)
theorem line {g₀ g} (u : (model F).Line w true g₀ g) : (model F').Line w' true g₀ g := by
  induction u with
  | first => exact .first
  | next _ a m did ih => exact let ⟨i, e, run, aux, b, c⟩ := did; .next ih (h.agreed a) m ⟨i, e, run, aux, h.started ▸ b, h.noted ▸ c⟩
theorem released {y c r} (u : w.Released y c r) : w'.Released y c r :=
  let ⟨i, e, run, a, b⟩ := u; ⟨i, e, run, h.started ▸ a, h.noted ▸ b⟩
theorem protects {g} (u : (model F).Protects w true g) : (model F').Protects w' true g := by
  refine ⟨u.1.imp (fun e => e.trans (by rw [h.pub])) fun ⟨c, m, i, e, run, aux, a, b⟩ =>
    ⟨c, m, i, e, run, aux, h.started ▸ a, h.noted ▸ b⟩, fun k l => lt_of_le_of_lt (Finset.card_le_card fun c m => ?_) (u.2 k (h.symm.reach l))⟩
  simp only [Finset.mem_filter] at m ⊢
  exact ⟨m.1, mt h.honest.1 m.2⟩
theorem unsigned {f} (u : Unsigned F .opened w f) : Unsigned F' .opened w' f := fun y k l ⟨r, a, enough, all, exact⟩ =>
  u y k (h.symm.line l) ⟨r, a, h.symm.enough (fun _ => h.symm.released) enough,
    fun c m z => h.symm.released (all c m (h.honest.1 z)), fun t c z ⟨y, v⟩ => ⟨(exact t c (h.honest.1 z) ⟨y, h.released v⟩).1, nofun⟩⟩
end Twin
end Graupel.Reshare.Out.Late
