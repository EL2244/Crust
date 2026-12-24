import MoulinHelped.Model.LightSimulator
import MoulinHelped.Proof.CallFlowBlind
open MoulinHelped.ByteBlame.Road.Sight
noncomputable section
namespace MoulinHelped.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame.Road.Sight
open Quantum (Same)
variable {G : Setup} {α β : Type} {t : Task G} {i : Party G} {o o' : PartyState G}

structure Near (t : Task G) (o o' : PartyState G) : Prop where
  keys : ∀ j ∈ partiesOf t, o.streams j = o'.streams j
  handed : o.received = o'.received
  dith : o.dither = o'.dither
theorem Near.alike (h : Near t o o') (i : Party G) : ByteBlame.Road.Sight.Alike t i o o' := by
  refine ⟨fun j hj => ?_, h.handed, fun c _ => by rw [h.dith]⟩
  have m : j ∈ partiesOf t := by
    rcases List.mem_append.1 (List.mem_of_mem_erase hj) with m | m
    exacts [mem_union_left _ ((mem_sort _).1 m), mem_union_right _ ((mem_sort _).1 m)]
  rw [h.keys j m]
  exact ⟨fun _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩⟩
theorem pad_eq {s : Finset (Party G)} {x x' : Party G → PairStreams × PairStreams} (h : ∀ j ∈ s, x j = x' j) (u : Use) :
    padOver i s x u = padOver i s x' u := by
  unfold padOver; split_ifs
  · exact sum_congr rfl fun j hj => by rw [h j (mem_of_mem_erase hj)]
  · rfl
theorem side_sub (t : Task G) (i : Party G) : t.padSet i ⊆ partiesOf t := by
  unfold Task.padSet; split_ifs
  exacts [subset_union_right, t.holders_subset.trans subset_union_left]
def Outs (t : Task G) (κ : PrepResult G) : Prop := ∀ j o o', Near t o o' → κ.out j o = κ.out j o'
def Local (t : Task G) : PreCommit G (PrepResult G) → Prop
  | .done κ => Outs t κ
  | .send m k => (∀ o o', Near t o o' → m.body o = m.body o') ∧ ∀ r l, Local t (k r l)
  | _ => True
def Gives (fin : β → Prop) : PreCommit G β → Prop
  | .done b => fin b
  | .send _ k => ∀ r l, Gives fin (k r l)
  | _ => True
theorem gives_then (p : PreCommit G α) {f : α → PreCommit G β} {fin : β → Prop} (h : ∀ a, Gives fin (f a)) : Gives fin (p >>= f) := by
  show Gives fin (p.bind f)
  induction p with
  | done a => exact h a
  | fail => trivial
  | send m k ih => exact ih
  | ask x k ih => trivial
theorem local_of {p : PreCommit G (PrepResult G)} {fin} (h : Reads t i fin p) (h' : Gives (Outs t) p) : Local t p := by
  induction p with
  | done a => exact h'
  | send m k ih => exact ⟨fun o o' a => h.1 o o' (a.alike i), fun r l => ih r l (h.2 r l) (h' r l)⟩
  | _ => trivial
variable (hG : G.Ok) (ht : t.Ok)
include hG ht
theorem gives_member (P : Plan) : Gives (Outs t) (P.party t i) := by
  unfold Plan.party
  refine gives_then _ fun _ => ?_
  by_cases hk : t.slots ≠ 0
  · rw [if_pos hk]; unfold Packed.engine
    refine gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ =>
      gives_then _ fun _ => gives_then _ fun _ j o o' a => ?_
    simp only [pack_held hk (a.alike j), pack_points hk (a.alike j)]
  rw [if_neg hk]
  refine gives_then _ fun _ => ?_
  split_ifs with hn
  · unfold Plan.engine
    refine gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ => gives_then _ fun _ j o o' a => ?_
    simp only [held_eq hG ht (a.alike j), points_eq hG ht (a.alike j)]
  · refine gives_then _ fun _ j o o' a => ?_
    funext x
    cases x <;> simp only [points_eq hG ht (a.alike j)]
    split_ifs with hi
    · have d : j ∈ t.dealers := by
        cases t with
        | reshare S k ρ => exact (mem_sort _).2 hi
        | _ => exact absurd rfl hn
      simp only [curve_eq hG ht (a.alike j) d true (.inl rfl)]
    · rfl
theorem local_member : Local t (t.plan.party t i) := local_of (reads_member hG ht t.plan) (gives_member hG ht t.plan)
theorem share_eq (h : Near t o o') (P : Plan) : P.additiveShare t i o = P.additiveShare t i o' := by
  funext n; simp only [Plan.additiveShare, Plan.weightedMask, cx_eq hG ht (h.alike i), ByteBlame.Road.Sight.round_eq hG ht (h.alike i)]
theorem y_eq (h : Near t o o') (P : Plan) : P.roundedShare t i o = P.roundedShare t i o' := by
  funext c; simp only [Plan.roundedShare, share_eq hG ht h, h.dith]
end MoulinHelped.LightSimulator
