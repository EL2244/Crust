import Moulin.Proof.Majority.Roster.FlatSimTop
import MoulinUnaided.Proof.Whole.Flat.Plan
import MoulinUnaided.Proof.Whole.Flat.Sum
import MoulinUnaided.Proof.Whole.Flat.UpAdd
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open Shared.Gauss.Tool MeasureTheory
variable {G : Setup} {α : Type} {l : Places}

theorem rel_init (x : Fin 128) : Rel l x (.init : St G) (⟨[], [], [], [], [], 0⟩, fun _ => .init) := by
  refine ⟨⟨⟨⟨.nil, nofun, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, rfl, rfl, rfl⟩, fun s =>
    ⟨rfl, nofun, fun _ _ => rfl, nofun, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, nofun, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, nofun, fun _ _ _ => rfl, nofun, fun _ _ _ _ _ => rfl⟩,
    ⟨nofun, nofun, nofun, nofun, fun _ => ⟨.nil, rfl, fun _ => ⟨nofun, fun h => nomatch h.1⟩⟩⟩, rfl, rfl, nofun, rfl, nofun,
    fun _ => ⟨rfl, le_rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩⟩⟩
theorem Marked.low {gs : Gates G} {x} {z : State G} (h : Marked gs x z) (e : ∀ y ∈ gs, ∀ ρ, y.task.kind = .make ρ → Early l G ρ)
    {of : ℕ} (lt : of < gs.countP (·.makes)) : lineOf z of ∈ lines l := by
  rw [lines, lineOf_eq]
  cases q : (z.runs.filterMap born)[of]? with
  | none => exact absurd (gens_length h.runs ▸ lt) (not_lt.2 (List.getElem?_eq_none_iff.1 q))
  | some ρ =>
    obtain ⟨u, hu, b⟩ := List.mem_filterMap.1 (List.mem_of_getElem? q)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have lt : i < gs.length := h.runs.length_eq ▸ hi
    have ran : Ran gs gs[i] z.runs[i] := List.forall₂_iff_get.1 h.runs |>.2 i lt hi
    have mem := List.getElem_mem lt
    generalize z.runs[i] = u at b ran
    generalize gs[i] = y at ran mem
    cases u <;> cases b
    obtain ⟨s, ⟨ρ' | _ | _⟩, _, _⟩ := y
    · have same : G.on ρ = G.on ρ' := ran.2.1
      have := e _ mem ρ' rfl
      simp only [Early, spot, Option.elim_some] at this ⊢
      rwa [same]
    all_goals exact absurd ran.2.2 nofun
theorem costs {nb} {last : α → State G → X Bool} {idle name} (two : Two) (ok : G.Ok) (hi : ∀ x ∈ lines l, Idle x (idle x))
    (keeps : ∀ x ∈ lines l, ∀ g y, Stays l x g nb (idle x) y) (ends : Ends last name) : Costs l nb last idle name := fun B => by
  have : ∀ z, Countable ((flat l nb last true).V z) := fun
    | .inl z => (by cases z <;> infer_instance : Countable (Ora.Ans z))
    | .inr (.inl _) => (inferInstance : Countable (Moulin.Engine.Val (eng G)))
    | .inr (.inr _) => (inferInstance : Countable CrsLayer.Block)
  rw [← sum_coe_sort]
  simp only [chance_eq]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (lazy_le_sum _ _ _ fun g => ?_)
  obtain ⟨one, two⟩ := two G α l g nb last name B
  choose key hp using ends (Table.ora g)
  let pick (a : α) (z : State G) : lines l := if h : lineOf z (key a z) ∈ lines l then ⟨_, h⟩ else ⟨_, l.any_mem⟩
  refine one.trans_le ((val_le_sum _ (f' := fun x a z => if pick a (seven z.2.2) = x then win g last a z else 0)
    (fun a z => by simp) ..).trans (sum_le_sum fun x _ => le_trans ?_ (two ok x _ (hi x x.2))))
  refine val_le_rel (Rel l x.1) (fun a z w h => ?_) (fun y z w F F' h le => ?_) _ _ _ (rel_init x)
  · split_ifs with e
    · rw [h.later.2.1.2.1]
      exact hp a _ _ _ _ h.later.1 fun lt => by rw [← e]; simp only [pick, dif_pos (h.later.1.1.low h.early lt)]
    · exact zero_le
  · exact keeps x x.2 g y z w h F F' fun a b ⟨e, r⟩ => by obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; cases e; exact le _ _ _ r
theorem splits_of (two : Two) (start : SimStart) (reply : SimReply) (gate : SimGate) (audit : SimAudit) (base : SimBase) :
    Lines.Splits := fun G l nb idle ok hi => by
  have keeps (x) (hx : x ∈ lines l) (g) : ∀ y, Stays l x g nb (idle x) y
    | .move (.base y) => (base G l x g nb _ (hi x hx)).1 y
    | .move (.start j t) => start G l x g nb _ (hi x hx) j t
    | .move (.audit c) => (audit G l x g nb _ (hi x hx)).1 c
    | .move (.coin e d) => (base G l x g nb _ (hi x hx)).2.1 e d
    | .move (.pass c v) => gate G l x g nb _ (hi x hx) c v
    | .move (.reply c r held off) => reply G l x g nb _ (hi x hx) c r held off
    | .move .look => (audit G l x g nb _ (hi x hx)).2
    | .oracle p => (base G l x g nb _ (hi x hx)).2.2 p
  obtain ⟨a, b, c⟩ := sum G
  exact ⟨costs two ok hi keeps a, costs two ok hi keeps b, costs two ok hi keeps c⟩
end MoulinUnaided.Whole.Marking.Spot
