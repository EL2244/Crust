import Refine.MoulinMajorityFull.Proof.Game.Run.CopyDealEq
import Refine.MoulinMajorityFull.Proof.Game.Run.FastEq
import Refine.MoulinMajorityFull.Proof.Game.Run.NatKey
import MoulinMajority.Model.Party
open Moulin
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof
variable {G : Setup} {β γ : Type}

abbrev ShownP := (List (Fp × Fp) × Fp) × Fp
noncomputable def evalShown (a : Affine → Fp) (s : OpenedRelation) : ShownP := ((s.1.1.map fun p => (a p.1, a p.2), a s.1.2), s.2)
def masksC (plain kept : Array Fp) (l : List (Relation Fp)) (z : Array Fp × ℕ × ℕ) : Array Fp × ℕ × ℕ :=
  l.foldl (fun z x => match x.mask with
    | none => (z.1.push 0, z.2)
    | some false => (z.1.push (rd' plain z.2.1), z.2.1 + 1, z.2.2)
    | some true => (z.1.push (rd' kept z.2.2), z.2.1, z.2.2 + 1)) z
def lowC (l : List (Relation Fp)) (m : Array Fp) : Array (List (Fp × Fp) × Fp) := (l.toArray.zip m).map fun y => (y.1.pairs, y.1.v - y.2)
def valuesC (low : Array (List (Fp × Fp) × Fp)) : Array Fp := low.map fun y => (y.1.map fun p => p.1 * p.2).sum + y.2
def resultsC (m y : Array Fp) : List (Fp × Fp) := ((m.zip y).map fun z => (z.2, z.1 + z.2)).toList

variable (t : Task G) (i : Party G) (o : PartyState G)
def ShowsAgree (R : β → γ → Prop) (a : Affine → Fp) (plain kept : Array Fp) :
    Program Fp γ → PreCommit G (β × List OpenedRelation × ℕ) → ℕ × ℕ → Array ShownP → ℕ → Prop
  | .done b', e, _, seen', n => ∃ b seen, e = .done (b, seen, n) ∧ R b b' ∧ seen.map (evalShown a) = seen'.toList
  | .fail, e, _, _, _ => e = .fail
  | .step c k, e, at', seen', n => let m := masksC plain kept c (#[], at'); let low := lowC c m.1
    ∃ s κ, e = .send s κ ∧ (s.body o).sum = (paddedC t i o n low.size (rd' (valuesC low))).vals ∧ ∀ r l,
      let y := tab' low.size fun j => (r.sum j).1
      ShowsAgree R a plain kept (k (resultsC m.1 y)) (κ r l) m.2 (seen' ++ low.zip y) (n + 1)

noncomputable def readAt (v : Bool → ℕ → Fp) : Affine →ₗ[Fp] Fp := ⟨⟨fun x => x v, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem toList_tab {α : Type} (n : ℕ) (f : ℕ → α) : (tab' n f).toList = (List.range n).map f := by
  apply List.ext_getElem <;> simp [tab']
theorem masksC_eq (v : Bool → ℕ → Fp) (plain kept : Array Fp) (hp : v false = rd' plain) (hk : v true = rd' kept) (c : List (Relation Affine))
    (n : Bool → ℕ) (acc : Array Fp) : masksC plain kept (c.map (Relation.map' (readAt v))) (acc, n false, n true) =
      (acc ++ ((assign c n).1.map (readAt v)).toArray, (assign c n).2 false, (assign c n).2 true) := by
  induction c generalizing n acc with
  | nil => simp [masksC, assign]
  | cons x c ih =>
    have h1 (k : ℕ) : readAt v (cell false k) = rd' plain k := by rw [← hp]; rfl
    have h2 (k : ℕ) : readAt v (cell true k) = rd' kept k := by rw [← hk]; rfl
    have ih' := ih fun b => if x.mask = some b then n b + 1 else n b
    unfold masksC at ih' ⊢
    rcases hx : x.mask with _ | _ | _ <;> simp only [hx] at ih' <;>
      simp only [List.map_cons, List.foldl_cons, Relation.map', assign, hx] <;> simp at ih' <;> simp [ih', h1, h2]
theorem low_list (g : Affine →ₗ[Fp] Fp) (c : List (Relation Affine)) (ms : List Affine) :
    (lowC (c.map (Relation.map' g)) (ms.map g).toArray).toList =
      (List.zipWith (fun c r => (c.pairs, c.v - r)) c ms).map fun z => (z.1.map fun p => (g p.1, g p.2), g z.2) := by
  simp only [lowC, Array.toList_map, Array.toList_zip]
  induction c generalizing ms with
  | nil => simp
  | cons x c ih => cases ms with
    | nil => simp
    | cons r ms => simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, ih]; simp [Relation.map']
theorem results_list (g : Affine →ₗ[Fp] Fp) (hg : g 1 = 1) (ms : List Affine) (y : Array Fp) : resultsC (ms.map g).toArray y =
    (List.zipWith (fun r y => (y, r + y • (1 : Affine))) ms y.toList).map fun z => (z.1, g z.2) := by
  simp only [resultsC, Array.toList_map, Array.toList_zip]
  generalize y.toList = ys
  induction ms generalizing ys with
  | nil => simp
  | cons r ms ih => cases ys with
    | nil => simp
    | cons y ys => simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, ih]; simp [hg]

theorem shows_agree (P : Plan) (plain kept : Tw) (hp : plain.vals = P.points t i o false) (hk : kept.vals = P.points t i o true)
    (R : β → γ → Prop) (p : Program Affine β) : ∀ (q : Program Fp γ) (n : Bool → ℕ) (seen : List OpenedRelation) (seen' : Array ShownP) (k : ℕ)
    (x : PartyState G → Message G), p.Maps' (readAt fun b n => (P.points t i o b n).1) R q → seen.map (evalShown (P.eval t i o)) = seen'.toList →
    ShowsAgree t i o R (P.eval t i o) plain.p kept.p q (P.openings t i p n seen k x) (n false, n true) seen' k := by
  set g := readAt fun b n => (P.points t i o b n).1
  induction p with
  | done b => intro q n seen seen' k x h hs; cases q <;> simp [Program.Maps'] at h; exact ⟨b, seen, rfl, h, hs⟩
  | fail => intro q n seen seen' k x h hs; cases q <;> simp [Program.Maps'] at h; rfl
  | step c f ih =>
    intro q n seen seen' k x h hs
    cases q with
    | step c' f' =>
      obtain ⟨rfl, h2⟩ := (maps_step' _ _ _ _ _).1 h
      have hm := masksC_eq (fun b n => (P.points t i o b n).1) plain.p kept.p (by rw [← hp]; rfl) (by rw [← hk]; rfl) c n #[]
      have hl := low_list g c (assign c n).1
      rw [ShowsAgree, hm]
      simp only [Array.empty_append]
      generalize lowC (c.map (Relation.map' g)) ((assign c n).1.map g).toArray = low at hl
      have hn : low.size = (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).length := by
        rw [← Array.length_toList, hl, List.length_map]
      refine ⟨_, _, rfl, ?_, fun r l => ?_⟩
      · rw [paddedC_vals, hn]
        refine congrArg (o.padded t i k _) (funext fun j => ?_)
        rw [rd', Array.getD_eq_getD_getElem?, valuesC, Array.getElem?_map, ← Array.getElem?_toList, hl, List.getElem?_map]
        cases (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1)[j]? with
        | none => rfl
        | some z => simp [onPoints, Function.comp_def]; rfl
      · rw [results_list g rfl, toList_tab, hn]
        refine ih _ _ _ _ _ _ _ (h2 _) ?_
        rw [List.map_append, hs, Array.toList_append, Array.toList_zip, toList_tab, hl, List.zip_map_left]
        rfl
    | _ => simp [Program.Maps'] at h

def programF (kept e : ℕ → Fp) (live : ℕ → ℕ) : Program Fp (Outputs Fp) := match t with
  | .batch _ _ ⟨K, _, _⟩ => batchingF t.row kept e K live
  | _ => makingF t.row kept e
attribute [local irreducible] Program.Maps' batchProgram keygenProgram batchingF makingF
theorem plan_run_eq (e : ℕ → Affine) (live : ℕ → ℕ) : t.plan.program e live = match t with
    | .batch _ _ ⟨K, _, _⟩ => batchProgram t.row (cell true) e K live
    | _ => keygenProgram t.row (cell true) e := by cases t <;> rfl
theorem engine_agrees (plain kept : Tw) (hp : plain.vals = t.plan.points t i o false) (hk : kept.vals = t.plan.points t i o true)
    (w : ℕ → Fp) (live : ℕ → ℕ) (n : Bool → ℕ) (seen : List OpenedRelation) (seen' : Array ShownP) (k : ℕ) (x : PartyState G → Message G)
    (hs : seen.map (evalShown (t.plan.eval t i o)) = seen'.toList) :
    ShowsAgree t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) plain.p kept.p
      (programF t (rd' kept.p) (fun n => w n * rd' plain.p n) live)
      (t.plan.openings t i (t.plan.program (fun n => w n • cell false n) live) n seen k x) (n false, n true) seen' k := by
  refine shows_agree t i o t.plan plain kept hp hk _ _ _ _ _ _ _ _ ?_ hs
  have h1 : rd' kept.p = fun k => readAt (fun b n => (t.plan.points t i o b n).1) (cell true k) := by
    funext k; show _ = (t.plan.points t i o true k).1; rw [← hk]; rfl
  have h2 : (fun n => w n * rd' plain.p n) = fun k => readAt (fun b n => (t.plan.points t i o b n).1) (w k • cell false k) := by
    funext k; show _ = w k * (t.plan.points t i o false k).1; rw [← hp]; rfl
  have hb (K : ℕ) := maps_batching' (readAt fun b n => (t.plan.points t i o b n).1) rfl t.row (cell true) (fun n => w n • cell false n) K live
  have hm := maps_making' (readAt fun b n => (t.plan.points t i o b n).1) rfl t.row (cell true) fun n => w n • cell false n
  simp only [← h1, ← h2, batchingF_eq, makingF_eq] at hb hm
  have e : (t.plan.eval t i o) = readAt fun b n => (t.plan.points t i o b n).1 := rfl
  rw [e, plan_run_eq]
  cases t with
  | batch S key K => exact hb K.attempts
  | keygen ρ => exact hm
  | reshare S key ρ => exact hm
end MoulinMajority
