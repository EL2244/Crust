import Moulin.Proof.Majority.Grant.CountUpperBase
import MoulinUnaided.Proof.Whole.Flat.BookStart
import MoulinUnaided.Proof.Whole.Flat.KeySplit
import MoulinUnaided.Proof.Whole.Flat.PadEnter
import MoulinUnaided.Proof.Whole.Flat.SimBase
import MoulinUnaided.Proof.Whole.Flat.SimGate
import MoulinUnaided.Proof.Whole.Flat.SimTop
import MoulinUnaided.Proof.Whole.Flat.TwoLine
import MoulinUnaided.Proof.Whole.Flat.UpEnter
import MoulinUnaided.Proof.Whole.Flat.UpTurn
import MoulinUnaided.Proof.Whole.Flat.WorldReply
open Common.Hop MoulinUnaided.Whole.CrsLayer.Any
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads wider starts replies audits gates)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (crowd patterns pattern)
open Moulin.Proof.Tally (Tallies leaves_any)
open Moulin.Proof.Taken.Grant (adds)
open Common.Hop (raise)
open Shared.Gauss.Tool
variable {G : Setup} {α β σ Q : Type} {R : Q → Type} {l : Places} {g : Table G} {nb n : ℕ}

def founding (j : Party G) (t : Moulin.Engine.Task (eng G)) : List ℕ := match t.kind with
  | .make ρ => if j ∈ G.on ρ then [ρ] else []
  | _ => []
def founded : Ask G → List ℕ | .move (.start j t) => founding j t | _ => []
theorem leaves_law {h : (x : Q) → σ → PMF (R x × σ)} {P : β → Prop} {p : Prog Q R β} (e : Leaves P p) {s r}
    (hr : r ∈ (lawWith h p s).support) : P r.1 := by
  induction p generalizing s with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; exact e
  | draw q k ih => obtain ⟨b, -, c⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (e b) c
  | ask x k ih => obtain ⟨b, -, c⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (e b.1) c
theorem keeps {x} {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) : ∀ y, Stays l x g nb idle y
  | .move (.base y) => (simBase (nets upNet) (relays upRelay) (turns upTurn) looks G l x g nb _ hi).1 y
  | .move (.start j t) => simStart starts G l x g nb _ hi j t
  | .move (.audit c) => (simAudit aims_hold audits G l x g nb _ hi).1 c
  | .move (.coin e d) => (simBase (nets upNet) (relays upRelay) (turns upTurn) looks G l x g nb _ hi).2.1 e d
  | .move (.pass c v) => simGate (enters upEnter) aims_hold wider gates G l x g nb _ hi c v
  | .move (.reply c r held off) => simReply wider replies audits G l x g nb _ hi c r held off
  | .move .look => (simAudit aims_hold audits G l x g nb _ hi).2
  | .oracle p => (simBase (nets upNet) (relays upRelay) (turns upTurn) looks G l x g nb _ hi).2.2 p
theorem route_runs {idle : Party G × Moulin.Engine.Task (eng G)} {x} (y : Ask G) (hy : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) :
    Leaves (·.2.runs = m.runs) (route l idle x y m) := by
  have one {δ ε : Type} (p : Both G δ) {f : δ → ε × Marks G} (e : ∀ a, (f a).2.runs = m.runs) : Leaves (·.2.runs = m.runs) (f <$> p) :=
    leaves_any p e
  have aft (s r relay q) : Leaves (·.2.runs = m.runs) (after m s r relay q) := leaves_any _ fun _ => leaves_any _ fun _ => rfl
  rcases y with ((((⟨y, h⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact h.elim | exact one _ fun _ => rfl | exact aft _ _ _ _ | skip
    · rw [route_net]; split_ifs
      · rfl
      refine leaves_bind (aft _ _ _ _) fun o e => ?_
      show Marks.runs (ite ..) = _
      split_ifs
      · cases Gates.tries .. <;> exact e
      · exact e
    · exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
  case move.start => exact absurd rfl (hy j t)
  case move.pass =>
    simp only [route]
    cases m.runs[c]? with
    | none => rfl
    | some y =>
      simp only [Option.elim]; split_ifs
      · rfl
      · exact one _ fun o => by dsimp only; split_ifs <;> rfl
  case move.look => exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
  all_goals exact one _ fun _ => rfl
theorem route_start {idle : Party G × Moulin.Engine.Task (eng G)} {x} (j t) (m : Marks G) : Leaves
    (fun o => o.2.runs = m.runs ∨ o.1.1.isSome ∧ ∃ s, o.2.runs = m.runs ++ [(s, j, t)]) (route l idle x (.move (.start j t)) m) := by
  simp only [route]
  split_ifs
  · refine leaves_any _ fun o => ?_
    split_ifs with k
    exacts [leaves_any _ fun _ => .inr ⟨k, _, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem step_refused {j ρ} (hj : j ∉ G.on ρ) (z : St G) : step l g nb true (.move (.start j ⟨.make ρ⟩)) z = .pure ((none, []), z) := by
  refine step_pure ?_
  by_cases e : Early l G ρ
  · rw [← law_refused l g nb (fun c => hj (mem_sdiff.1 c).1) z.1 z.2]
    simp only [lay, layer, source, e, implies_true]
  · exact start_none ((origin_make ρ).trans (if_neg fun c => e (c rfl)))
theorem patterns_le (x) {ts : List (Moulin.Engine.Task (eng G))} {o : List ℕ} (h : ∀ ρ, ⟨.make ρ⟩ ∈ ts → ρ ∈ o) :
    (patterns x ts).length ≤ #o.toFinset := by
  rw [patterns, List.length_reverse, ← List.card_toFinset]
  refine le_trans (card_le_card fun s hs => ?_) (card_image_le (f := pattern (eng G)))
  obtain ⟨⟨ρ | _ | _⟩, ht, e⟩ := List.mem_filterMap.1 (List.mem_reverse.1 (List.mem_toFinset.1 hs))
  · dsimp only at e
    split_ifs at e
    exact mem_image.2 ⟨ρ, List.mem_toFinset.2 (h ρ ht), Option.some.inj e⟩
  all_goals cases e
variable (last : α → State G → X Bool)
theorem val_crowd {x} {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) (p : Prog (Ask G) Reply α) {o z w}
    (hp : Tallies (adds founded) p o fun _ o => #o.toFinset ≤ n) (h : Rel l x z w) (k : ∀ y ∈ w.1.runs, ∀ ρ, y.2.2 = ⟨.make ρ⟩ → ρ ∈ o) :
    Hop.val (step l g nb true) (fun a z => fixed g (raise ((crowd l nb last n).last a (full l nb last true z))) true) p z ≤ 0 := by
  induction p generalizing o z w with
  | ret a =>
    rw [val_ret]
    have : ¬ ∃ x, n < (patterns x (z.2.1.runs.map (·.dg.1))).length := by
      rintro ⟨x', lt⟩
      refine lt.not_ge ((patterns_le x' fun ρ m => ?_).trans hp)
      obtain ⟨a, ha, e⟩ := List.mem_map.1 m
      refine k ((aim w.1 x a.dg.1.back).1, a.party, a.dg.1.back) ?_ ρ (by rw [e]; rfl)
      rw [h.runs]
      exact List.mem_map.2 ⟨(a.party, a.dg.1), List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩
    exact le_of_eq ((congrArg (fun b => PMF.pure b true) (decide_eq_false this)).trans (by simp))
  | draw q f ih => rw [val_draw]; exact (avg_le_on fun b _ => ih b (hp b) h k).trans_eq (avg_const' ..)
  | ask y f ih =>
    rw [val_ask]
    refine ((keeps hi y z w h).left _ (fun b => if b ∈ (both l x g nb idle y w).support then 0 else ⊤) ?_).trans
      ((avg_le_on fun b hb => (if_pos hb).le).trans_eq (avg_const' ..))
    rintro a b ⟨⟨e, r⟩, ha⟩
    split_ifs with hb
    swap
    · exact le_top
    refine ih a.1 (hp a.1) r fun u hu ρ c => ?_
    obtain ⟨b', hb', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    by_cases s : ∃ j t, y = .move (.start j t)
    swap
    · rw [show b'.1.2.runs = _ from leaves_law (route_runs y (fun j t q => s ⟨j, t, q⟩) w.1) hb'] at hu
      exact List.mem_append_right _ (k u hu ρ c)
    obtain ⟨j, t, rfl⟩ := s
    rcases leaves_law (route_start j t w.1) hb' with q | ⟨some, s, q⟩ <;> rw [show b'.1.2.runs = _ from q] at hu
    · exact List.mem_append_right _ (k u hu ρ c)
    rcases List.mem_append.1 hu with hu | hu
    · exact List.mem_append_right _ (k u hu ρ c)
    cases List.mem_singleton.1 hu
    cases c
    by_cases hj : j ∈ G.on ρ
    · exact List.mem_append_left _ (by simp [founded, founding, hj])
    rw [step_refused hj, PMF.mem_support_pure_iff] at ha
    subst ha
    rw [← show _ = b'.1.1 from e] at some
    cases some
theorem crowd_zero {x} {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) {B : Unit → Prog (Ask G) Reply α}
    (hB : Moulin.Proof.Taken.Grant.Noted founded (fun _ o => #o.toFinset ≤ n) B) : (crowd l nb last n).chance B = 0 := by
  have : ∀ z, Countable ((flat l nb last true).V z) := fun
    | .inl z => (by cases z <;> infer_instance : Countable (Ora.Ans z))
    | .inr (.inl _) => (inferInstance : Countable (Moulin.Engine.Val (eng G)))
    | .inr (.inr _) => (inferInstance : Countable CrsLayer.Block)
  have e := lazy_le_sum (ι := Empty) (flat l nb last true).ν ((crowd l nb last n).play B) nofun fun g => by
    refine le_trans (le_of_eq ?_) ((val_crowd (l := l) (g := g) (nb := nb) last hi (B ()) (hB ()) (rel_init x) nofun).trans zero_le)
    refine (fixed_run g (fun y s => raise ((flat l nb last true).host y s)) (fun a s => raise ((crowd l nb last n).last a s)) (B ())
      (full l nb last true .init)).trans ?_
    exact (congrArg (avg · _) (lawWith_embed (h := fun y s => fixed g (raise ((flat l nb last true).host y s))) (full l nb last true)
      (host_flat g l nb last true) ..)).trans (avg_map' ..)
  rw [chance_eq]
  rw [sum_of_isEmpty] at e
  exact (congrArg ENNReal.toReal (le_antisymm e zero_le)).trans rfl
end MoulinUnaided.Whole.Marking.Spot
