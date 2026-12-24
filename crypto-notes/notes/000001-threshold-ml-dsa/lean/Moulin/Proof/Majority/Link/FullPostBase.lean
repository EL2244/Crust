import Common.Hops.Proof.Eval
import Shared.Games.Base.Mean
import Moulin.Proof.Engine.Inner
import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Majority.Flow.Base
import Moulin.Proof.Majority.Link.FullBase
import Moulin.Proof.Majority.Link.Net
import MoulinUnaided.Whole.Pads
open Common.Hop Moulin.Base Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Real.Full
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj.Full (Redraws Weighs)
open Moulin.Engine.Maj.Dig (merge Pairs)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : MoulinUnaided.Box.Setup} {α β γ : Type}

theorem flat_merge [Fintype β] [Nonempty β] (t : Engine.Task (eng G)) (g : Pairs (eng G) β → γ) :
    ((unif (Pairs (eng G) β)).bind fun π₀ => (unif (Pairs (eng G) β)).map fun π => g (merge t π π₀)) = (unif _).map g := by
  have i : Involutive fun p : Pairs (eng G) β × Pairs (eng G) β => (merge t p.2 p.1, merge t p.1 p.2) := fun p =>
    Prod.ext (funext₂ fun a b => by simp only [merge]; split <;> rfl) (funext₂ fun a b => by simp only [merge]; split <;> rfl)
  have e := congrArg (PMF.map (g ∘ Prod.fst)) (flat_map_equiv i.toPerm)
  rw [PMF.map_comp, flat_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp] at e
  exact e.trans (congrArg _ (funext fun a => PMF.map_const _ (g a)))
theorem pad_merge [AddCommGroup β] {t : Engine.Task (eng G)} {j} (hj : j ∈ t.old \ G.C) (π π₀ : Pairs (eng G) β) :
    pad (merge t π π₀) t.old j = pad π t.old j := sum_congr rfl fun i hi => by
  simp only [merge, hi, hj, and_true]
  split_ifs <;> rfl
theorem leaves_if {Q : Type} {R : Q → Type} {p p' : Prog Q R β} {P : β → Prop} {b : Prop} {i : Decidable b}
    (h : b → Leaves P p) (h' : Leaves P p') : Leaves P (@ite _ b i p p') := by cases i; exacts [h', h ‹_›]
theorem leaves_and {Q : Type} {R : Q → Type} {p : Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_of_map {Q : Type} {R : Q → Type} {p : Prog Q R β} {f : β → γ} {P : γ → Prop} (h : Leaves P (f <$> p)) :
    Leaves (fun a => P (f a)) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_to {Q : Type} {R : Q → Type} {p : Prog Q R β} {f : β → γ} {P : γ → Prop} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_bind h fun _ h => h
theorem leaves_imp {Q : Type} {R : Q → Type} {p : Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := bind_pure p ▸ leaves_bind h i
theorem leaves_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {wt : Q → ℕ} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (Inv : σ → Prop) (hh : ∀ x s, wt x = 0 → Inv s → Leaves (Inv ·.2) (h x s)) {p : Prog Q R β} (hp : Weighs wt p 0) {s}
    (hs : Inv s) : Leaves (Inv ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret b => exact hs
  | draw q k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact leaves_bind (hh x s (Nat.le_zero.1 hp.1) hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr

def Kept (s : MoulinUnaided.Box.State G) (x : Call G) (o : Option (Msg × MoulinUnaided.Box.State G)) : Prop := ∀ y ∈ o, y.2.runs = s.runs ∧
  ∀ a ∈ MoulinUnaided.Whole.PadLayer.moved x y.2.requests, match x with | .net r .. => a.run = r | .turn c _ => ∃ b ∈ s.requests[c]?, a.run = b.run | _ => True
variable (s : MoulinUnaided.Box.State G)
theorem kept_if {x o o'} {b : Prop} {i : Decidable b} (h : Kept s x o) (h' : Kept s x o') : Kept s x (@ite _ b i o o') := by
  cases i <;> assumption
theorem kept_some {x m s'} (h : s'.runs = s.runs) (hx : ∀ l : List (Request G), MoulinUnaided.Whole.PadLayer.moved x l = none) : Kept s x (some (m, s')) :=
  fun _ e => by cases e; exact ⟨h, fun a ha => by rw [hx] at ha; cases ha⟩
theorem kept_step (r j u x) : Leaves (Kept s (.net r j x)) (s.step r j u x) := by
  unfold State.step
  dsimp only
  split
  iterate 4 exact kept_some s rfl fun _ => rfl
  · exact kept_if s (kept_some s rfl fun _ => rfl) nofun
  · refine leaves_if (fun _ => ?_) nofun
    cases ‹Then G›
    exacts [fun _ _ => kept_some s rfl fun _ => rfl, kept_if s (kept_some s rfl fun _ => rfl) nofun, kept_some s rfl fun _ => rfl,
      fun _ => kept_some s rfl fun _ => rfl, kept_if s (kept_some s rfl fun _ => rfl) nofun]
  · exact kept_if s (kept_some s rfl fun _ => rfl) nofun
  · refine leaves_if (fun _ => leaves_map _ fun _ _ e => ?_) nofun
    cases e
    exact ⟨rfl, fun a ha => by simp only [MoulinUnaided.Whole.PadLayer.moved, List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha; rw [← ha]⟩
  · exact kept_some s rfl fun _ => rfl
  · nofun
theorem kept_follow (r j u L) : Leaves (Kept s (.relay r j L)) (s.follow r j u L) := by
  unfold State.follow
  split
  exacts [leaves_if (fun _ _ => kept_some s rfl fun _ => rfl) nofun, kept_if s (kept_some s rfl fun _ => rfl) nofun, nofun]
theorem kept_turn (u c a x) (ha : s.requests[c]? = some a) : Leaves (Kept s (.turn c x)) (s.turn u c a x) := by
  have k {m b τ} (h : b.run = a.run) : Kept s (.turn c x) (some (m, { s.request c b with tags := τ })) := fun _ e => by
    cases e
    refine ⟨rfl, fun a' ha' => ⟨a, ha, ?_⟩⟩
    rw [MoulinUnaided.Whole.PadLayer.moved, State.request, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at ha'
    cases ha'; exact h
  unfold State.turn
  dsimp only
  split
  exacts [leaves_map _ fun _ => kept_if s (k rfl) (k rfl), k rfl, k rfl, nofun]
def Ran (x : Call G) (o : Option Msg × MoulinUnaided.Box.State G) : Prop := o.2.runs = s.runs ∧ (o.1.isSome → ∀ a ∈ MoulinUnaided.Whole.PadLayer.moved x o.2.requests,
  match x with | .net r .. => a.run = r | .turn c _ => ∃ b ∈ s.requests[c]?, a.run = b.run | _ => True)
theorem ran_inRun {x r} {f : MoulinUnaided.Box.Run G → X (Option (Msg × MoulinUnaided.Box.State G))} (h : ∀ u, Leaves (Kept s x) (f u)) : Leaves (Ran s x) (s.inRun r f) := by
  refine leaves_bind (P := Kept s x) (by cases s.runs[r]?; exacts [nofun, h _]) ?_
  rintro (_ | y) hy
  exacts [⟨rfl, nofun⟩, ⟨(hy y rfl).1, fun _ => (hy y rfl).2⟩]
theorem ran_turn (c x) : Leaves (Ran s (.turn c x)) (MoulinUnaided.Box.answer (.turn c x) s) := by
  rw [MoulinUnaided.Box.answer, State.inRequest]
  rcases h : s.requests[c]? with _ | a
  exacts [⟨rfl, nofun⟩, ran_inRun s fun u => kept_turn s u c a x h]
def Entered (t : Engine.Task (eng G)) (o : Firsts G × MoulinUnaided.Box.State G) : Prop := (o.1 = none → o.2 = s) ∧ (o.1.isSome → ∃ u,
  o.2.runs = s.runs ++ [u] ∧ ∀ P key, u = .batch P key → P = t.old ∧
    ∀ j L k pool, o.2.place s.runs.length j = ⟨L, .entered k pool⟩ → j ∈ P \ G.C)
theorem entered (rid e) : Leaves (Entered s e.t) (MoulinUnaided.Join.enter rid e s) := by
  refine leaves_if (fun _ => ?_) ⟨fun _ => rfl, nofun⟩
  split
  · exact ⟨nofun, fun _ => ⟨_, rfl, nofun⟩⟩
  · next P _ _ _ h =>
    refine fun _ _ _ => ⟨nofun, fun _ => ⟨_, rfl, fun P' _ e' => ?_⟩⟩
    cases e'
    refine ⟨by rw [Task.old, h], fun j L k pool hj => ?_⟩
    simp only [State.addBatch, State.start, update_self] at hj
    split_ifs at hj with h1 h2 <;> cases hj
    exact mem_sdiff.2 ⟨h2, h1⟩
  · exact fun _ => ⟨nofun, fun _ => ⟨_, rfl, nofun⟩⟩
theorem shared_shared (π π' : Streams G (Vec 5 Fq)) : shared (shared s π) π' = shared s π' := by
  rcases h : s.runs.getLast? with _ | _ | _ | _ <;> simp only [shared, h, update_idem, update_self]
  congr 2
  funext j
  rcases s.place (s.runs.length - 1) j with ⟨L, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
theorem shared_runs (π : Streams G (Vec 5 Fq)) : (shared s π).runs = s.runs := by unfold shared; split <;> rfl
end Moulin.Proof.Real.Full
