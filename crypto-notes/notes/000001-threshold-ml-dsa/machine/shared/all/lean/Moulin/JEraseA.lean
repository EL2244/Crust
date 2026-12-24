import Moulin.JEraseDef
import Lang.CostBudget
/-! A real computation and the erased one in step: the judgement and its rules. -/
namespace Threshold.Moulin
open Skel Lang

abbrev EM := OptionT (StateT ES Orc)
variable (O : Oracle) (f : Ev Store → Ev Bytes) {α β γ δ : Type}
/-- From the words of ev followed by others, y shows the view of ev and gives r. -/
def Tells (y : EM β) (ev : Events) (r : Option β) : Prop :=
  ∀ rest seen, Gives O (y.run.run (reveals ev ++ rest, seen)) (r, rest, seen ++ ev.map f)
def SimsM (x : Full α) (y : EM β) (Q : α → β → Prop) : Prop :=
  ∀ tr, ∃ ev, (x.run tr).2 = tr ++ ev ∧
    match (x.run tr).1 with
    | some a => ∃ b, Q a b ∧ Tells O f y ev (some b)
    | none => Ev.fault ∉ ev → Tells O f y ev none

variable {O f}
theorem reveals_append (a b : Events) : reveals (a ++ b) = reveals a ++ reveals b := List.filterMap_append
theorem Tells.pure (b : β) : Tells O f (pure b) [] (some b) := fun _ seen => by rw [List.map_nil, List.append_nil]; rfl
theorem Tells.bind {y : EM β} {h : β → EM δ} {ev ev' : Events} {b : β} {r : Option δ} (h1 : Tells O f y ev (some b))
    (h2 : Tells O f (h b) ev' r) : Tells O f (y >>= h) (ev ++ ev') r := fun rest seen => by
  rw [reveals_append, List.append_assoc, List.map_append, ← List.append_assoc seen]
  exact Gives.bind (h1 _ seen) (h2 rest _)
theorem Tells.stop {y : EM β} {h : β → EM δ} {ev : Events} (h1 : Tells O f y ev none) : Tells O f (y >>= h) ev none :=
  fun rest seen => Gives.bind (h1 rest seen) rfl

namespace SimsM
theorem pure {a : α} {b : β} {Q : α → β → Prop} (h : Q a b) : SimsM O f (pure a) (pure b) Q :=
  fun tr => ⟨[], (List.append_nil tr).symm, b, h, .pure b⟩
theorem bind {x : Full α} {y : EM β} {Q : α → β → Prop} {g : α → Full γ} {h : β → EM δ} {P : γ → δ → Prop}
    (hx : SimsM O f x y Q) (hg : ∀ a b, Q a b → SimsM O f (g a) (h b) P) : SimsM O f (x >>= g) (y >>= h) P := by
  intro tr
  obtain ⟨ev, e1, h1⟩ := hx tr
  rw [run_bind]
  rcases hr : x.run tr with ⟨_ | a, tr'⟩
  · rw [hr] at e1 h1
    exact ⟨ev, e1, fun hn => (h1 hn).stop⟩
  · rw [hr] at e1 h1
    simp only at e1 h1 ⊢
    obtain ⟨b, hb, ha⟩ := h1
    obtain ⟨ev', e2, h2⟩ := hg a b hb tr'
    refine ⟨ev ++ ev', by rw [e2, e1, List.append_assoc], ?_⟩
    rcases hr2 : (g a).run tr' with ⟨_ | c, tr''⟩
    · rw [hr2] at h2
      exact fun hf => ha.bind (h2 fun m => hf (List.mem_append_right _ m))
    · rw [hr2] at h2
      obtain ⟨d, hd, h4⟩ := h2
      exact ⟨d, hd, ha.bind h4⟩
theorem left {x : Full α} {Q : α → Prop} {g : α → Full γ} {h : EM δ} {P : γ → δ → Prop}
    (hx : SimsM O f x (Pure.pure ()) fun a _ => Q a) (hg : ∀ a, Q a → SimsM O f (g a) h P) : SimsM O f (x >>= g) h P := by
  have := bind (h := fun _ => h) hx fun a _ => hg a
  rwa [pure_bind] at this
theorem stop {Q : α → β → Prop} : SimsM O f (failure : Full α) (failure : EM β) Q :=
  fun tr => ⟨[], (List.append_nil tr).symm, fun _ _ seen => by rw [List.map_nil, List.append_nil]; rfl⟩
theorem fault {y : EM β} {Q : α → β → Prop} : SimsM O f (do (keepAll .fault : StateM Events Unit); failure : Full α) y Q :=
  fun _ => ⟨[.fault], rfl, fun h => absurd (List.mem_singleton.mpr rfl) h⟩
theorem check (b : Bool) : SimsM O f (check keepAll b) (Pure.pure ()) fun _ _ => b = true := by
  cases b
  · exact fault
  · exact pure rfl
theorem tell {e : Ev Store} {e' : Ev Bytes} (he : reveals [e] = []) (hf : f e = e') :
    SimsM O f (monadLift (keepAll e) : Full Unit) (tell e') fun _ _ => True :=
  fun _ => ⟨[e], rfl, (), trivial, fun _ _ => by rw [he, List.map_singleton, hf]; rfl⟩
theorem word {l : List Nat} (hf : f (.reveal l) = .reveal l) :
    SimsM O f (monadLift (keepAll (.reveal l)) : Full Unit) word fun _ w => w = l :=
  fun _ => ⟨[.reveal l], rfl, l, rfl, fun _ _ => by rw [List.map_singleton, hf]; rfl⟩
theorem xof (d : Dom) (x x' : Bytes) (n : Nat) :
    SimsM O f (OptionT.lift (xof (askO O) d x n)) (OptionT.lift (xof (fun q => StateT.lift (Prog.ask q .ret : Orc Chunk)) d x' n))
      fun y y' => x = x' → y = y' := by
  intro tr
  have e : (OptionT.lift (Threshold.xof (askO O) d x n) : Full Bytes).run tr = (some (stream O d x n), tr) := by
    show (some ((Threshold.xof (askO O) d x n).run tr).1, ((Threshold.xof (askO O) d x n).run tr).2) = _
    rw [xof_askO]
  rw [e]
  refine ⟨[], (List.append_nil tr).symm, stream O d x' n, fun h => by rw [h], fun rest seen => ?_⟩
  let M : MRel (StateT ES Orc) (StateM Events) :=
    { R := fun x y => ∀ s tr, Gives O (x.run s) ((y.run tr).1, s) ∧ (y.run tr).2 = tr
      pure := fun _ _ _ => ⟨rfl, rfl⟩
      bind := fun {_ _ x y f g} hx hf s tr => by
        have h := hf (y.run tr).1 s (y.run tr).2
        exact ⟨Gives.bind (hx s tr).1 h.1, h.2.trans (hx s tr).2⟩ }
  have h := (M.xof (ask := fun q => StateT.lift (Prog.ask q .ret : Orc Chunk)) (ask' := askO O) (fun _ _ _ => ⟨rfl, rfl⟩) d x' n
    (rest, seen) []).1
  rw [xof_askO] at h
  rw [List.map_nil, List.append_nil]
  exact Gives.bind h rfl
end SimsM
end Threshold.Moulin
