import MoulinUnaided.Proof.Whole.Flat.KeyPlanAfter
import MoulinUnaided.Proof.Whole.Flat.TwoLine
open Common.Hop MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads Wider)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern patterns chosen crowd)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
variable {G : Setup} {p : Fin 128} {i : ℕ} {ts : List (Moulin.Engine.Task (eng G))}

def Known (ts : List (Moulin.Engine.Task (eng G))) (c : Lane) : Prop := ∃ ρ, ⟨.make ρ⟩ ∈ ts ∧ lane G ρ = c
theorem mem_patterns {s} : s ∈ patterns p ts ↔ Known ts (some (p, s)) := by
  simp only [patterns, List.mem_reverse, List.mem_dedup, List.mem_filterMap]
  refine ⟨fun ⟨⟨k⟩, m, e⟩ => ?_, fun ⟨ρ, m, e⟩ => ⟨_, m, ?_⟩⟩
  · cases k <;> simp only [reduceCtorEq] at e
    split_ifs at e with q
    cases e; cases q
    exact ⟨_, m, rfl⟩
  · cases e; exact if_pos rfl
theorem patterns_append (t) : patterns p (ts ++ [t]) = patterns p ts ∨ ∃ s ∉ patterns p ts, patterns p (ts ++ [t]) = patterns p ts ++ [s] := by
  simp only [patterns, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split
  · exact .inl (by rw [List.append_nil])
  next s _ =>
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  generalize (List.filterMap _ ts).reverse = L
  by_cases e : s ∈ L
  · exact .inl (by rw [List.dedup_cons_of_mem e])
  · exact .inr ⟨s, by simpa using e, by rw [List.dedup_cons_of_notMem e, List.reverse_cons]⟩
theorem chosen_append (t) {c} (h : Known ts c) : c = chosen p i ts ↔ c = chosen p i (ts ++ [t]) := by
  unfold chosen
  obtain e | ⟨s, n, e⟩ := patterns_append (p := p) (ts := ts) t <;> rw [e]
  by_cases lt : i < (patterns p ts).length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_eq_none (not_lt.1 lt), List.getElem?_append_right (not_lt.1 lt)]
  refine iff_of_false (fun q => ?_) fun q => ?_
  · obtain ⟨_, -, rfl⟩ := h; cases q
  · obtain ⟨s', a, b⟩ := Option.map_eq_some_iff.1 (q.symm.trans (Classical.choose_spec h).2.symm)
    obtain rfl : s' = s := List.mem_singleton.1 (List.mem_of_getElem? a)
    rw [a] at q
    subst q
    exact n (mem_patterns.2 h)
theorem patterns_back : patterns p (ts.map (·.back)) = patterns p ts := by
  simp only [patterns, List.filterMap_map]
  congr 3
  exact List.filterMap_congr fun ⟨k⟩ _ => by cases k <;> rfl
def lanes (p : Fin 128) (i : ℕ) (ts : List (Moulin.Engine.Task (eng G))) : Lanes := (chosen p i ts, Known ts)

variable {Q β γ σ : Type} {R : Q → Type}
def Yields (P : β → Prop) : Prog Q R β → Prop
  | .ret b => P b | .draw _ k => ∀ b, Yields P (k b) | .ask _ k => ∀ r, Yields P (k r)
theorem Yields.bind {P : γ → Prop} (q : Prog Q R β) {k : β → Prog Q R γ} (hk : ∀ a, Yields P (k a)) : Yields P (q >>= k) := by
  induction q with
  | ret a => exact hk a
  | draw q f ih => exact ih
  | ask q f ih => exact ih
theorem Yields.map {P : γ → Prop} {P' : β → Prop} {q : Prog Q R β} {f : β → γ} (h : Yields P' q) (hf : ∀ a, P' a → P (f a)) :
    Yields P (f <$> q) := by
  induction q with
  | ret a => exact hf a h
  | draw q f ih => exact fun b => ih b (h b)
  | ask q f ih => exact fun b => ih b (h b)
theorem Yields.any {P : γ → Prop} (q : Prog Q R β) {f : β → γ} (hf : ∀ a, P (f a)) : Yields P (f <$> q) := Yields.bind q hf
theorem Yields.val {P : β → Prop} {q : Prog Q R β} (h : Yields P q) (H : (y : Q) → σ → PMF (R y × σ)) {F F' : β → σ → ℝ≥0∞}
    (le : ∀ b t, P b → F b t ≤ F' b t) (t) : Hop.val H F q t ≤ Hop.val H F' q t := by
  induction q generalizing t with
  | ret a => rw [val_ret, val_ret]; exact le a t h
  | draw q f ih => rw [val_draw, val_draw]; exact Hyb.avg_mono _ fun b => ih b (h b) t
  | ask q f ih => rw [val_ask, val_ask]; exact Hyb.avg_mono _ fun r => ih r.1 (h _) r.2
theorem yields_after (m : Marks G) (s r relay y) : Yields (·.2.runs = m.runs) (after m s r relay y) :=
  Yields.bind _ fun _ => Yields.bind _ fun _ => rfl
theorem yields_route (l idle x) {y : Ask G} (h : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) :
    Yields (·.2.runs = m.runs) (Lines.route l idle x y m) := by
  rcases y with ((((⟨y, hy⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact hy.elim | exact Yields.any _ fun _ => rfl | exact yields_after m _ _ _ _ | skip
    · rw [Spot.route_net]
      split_ifs
      · rfl
      · refine (yields_after m _ _ _ _).map fun a e => ?_
        dsimp only
        split_ifs
        · cases Gates.tries .. <;> exact e
        · exact e
    · exact Yields.bind _ fun _ => Yields.bind _ fun _ => rfl
  case move.start => exact absurd rfl (h j t)
  case move.pass =>
    simp only [Lines.route]
    cases m.runs[c]? with
    | none => rfl
    | some y =>
      simp only [Option.elim]
      split_ifs
      · rfl
      · exact Yields.any _ fun a => by dsimp only; split_ifs <;> rfl
  case move.look => exact Yields.bind _ fun _ => Yields.bind _ fun _ => rfl
  all_goals exact Yields.any _ fun _ => rfl
end MoulinUnaided.Whole.Marking.Spot.Kinds
