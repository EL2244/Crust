import Moulin.Proof.Majority.Roster.FlatSimTop
import MoulinUnaided.Proof.Whole.Flat.KeyLanes
import MoulinUnaided.Proof.Whole.Flat.KeyMove
import MoulinUnaided.Proof.Whole.Flat.KeySum
import MoulinUnaided.Proof.Whole.Flat.KeyTwo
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
open MeasureTheory
variable {G : Setup} {α : Type} {l : Places} {g : Table G} {nb : ℕ} {idle : Party G × Moulin.Engine.Task (eng G)} {p : Fin 128} {i : ℕ}

theorem rel_init (x : Lanes) : Rel l x (.init : St G) (⟨[], [], [], [], [], 0⟩, fun _ => .init) := by
  refine ⟨⟨⟨⟨.nil, nofun, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, rfl, rfl, rfl⟩, fun s =>
    ⟨rfl, nofun, fun _ _ => rfl, nofun, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, nofun, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, nofun, fun _ _ _ => rfl, nofun, fun _ _ _ _ _ => rfl⟩,
    ⟨nofun, nofun, nofun, nofun, fun _ => ⟨.nil, rfl, fun _ => ⟨nofun, fun h => nomatch h.1⟩⟩⟩, rfl, rfl, nofun, rfl, nofun,
    fun _ => ⟨rfl, le_rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩⟩⟩
variable (l p i) in
def Follows (z : St G) (w : Marks G × (Bool → St G)) : Prop := Rel l (lanes p i (w.1.runs.map (·.2.2))) z w
theorem Rel.tasks {x} {z : St G} {w} (h : Rel l x z w) : w.1.runs.map (·.2.2) = (Kinds.tasks z).map (·.back) := by
  rw [h.runs, heads, Kinds.tasks, List.map_map, List.map_map, List.map_map]; rfl
theorem both_rest {x} {y : Ask G} (h : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) : route l idle x y m = Lines.route l idle p y m := by
  rcases y with ((((⟨y, hy⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up => cases y <;> rfl
  case move.start => exact absurd rfl (h j t)
  all_goals rfl
theorem follows (W : Wider) (start : SimStart) (hi : Lines.Idle p idle)
    (rest : ∀ x y, Idle x idle → (∀ j t, y ≠ .move (.start j t)) → Stays l x g nb idle y) (y z w) (h : Follows l p i z w) :
    Couples (step l g nb true y z) (paired l g nb idle p i y w) fun o o' => o.1 = o'.1 ∧ Follows l p i o.2 o'.2 := by
  have hi' (x) : Idle x idle := let ⟨a, ρ, b, _, c⟩ := hi; ⟨a, ρ, b, trivial, c⟩
  by_cases e : ∃ j t, y = .move (.start j t)
  · obtain ⟨j, t, rfl⟩ := e
    have h' : Rel l (lanes p i (w.1.runs.map (·.2.2) ++ [t])) z w := Rel.move (x := lanes p i (w.1.runs.map (·.2.2)))
      (x' := lanes p i (w.1.runs.map (·.2.2) ++ [t]))
      (fun c ⟨ρ, a, b⟩ => ⟨ρ, List.mem_append_left _ a, b⟩) (fun c k => chosen_append t k) W h
    refine (start G l (lanes p i (w.1.runs.map (·.2.2) ++ [t])) g nb idle (hi' _) j t (fun ρ q => ⟨ρ, ?_, rfl⟩) z w h').mono fun a b ⟨q, r⟩ => ⟨q, ?_⟩
    · obtain ⟨k⟩ := t
      cases q
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨r, r'⟩ | ⟨r, r'⟩ := r
      · rw [r, r']; exact h
      · rw [Follows, r']; exact r
  · have e' (j t) : y ≠ .move (.start j t) := fun q => e ⟨j, t, q⟩
    intro F F' le
    refine (rest _ y (hi' _) e' z w h F (fun b => if b.2.1.runs = w.1.runs then F' b else ⊤) fun a b ⟨q, r⟩ => ?_).trans ?_
    · split_ifs with k
      · exact le a b ⟨q, by rw [Follows, k]; exact r⟩
      · exact le_top
    rw [both, paired, avg_map', avg_map', both_rest (p := p) e', route_rest l idle p i e']
    exact (yields_route l idle p e' w.1).val (sides l g nb) (F := fun b t => if b.2.runs = w.1.runs then F' (b.1, b.2, t) else ⊤)
      (F' := fun b t => F' (b.1, b.2, t)) (fun b t k => (if_pos k).le) w.2
theorem costs {last : α → State G → X Bool} {idle : Fin 128 → Party G × Moulin.Engine.Task (eng G)} {n} (ok : G.Ok)
    (hi : ∀ x ∈ lines l, Lines.Idle x (idle x))
    (keeps : ∀ x ∈ lines l, ∀ i g y z w, Follows l x i z w → Couples (step l g nb true y z) (paired l g nb (idle x) x i y w)
      fun o o' => o.1 = o'.1 ∧ Follows l x i o.2 o'.2) (ends : Ends last) : Key.Costs l nb last idle n := fun B => by
  have : ∀ z, Countable ((flat l nb last true).V z) := fun
    | .inl z => (by cases z <;> infer_instance : Countable (Ora.Ans z))
    | .inr (.inl _) => (inferInstance : Countable (Moulin.Engine.Val (eng G)))
    | .inr (.inr _) => (inferInstance : Countable CrsLayer.Block)
  let q : Option (lines l × Fin n) → Prog (flat l nb last true).Z (flat l nb last true).V Bool := fun
    | none => (crowd l nb last n).play B
    | some c => (line nb last c.1).play ((Key.apart l nb last (idle c.1) c.1 c.2).run B)
  have top := lazy_le_sum (flat l nb last true).ν ((flat l nb last true).play B) q fun g => ?_
  · have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) top
    rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, Fintype.sum_option, Fintype.sum_prod_type] at this
    rw [← sum_coe_sort]
    simp only [chance_eq, sum_range]
    exact this
  choose key hp using ends (Table.ora g)
  let many (z : St G) := ∃ x, n < (patterns x (tasks z)).length
  let good (a : α) (z : St G) (c : lines l × Fin n) := lineOf (seven z.2.2) (key a (seven z.2.2)) = chosen c.1 c.2 (tasks z)
  let f : Option (Option (lines l × Fin n)) → α → St G → ℝ≥0∞ := fun
    | none => fun a z => if ¬ many z ∧ ¬ ∃ c, good a z c then win g last a z else 0
    | some none => fun _ z => if many z then 1 else 0
    | some (some c) => fun a z => if good a z c then win g last a z else 0
  have part (x : lines l) (i) {F : α → St G → ℝ≥0∞} {F'} (h : ∀ a z w, Follows l x i z w → F a z ≤ F' a w) :
      Hop.val (step l g nb true) F (B ()) .init ≤ Hop.val (paired l g nb (idle x) x i) F' (B ()) (⟨[], [], [], [], [], 0⟩, fun _ => .init) :=
    val_le_rel (Follows l x i) h (fun y z w F F' h le => keeps x x.2 i g y z w h F F' fun a b ⟨e, r⟩ => by
      obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; cases e; exact le _ _ _ r) _ _ _ (rel_init _)
  refine ((two G α l g nb last (fun _ => id) B).1).trans_le ((val_le_sum _ (f' := f) (fun a z => ?_) ..).trans ?_)
  · have one (c) (e : win g last a z ≤ f c a z) : win g last a z ≤ ∑ c, f c a z :=
      e.trans (single_le_sum (f := fun c => f c a z) (fun _ _ => zero_le) (mem_univ c))
    by_cases e : many z
    · exact one (some none) ((PMF.coe_le_one ..).trans (if_pos e).ge)
    by_cases e' : ∃ c, good a z c
    · exact e'.elim fun c k => one (some (some c)) (if_pos k).ge
    · exact one none (if_pos ⟨e, e'⟩).ge
  rw [Fintype.sum_option]
  refine (add_le_add (b := 0) ?_ (sum_le_sum fun c _ => ?_)).trans_eq (zero_add _)
  · refine (part ⟨_, l.any_mem⟩ 0 (F' := fun _ _ => 0) fun a z w h => ?_).trans_eq (avg_const' ..)
    simp only [f]
    split_ifs with e
    swap
    · rfl
    obtain k | ⟨y, hy, k⟩ := (hp a _ _ _ _ h.later.1).1
    · exact k.le
    obtain ⟨y', hy', ρ, a₁, a₂⟩ := h.later.1.1.born hy
    obtain ⟨b₁, b₂⟩ := h.early y' hy' ρ a₁
    have m : pattern (eng G) ρ ∈ patterns (spot G ρ) (tasks z) := by
      rw [← patterns_back, ← h.tasks]; exact mem_patterns.2 b₂
    obtain ⟨j, lt, c⟩ := List.getElem_of_mem m
    refine absurd ⟨(⟨spot G ρ, b₁⟩, ⟨j, lt.trans_le (not_lt.1 fun r => e.1 ⟨_, r⟩)⟩), ?_⟩ e.2
    simp only [good, ← k, a₂, chosen, List.getElem?_eq_getElem lt, c]
    rfl
  rcases c with _ | ⟨x, i⟩
  · exact (two_crowd l g nb last n B).ge
  refine (part x i fun a z w h => ?_).trans (two_line l g nb last i ok (hi x x.2) B)
  simp only [f]
  split_ifs with e
  · refine (hp a _ _ _ _ h.later.1).2 (e.trans ?_)
    simp only [lanes, chosen, h.tasks, patterns_back]
  · exact zero_le
theorem splits_of (W : Wider) (start : SimStart) (reply : SimReply) (gate : SimGate) (audit : SimAudit) (base : SimBase) :
    Key.Splits := fun G l nb idle n ok hi => by
  have keeps (x) (hx : x ∈ lines l) (i g) := follows (l := l) (g := g) (nb := nb) (i := i) W start (hi x hx) fun c y h => match y with
    | .move (.base y) => fun _ => (base G l c g nb _ h).1 y
    | .move (.start j t) => fun k => absurd rfl (k j t)
    | .move (.audit r) => fun _ => (audit G l c g nb _ h).1 r
    | .move (.coin e d) => fun _ => (base G l c g nb _ h).2.1 e d
    | .move (.pass r v) => fun _ => gate G l c g nb _ h r v
    | .move (.reply r s held off) => fun _ => reply G l c g nb _ h r s held off
    | .move .look => fun _ => (audit G l c g nb _ h).2
    | .oracle p => fun _ => (base G l c g nb _ h).2.2 p
  exact ⟨costs ok hi keeps (sum G).1, costs ok hi keeps (sum G).2⟩
end MoulinUnaided.Whole.Marking.Spot.Kinds
