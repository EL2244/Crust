import KeyMoves.Proof.EngineCallsTools
import MoulinTables.Proof.Engine.Runs.Joined
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The calls of the reduction -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs costs_iff)
open MoulinCores.Run.Swap (costs_forM costs_aside)
open MoulinTables.Run.Swap (onWire onRun onMail inRelay costs_ideal costs_inner costs_touch length_items)
open MoulinTables.Run.Frame (Copy Turn)
open MoulinTables.Wire.Ends (Brief costs_relay costs_look)

theorem costs_serve_inv {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {I : σ → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → Costs c' (h x s) (c x) ∧ Leaves (I ·.2) (h x s)) {p : Prog Q R α} {n : ℕ}
    (hp : Costs c p n) {s : σ} (hs : I s) : Costs c' (p.serve h s) n ∧ Leaves (I ·.2) (p.serve h s) := by
  refine ⟨MoulinTables.Wire.Ends.Tally.serve hh hp s hs, ?_⟩
  clear hp
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b hs
  | ask x k ih => exact Spend.leaves_bind (hh x s hs).2 fun r hr => ih r.1 hr

namespace Team
variable (t : Team) (Q u v w : ℕ)
theorem costs_through (x : t.Move) (s) : Costs (onRun u v w) (t.through x s) (MoulinTables.Run.Swap.onMail u v w (.inr x)) := by
  have sim {β : Type} (x : t.G.Acts β) (k) : Costs (onRun (F := t.F) (C := t.C) (C' := t.C') u v w)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := t.F) (C := t.C) (C' := t.C') ℕ (SeedEngine.Setting.Adv.Ans t.G))) (.inr (.engine z))) k := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x k)
    exact fun z => Costs.call (le_refl 0)
  have b : 3 * t.F.most * w + 3 * t.F.most * w ≤ w + 6 * t.F.most * w := by rw [Nat.mul_assoc, Nat.mul_assoc 6]; omega
  rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z | _ | _ | _
  case start =>
    refine Costs.bind (b := 3 * t.F.most * w) (Costs.call le_rfl) (fun a => ?_) b
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (b := 0) (Costs.call le_rfl) (fun _ => (sim ..).map) le_rfl
  all_goals first
    | exact sim ..
    | (refine Costs.map (Costs.call ?_); first | exact le_rfl | exact (Nat.le_add_right ..).trans b)
theorem costs_copy (x) (s) : Costs (inRelay u v w) (Copy.move t.X x s) (onRun u v w (.inr x)) := by
  rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z
  all_goals simp only [Copy.move, onRun]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((costs_ideal ..).bind (fun _ => Costs.pure _ 0) (by omega))
  · trivial
  · exact Costs.ite (costs_touch ..).map trivial
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ((costs_inner u v w _ 0).bind (b := 3 * t.F.most * w) (fun r => ?_) (by omega)) trivial
    split
    exacts [(costs_touch ..).map, trivial]
  · split
    · exact ((costs_forM (fun _ => costs_ideal ..) _).le (Nat.mul_le_mul_right _ (length_items ..))).map
    · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (costs_inner ..).map
theorem costs_down (x : t.Move) {s : t.Below} (h : Brief s.2.1.book) :
    Costs (Sum.elim (Sum.elim (fun _ => u) fun _ => w) fun _ => 0) (t.down Q x s) (MoulinTables.Run.Swap.onMail u 0 (544 * u + 33 * w) (.inr x)) ∧
      Leaves (fun r => Brief r.2.2.1.book) (t.down Q x s) := by
  have a := Costs.serve (c' := inRelay u 0 (544 * u + 33 * w)) (h := fun
    | .inl z, c => (·, c) <$> MoulinTables.Run.Frame.relay (.inl z) | .inr y, c => Copy.move t.X y c)
    (by rintro (z | y) c; exacts [Costs.map (Costs.call le_rfl), t.costs_copy u 0 _ y c]) (t.costs_through u 0 (544 * u + 33 * w) x s.1.1) s.1.2
  refine (fun b => ⟨Costs.map b.1, Spend.leaves_bind (f := fun _ => pure _) b.2 fun _ e => e⟩)
    (costs_serve_inv (I := fun d : MoulinTables.Wire.Desk t.F.R × MoulinTables.Wire.Notes t.F.R => Brief d.1.book) ?_ a h)
  rintro ((z | y) | z) d hd
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => hd⟩
  · have via {β} {p : MoulinTables.Wire.Relay t.F.R β} {n} (e : Costs (Sum.elim (Sum.elim (fun _ => u) fun _ => w) fun _ => 0) p n) :
        Costs (Sum.elim (Sum.elim (fun _ => u) fun _ => w) fun _ => 0) (p.via fun
          | .inl z => (call (R := Two (Two (fun _ : Bytes => Out) (MoulinTables.Call.Reply (p := t.p))) (Own.Val t)) (.inl z) : t.Down _)
          | .inr z => call (R := Two (Two (fun _ : Bytes => Out) (MoulinTables.Call.Reply (p := t.p))) (Own.Val t)) (.inr (.inl (.inr z)))) n :=
      Costs.via (by rintro (z | z) <;> exact Costs.call le_rfl) e
    by_cases hy : ∀ z, y ≠ .hash z
    · have := costs_relay t.C t.C'.1 Q (c := Sum.elim (fun _ => u) fun _ => w) (fun _ => le_rfl) (fun _ => le_rfl) y hy d hd
      refine ⟨(via this.1).le ?_, MoulinTables.Wire.Ends.leaves_via _ this.2⟩
      cases y <;> first | exact (hy _ rfl).elim | exact le_rfl
    · obtain ⟨z, rfl⟩ : ∃ z, y = .hash z := by simpa using hy
      refine ⟨via (Costs.map ?_), MoulinTables.Wire.Ends.leaves_via _ (Spend.leaves_map _ fun _ => hd)⟩
      cases d.2.set z with
      | none => exact costs_look _
      | some v => trivial
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => hd⟩
end Team

variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {Q : ℕ} (u w most : ℕ)
abbrev onUp : (Bytes ⊕ CrewCalls π.crew) ⊕ Pos T ⊕ π.Own → ℕ := Sum.elim (Sum.elim (fun _ => u) fun _ => w) fun _ => 0
def Briefs (s : π.Front) : Prop := ∀ v, Brief (s.below v).2.1.book
theorem costs_down (v : Serving D g) (x) {s : π.Front} (h : Briefs s) :
    Costs (onUp u w) (π.down Q v x s) (onMail u 0 (544 * u + 33 * w) (.inr x)) ∧ Leaves (Briefs ·.2) (π.down Q v x s) := by
  obtain ⟨a, b⟩ := (π.at' v).costs_down Q u w x (h v)
  refine ⟨Costs.map (Costs.via (by rintro ((z | z) | z) <;> exact Costs.call le_rfl) a),
    Spend.leaves_bind (f := fun _ => pure _) (MoulinTables.Wire.Ends.leaves_via _ b) fun r e v' => ?_⟩
  by_cases d : v' = v
  · subst d; simpa only [update_self] using e
  · simpa only [update_of_ne d] using h v'
theorem costs_known (z v l) : Costs (onUp u w) (π.known z v l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact Costs.bind (a := 0) (Costs.call le_rfl) (fun _ => ih.map) le_rfl
/-- The price of a call behind the gates. -/
def price : π.Call → ℕ
  | .inl (.inl _) => u
  | .inl (.inr (.look _ (.seed _ _ (.other _)))) => (544 * u + 33 * w) + 6 * most * (544 * u + 33 * w)
  | .inl _ => 0
  | .inr ⟨⟨_, y⟩, l⟩ => (if l = none then 0 else 2 * (544 * u + 33 * w)) + onMail u 0 (544 * u + 33 * w) (.inr y)
theorem costs_front (hm : ∀ v, (π.at' v).F.most ≤ most) (x : π.Call) (s : π.Front) (h : Briefs s) :
    Costs (onUp u w) (π.front C Q x s) (price u w most x) ∧ Leaves (Briefs ·.2) (π.front C Q x s) := by
  rcases x with (z | x) | ⟨⟨v, y⟩, l⟩
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => h⟩
  · have a : Costs (onUp u w) ((keyed (ideal D C) x s.moves).via fun z => π.ask (.inr (.inl z))) 0 := by
      refine Costs.via (c := fun _ => 0) ?_ (Costs.zero _ _)
      exact fun z => ⟨le_rfl, fun _ => trivial⟩
    refine ⟨Costs.bind a (fun r => ?_) (Nat.zero_add _).le,
      Spend.leaves_seq _ fun r => ?_⟩
    all_goals dsimp only; split
    · rename_i e
      obtain ⟨-, k, e', -⟩ := e.choose_spec
      refine Costs.bind (b := 0) (costs_down u w _ _ (s := { s with moves := r.2 }) h).1 (fun _ => trivial) ?_
      generalize e.choose = c at e' ⊢
      subst e'
      have := Nat.mul_le_mul_right (544 * u + 33 * w) (Nat.mul_le_mul_left 6 (hm c.1))
      simp only [price, Plan.word, Team.Mark.key, onMail]
      omega
    · trivial
    · exact Spend.leaves_bind (costs_down u w _ _ (s := { s with moves := r.2 }) h).2 fun _ e => e
    · exact h
  · have last (s : π.Front) (h : Briefs s) := costs_down (Q := Q) u w v y h
    simp only [Plan.front]
    split
    · exact ⟨(last s h).1.le (Nat.le_add_left ..), (last s h).2⟩
    cases l with
    | none => exact ⟨(last s h).1.le (Nat.le_add_left ..), (last s h).2⟩
    | some l =>
      have a : Costs (onUp u w) (π.serve Q v l s) (2 * (544 * u + 33 * w)) ∧ Leaves Briefs (π.serve Q v l s) :=
        ⟨MoulinTables.Wire.Ends.Tally.bind (costs_down u w v _ h).1 (costs_down u w v _ h).2 (fun r e => Costs.bind (b := 544 * u + 33 * w) (costs_known u w _ v _)
          (fun k => Costs.bind (b := 0) (costs_down u w v (.fix k.table) e).1 (fun _ => trivial) le_rfl) (Nat.zero_add _).le) (show (544 * u + 33 * w) + (544 * u + 33 * w) ≤ _ by omega),
        Spend.leaves_bind (costs_down u w v _ h).2 fun r e => Spend.leaves_seq _ fun k => Spend.leaves_bind (costs_down u w v (.fix k.table) e).2 fun _ e => e⟩
      exact ⟨MoulinTables.Wire.Ends.Tally.bind a.1 a.2 (fun s h => (last s h).1) le_rfl, Spend.leaves_bind a.2 fun s h => (last s h).2⟩
theorem costs_reduction (hm : ∀ v, (π.at' v).F.most ≤ most) {A : Public → π.Player (Bytes × Sig)} {h m b}
    (c : ∀ pub, Plan.Counted (A pub) h m b) :
    Costs (Sum.elim (fun _ => u) fun _ => w) (π.reduction C Q A) (w + (u * h + 3 * (544 * u + 33 * w) * m + 6 * most * (544 * u + 33 * w) * b)) := by
  refine costs_aside _ (Costs.bind (Costs.call le_rfl) (fun pub => Costs.map (costs_serve_inv (costs_front u w most hm) (Costs.serve (fun x s => ?_)
    ((((Costs.of_calls (c _).hash).times u).add ((Costs.of_calls (c _).moves).times (3 * (544 * u + 33 * w)))).add
      ((Costs.of_calls (c _).items).times (6 * most * (544 * u + 33 * w)))) _) fun _ _ _ _ e => by cases e).1) le_rfl)
  refine Spend.costs (spent_gates Q (fun y hy => by cases y <;> first | exact hy.elim | rfl) _ _ x s ?_ ?_ (fun _ _ _ => rfl) ?_)
  · rintro z rfl; simp [price]
  · rintro y rfl -
    unfold price
    split <;> simp_all
    omega
  · rintro v y l rfl k e
    have := Nat.mul_le_mul_right (544 * u + 33 * w) (Nat.mul_le_mul_left 6 (hm v))
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | exact (k trivial).elim | (cases e rfl; simp [price, onMail]) | (simp only [price, onMail]; split <;> simp <;> omega)

theorem reductionCalls : ReductionCalls := fun T D C g π Q A most h m b hm c =>
  ⟨costs_iff.1 ((costs_reduction 1 0 most hm c).mono (by rintro (_ | _) <;> simp) (le_of_eq (by ring))),
    costs_iff.1 ((costs_reduction 0 1 most hm c).mono (by rintro (_ | _) <;> simp) (le_of_eq (by ring)))⟩

end KeyMoves.OnEngine
