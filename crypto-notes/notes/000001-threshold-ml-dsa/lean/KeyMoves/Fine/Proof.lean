import KeyMoves.Fine.Statement
import KeyMoves.Proof.SignerCounts
import KeyMoves.Proof.SignerMoved
import KeyMoves.Proof.EngineCallsReduction
import MoulinTables.Proof.Fine

/-! # Moves of a key on rows: the calls of the key-only forger, counted by signing moves -/
noncomputable section
namespace KeyMoves
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open MoulinTables (Book)
open MoulinTables.Fine (charge weighed quiet)

theorem forgerAll_costs {ι : Type} {s : ι → Crew} (Q : ℕ) {A : Forger s (Bytes × Sig)} {n : ℕ}
    (hA : Costs (charge (fun x : CrewCalls s => x.2.signs) 1 544) A n) : MoulinTables.Asks (forgerAll s Q A) n := fun k => by
  have one : Costs (Sum.elim (fun _ => 1) fun x : VaultCalls s => MoulinTables.Counted.price (.inr x.2)) (aroundAll s Q A) n := by
    refine MoulinTables.Counted.serve_kept (I := fun B : Books s => ∀ i, MoulinTables.Counted.Short (B.1 i)) ?_ hA _ fun _ _ _ _ e => nomatch e
    rintro (x | ⟨i, x⟩) B hB
    · exact ⟨(Costs.call le_rfl).map, MoulinTables.Counted.leaves_map fun _ => hB⟩
    · obtain ⟨c, l⟩ := MoulinTables.Keys.step_three (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) (c := MoulinTables.Counted.price) (n := 544) (j := 1) (a := 0)
        (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun x => by cases x <;> simp [MoulinTables.Counted.price]) le_rfl x (hB i)
      have c' : Costs MoulinTables.Counted.price (Book.step (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) x (B.1 i)) (544 * x.signs.toNat) := by
        cases e : x.signs
        · exact quiet _ _ _ (fun y a b => by cases y <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim) x e _
        · exact c
      refine ⟨(Costs.via (by rintro (y | y) <;> exact Costs.call le_rfl) c').map,
        MoulinTables.Keys.leaves_mapped (MoulinTables.Keys.leaves_via l _) fun r hr j => ?_⟩
      by_cases e : j = i
      · subst e; simpa only [update_self] using hr
      · simpa only [update_of_ne e] using hB j
  refine costs_iff.1 (Costs.serve ?_ one.map _).map
  rintro (x | ⟨i, x⟩) z
  · exact (MoulinCores.costs_read _ _).map
  · have e : simHost (bareAll s) k (.inr ⟨i, x⟩) z =
        (fun r => (r.1, update z.1 i r.2.1, r.2.2)) <$> simHost (MoulinTables.bare (s i).p) k (.inr x) (z.1 i, z.2) := by
      simp only [simHost, via_map, bind_map_left, _root_.map_bind]; rfl
    exact e ▸ (MoulinTables.Counted.costs_simHost k _ _).map

theorem fineMany : FineMany := fun _ _ Q _ _ _ a b => forgerAll_costs Q (weighed a b _)
theorem fineMoved : FineMoved := fun _ _ _ _ _ Q _ _ _ a b =>
  fineMany _ _ Q _ _ _ (inside_calls (by rintro (x | x) <;> rfl) a) (inside_calls (by rintro (x | x) <;> rfl) b)
theorem fineFigures : FineFigures := by unfold FineFigures; norm_num

namespace OnEngine
open MoulinCores.Run.Swap (costs_forM costs_aside)
open MoulinTables.Run.Frame (Copy Turn)
open MoulinTables.Run.Fine (inRelay ideal_costs inner_costs touch_costs)
open MoulinTables.Wire.Ends (Brief Tally.bind)

namespace Team
variable (t : Team) (Q : ℕ)
theorem through_fine (x : t.Move) (s) : Costs (charge Turn.signs 1 1088) (t.through x s) (1088 * x.signs.toNat) := by
  have sim {β : Type} (x : t.G.Acts β) (k) : Costs (charge Turn.signs 1 1088)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := t.F) (C := t.C) (C' := t.C') ℕ (SeedEngine.Setting.Adv.Ans t.G))) (.inr (.engine z))) k := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x k)
    exact fun z => Costs.call (le_refl 0)
  rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z | _ | _ | _
  case start =>
    refine Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun _ => (sim ..).map) le_rfl
  all_goals first | exact sim .. | exact Costs.map (Costs.call le_rfl)
theorem copy_fine (x) (s) : Costs inRelay (Copy.move t.X x s) (1088 * x.signs.toNat) := by
  rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z
  all_goals simp only [Copy.move]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((ideal_costs ..).bind (fun _ => Costs.pure _ 0) le_rfl)
  · trivial
  · exact Costs.ite (touch_costs ..).map trivial
  · exact Costs.ite trivial (inner_costs ..).map
  · refine Costs.ite ((inner_costs _ 0).bind (b := 0) (fun r => ?_) le_rfl) trivial
    split
    exacts [(touch_costs ..).map, trivial]
  · split
    · exact ((costs_forM (k := 0) (fun _ => ideal_costs ..) _).le (by simp)).map
    · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (inner_costs ..).map
theorem down_fine (x : t.Move) {s : t.Below} (h : Brief s.2.1.book) :
    Costs (Sum.elim (charge MoulinTables.Call.signs 1 544) fun _ => 0) (t.down Q x s) (1088 * x.signs.toNat) := by
  have a := Costs.serve (c' := inRelay) (h := fun
    | .inl z, c => (·, c) <$> MoulinTables.Run.Frame.relay (.inl z) | .inr y, c => Copy.move t.X y c)
    (by rintro (z | y) c; exacts [Costs.map (Costs.call le_rfl), t.copy_fine y c]) (t.through_fine x s.1.1) s.1.2
  refine Costs.map (costs_serve_inv (I := fun d : MoulinTables.Wire.Desk t.F.R × MoulinTables.Wire.Notes t.F.R => Brief d.1.book) ?_ a h).1
  rintro ((z | y) | z) d hd
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => hd⟩
  · refine ⟨Costs.via (by rintro (z | z) <;> exact Costs.call le_rfl) (MoulinTables.Fine.relay_costs t.C t.C'.1 Q y d hd),
      MoulinTables.Wire.Ends.leaves_via _ ?_⟩
    by_cases hy : ∀ z, y ≠ .hash z
    · exact (MoulinTables.Wire.Ends.costs_relay t.C t.C'.1 Q (c := fun _ => 0) (u := 0) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) y hy d hd).2
    · obtain ⟨z, rfl⟩ : ∃ z, y = .hash z := by simpa using hy
      exact Spend.leaves_map _ fun _ => hd
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => hd⟩
end Team

variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {Q : ℕ}
abbrev upFine : (Bytes ⊕ CrewCalls π.crew) ⊕ Pos T ⊕ π.Own → ℕ := Sum.elim (charge (fun x : CrewCalls π.crew => x.2.signs) 1 544) fun _ => 0
theorem down_fine (v : Serving D g) (x) {s : π.Front} (h : Briefs s) :
    Costs upFine (π.down Q v x s) (1088 * x.signs.toNat) ∧ Leaves (Briefs ·.2) (π.down Q v x s) :=
  ⟨Costs.map (Costs.via (by rintro ((z | z) | z) <;> exact Costs.call le_rfl) ((π.at' v).down_fine Q x (h v))), (costs_down 0 0 v x h).2⟩
theorem known_fine (z v l) : Costs upFine (π.known z v l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact Costs.bind (a := 0) (Costs.call le_rfl) (fun _ => ih.map) le_rfl
/-- The price of a call behind the gates. -/
def priceFine : π.Call → ℕ | .inl (.inl _) => 1 | .inl _ => 0 | .inr x => 1088 * x.1.2.signs.toNat
theorem front_fine (x : π.Call) (s : π.Front) (h : Briefs s) :
    Costs upFine (π.front C Q x s) (priceFine x) ∧ Leaves (Briefs ·.2) (π.front C Q x s) := by
  rcases x with (z | x) | ⟨⟨v, y⟩, l⟩
  · exact ⟨Costs.map (Costs.call le_rfl), Spend.leaves_map _ fun _ => h⟩
  · have a : Costs upFine ((keyed (ideal D C) x s.moves).via fun z => π.ask (.inr (.inl z))) 0 := by
      refine Costs.via (c := fun _ => 0) ?_ (Costs.zero _ _)
      exact fun z => ⟨le_rfl, fun _ => trivial⟩
    refine ⟨Costs.bind (b := 0) a (fun r => ?_) le_rfl, Spend.leaves_seq _ fun r => ?_⟩
    all_goals dsimp only; split
    · exact Costs.bind (a := 0) (b := 0) (down_fine _ _ (s := { s with moves := r.2 }) h).1 (fun _ => trivial) le_rfl
    · trivial
    · exact Spend.leaves_bind (down_fine _ _ (s := { s with moves := r.2 }) h).2 fun _ e => e
    · exact h
  · have last (s : π.Front) (h : Briefs s) := down_fine (Q := Q) v y h
    simp only [Plan.front]
    split
    · exact last s h
    cases l with
    | none => exact last s h
    | some l =>
      have a : Costs upFine (π.serve Q v l s) 0 ∧ Leaves Briefs (π.serve Q v l s) :=
        ⟨Tally.bind (a := 0) (b := 0) (down_fine v _ h).1 (down_fine v _ h).2 (fun r e => Costs.bind (b := 0) (known_fine _ v _)
          (fun k => Costs.bind (a := 0) (b := 0) (down_fine v (.fix k.table) e).1 (fun _ => trivial) le_rfl) le_rfl) le_rfl,
        Spend.leaves_bind (down_fine v _ h).2 fun r e => Spend.leaves_seq _ fun k => Spend.leaves_bind (down_fine v (.fix k.table) e).2 fun _ e => e⟩
      exact ⟨Tally.bind a.1 a.2 (fun s h => (last s h).1) (Nat.zero_add _).le, Spend.leaves_bind a.2 fun s h => (last s h).2⟩

theorem fineServed : FineServed := by
  intro T D C g π Q A h n c
  refine forgerAll_costs Q (costs_aside _ (Costs.bind (a := 0) (Costs.call le_rfl) (fun pub => Costs.map (costs_serve_inv front_fine (Costs.serve (fun x s => ?_)
    ((Costs.of_calls (c _).1).add ((Costs.of_calls (c _).2).times 1088)) _) fun _ _ _ _ e => by cases e).1) (Nat.zero_add _).le))
  refine Spend.costs (spent_gates Q (fun y hy => rfl) _ _ x s ?_ ?_ (fun _ _ _ => rfl) ?_)
  · rintro z rfl; simp [priceFine]
  · rintro y rfl -; simp [priceFine]
  · rintro v y l rfl - -; simp [priceFine]

end OnEngine
end KeyMoves
