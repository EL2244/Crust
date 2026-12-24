import SeedEngine.Proof.Honest
import SeedEngine.Proof.LinkTree
import SeedEngine.Proof.Game.MendFew
import Common.Tools.CoupledDist
/-! The calls of an honest batch, and its pass in the ideal world. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable {α β : Type} {c : G.Call → Bool}

theorem grow_calls (g : G.Dg) (j : G.H) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) :
    ∀ n, (grow (call (R := Hash.Ans G)) g j (fun i z => pure (f i z)) n).Calls (fun _ => true) n
  | 0 => trivial
  | n + 1 => .bind (grow_calls g j f n) fun _ => ⟨le_rfl, fun _ => trivial⟩

theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l : List G.H, (∀ j ∈ l, P.layers j ≤ G.deep) →
    (trees (call (R := Hash.Ans G)) P g m l).Calls (fun _ => true) (l.length * parts G.deep)
  | [], _ => trivial
  | i :: l, h => .bind_le ((grow_calls g i (fun n _ => m.part i n) _).mono (LinkTree.parts_mono (h i (by simp))))
      (fun _ => .bind (b := 0) (trees_calls P g m l fun j hj => h j (by simp [hj])) fun _ => trivial)
      (by rw [List.length_cons, add_mul]; omega)

theorem advance_calls {P : G.Program} (hP : P.Shape X) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (call (R := Hash.Ans G)) X P j v sent e).Calls (fun _ => true) (2 + Fintype.card G.H * parts G.deep) := by
  have t (m : G.Msg) := (trees_calls P v.now m P.dealers.toList fun j hj => (hP.dealers j (mem_toList.1 hj)).2.2.1).mono
    (Nat.mul_le_mul_right _ ((length_toList _).trans_le (card_le_univ _)))
  unfold advance
  dsimp only
  split
  · trivial
  · refine .ite trivial (.bind_le (a := 1) (b := 1 + Fintype.card G.H * parts G.deep) (.call_one _) (fun a => ?_) (by omega))
    refine .ite (.bind (.map (.call_one _)) fun _ => ?_) (.ite (.bind (.map (.call_one _)) fun _ => ?_) (.bind (.pure _ 1) fun _ => ?_))
    all_goals exact .ite (.bind (b := 0) (t _) fun _ => trivial) trivial

theorem send_calls {L : G.Live} (hP : L.req.prog.Shape X) (t : G.Table) (j : G.H) (y : G.Entry) :
    (L.send X t j y).Calls (fun _ => true) (parts G.deep) := by
  unfold Live.send
  dsimp only
  split_ifs with h1 h2
  · exact .bind (b := 0) (.map ((grow_calls _ _ (fun i z => (L.message t j y z).part j i) _).mono
      (LinkTree.parts_mono (hP.dealers j h2.2).2.2.1))) fun _ => trivial
  all_goals trivial

theorem hashing_calls {q : Prog G.Hash (Hash.Ans G) α} {m : ℕ} (h : q.Calls (fun _ => true) m) : (hashing q).Calls c m := by
  simpa [hashing] using Prog.Calls.via (o' := c) (k := 1) (g := fun z => call (Call.hash z)) (fun _ => .call_one _) h

theorem inTurn_calls {ι : Type} [Fintype ι] {f : ι → Prog G.Call (Call.Ans G) β} {m : ℕ} (h : ∀ i, (f i).Calls c m) :
    (inTurn f).Calls c (Fintype.card ι * m) := .map (.each fun _ => h _)

theorem ask_calls (z : β) {f : G.H → Prog G.Call (Call.Ans G) β} {m : ℕ} (h : ∀ i, (f i).Calls c m) :
    (p.ask z f).Calls c (Fintype.card G.H * m) := inTurn_calls fun i => .ite (h i) trivial

theorem sends_calls (hP : p.prog.Shape X) {f : G.H → Prog G.Call (Call.Ans G) G.Sent} (h : ∀ i, (f i).Calls c 1) (y) :
    (p.sends X ν v f y).Calls c (Fintype.card G.H * (2 + Fintype.card G.H * parts G.deep)) :=
  inTurn_calls fun i => .ite ((h i).mono (by omega)) (.ite (.map (hashing_calls ((send_calls hP ..).mono
    ((Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨i⟩)).trans (Nat.le_add_left ..))))) trivial)

theorem rounds_calls (hP : p.prog.Shape X) : ∀ n v o a,
    (p.rounds X ν n v o a).Calls c (n * ((Fintype.card G.H + 1) * (2 + Fintype.card G.H * parts G.deep)))
  | 0, _, _, _ => trivial
  | n + 1, v, o, a => by
    refine .bind_le (b := Fintype.card G.H * (2 + Fintype.card G.H * parts G.deep) +
      n * ((Fintype.card G.H + 1) * (2 + Fintype.card G.H * parts G.deep))) (hashing_calls (advance_calls hP ..)) (fun x => ?_) ?_
    · cases x with
      | none => trivial
      | some v' => exact .bind (sends_calls hP (fun _ => .call_one _) _) fun _ => rounds_calls hP n _ _ _
    · ring_nf; rfl

theorem run_calls (hP : p.prog.Shape X) : (p.run X).Calls c p.calls := by
  refine .bind_le (a := 1) (.call_one _) (fun _ => .bind (inTurn_calls (m := 1) fun l => ?_) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (.call_one _) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (sends_calls hP (fun _ => .call_one _) _) fun _ =>
    .bind (b := Fintype.card G.H * (Fintype.card G.Place * 1) + (Fintype.card G.H * 1 + Fintype.card G.H * 1))
      (rounds_calls hP ..) fun y => ?_) ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_one _]
  · rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (.bind (ask_calls _ fun _ => inTurn_calls fun _ => .ite (.call_one _) trivial) fun _ =>
        .bind (ask_calls _ fun _ => .call_one _) fun _ => ask_calls _ fun _ => .call_one _)
  · unfold Plan.calls
    nlinarith [Nat.zero_le (Fintype.card G.H * parts G.deep)]

/-- Starts on an input in the class `t`. -/
def startsOn (t : G.Name → Bool) : G.Call → Bool
  | .start _ x _ => t x
  | _ => false

section None
variable {t : G.Name → Bool}

theorem hashing_none (q : Prog G.Hash (Hash.Ans G) α) : (hashing q).Calls (startsOn t) 0 := by
  simpa [hashing] using Prog.Calls.via (o := fun _ => false) (o' := startsOn t) (k := 0) (g := fun z => call (Call.hash z))
    (fun z => .call_zero (x := Call.hash z) rfl _) (.none q 0)

theorem sends_none {f : G.H → Prog G.Call (Call.Ans G) G.Sent} (h : ∀ i, (f i).Calls (startsOn t) 0) (y) :
    (p.sends X ν v f y).Calls (startsOn t) 0 :=
  inTurn_calls (m := 0) fun i => .ite (h i) (.ite (.map (hashing_none _)) trivial)

theorem rounds_none : ∀ n v o a, (p.rounds X ν n v o a).Calls (startsOn t) 0
  | 0, _, _, _ => trivial
  | n + 1, v, o, a => by
    refine .bind (b := 0) (hashing_none _) fun x => ?_
    cases x with
    | none => trivial
    | some v' => exact .bind (b := 0) (sends_none (fun _ => .call_zero rfl _) _) fun _ => rounds_none n _ _ _
end None

/-- The batch has one name. -/
theorem run_names : Few Call.taken 1 (p.run X) ∅ := by
  have ho : ∀ c r, (Call.taken (G := G) c r).isSome → startsOn (fun _ => true) c := fun c r h => by
    cases c <;> first | rfl | exact absurd h (by simp [Call.taken])
  refine .bind ho (.call_zero rfl _) fun _ => .bind ho (inTurn_calls (m := 0) fun l => ?_) fun _ =>
    .bind ho (ask_calls (m := 0) _ fun j => .call_zero (x := Call.draw j) rfl _) fun d => ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_zero rfl _]
  refine (Few.only (x := p.name fun j => (d j).getD (p.salt j))
    (o := startsOn fun y => y ≠ p.name fun j => (d j).getD (p.salt j)) (fun c r y e ne => ?_) ?_).mono (empty_subset _) le_rfl
  · cases c with
    | start i x a => cases r <;> cases e; simpa [startsOn] using ne
    | _ => cases e
  · refine .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => .bind (b := 0) (a := 0)
      (ask_calls (m := 0) _ fun _ => .call_zero (by simp [startsOn]) _) fun _ =>
      .bind (b := 0) (sends_none (fun _ => .call_zero rfl _) _) fun _ => .bind (b := 0) (rounds_none ..) fun y => ?_
    rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (.bind (a := 0) (b := 0) (ask_calls (m := 0) _ fun _ => inTurn_calls (m := 0) fun _ => .ite (.call_zero rfl _) trivial)
        fun _ => .bind (a := 0) (b := 0) (ask_calls (m := 0) _ fun _ => .call_zero rfl _) fun _ =>
          ask_calls (m := 0) _ fun _ => .call_zero rfl _)

theorem passesIdeal_of (h : Realizes) : PassesIdeal := fun G _ ok X M hX k link one res hl p fits => by
  have good := (hX.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  have d := h G ok X M hX k link one res hl _ (p.run X) ⟨p.calls, p.calls, p.calls, p.calls, 1⟩
    ⟨run_calls good.shape, run_calls good.shape, run_calls good.shape, run_calls good.shape, run_names⟩
  rw [statDist_comm] at d
  refine ((Coupled.of_statDist d).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  rw [one_mul]
  exact passesMostly G ok X _ p good fits

end SeedEngine.Proof.Honest
