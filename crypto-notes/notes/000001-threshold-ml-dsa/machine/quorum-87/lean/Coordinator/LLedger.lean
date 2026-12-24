import Coordinator.LDef
import Coordinator.JRun
/-! The programs on the coordinator's record, under a fixed oracle. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog E2E.RO Fields Spec Lang Classical Orc
variable {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop} {O : Oracle} {o : Ops}

theorem Gives.one {X A α : Type} {O : X → A} {T : Prog X A α} {a b : α} (g : Gives O T a) (h : Gives O T b) : a = b := g.unique h
theorem notes_give (hC : BatchCoords J RepB Run) (T : Tied O o) : ∀ (xs : List Bytes) (s : Stage Unit), (∀ x ∈ xs, IsBytes x) → (∃ x, RepB o x s.phaseCoord.1) →
    ∃ z, Gives O (xs.foldlM (fun s x => (Stage.run s J.note x []).map (·.2)) s) { s with phaseCoord := z } ∧ (RepB o none s.phaseCoord.1 → RepB o none z.1) ∧
      ∀ c b, RepB o (Option.map (c, ·) b) s.phaseCoord.1 → RepB o ((xs.foldl (fun b x => b.bind (note o c · x)) b).map (c, ·)) z.1
  | [], s, _, _ => ⟨s.phaseCoord, rfl, id, fun _ _ => id⟩
  | x :: xs, s, bx, ⟨y, hy⟩ => by
    have b := bx x List.mem_cons_self
    obtain ⟨z, q, g⟩ := run_gives (hC.note O o T y s.phaseCoord x hy b)
    have k : ∀ y', RepB o y' s.phaseCoord.1 → RepB o (y'.bind fun v => (note o v.1 v.2 x).map (v.1, ·)) z.1 := fun y' h => by
      obtain ⟨z', q', g'⟩ := run_gives (hC.note O o T y' s.phaseCoord x h b)
      cases congrArg (·.2.phaseCoord) (Gives.one g g')
      exact q'
    obtain ⟨z', g', n, a⟩ := notes_give hC T xs { s with phaseCoord := z } (fun u m => bx u (List.mem_cons_of_mem _ m)) ⟨_, q⟩
    refine ⟨z', (g.map _).bind g', fun h => n (k none h), fun c b h => a c _ ?_⟩
    have := k _ h
    cases b <;> exact this
theorem tab_len {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem ledger_core (hC : BatchCoords J RepB Run) (T : Tied O o) {a b : Bytes} {xs : List Bytes} (bx : ∀ x ∈ xs, IsBytes x) {s : Stage Unit} (n : Nat) (k : Nat → Fin 256)
    (h : let l := marks O J.open [s.phaseCoord.1, s.phaseCoord.2, a, b, [], []]
      (∀ c : Lot, c.Reads a b → Did s.phaseCoord l [] fun z => RepB o (some (c, {})) z.1) ∧ ((¬ ∃ c : Lot, c.Reads a b) → Did s.phaseCoord l [] fun z => RepB o none z.1)) :
    ∃ t, Gives O ((s.run J.open a b).bind fun s => (xs.foldlM (fun s x => (Stage.run s J.note x []).map (·.2)) s.2).map fun s =>
        ({ s with phaseCoord := (s.phaseCoord.1, tab n (k ·)) } : Stage Unit)) t ∧ t.flag = s.flag ∧ t.phaseCoord.2.length = n ∧ IsBytes t.phaseCoord.2 ∧
      (∀ c : Lot, c.Reads a b → RepB o ((ledgerAt o c xs).map (c, ·)) t.phaseCoord.1) ∧ ((¬ ∃ c : Lot, c.Reads a b) → RepB o none t.phaseCoord.1) := by
  have e : ∃ z, Gives O (s.run J.open a b) ([], { s with phaseCoord := z }) ∧ (∃ x, RepB o x z.1) := by
    by_cases c : ∃ c : Lot, c.Reads a b
    · obtain ⟨z, q, g⟩ := run_gives (h.1 _ c.choose_spec); exact ⟨z, g, _, q⟩
    · obtain ⟨z, q, g⟩ := run_gives (h.2 c); exact ⟨z, g, _, q⟩
  obtain ⟨z, g, q⟩ := e
  obtain ⟨z', g', m, u⟩ := notes_give hC T xs { s with phaseCoord := z } bx q
  refine ⟨_, g.bind (g'.map _), rfl, tab_len .., fun x m => ?_, fun c k => u c (some {}) ?_, fun k => m ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 m; exact Fin.isLt _
  · obtain ⟨z₁, q₁, g₁⟩ := run_gives (h.1 _ k)
    cases congrArg (·.2.phaseCoord) (Gives.one g g₁); exact q₁
  · obtain ⟨z₁, q₁, g₁⟩ := run_gives (h.2 k)
    cases congrArg (·.2.phaseCoord) (Gives.one g g₁); exact q₁
theorem ledger_gives (hC : BatchCoords J RepB Run) (T : Tied O o) (r : Record) (bt : IsBytes r.task) (bf : IsBytes r.file) (bx : ∀ x ∈ r.xs, IsBytes x) :
    ∃ s, Gives O (r.ledger J) s ∧ s.flag = false ∧ s.phaseCoord.2.length = 2 ^ 25 ∧ IsBytes s.phaseCoord.2 ∧
      (∀ c : Lot, c.Reads r.task r.file → RepB o ((ledgerAt o c (r.xs.take 20)).map (c, ·)) s.phaseCoord.1) ∧
      ((¬ ∃ c : Lot, c.Reads r.task r.file) → RepB o none s.phaseCoord.1) :=
  ledger_core hC T (s := blank (2 ^ 19) []) (fun x m => bx x (List.mem_of_mem_take m)) (2 ^ 25) r.junk (hC.open O o T r.task r.file bt bf)
theorem look_gives {s : Stage Unit} {q : Lang.Proc} {a b c d r : Bytes} (h : Did s.phaseCoord (marks O q [s.phaseCoord.1, s.phaseCoord.2, a, b, c, d]) r (·.1 = s.phaseCoord.1)) :
    Gives O (s.look q a b c d) (r, s.flag) := by
  obtain ⟨z, e, g⟩ := run_gives h
  have := g.map fun x : Bytes × Stage Unit => (x.1, x.2.flag || decide (x.2.phaseCoord.1 ≠ s.phaseCoord.1))
  dsimp only at this
  rwa [decide_eq_false (not_not.2 e), Bool.or_false] at this
theorem look_budget {q : Lang.Proc} {n : Nat} (h : ∃ m, m < n ∧ q.cost = some m) (s : Stage Unit) (a b c d : Bytes) :
    (s.look q a b c d).Budget (fun _ => 1) n := budget_map (run_budget h ..) _
theorem ledger_budget (hC : BatchCoords J RepB Run) (r : Record) : (r.ledger J).Budget (fun _ => 1) (21 * 2 ^ 31) :=
  ((run_budget (hC.cost _ (by simp)) ..).bind fun _ => budget_map (budget_foldlM (n := 2 ^ 31)
    (fun _ _ => budget_map (run_budget (hC.cost _ (by simp)) ..) _) _ _) _).mono (by
      have : (r.xs.take 20).length ≤ 20 := List.length_take_le ..
      omega)
theorem ask_always {β : Type} {p : β → Prop} (B : Player Unit) {f : List Nat → Orc β} (h : ∀ l, Always O p (f l)) : Always O p (B.ask.bind f) :=
  Always.bind (Always.triv.mono fun l _ => h l)
theorem ask_budget {B : Player Unit} {q : Nat} (h : B.Budget Move.isXof q) : B.ask.Budget (fun _ => 1) q :=
  budget_map (Budget.via (fun _ m => by cases m <;> first | trivial | exact ⟨Nat.le_refl _, fun _ => trivial⟩) h _) _
theorem bytes_nat (x : Octets) : IsBytes x.nat := fun _ m => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 m; exact Fin.isLt _
end Threshold.Moulin.Out.L
