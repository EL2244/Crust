import LargeTables.Proof.Engine.Ends.Real
import LargeTables.Proof.Rings.Rows

/-! The state of simulator and functionality behind a public state. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {ω : Omega G}

variable (C C' X) in
def both : (c : G.Both) → G.Func → G.Code (Both.Ans G c × G.Func) | .inl c => user C X c | .inr c => adversary C C' c
variable (C C' X) in
/-- The functionality over the oracle. -/
abbrev fh := under (ro (Hash.law G)) (both C C' X)
theorem mean_user (c : G.User) (F : G.Func) (T : Tab (Hash.Ans G)) (φ : User.Ans G c × G.Func × Tab (Hash.Ans G) → ℝ≥0∞) :
    mean (lawWith (fh C C' X) (call (R := Both.Ans G) (Sum.inl c)) (F, T)) φ =
      mean (lawWith (ro (Hash.law G)) (user C X c F) T) fun r => φ (r.1.1, r.1.2, r.2) := by
  rw [lawWith_call]; exact mean_map ..
theorem mean_adv (c : G.Adv) (F : G.Func) (T : Tab (Hash.Ans G)) (φ : Adv.Ans G c × G.Func × Tab (Hash.Ans G) → ℝ≥0∞) :
    mean (lawWith (fh C C' X) (call (R := Both.Ans G) (Sum.inr c)) (F, T)) φ =
      mean (lawWith (ro (Hash.law G)) (adversary C C' c F) T) fun r => φ (r.1.1, r.1.2, r.2) := by
  rw [lawWith_call]; exact mean_map ..
theorem mean_hashed {α : Type} (p : G.Code α) (F : G.Func) (T : Tab (Hash.Ans G)) (φ : α × G.Func × Tab (Hash.Ans G) → ℝ≥0∞) :
    mean (lawWith (fh C C' X) (hashed p) (F, T)) φ = mean (lawWith (ro (Hash.law G)) p T) fun r => φ (r.1, F, r.2) := by
  induction p generalizing T with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, T) fun r => φ (r.1, F, r.2)).symm
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b T)).trans (mean_bind ..).symm)
  | ask z k ih =>
    show mean (lawWith _ (call (R := Both.Ans G) (Sum.inr (Adv.hash z)) >>= fun r => hashed (k r)) _) _ = _
    rw [mean_lawWith_seq, mean_adv, adversary, mean_lawWith_map, lawWith_call]
    simp only [lawWith, mean_bind]
    exact mean_congr _ fun r _ => ih r.1 r.2

theorem descend_eq (T : Tab (Hash.Ans G)) (d : ℕ → G.Dg) (l : G.Seen) (r : ℕ)
    (h : ∀ k e c, l[k]? = some (e, c) → T (.chain (r + k) (d (r + k)) e) = some (d (r + k + 1), c)) :
    lawWith (ro (Hash.law G)) (descend (l.map (·.1)) r (d r)) T = PMF.pure (d (r + l.length), T) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, descend, lawWith_call_seq, ro_some _ (show T (.chain r (d r) a.1) = some (d (r + 1), a.2) from h 0 a.1 a.2 rfl), PMF.pure_bind, List.length_cons, show r + (l.length + 1) = r + 1 + l.length by omega]
    exact ih (r + 1) fun k e c x => by rw [show r + 1 + k = r + (k + 1) by omega]; exact h (k + 1) e c x

theorem within {Pr : G.Program} (hP : Pr.Good) (S : Snap G) (h : Pr.RowsHold (S.values C C' true ω.1)) : Pr.Within (S.shift C C' ω.1 Pr) := by
  intro ρ x hx
  refine ⟨fun s hs => if_neg hs, fun i => ?_⟩
  have m : ρ ∈ Pr.rings := (hP.wires ρ x).2.1 fun e => hx (by simp only [Program.slice, e])
  exact (Pr.rowValue_guard _ hx i).symm.trans (h ρ m (.guard (.prog x) i))

structure Twin (C C' : Finset G.H) (X : G.Profile) (ω : Omega G) (z : Pub G) (s : G.Sim) (F : G.Func) : Prop where
  parties : s.parties = parties C' true ω z
  run : ∀ rid j, s.run rid j = (z.run rid j).getD 0
  ready : F.ready ↔ z.known.isSome
  store : F.store = z.store
  salts : F.salts = z.salts
  joined : ∀ i n, F.joined i n = (z.runs i n).map (·.1.L.rid)
  passed : ∀ i n g, F.passed i n = some g ↔ ∃ p, z.runs i n = some (p, .passed) ∧ p.L.now = g
  results : ∀ i n, z.results i n = (F.passed i n).map fun g => (g, F.outs i g)
  made : F.made = z.made
  madeOf : ∀ i n g, F.passed i n = some g → (z.made g).isSome
  memory : ∀ i, z.memory i = F.held i
  blank : ∀ rid, F.records rid = none → (∀ j, z.run rid j = none) ∧ z.first rid = none
  records : ∀ rid B, F.records rid = some B → z.tab (.name B.x) = some rid ∧ (∃ y, X B.x = some y ∧ y.prog = B.prog) ∧
    (∀ j, B.priv j = (z.past rid j).map (·.L.priv)) ∧ B.first = z.first rid
  unnamed : ∀ g, z.made g = none → s.named g = none
  named : ∀ g m, z.made g = some m → ∃ y, s.named g = some y ∧ ∃ (Pr : G.Program) (w : G.Vals), m = Pr.outs C' w y

namespace Twin
variable {z : Pub G} {s : G.Sim} {F : G.Func} (h : Twin C C' X ω z s F)
include h
theorem outs : F.outs = z.outs := by funext j g; simp only [Func.outs, Pub.outs, h.made]
theorem given_eq {Pr : G.Program} {i : G.H} {ρ x} (e : (Pr.given i z.store (z.memory i) ρ x).isSome) :
    s.given C' Pr (fun ρ l => (F.store ρ l).map fun y j => if j ∈ C' then y j else 0) i ρ x = (G.kind ρ).fill (Pr.shape ρ x).used C' 0 (z.given Pr ρ x) i := by
  refine congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => ?_) i
  simp only [Pub.given, Program.given, h.store] at e ⊢
  split
  · rename_i a _; cases z.store ρ a <;> simp [hl]
  · rename_i ρ' g x' m r
    simp only [r, h.memory, Func.held, h.outs] at e
    split_ifs at e
    · cases o : z.made g with
      | none => simp [Pub.outs, o] at e
      | some v =>
        obtain ⟨y, hy, Pr', w, rfl⟩ := h.named g v o
        simp only [Pub.outs, o, hy, Option.map_some, Option.getD_some, Program.outs] at e ⊢
        by_cases u : Pr'.output ρ' x'
        · simp only [if_pos u, Option.bind_some] at e ⊢
          by_cases v : (Pr'.shape ρ' x').used = (Pr.shape ρ x).used
          · rw [if_pos v, Ring.fill_mem _ _ _ hl, if_pos trivial]
          · simp [if_neg v] at e
        · simp [if_neg u] at e
    · simp at e
  · rfl
end Twin
/-- The points of the simulator's runs on a name. -/
theorem sim_points {z : Pub G} {s : G.Sim} {p : Past G} (hs : s.parties = parties C' true ω z) (hr : ∀ rid j, s.run rid j = (z.run rid j).getD 0)
    (zero : ∀ l, z.runs l 0 = none) (k : z.known.isSome) (f : ∀ l n, z.run p.L.rid l = some n → ∃ q a, z.runs l n = some (q, a) ∧ p.L.prog = q.L.prog) :
    s.points C C' p.L.rid = (z.snap p).points C C' true ω.1 := by
  funext l
  simp only [Sim.points, Snap.points, hr, hs, Pub.snap]
  cases o : z.run p.L.rid l with
  | none => simp only [parties, Option.getD_none, zero l, face, Run.state, Pub.past, o, Option.bind_none, Option.map_none]
  | some n =>
    obtain ⟨q, a, hq, e⟩ := f l n o
    have t : z.past p.L.rid l = some q := by simp only [Pub.past, o, Option.bind_some, hq, Option.map_some]
    have st : ((parties C' true ω z).runs l n).state = some (q.as C' true l) := by simp only [parties, hq]; cases a <;> rfl
    simp only [Option.getD_some, st, t, Option.map_some]
    rw [parties_table k (p := p) (e.trans (as_prog q l).symm)]
    simp only [Pub.snap, Snap.table]

/-- A live run is replaced by one with the same name and private values. -/
theorem past_put {z z' : Pub G} {i n p p' a a'} (hp : z.runs i n = some (p, a)) (hr : z'.runs = put z.runs i n (some (p', a'))) (hn : z'.run = z.run)
    (e : p'.L.priv = p.L.priv) (rid j) : (z'.past rid j).map (·.L.priv) = (z.past rid j).map (·.L.priv) := by
  simp only [Pub.past, hn, hr]
  cases z.run rid j with
  | none => rfl
  | some m =>
    rcases put_cases z.runs i n (some (p', a')) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩
    · simp only [Option.bind_some, x, hp, Option.map_some, e]
    · simp only [Option.bind_some, x]

/-- A reply that does not pass. -/
theorem Twin.replace {z z' : Pub G} {s : G.Sim} {F : G.Func} (h : Twin C C' X ω z s F) {i n p p' a} (hp : z.runs i n = some (p, .live)) (ha : a ≠ .passed)
    (e : z' = { z with runs := put z.runs i n (some (p', a)), said := z'.said, tab := z'.tab, clash := z'.clash, early := z'.early, forged := z'.forged })
    (tab : ∀ y v, z.tab y = some v → z'.tab y = some v) (rid : p'.L.rid = p.L.rid) (priv : p'.L.priv = p.L.priv) :
    Twin C C' X ω z' { s with parties := { s.parties with runs := put s.parties.runs i n (face C' true i (some (p', a))) } } F := by
  have hr : z'.runs = put z.runs i n (some (p', a)) := by rw [e]
  refine ⟨?_, by rw [e]; exact h.run, by rw [e]; exact h.ready, by rw [e]; exact h.store, by rw [e]; exact h.salts, fun j m => ?_, fun j m g => ?_,
    by rw [e]; exact h.results, by rw [e]; exact h.made, by rw [e]; exact h.madeOf, by rw [e]; exact h.memory, by rw [e]; exact h.blank, fun r B hB => ?_,
    by rw [e]; exact h.unnamed, by rw [e]; exact h.named⟩
  · rw [parties_put (by rw [e]) hr, h.parties]
  · rw [h.joined, hr]
    rcases put_cases z.runs i n (some (p', a)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [x]
    simp only [hp, Option.map_some, rid]
  · rw [h.passed, hr]
    rcases put_cases z.runs i n (some (p', a)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [x]
    simp [hp, ha]
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := h.records r B hB
    exact ⟨tab _ _ a₁, a₂, fun j => (a₃ j).trans (past_put hp hr (by rw [e]) priv r j).symm, by rw [e]; exact a₄⟩

end LargeTables.Engine.Ends
