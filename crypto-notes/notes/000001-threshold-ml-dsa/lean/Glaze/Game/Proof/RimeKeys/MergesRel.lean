import Glaze.Game.Proof.RimeKeys.MergesQuiet
import Glaze.Game.Proof.RimeKeys.Tools
/-! # The states of processes against the shared state -/
noncomputable section
namespace Glaze.Game.RimeKeys.Merging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Plant MeasureTheory
variable {Γ : Setting} {R : ℕ}

/-! ## The parts of a state -/
abbrev Local (Γ : Setting) := Option (Held Γ) × Option (Round Γ) × (ℕ → Option (Game.Entry × Measure (Vec 257))) ×
  (ℕ → Option ((ℤ × Measure (Vec 257)) × Pair)) × (ℕ → B32) × ℕ × Option Game.Made
def loc (s : (scheme₃ Γ).State) (id : B32) : Local Γ :=
  (s.1.1.2.1.pools id, s.1.2 id, fun n => s.1.1.2.2.listed (id, n), fun n => s.1.1.2.2.drawn (id, n), fun n => s.1.1.2.2.seed (id, n), s.2.1 id, s.2.2 id)
def appr (s : (scheme₃ Γ).State) (run : ℕ) : Option Bytes := s.1.1.2.1.approved run
def fix (s : (scheme₃ Γ).State) := fixedPart s.1
def blank : Local Γ := (none, none, fun _ => none, fun _ => none, fun _ => 0, 0, none)
def Still (l : Local Γ) : Prop := l.1 = none ∧ ∀ r ∈ l.2.1, r.step = 0
theorem still_blank : Still (blank (Γ := Γ)) := ⟨rfl, nofun⟩
section
variable {id id' : B32} {run run' : ℕ} {P M : (scheme₃ Γ).State}
theorem loc_on : loc (graft id run P M) id = loc M id := by simp only [loc, graft, graft₂, graftL, graftV, graftR, graftK, pick, update_self, if_true]
theorem loc_off (h : id' ≠ id) : loc (graft id run P M) id' = loc P id' := by
  simp only [loc, graft, graft₂, graftL, graftV, graftR, graftK, pick, update_of_ne h, if_neg h]
theorem appr_on : appr (graft id run P M) run = appr M run := update_self ..
theorem appr_off (h : run' ≠ run) : appr (graft id run P M) run' = appr P run' := update_of_ne h ..
theorem graft_self (f : fix P = fix M) (a : appr P run = appr M run) (l : loc P id = loc M id) : graft id run P M = P := by
  obtain ⟨⟨⟨k, ⟨ap, po⟩, ⟨key, pair, li, dr, se⟩⟩, ro⟩, sz, md⟩ := P
  simp only [fix, fixedPart, appr, loc, Prod.mk.injEq] at f a l
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ := l
  have one {β : Type} {u v : B32 × ℕ → β} (e : (fun n => u (id, n)) = fun n => v (id, n)) : pick id u v = u := funext fun z => by
    rw [pick]; split
    · next c => subst c; exact (congrFun e z.2).symm
    · rfl
  simp only [graft, graft₂, graftL, graftV, graftR, graftK, ← f.1, ← f.2.1, ← f.2.2, ← a, ← l₁, ← l₂, ← l₆, ← l₇, update_eq_self, one l₃, one l₄, one l₅]
end

/-! ## The invariant -/
abbrev Joint (Γ : Setting) := Party Γ.ρ × Data Γ.ρ → Option (scheme₃ Γ).State
/-- The state of level 4. -/
def up (m : Mach Γ R) (μ : Joint Γ) : Mach Γ R := { m with states := fun _ => none, merged := μ }
/-- The party took the coins of the pool. -/
def Taken (b : Board Γ) (i : Party Γ.ρ) (x : Data Γ.ρ) (id : B32) : Prop := ∃ c ∈ (b.coins x).coins id, i ∈ c.taken
structure Fit (m : Mach Γ R) (i : Party Γ.ρ) (x : Data Γ.ρ) (p : ℕ) (P M : (scheme₃ Γ).State) : Prop where
  fix : fix P = fix M
  appr : ∀ run, process run = p → appr P run = appr M run
  held : ∀ id, m.holder (i, x, id) = some p → loc P id = loc M id
  free : ∀ id, m.holder (i, x, id) ≠ some p → Still (loc P id) ∧ (Taken m.board i x id ∨ loc P id = blank)
structure Base (m : Mach Γ R) (i : Party Γ.ρ) (x : Data Γ.ρ) (M : (scheme₃ Γ).State) : Prop where
  start : ∃ s pair, m.boxes (i, x) = some s ∧ (∀ l, m.board.keys (x.salt, min i l, max i l) = some (pair l)) ∧ fix M = fix (x.start i s pair)
  loc : ∀ id, Taken m.board i x id ∨ loc M id = blank
  appr : ∀ run, (i, x, process run) ∉ m.loaded → appr M run = none
structure Good (m : Mach Γ R) (μ : Joint Γ) : Prop where
  loaded : ∀ y, y ∈ m.loaded ↔ m.states y ≠ none
  holder : ∀ i x id p, m.holder (i, x, id) = some p → (i, x, p) ∈ m.loaded ∧ Taken m.board i x id
  tie : ∀ i x p P, m.states (i, x, p) = some P → ∃ M, μ (i, x) = some M ∧ Fit m i x p P M
  base : ∀ i x M, μ (i, x) = some M → Base m i x M
/-- Loaded states and holders stay, and boxes, pair keys and taken coins last. -/
structure Keeps (m m' : Mach Γ R) : Prop where
  loaded : m'.loaded = m.loaded
  states : m'.states = m.states
  holder : m'.holder = m.holder
  boxes : ∀ y s, m.boxes y = some s → m'.boxes y = some s
  keys : ∀ y s, m.board.keys y = some s → m'.board.keys y = some s
  taken : ∀ i x id, Taken m.board i x id → Taken m'.board i x id
variable {m m' m'' : Mach Γ R} {μ : Joint Γ} {i : Party Γ.ρ} {x : Data Γ.ρ} {p : ℕ} {P M P' M' : (scheme₃ Γ).State}
theorem Keeps.refl (m : Mach Γ R) : Keeps m m := ⟨rfl, rfl, rfl, fun _ _ => id, fun _ _ => id, fun _ _ _ => id⟩
theorem Keeps.trans (a : Keeps m m') (b : Keeps m' m'') : Keeps m m'' :=
  ⟨b.loaded.trans a.loaded, b.states.trans a.states, b.holder.trans a.holder, fun y s e => b.boxes y s (a.boxes y s e),
    fun y s e => b.keys y s (a.keys y s e), fun i x id e => b.taken i x id (a.taken i x id e)⟩
theorem Fit.keeps (f : Fit m i x p P M) (k : Keeps m m') : Fit m' i x p P M :=
  ⟨f.fix, f.appr, k.holder ▸ f.held, fun id e => (f.free id (k.holder ▸ e)).imp_right (.imp_left (k.taken _ _ _))⟩
theorem Base.keeps (b : Base m i x M) (k : Keeps m m') : Base m' i x M :=
  ⟨let ⟨s, pair, a, c, d⟩ := b.start; ⟨s, pair, k.boxes _ _ a, fun l => k.keys _ _ (c l), d⟩, fun id => (b.loc id).imp_left (k.taken _ _ _), k.loaded ▸ b.appr⟩
theorem Good.keeps (g : Good m μ) (k : Keeps m m') : Good m' μ :=
  ⟨k.loaded ▸ k.states ▸ g.loaded, fun i x id p e => (g.holder i x id p (k.holder ▸ e)).imp (k.loaded ▸ _root_.id) (k.taken _ _ _),
    fun i x p P e => let ⟨M, a, f⟩ := g.tie i x p P (k.states ▸ e); ⟨M, a, f.keeps k⟩, fun i x M e => (g.base i x M e).keeps k⟩
/-- One process and the shared state change at the pools of `D` and at runs of the process. -/
theorem Good.put (g : Good m μ) (hP : m.states (i, x, p) = some P) (hM : μ (i, x) = some M) (D : B32 → Prop) {H L}
    (fixP : fix P' = fix M) (fixM : fix M' = fix M)
    (ap : ∀ run, (process run = p → appr P' run = appr M' run) ∧ (process run ≠ p → appr M' run = appr M run))
    (out : ∀ id, ¬ D id → loc P' id = loc P id ∧ loc M' id = loc M id ∧ H (i, x, id) = m.holder (i, x, id))
    (ins : ∀ id, D id → loc P' id = loc M' id ∧ (∀ q ≠ p, H (i, x, id) ≠ some q ∧ m.holder (i, x, id) ≠ some q) ∧
      (Taken m.board i x id ∨ loc M' id = blank ∧ H (i, x, id) = none) ∧ (H (i, x, id) ≠ some p → Still (loc M' id)))
    (other : ∀ l y id, (l, y) ≠ (i, x) → H (l, y, id) = m.holder (l, y, id)) :
    Good { m with states := update m.states (i, x, p) (some P'), holder := H, logs := L } (update μ (i, x) (some M')) := by
  obtain ⟨_, e, f⟩ := g.tie i x p P hP
  cases hM.symm.trans e
  have b := g.base i x M hM
  have isOn : (i, x, p) ∈ m.loaded := (g.loaded _).2 (by rw [hP]; nofun)
  refine ⟨fun y => (g.loaded y).trans ?_, fun l y id q e => ?_, fun l y q Q e => ?_, fun l y N e => ?_⟩
  · by_cases c : y = (i, x, p)
    · subst c; simp [hP]
    · simp only [update_of_ne c]
  · by_cases c : (l, y) = (i, x)
    · cases c
      by_cases d : D id
      · obtain ⟨-, a₁, a₂, -⟩ := ins id d
        obtain rfl : q = p := by_contra fun n => (a₁ q n).1 e
        exact ⟨isOn, a₂.resolve_right fun z => nomatch z.2.symm.trans e⟩
      · exact g.holder _ _ _ _ ((out id d).2.2.symm.trans e)
    · exact g.holder _ _ _ _ ((other l y id c).symm.trans e)
  · by_cases c : (l, y) = (i, x)
    · cases c
      refine ⟨M', update_self .., ?_⟩
      by_cases n : q = p
      · subst n
        cases (update_self ..).symm.trans e
        refine ⟨fixP.trans fixM.symm, fun run a => (ap run).1 a, fun id a => ?_, fun id a => ?_⟩ <;> by_cases d : D id
        · exact (ins id d).1
        · rw [(out id d).1, (out id d).2.1]; exact f.held id ((out id d).2.2.symm.trans a)
        · rw [(ins id d).1]; exact ⟨(ins id d).2.2.2 a, (ins id d).2.2.1.imp_right And.left⟩
        · rw [(out id d).1]; exact f.free id ((out id d).2.2 ▸ a)
      · obtain ⟨_, e', f'⟩ := g.tie i x q Q ((update_of_ne (by simp [n]) ..).symm.trans e)
        cases hM.symm.trans e'
        refine ⟨f'.fix.trans fixM.symm, fun run a => (f'.appr run a).trans ((ap run).2 (a ▸ n)).symm, fun id a => ?_, fun id a => ?_⟩ <;> by_cases d : D id
        · exact (((ins id d).2.1 q n).1 a).elim
        · rw [(out id d).2.1]; exact f'.held id ((out id d).2.2.symm.trans a)
        · exact f'.free id ((ins id d).2.1 q n).2
        · exact f'.free id ((out id d).2.2 ▸ a)
    · obtain ⟨N, e', f'⟩ := g.tie l y q Q ((update_of_ne (fun z => c (by cases z; rfl)) ..).symm.trans e)
      exact ⟨N, (update_of_ne c ..).trans e', f'.fix, f'.appr, fun id a => f'.held id ((other l y id c).symm.trans a),
        fun id a => f'.free id (other l y id c ▸ a)⟩
  · by_cases c : (l, y) = (i, x)
    · cases c
      cases (update_self ..).symm.trans e
      refine ⟨let ⟨s, pair, a, c, d⟩ := b.start; ⟨s, pair, a, c, fixM.trans d⟩, fun id => ?_, fun run a => ?_⟩
      · by_cases d : D id
        · exact (ins id d).2.2.1.imp_right And.left
        · rw [(out id d).2.1]; exact b.loc id
      · exact ((ap run).2 fun z => a (z ▸ isOn)).trans (b.appr run a)
    · have b' := g.base l y N ((update_of_ne c ..).symm.trans e)
      exact ⟨b'.start, b'.loc, b'.appr⟩
/-- A process loads a key. -/
theorem Good.load (g : Good m μ) {s pair} (box : m.boxes (i, x) = some s) (keys : ∀ l, m.board.keys (x.salt, min i l, max i l) = some (pair l)) :
    Good { m with states := update m.states (i, x, p) ((m.states (i, x, p)).or (some (x.start i s pair))), loaded := insert (i, x, p) m.loaded }
      (update μ (i, x) ((μ (i, x)).or (some (x.start i s pair)))) := by
  rcases hP : m.states (i, x, p) with _ | P
  swap
  · obtain ⟨M, hM, -⟩ := g.tie i x p P hP
    rw [hM, Option.some_or, Option.some_or, ← hM, ← hP, update_eq_self, update_eq_self, Set.insert_eq_of_mem ((g.loaded _).2 (by rw [hP]; nofun))]
    exact g
  have off : (i, x, p) ∉ m.loaded := fun c => (g.loaded _).1 c hP
  have none' (id) : m.holder (i, x, id) ≠ some p := fun c => off (g.holder _ _ _ _ c).1
  obtain ⟨M, hM, b⟩ : ∃ M, (μ (i, x)).or (some (x.start i s pair)) = some M ∧ Base m i x M := by
    rcases e : μ (i, x) with _ | M
    exacts [⟨_, rfl, ⟨s, pair, box, keys, rfl⟩, fun _ => .inr rfl, fun _ _ => rfl⟩, ⟨M, rfl, g.base i x M e⟩]
  have old {l y N} (e : μ (l, y) = some N) : update μ (i, x) (some M) (l, y) = some N := by
    rw [update_apply]; split
    · next c => cases c; rwa [e, Option.some_or, eq_comm] at hM
    · exact e
  rw [hM, Option.none_or]
  refine ⟨fun y => ?_, fun l y id q e => (g.holder l y id q e).imp_left .inr, fun l y q Q e => ?_, fun l y N e => ?_⟩
  · by_cases c : y = (i, x, p)
    · subst c; simp
    · simp only [update_of_ne c, Set.mem_insert_iff, c, false_or]; exact g.loaded y
  · by_cases c : (l, y, q) = (i, x, p)
    · cases c
      cases (update_self ..).symm.trans e
      obtain ⟨s', pair', a, c, d⟩ := b.start
      cases box.symm.trans a
      obtain rfl : pair = pair' := funext fun l => Option.some.inj ((keys l).symm.trans (c l))
      exact ⟨M, update_self .., d.symm, fun run a => (b.appr run (a ▸ off)).symm, fun id a => (none' id a).elim, fun id _ => ⟨still_blank, .inr rfl⟩⟩
    · obtain ⟨N, e', f⟩ := g.tie l y q Q ((update_of_ne c ..).symm.trans e)
      exact ⟨N, old e', f.fix, f.appr, f.held, f.free⟩
  · have b' : Base m l y N := by
      rw [update_apply] at e; split at e
      · next c => cases c; cases e; exact b
      · exact g.base l y N e
    exact ⟨b'.start, b'.loc, fun run a => b'.appr run fun c => a (.inr c)⟩

end Glaze.Game.RimeKeys.Merging
