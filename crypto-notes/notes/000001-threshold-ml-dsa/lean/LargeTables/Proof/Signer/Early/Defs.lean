import LargeTables.Proof.Signer.Plan
import MoulinCores.Proof.Redraw

/-! # Early draws: a game in between, and what the rules keep

The *chained* game draws fresh values at each complete list, as the late game does, and then `D` and the outcome for the live positions, as the
early game does. It keeps them for each list, from the next position to be asked on. -/
noncomputable section
namespace LargeTables.Signer.Chain
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal redraw)
open scoped ENNReal

section Couple
variable {Q S T : Type} {R : Q → Type}
/-- The chance of the event on a run that is not lost. -/
def value (h : (x : Q) → Option S → PMF (R x × Option S)) (D : Prog Q R Prop) (s : Option S) : ℝ≥0∞ :=
  mean (lawWith h D s) fun r => ind (r.1 ∧ r.2 ≠ none)
theorem value_none {ok : Q → S → Prop} {no} {h : (x : Q) → S → PMF (R x × Option S)} (D : Prog Q R Prop) : value (guarded ok no h) D none = 0 := by
  induction D with
  | ret a => simp [value, lawWith]
  | draw d k ih => simp only [value, lawWith, mean_bind] at ih ⊢; simp [ih]
  | ask x k ih => simp only [value, lawWith, mean_bind, guarded, mean_pure'] at ih ⊢; exact ih _
/-- A state of the first host stands for a distribution of states of the second. -/
theorem couple {ok : Q → S → Prop} {ok' : Q → T → Prop} {no no'} {h : (x : Q) → S → PMF (R x × Option S)} {h' : (x : Q) → T → PMF (R x × Option T)}
    (Fits : S → PMF T → Prop) (allow : ∀ x s μ, Fits s μ → ok x s → ∀ t ∈ μ.support, ok' x t)
    (step : ∀ x s μ, Fits s μ → ok x s → ∀ (g : R x → S → ℝ≥0∞) (G : R x → T → ℝ≥0∞), (∀ r s' μ', Fits s' μ' → g r s' ≤ mean μ' (G r)) →
      mean (h x s) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun t => mean (h' x t) fun r => r.2.elim 0 (G r.1)) (D : Prog Q R Prop) :
    ∀ s μ, Fits s μ → value (guarded ok no h) D (some s) ≤ mean μ fun t => value (guarded ok' no' h') D (some t) := by
  induction D with
  | ret a => intro s μ _; simp [value, lawWith]
  | draw d k ih =>
    intro s μ f
    simp only [value, lawWith, mean_bind] at ih ⊢
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b s μ f
  | ask x k ih =>
    intro s μ f
    have e {S : Type} {ok : Q → S → Prop} {no} {h : (x : Q) → S → PMF (R x × Option S)} (s : S) (y : ok x s) :
        value (guarded ok no h) (.ask x k) (some s) = mean (h x s) fun r => r.2.elim 0 fun s' => value (guarded ok no h) (k r.1) (some s') := by
      simp only [value, lawWith, mean_bind, guarded, if_pos y]
      refine congrArg _ (funext fun r => ?_)
      obtain ⟨r, _ | s'⟩ := r
      · exact value_none _
      · rfl
    by_cases y : ok x s
    · rw [e s y]
      exact (step x s μ f y _ _ fun r s' μ' f' => ih r s' μ' f').trans (mean_mono _ fun t ht => (e t (allow x s μ f y t ht)).ge)
    · simp only [value, lawWith, mean_bind, guarded, if_neg y, mean_pure']
      exact (value_none _).trans_le zero_le
theorem mean_redraw {ι β : Type} [DecidableEq ι] {a : ι} {d : PMF β} {μ : PMF (ι → β)} (h : redraw a d μ = μ) (f : (ι → β) → ℝ≥0∞) :
    mean μ f = mean μ fun m => mean d fun c => f (update m a c) := by
  conv_lhs => rw [← h]
  simp only [redraw, mean_bind, mean_map]
  congr!
end Couple

variable {F : Form} {p : Profile}
/-- `D` and the outcome at a live position. -/
abbrev Cell (F : Form) := F.M × Option Pair
/-- The cells of the live positions among the given ones, if the first is live. -/
def chain (law : Position → Chal → PMF F.M) (test : Position → Chal → F.M → PMF (Option Pair)) : List (Position × Option Chal) → PMF (List (Cell F))
  | (x, some c) :: rest => (law x c).bind fun D => (test x c D).bind fun z =>
      if z.isNone then (chain law test rest).map ((D, z) :: ·) else .pure [(D, z)]
  | _ => .pure []
theorem chain_congr {law law' : Position → Chal → PMF F.M} {test test'} {l : List (Position × Option Chal)}
    (h : ∀ x c, (x, some c) ∈ l → law x c = law' x c ∧ test x c = test' x c) : chain law test l = chain law' test' l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨x, _ | c⟩ := y
    · rfl
    · simp only [chain, (h x c (by simp)).1, (h x c (by simp)).2, ih fun x c m => h x c (List.mem_cons_of_mem _ m)]
variable (s : Seen F p) (test : Test F)
/-- The number `D` of a position, if it has shown under this challenge. -/
def maskLaw (x : Position) (c : Chal) : PMF F.M :=
  (s.masks x.kit).elim (unif F.M) fun y => if y.1 = x.attempt ∧ y.2.1 = c then .pure y.2.2 else unif F.M
def testAt (x : Position) (c : Chal) (D : F.M) : PMF (Option Pair) := test (s.cover x.attempt) (s.face x.kit) c D (s.commit x.attempt).1
/-- The positions that were not yet asked for, with their picks. -/
def left (e : Entry p.base) : List (Position × Option Chal) := (e.list.positions.zip e.picks).drop e.asked
/-- The cells of a list, given the record. -/
def post (n : Name) : PMF (List (Cell F)) :=
  (s.lists n).elim (.pure []) fun e => if e.passed = none then chain (maskLaw s) (testAt s test) (left e) else .pure []
abbrev Cells (F : Form) := Name → List (Cell F)
/-- The cell of a kit, if its pick is `c`. -/
def cellOf (m : Cells F) (κ : Name) (c : Chal) : Option (Cell F) := (s.home κ).bind fun y => (s.lists y.1).bind fun e =>
  if e.picks[y.2]? = some (some c) then (m y.1)[y.2 - e.asked]? else none
variable (N : Counts) (ball : Seed → Out) (k : Public)
def answer : (x : Use F p) → Seen F p × Cells F → PMF (x.Shown × Option (Seen F p × Cells F))
  | .complete l, s => (lateAnswer ball k test (.complete l) s.1).bind fun r => r.2.elim (.pure (r.1, none)) fun t =>
      (post t test l.coin).map fun c => (r.1, some (t, update s.2 l.coin c))
  | .mask a κ c, s => (unif F.M).map fun D => let D := (cellOf s.1 s.2 κ c).elim D (·.1); ((D, []), some (s.1.note (.mask a κ c) D, s.2))
  | .verdict a κ c D, s => (s.1.finish k a c ((cellOf s.1 s.2 κ c).bind (·.2))).map fun z =>
      ((z, []), some (s.1.note (.verdict a κ c D) z, fun n => if (s.1.home κ).map (·.1) = some n then (s.2 n).tail else s.2 n))
  | x, s => (lateAnswer ball k test x s.1).map fun r => (r.1, r.2.map (·, s.2))
def chained := guarded (fun x (s : Seen F p × Cells F) => s.1.Allows N x) (fun x => (x.refuse, [])) (answer test ball k)

/-- What the rules keep. -/
structure Sound : Prop where
  covered : ∀ a, s.commits a ≠ none → s.covers a ≠ none
  entry : ∀ n e, s.lists n = some e → e.list.coin = n ∧ e.picks.length = e.list.positions.length ∧ (e.list.positions.map (·.kit)).Nodup ∧
    (e.list.positions.map (·.attempt)).Nodup ∧ (∀ x ∈ e.list.positions, s.commits x.attempt ≠ none ∧ s.faces x.kit ≠ none) ∧
    (∀ j, e.passed = some j → e.asked = j + 1) ∧
    ∀ i x, e.list.positions[i]? = some x → (e.passed = none → s.home x.kit = some (n, i)) ∧ (i < e.asked → s.masks x.kit ≠ none)
  home : ∀ κ n i, s.home κ = some (n, i) → ∃ e x, s.lists n = some e ∧ e.list.positions[i]? = some x ∧ x.kit = κ

theorem items_nodup {l : List Position} (h : (l.flatMap fun x => [Item.attempt x.attempt, .kit x.kit]).Nodup) :
    (l.map (·.kit)).Nodup ∧ (l.map (·.attempt)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨⟨fun ⟨y, m, e⟩ => h.2.1 ⟨y, m, by simp [e]⟩, (ih h.2.2).1⟩, fun ⟨y, m, e⟩ => h.1.2 ⟨y, m, by simp [e]⟩, (ih h.2.2).2⟩
theorem index_iff {l : List Position} (h : (l.map (·.kit)).Nodup) {κ i} : (l.map (·.kit)).idxOf? κ = some i ↔ ∃ x, l[i]? = some x ∧ x.kit = κ := by
  rw [List.idxOf?_eq_some_iff]
  constructor
  · rintro ⟨b, e, -⟩
    exact ⟨l[i]'(by simpa using b), by simp, by simpa using e⟩
  · rintro ⟨x, e, rfl⟩
    obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 e
    refine ⟨by simpa using b, by simp, fun j hj e => hj.ne ?_⟩
    exact (List.Nodup.getElem_inj_iff h (hi := by simp; omega) (hj := by simpa using b)).1 (by simpa using e)
theorem index_none {l : List Position} {κ} : (l.map (·.kit)).idxOf? κ = none ↔ ∀ x ∈ l, x.kit ≠ κ := by simp [List.idxOf?_eq_none_iff]
theorem same_place {β : Type} {l : List Position} {f : Position → β} (h : (l.map f).Nodup) {i j : ℕ} {x y} (a : l[i]? = some x) (b : l[j]? = some y)
    (e : f x = f y) : i = j := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 b
  exact (List.Nodup.getElem_inj_iff h (hi := by simpa) (hj := by simpa)).1 (by simpa using e)

variable {s}
theorem Sound.note (h : Sound s) {Q : ℕ} {x : Use F p} (hx : s.Rules Q x) (r : x.Reply) (o : Drawn)
    (ho : ∀ l, x = .complete l → o.length = l.positions.length) : Sound (s.note x r o) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases x with
  | key | coin | plus => exact ⟨h₁, h₂, h₃⟩
  | nonce a v => exact ⟨fun b e => by have := h₁ b e; simp only [Seen.note, Seen.after, update_apply]; grind, h₂, h₃⟩
  | kit κ v =>
    refine ⟨h₁, fun n e y => ?_, h₃⟩
    obtain ⟨a, b, c, d, f, g⟩ := h₂ n e y
    exact ⟨a, b, c, d, fun x m => ⟨(f x m).1, by have := (f x m).2; simp only [Seen.note, Seen.after, update_apply]; grind⟩, g⟩
  | commit a v =>
    refine ⟨fun b e => ?_, fun n e y => ?_, h₃⟩
    · have := h₁ b; have := hx.1; simp only [Seen.note, Seen.after, update_apply] at *; grind
    obtain ⟨a, b, c, d, f, g⟩ := h₂ n e y
    exact ⟨a, b, c, d, fun x m => ⟨by have := (f x m).1; simp only [Seen.note, Seen.after, update_apply]; grind, (f x m).2⟩, g⟩
  | mask a κ c =>
    refine ⟨h₁, fun n e y => ?_, h₃⟩
    obtain ⟨a, b, c, d, f, g, u⟩ := h₂ n e y
    exact ⟨a, b, c, d, f, g, fun i x m => ⟨(u i x m).1, fun l => by have := (u i x m).2 l; simp only [Seen.note, Seen.after, update_apply]; grind⟩⟩
  | verdict a κ c D =>
    obtain ⟨mk, e₀, ⟨hm, hl, x₀, hx₀, -, hk⟩, np, -⟩ := hx
    refine ⟨h₁, fun n e y => ?_, fun κ' n i y => ?_⟩
    · simp only [Seen.note, Seen.after, hm, Option.map_some, Option.some.injEq] at y ⊢
      split_ifs at y with z
      · subst z
        rw [hl] at y
        obtain rfl := Option.some.inj y
        obtain ⟨a, b, c, d, f, g, u⟩ := h₂ _ e₀ hl
        refine ⟨a, b, c, d, f, fun j t => by cases r <;> simp_all, fun i x m => ⟨fun _ => (u i x m).1 np, fun l => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
        · exact (u i x m).2 l
        · obtain rfl : x = x₀ := Option.some.inj (m.symm.trans hx₀)
          simp [hk, mk]
      · exact h₂ n e y
    · obtain ⟨e, x, a, b⟩ := h₃ κ' n i y
      simp only [Seen.note, Seen.after]
      split_ifs
      · exact ⟨{ e with asked := e.asked + 1, passed := r.map fun _ => e.asked }, x, by rw [a]; rfl, b⟩
      · exact ⟨e, x, a, b⟩
  | complete l =>
    obtain ⟨-, fresh, -, nd, all⟩ := hx
    obtain ⟨nk, na⟩ := items_nodup nd
    refine ⟨h₁, fun n e y => ?_, fun κ' n i y => ?_⟩
    · simp only [Seen.note, Seen.after, update_apply] at y ⊢
      split_ifs at y with z
      · obtain rfl := Option.some.inj y
        exact ⟨z.symm, by simpa using ho l rfl, nk, na, fun x m => ⟨(all x m).1, (all x m).2.1⟩, nofun,
          fun i x m => ⟨fun _ => by rw [(index_iff nk).2 ⟨x, m, rfl⟩, z]; rfl, nofun⟩⟩
      · obtain ⟨a, b, c, d, f, g, u⟩ := h₂ n e y
        refine ⟨a, b, c, d, f, g, fun i x m => ⟨fun np => ?_, (u i x m).2⟩⟩
        rw [index_none.2 fun x' m' t => ?_]
        · exact (u i x m).1 np
        · obtain ⟨_, -, t⟩ := (all x' m').2.2.2 n e i x y m (.inr t.symm)
          simp [np] at t
    · simp only [Seen.note, Seen.after, update_apply] at y ⊢
      cases t : (l.positions.map (·.kit)).idxOf? κ' with
      | some j =>
        rw [t] at y
        obtain ⟨rfl, rfl⟩ : l.coin = n ∧ j = i := by simpa using y
        obtain ⟨x, a, b⟩ := (index_iff nk).1 t
        exact ⟨_, x, if_pos rfl, a, b⟩
      | none =>
        rw [t] at y
        obtain ⟨e, x, a, b⟩ := h₃ κ' n i y
        exact ⟨e, x, by rw [if_neg fun z => by simp [z, fresh] at a, a], b⟩
theorem length_openAll (A : Mat) (l : Listing p) (xs : List Position) : ∀ w ∈ (openAll ball A l xs).support, w.2.length = xs.length := by
  induction xs with
  | nil => intro w hw; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw; rfl
  | cons x xs ih =>
    intro w hw
    simp only [openAll, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hw
    obtain ⟨_, -, _, -, w', m, rfl⟩ := hw
    simp [ih w' m]

end LargeTables.Signer.Chain
