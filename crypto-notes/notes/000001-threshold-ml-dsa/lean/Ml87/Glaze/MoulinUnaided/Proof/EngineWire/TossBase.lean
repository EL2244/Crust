import MoulinUnaided.Statement.Tosses
import Ml87.Glaze.Common.Channels.Proof.Par
-- A copy of `MoulinUnaided.Proof.EngineWire.TossBase`, cut to what is used here, with no constant changed.
/-! # Tables, and the two games between real and ideal tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Classical Function Finset
open scoped ENNReal
section
variable {X Y α β σ : Type} {μ : PMF Y} {T : X → Option Y} {x : X}
theorem value_some_t {y : Y} (h : T x = some y) : value μ T x = .pure (y, T) := by
  rw [value, h, Option.elim, PMF.pure_map, ← h, update_eq_self]
theorem value_eq [DecidableEq X] (μ : PMF Y) (T : X → Option Y) (x : X) :
    value μ T x = ((T x).elim μ .pure).map fun y => (y, update T x (some y)) := by unfold value; congr!
theorem value_none_t [DecidableEq X] (h : T x = none) : value μ T x = μ.map fun y => (y, update T x (some y)) := by
  rw [value_eq, h]; rfl
theorem mem_value_t [DecidableEq X] {r : Y × (X → Option Y)} (hr : r ∈ (value μ T x).support) :
    r.2 = update T x (some r.1) ∧ ∀ y, T x = some y → r.1 = y := by
  rw [value_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨rfl, fun y' h => by rw [h] at hy; exact (PMF.mem_support_pure_iff ..).1 hy⟩
theorem value_keeps {r : Y × (X → Option Y)} (hr : r ∈ (value μ T x).support) {x' y} (h : T x' = some y) : r.2 x' = some y := by
  rw [(mem_value_t hr).1]
  by_cases e : x' = x
  · subst e; rw [update_self, (mem_value_t hr).2 y h]
  · rwa [update_of_ne e]
/-- The number of entries of a table. -/
def sz (T : X → Option Y) : ℕ∞ := {x | T x ≠ none}.encard
theorem sz_update [DecidableEq X] (T : X → Option Y) (x y) : sz (update T x (some y)) ≤ sz T + 1 :=
  (Set.encard_le_encard fun z hz => by
    by_cases e : z = x
    exacts [.inl e, .inr (by simpa [update_of_ne e] using hz)]).trans (Set.encard_insert_le {z | T z ≠ none} x)
theorem sz_value {r : Y × (X → Option Y)} (hr : r ∈ (value μ T x).support) : sz r.2 ≤ sz T + 1 :=
  (mem_value_t hr).1 ▸ sz_update ..
theorem sz_none : sz (fun _ : X => (none : Option Y)) = 0 := by simp [sz]
/-- Two reads of one table commute. -/
theorem value_comm (x x' : X) (F : Y → Y → (X → Option Y) → ℝ≥0∞) :
    mean (value μ T x) (fun a => mean (value μ a.2 x') fun b => F a.1 b.1 b.2) =
      mean (value μ T x') fun b => mean (value μ b.2 x) fun a => F a.1 b.1 a.2 := by
  by_cases e : x = x'
  · subst e
    refine mean_congr _ fun a ha => ?_
    rw [value_some_t (y := a.1) (by rw [(mem_value_t ha).1, update_self]), mean_pure, mean_pure]
  · simp only [value, mean_map, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
    exact mean_comm ..
theorem wins_eq_t {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (A : Prog Q R Prop) :
    wins h s A = win h A s := by rw [wins, ← mean_ind_true, mean_map]; rfl
theorem coupled_of_bad {p : PMF α} {P : α → Prop} {ε : ℝ≥0∞} (h : mean p (fun a => ind (¬ P a)) ≤ ε) :
    Coupled (fun a b => a = b ∧ P a) 1 ε p p := fun F F' h1 hF => by
  rw [one_mul]
  exact (mean_le_add_bad p (B := fun a => ¬ P a) h1 fun a _ b => hF a a ⟨rfl, not_not.1 b⟩).trans (add_le_add_right h _)
end

namespace Tosses
variable {P : Plan}
/-- A step of an honest party weighs `N + 2` entries of `G`. -/
def weight : Call P → ℕ | .G _ => 1 | _ => P.N + 2
theorem one_le_weight (x : Call P) : 1 ≤ weight x := by cases x <;> simp [weight]
theorem spent {A : Prog (Call P) (Call.Ans P) Prop} {q n : ℕ} (hq : A.Calls (· matches .G _) q)
    (hn : A.Calls (fun x => !(x matches .G _)) n) : A.Spent weight (q + n * (P.N + 2)) := by
  induction A generalizing q n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hq b) (hn b)
  | ask x k ih =>
    have a := hq.1; have b := hn.1
    cases x
    case G =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from a)
      exact ⟨by simp only [weight]; omega, fun r => by
        rw [show q + 1 + n * (P.N + 2) - weight (.G _) = q + n * (P.N + 2) by simp only [weight]; omega]
        exact ih r (hq.2 r) (hn.2 r)⟩
    all_goals
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from b)
      refine ⟨by simp only [weight, Nat.succ_mul]; omega, fun r => ?_⟩
      simp only [weight]
      rw [show q + (n + 1) * (P.N + 2) - (P.N + 2) = q + n * (P.N + 2) by simp only [Nat.succ_mul]; omega]
      exact ih r (hq.2 r) (hn.2 r)
/-- The state with the commitment `c` opened at `r`. -/
def State.set (z : State P) (s : P.S) (j : P.Id) (c : P.Fp × P.W) (r : P.Rnd) (pad : P.W) : State P :=
  { z with com := update z.com (s, j, r) (some (c.1, pad)), vowed := update z.vowed (s, j) (some (c, some r)) }
def plainRead (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) (z : State P) : PMF (Option (P.V × P.U) × State P) :=
  (total s k r ((P.who s).sort (· ≤ ·)) 0 z).bind fun y => y.1.elim (.pure (none, y.2)) fun m => expand s m y.2
/-- Late commitments, and nothing else. -/
def hostA : (x : Call P) → State P → PMF (Call.Ans P x × State P)
  | .reveal s j _, z => match z.vowed (s, j) with
    | some (_, some r) => .pure (r, z)
    | some (c, none) => (unif P.Rnd).bind fun r => (unif P.W).map fun pad => (r, z.set s j c r pad)
    | none => .pure (default, z)
  | .read s k r, z => plainRead s k r z
  | x, z => host false x z
/-- The last late holder opens. -/
def Last (z : State P) (s : P.S) (k : P.κ) : Prop :=
  ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i)
def State.opens (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (r : P.Rnd) (pad : P.W) : State P :=
  { z.set s j c r pad with opened := update z.opened (s, j) (some k) }
def State.sum (z : State P) (s : P.S) (k : P.κ) : P.M := ∑ i ∈ P.who s, extract z s k i
/-- The same, where the last opening reads `G` at the total. -/
def hostB : (x : Call P) → State P → PMF (Call.Ans P x × State P)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => .pure (r, z)
    | some (c, none) => (unif P.Rnd).bind fun r => (unif P.W).bind fun pad => let z := z.opens s j k c r pad
      if Last z s k then (expand s (z.sum s k) z).map fun y => (r, { y.2 with done := update z.done s (y.1.map (k, ·)) })
      else .pure (r, z)
    | none => .pure (default, z)
  | x, z => hostA x z
theorem opening_eq (s j k c v u) (z : State P) : opening s j k c v u z = (unif P.Rnd).bind fun r => (unif P.W).map fun pad =>
    let z := z.opens s j k c r pad; let m := z.sum s k
    (r, if Last z s k then { z with toss := update z.toss (s, m) (some v), crs := if P.seeded s then update z.crs m (some u) else z.crs
                                    done := update z.done s (some (k, v, if P.seeded s then u else default)) } else z) := by
  unfold opening; congr 1; funext r; congr 1; funext pad; exact congrArg (r, ·) (if_congr Iff.rfl rfl rfl)
/-- What a test of openings leaves: it adds entries for commitments alone. -/
theorem mem_total {s k r} {l : List P.Id} {m} {z : State P} {y} (hy : y ∈ (total s k r l m z).support) :
    y.2 = { z with com := y.2.com } ∧ sz y.2.com ≤ sz z.com + l.length ∧ ∀ x v, z.com x = some v → y.2.com x = some v := by
  induction l generalizing m z with
  | nil => cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨rfl, by simp, fun _ _ => id⟩
  | cons j l ih =>
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    dsimp only at hy
    split_ifs at hy
    · obtain ⟨h1, h2, h3⟩ := ih hy
      refine ⟨h1, h2.trans ?_, fun x v e => h3 x v (value_keeps hb e)⟩
      rw [List.length_cons]; push_cast; rw [add_comm (l.length : ℕ∞), ← add_assoc]; exact add_le_add_left (sz_value hb) _
    · cases (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨rfl, (sz_value hb).trans (by rw [List.length_cons]; push_cast; gcongr; exact le_add_self), fun x v e => value_keeps hb e⟩
theorem mem_expand {s m} {z : State P} {y} (hy : y ∈ (expand s m z).support) :
    y.2 = { z with toss := y.2.toss, crs := y.2.crs } ∧ sz y.2.toss + sz y.2.crs ≤ sz z.toss + sz z.crs + 2 ∧
      (∀ x v, z.toss x = some v → y.2.toss x = some v) ∧ ∀ x v, z.crs x = some v → y.2.crs x = some v := by
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  split_ifs at hy
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    refine ⟨rfl, (add_le_add (sz_value hb) (sz_value hd)).trans_eq ?_, fun x v => value_keeps hb, fun x v => value_keeps hd⟩
    rw [← one_add_one_eq_two]; ac_rfl
  · cases (PMF.mem_support_pure_iff ..).1 hy
    refine ⟨rfl, (add_le_add_left (sz_value hb) _).trans ?_, fun x v => value_keeps hb, fun _ _ => id⟩
    rw [add_right_comm]; gcongr; exact one_le_two
theorem length_who (s : P.S) : ((P.who s).sort (· ≤ ·)).length ≤ P.N := by rw [length_sort]; exact P.few s
end Tosses
end MoulinUnaided.EngineWire
