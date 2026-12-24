import Rime.Estimates.Repair.Proof.ToolLastBase
import Rime.Estimates.Repair.Proof.ToolSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable (K : Kem) {L D : Type} (a b : ℕ)

abbrev Tb (L D : Type) := Tab (Ans (L := L) (D := D))
def world0 (real : Bool) : (x : Lasting K L D) → Book K L D × Tb L D → PMF (x.Reply × Book K L D × Tb L D)
  | .key l, (s, T) => if l ∈ s.keys ∨ s.keys.length < a then
      (tab Lasting.law (.inl l) T).map fun r => (some (K.gen r.1).1, s.add l, r.2) else .pure (none, s, T)
  | .enc l d, (s, T) => match s.again l d with
    | some y => .pure (some y, s, T)
    | none => if l ∈ s.keys ∧ s.count l < b then
        (tab Lasting.law (.inl l) T).bind fun r => (tab Lasting.law (.inr (l, d)) r.2).map fun m =>
          let c := K.enc (K.gen r.1).1 m.1.1
          (some (c.1, if real then c.2 else m.1.2), { s with made := s.made ++ [(l, d, c.1, if real then c.2 else m.1.2)] }, m.2)
      else .pure (none, s, T)
  | .dec l ct, (s, T) => if l ∈ s.keys then
      match if real then none else s.given l ct with
      | some y => .pure (some y, { s with seen := (l, ct) :: s.seen }, T)
      | none => (tab Lasting.law (.inl l) T).map fun r => (some (K.dec (K.gen r.1).2 ct), { s with seen := (l, ct) :: s.seen }, r.2)
    else .pure (none, s, T)
abbrev St (K : Kem) (L D : Type) := Book K L D × Tb L D × Bool × List (ℕ × ℕ)
def world (uf : ℕ → ℕ → Bool) (stored : Bool) : (x : Lasting K L D) → St K L D → PMF (x.Reply × St K L D)
  | .key l, (s, T, f, e) => if l ∈ s.keys ∨ s.keys.length < a then
      (tab Lasting.law (.inl l) T).map fun r => (some (K.gen r.1).1, s.add l, r.2, f, e) else .pure (none, s, T, f, e)
  | .enc l d, (s, T, f, e) => match s.again l d with
    | some y => .pure (some y, s, T, f, e)
    | none => if l ∈ s.keys ∧ s.count l < b then
        (tab Lasting.law (.inl l) T).bind fun r => (tab Lasting.law (.inr (l, d)) r.2).map fun m =>
          let c := K.enc (K.gen r.1).1 m.1.1; let y := if uf (s.keys.idxOf l) (s.count l) then m.1.2 else c.2
          (some (c.1, y), { s with made := s.made ++ [(l, d, c.1, y)] }, m.2, f || decide (c.1 ∈ s.met l),
            if c.1 ∈ s.met l ∨ K.dec (K.gen r.1).2 c.1 ≠ c.2 then (s.keys.idxOf l, s.count l) :: e else e)
      else .pure (none, s, T, f, e)
  | .dec l ct, (s, T, f, e) => if l ∈ s.keys then
      match if stored then s.given l ct else none with
      | some y => .pure (some y, { s with seen := (l, ct) :: s.seen }, T, f, e)
      | none => (tab Lasting.law (.inl l) T).map fun r =>
          (some (K.dec (K.gen r.1).2 ct), { s with seen := (l, ct) :: s.seen }, r.2, f, e)
    else .pure (none, s, T, f, e)
def init : St K L D := (⟨[], [], []⟩, fun _ => none, false, [])
variable {K a b}

theorem host_lasting (real : Bool) (x : Lasting K L D) (s : Book K L D × Unit) (t : Unit × Tb L D)
    (G : x.Reply × Book K L D × Tb L D → ℝ≥0∞) :
    val (both nil Lasting.law) (fun r t' => G (r.1, r.2.1, t'.2)) ((lasting K L D a b real).host x s) t =
      avg (world0 K a b real x (s.1, t.2)) G := by
  obtain ⟨s, ⟨⟩⟩ := s; obtain ⟨⟨⟩, T⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · simp only [lasting, serve, world0]
    by_cases g : l ∈ s.keys ∨ s.keys.length < a
    · simp only [g, if_true, val_map, pairOf, call, val_ask, val_ret, both, avg_map]
    · simp only [g, if_false, val_pure, avg_pure]
  · simp only [lasting, serve, world0]
    rcases s.again l d with _ | y
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · simp only [g, and_self, if_true, val_map, val_bind, pairOf, coins, call, val_ask, val_ret, val_pure, both, avg_map,
          avg_bind']
      · simp only [g, if_false, val_pure, avg_pure]
    · simp only [val_pure, avg_pure]
  · simp only [lasting, serve, world0]
    by_cases g : l ∈ s.keys
    · cases real
      · rcases s.given l ct with _ | y
        · simp only [g, if_true, Bool.false_eq_true, if_false, val_map, pairOf, call, val_ask, val_ret, val_pure, both, avg_map]
        · simp only [g, if_true, Bool.false_eq_true, if_false, val_map, val_pure, avg_pure]
      · simp only [g, if_true, val_map, pairOf, call, val_ask, val_ret, val_pure, both, avg_map]
    · simp only [g, if_false, val_pure, avg_pure]
theorem world_erase (real : Bool) (x : Lasting K L D) (t : St K L D) (G : x.Reply × Book K L D × Tb L D → ℝ≥0∞) :
    avg (world K a b (fun _ _ => !real) (!real) x t) (fun r => G (r.1, r.2.1, r.2.2.1)) = avg (world0 K a b real x (t.1, t.2.1)) G := by
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · simp only [world, world0]
    by_cases g : l ∈ s.keys ∨ s.keys.length < a
    · simp only [g, if_true, avg_map]
    · simp only [g, if_false, avg_pure]
  · simp only [world, world0]
    rcases s.again l d with _ | y
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · simp only [g, and_self, if_true, avg_map, avg_bind']
        cases real <;> rfl
      · simp only [g, if_false, avg_pure]
    · simp only [avg_pure]
  · simp only [world, world0]
    by_cases g : l ∈ s.keys
    · cases real
      · rcases s.given l ct with _ | y
        · simp only [g, if_true, Bool.not_false, Bool.false_eq_true, if_false, avg_map]
        · simp only [g, if_true, Bool.not_false, Bool.false_eq_true, if_false, avg_pure]
      · simp only [g, if_true, Bool.not_true, Bool.false_eq_true, if_false, avg_map]
    · simp only [g, if_false, avg_pure]
theorem chance_lasting (real : Bool) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    (lasting K L D a b real).chance B = (val (world K a b (fun _ _ => !real) (!real)) (fun r _ => indB r) (B ()) (init K)).toReal := by
  rw [Game.chance, odds_val, Layer.run, val_aside]
  refine congrArg ENNReal.toReal ((val_bind ..).trans ((val_pure ..).trans ((val_bind ..).trans ?_)))
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => val_pure ..)) ?_
  exact (val_project (fun s t => (s.1, t.2)) (fun x s t G => host_lasting (a := a) (b := b) real x s t G) (fun r _ => indB r) (B ()) (⟨[], [], []⟩, ()) ((), fun _ => none)).trans
    (val_erase (fun t => (t.1, t.2.1)) (fun x t G => world_erase (a := a) (b := b) real x t G) (fun r _ => indB r) (B ()) (init K)).symm
end Rime.Estimates.Repair.Last
