import Rime.Estimates.Repair.Proof.ToolLastWorld
import Rime.Proof.Tools.PrimPair
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable (K : Kem) {L D : Type} (a b : ℕ)

abbrev Sv (K : Kem) (L D : Type) := Book K L D × Tb L D × (K.EK × K.CT × Key) × Bool × Bool
def solving (v j : ℕ) (o : K.CT → Option Key) : (x : Lasting K L D) → Sv K L D → PMF (x.Reply × Sv K L D)
  | .key l, (s, T, y, c, f) => if l ∈ s.keys ∨ s.keys.length < a then
      if (s.add l).keys.idxOf l = v then .pure (some y.1, s.add l, T, y, c, f)
      else (tab Lasting.law (.inl l) T).map fun r => (some (K.gen r.1).1, s.add l, r.2, y, c, f)
    else .pure (none, s, T, y, c, f)
  | .enc l d, (s, T, y, c, f) => match s.again l d with
    | some z => .pure (some z, s, T, y, c, f)
    | none => if l ∈ s.keys ∧ s.count l < b then
        if s.keys.idxOf l = v ∧ s.count l = j then
          .pure (some y.2, { s with made := s.made ++ [(l, d, y.2)] }, T, y, true, f || decide (y.2.1 ∈ s.met l))
        else (if s.keys.idxOf l = v then .pure (y.1, T) else (tab Lasting.law (.inl l) T).map fun r => ((K.gen r.1).1, r.2)).bind
          fun r => (tab Lasting.law (.inr (l, d)) r.2).map fun m =>
            let e := K.enc r.1 m.1.1
            let z := if s.keys.idxOf l < v ∨ s.keys.idxOf l = v ∧ s.count l < j then m.1.2 else e.2
            (some (e.1, z), { s with made := s.made ++ [(l, d, e.1, z)] }, m.2, y, c, f || decide (e.1 ∈ s.met l))
      else .pure (none, s, T, y, c, f)
  | .dec l ct, (s, T, y, c, f) => if l ∈ s.keys then
      match s.given l ct with
      | some z => .pure (some z, { s with seen := (l, ct) :: s.seen }, T, y, c, f)
      | none => if s.keys.idxOf l = v then .pure (o ct, { s with seen := (l, ct) :: s.seen }, T, y, c, f || (o ct).isNone)
        else (tab Lasting.law (.inl l) T).map fun r => (some (K.dec (K.gen r.1).2 ct), { s with seen := (l, ct) :: s.seen }, r.2, y, c, f)
    else .pure (none, s, T, y, c, f)
def inp (β : Bool) (k : Dig) (m u : Key) : K.EK × K.CT × Key :=
  ((K.gen k).1, (K.enc (K.gen k).1 m).1, if β then (K.enc (K.gen k).1 m).2 else u)
variable {K a b}
def oracle (o : K.CT → Option Key) : (x : K.CT) → Unit → PMF (Option Key × Unit) := fun x u => .pure (o x, u)
theorem host_toLast (v j : ℕ) (o : K.CT → Option Key) (x : Lasting K L D) (s : Book K L D × (K.EK × K.CT × Key) × Bool × Bool)
    (t : Unit × Tb L D) (G : x.Reply × Sv K L D → ℝ≥0∞) :
    val (both (oracle o) Lasting.law) (fun r t' => G (r.1, r.2.1, t'.2, r.2.2)) ((toLast K L D a b v j).host x s) t =
      avg (solving K a b v j o x (s.1, t.2, s.2)) G := by
  obtain ⟨s, y, c, f⟩ := s; obtain ⟨⟨⟩, T⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · simp only [toLast, serve, solving]
    by_cases g : l ∈ s.keys ∨ s.keys.length < a
    · by_cases h : (s.add l).keys.idxOf l = v
      · simp only [g, h, if_true, val_map, val_pure, avg_pure]
      · simp only [g, h, if_true, if_false, val_map, pairOf, call, val_ask, val_ret, both, avg_map]
    · simp only [g, if_false, val_pure, avg_pure]
  · simp only [toLast, serve, solving]
    rcases s.again l d with _ | z
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · rw [if_pos g, if_pos g]
        by_cases h1 : s.keys.idxOf l = v ∧ s.count l = j
        · rw [if_pos h1, if_pos h1]; simp only [val_map, val_pure, avg_pure]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : s.keys.idxOf l = v
          · rw [if_pos h2, if_pos h2]
            simp only [val_map, val_bind, val_pure, coins, call, val_ask, val_ret, both, avg_map, avg_bind', avg_pure,
              PMF.pure_bind]
          · rw [if_neg h2, if_neg h2]
            simp only [val_map, val_bind, val_pure, pairOf, coins, call, val_ask, val_ret, both, avg_map, avg_bind', avg_pure]
      · rw [if_neg g, if_neg g]; simp only [val_pure, avg_pure]
    · simp only [val_pure, avg_pure]
  · simp only [toLast, serve, solving]
    by_cases g : l ∈ s.keys
    · rcases s.given l ct with _ | z
      · by_cases h : s.keys.idxOf l = v
        · simp only [g, h, if_true, val_map, call, val_ask, val_ret, both, oracle, avg_map, avg_pure]
        · simp only [g, h, if_true, if_false, val_map, pairOf, call, val_ask, val_ret, both, avg_map]
      · simp only [g, if_true, val_map, val_pure, avg_pure]
    · simp only [g, if_false, val_pure, avg_pure]
theorem run_toLast (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) (y : K.EK × K.CT × Key)
    (o : K.CT → Option Key) :
    val nil (fun b _ => indB b) (((toLast K L D a b v j).run B y).via fun ct => pure (o ct)) () =
      val (solving K a b v j o) (fun r t => indB (r && t.2.2.2.1 && !t.2.2.2.2)) (B ())
        (⟨[], [], []⟩, fun _ => none, y, false, false) := by
  refine (val_via ..).trans <| (val_aside ..).trans <| (val_bind ..).trans <| (val_pure ..).trans <| (val_bind ..).trans ?_
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => val_pure ..)) ?_
  exact val_project (fun s t => (s.1, t.2, s.2)) (fun x s t G => host_toLast (a := a) (b := b) v j o x s t G)
    (fun r t => indB (r && t.2.2.2.1 && !t.2.2.2.2)) (B ()) (⟨[], [], []⟩, y, false, false) ((), fun _ => none)
def solved (v j : ℕ) (β : Bool) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) : ℝ≥0∞ :=
  avg (unif Dig) fun k => avg (unif Key) fun m => avg (unif Key) fun u =>
    val (solving K a b v j (opener K k m)) (fun r t => indB (r && t.2.2.2.1 && !t.2.2.2.2)) (B ())
      (⟨[], [], []⟩, fun _ => none, inp K β k m u, false, false)
theorem cca_toLast (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    cca K ((toLast K L D a b v j).run B) = |(solved (a := a) (b := b) v j true B).toReal - (solved (a := a) (b := b) v j false B).toReal| := by
  have one (β : Bool) : odds (do
      let k := K.gen (← sample (unif Dig)); let c := K.enc k.1 (← sample (unif Key)); let u ← sample (unif Key)
      ((toLast K L D a b v j).run B (k.1, c.1, if β then c.2 else u)).via
        fun y => pure (if y = c.1 then none else some (K.dec k.2 y))) = (solved (a := a) (b := b) v j β B).toReal := by
    rw [odds_val, solved]
    simp only [val_bind, val_sample, run_toLast]
    rfl
  rw [← one, ← one]; rfl
end Rime.Estimates.Repair.Last
