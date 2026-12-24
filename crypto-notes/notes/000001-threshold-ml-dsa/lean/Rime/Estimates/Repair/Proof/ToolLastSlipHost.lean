import Rime.Estimates.Repair.Proof.ToolLastRel
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable (K : Kem) {L D : Type} (a b : ℕ)

abbrev Sl (K : Kem) (L D : Type) := Book K L D × Tb L D × Dig × List K.CT
def slipping (v j : ℕ) : (x : Lasting K L D) → Sl K L D → PMF (x.Reply × Sl K L D)
  | .key l, (s, T, y, c) => if l ∈ s.keys ∨ s.keys.length < a then
      if (s.add l).keys.idxOf l = v then .pure (some (K.gen y).1, s.add l, T, y, c)
      else (tab Lasting.law (.inl l) T).map fun r => (some (K.gen r.1).1, s.add l, r.2, y, c)
    else .pure (none, s, T, y, c)
  | .enc l d, (s, T, y, c) => match s.again l d with
    | some z => .pure (some z, s, T, y, c)
    | none => if l ∈ s.keys ∧ s.count l < b then
        (if s.keys.idxOf l = v then .pure (K.gen y, T) else (tab Lasting.law (.inl l) T).map fun r => (K.gen r.1, r.2)).bind
          fun r => (tab Lasting.law (.inr (l, d)) r.2).map fun m =>
            (some (K.enc r.1.1 m.1.1), { s with made := s.made ++ [(l, d, K.enc r.1.1 m.1.1)] }, m.2, y,
              if s.keys.idxOf l = v ∧ s.count l = j then s.met l else c)
      else .pure (none, s, T, y, c)
  | .dec l ct, (s, T, y, c) => if l ∈ s.keys then
      (if s.keys.idxOf l = v then .pure (K.gen y, T) else (tab Lasting.law (.inl l) T).map fun r => (K.gen r.1, r.2)).map
        fun r => (some (K.dec r.1.2 ct), { s with seen := (l, ct) :: s.seen }, r.2, y, c)
    else .pure (none, s, T, y, c)
def slipFin (x : Dig) (c : List K.CT) : ℝ≥0∞ := avg (unif Key) fun m =>
  indB (decide ((K.enc (K.gen x).1 m).1 ∈ c ∨ K.dec (K.gen x).2 (K.enc (K.gen x).1 m).1 ≠ (K.enc (K.gen x).1 m).2))
variable {K a b}
theorem host_toSlip (v j : ℕ) (x : Lasting K L D) (s : Book K L D × Dig × List K.CT) (t : Unit × Tb L D)
    (G : x.Reply × Sl K L D → ℝ≥0∞) :
    val (both nil Lasting.law) (fun r t' => G (r.1, r.2.1, t'.2, r.2.2)) ((toSlip K L D a b v j).host x s) t =
      avg (slipping K a b v j x (s.1, t.2, s.2)) G := by
  obtain ⟨s, y, c⟩ := s; obtain ⟨⟨⟩, T⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · simp only [toSlip, serve, slipping]
    by_cases g : l ∈ s.keys ∨ s.keys.length < a
    · rw [if_pos g, if_pos g]
      by_cases h : (s.add l).keys.idxOf l = v
      · rw [if_pos h, if_pos h]; simp only [val_map, val_pure, avg_pure]
      · rw [if_neg h, if_neg h]; simp only [val_map, pairOf, call, val_ask, val_ret, both, avg_map]
    · rw [if_neg g, if_neg g]; simp only [val_pure, avg_pure]
  · simp only [toSlip, serve, slipping]
    rcases s.again l d with _ | z
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · rw [if_pos g, if_pos g]
        by_cases h : s.keys.idxOf l = v
        · rw [if_pos h, if_pos h]
          simp only [val_map, val_bind, val_pure, coins, call, val_ask, val_ret, both, avg_map, avg_bind', avg_pure,
            PMF.pure_bind]
        · rw [if_neg h, if_neg h]
          simp only [val_map, val_bind, val_pure, pairOf, coins, call, val_ask, val_ret, both, avg_map, avg_bind', avg_pure]
      · rw [if_neg g, if_neg g]; simp only [val_pure, avg_pure]
    · simp only [val_pure, avg_pure]
  · simp only [toSlip, serve, slipping]
    by_cases g : l ∈ s.keys
    · rw [if_pos g, if_pos g]
      by_cases h : s.keys.idxOf l = v
      · rw [if_pos h, if_pos h]; simp only [val_map, val_pure, avg_map, avg_pure]
      · rw [if_neg h, if_neg h]; simp only [val_map, pairOf, call, val_ask, val_ret, both, avg_map]
    · rw [if_neg g, if_neg g]; simp only [val_pure, avg_pure]
theorem slip_toSlip (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    slip K ((toSlip K L D a b v j).run B) = (avg (unif Dig) fun x => val (slipping K a b v j)
      (fun _ t => slipFin K x t.2.2.2) (B ()) (⟨[], [], []⟩, fun _ => none, x, [])).toReal := by
  rw [slip, odds_val]
  simp only [val_bind, val_sample, val_pure]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  refine (val_aside ..).trans <| (val_bind ..).trans <| (val_pure ..).trans <| (val_bind ..).trans ?_
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => val_pure ..)) ?_
  have := val_project (fun s t => (s.1, t.2, s.2)) (fun x s t G => host_toSlip (a := a) (b := b) v j x s t G)
    (fun _ t => slipFin K x t.2.2.2) (B ()) (⟨[], [], []⟩, x, []) ((), fun _ => none)
  dsimp only [slipFin] at this ⊢
  exact this
theorem not_place {v j : ℕ} {s : Book K L D} {l : L} (hd : Done v j s) (hl : l ∈ s.keys) :
    ¬(s.keys.idxOf l = v ∧ s.count l = j) := by
  rintro ⟨h1, h2⟩
  obtain ⟨l', hl', hi', hc'⟩ := hd
  have := (idx_iff hl' hi' hl).mp h1; subst this; omega
theorem slip_const {v j : ℕ} {x : Dig} {c : List K.CT} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {T : Tb L D}, Done v j s →
    val (slipping K a b v j) (fun _ t => slipFin K x t.2.2.2) p (s, T, x, c) = slipFin K x c := by
  induction p with
  | ret r => intro s T hd; simp
  | draw p k ih => intro s T hd; simp only [val_draw, ih _ hd, avg_const]
  | ask z k ih =>
    intro s T hd
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, slipping]
    · have e (r) {T'} := ih r (s := s.add l) (T := T') ((grows_add s l).done hd)
      have e0 (r) {T'} := ih r (s := s) (T := T') hd
      split_ifs <;> simp only [avg_pure, avg_map, e, e0, avg_const]
    · have e0 (r) {T'} := ih r (s := s) (T := T') hd
      rcases s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · have e (r) (q : K.CT × Key) {T'} := ih r (s := { s with made := s.made ++ [(l, d, q)] }) (T := T')
            ((grows_made s _).done hd)
          simp only [if_pos g, if_neg (not_place hd g.1)]
          split_ifs <;> simp only [PMF.pure_bind, avg_bind', avg_map, e, avg_const]
        · simp only [if_neg g, avg_pure, e0]
      · simp only [avg_pure, e0]
    · have e (r) {T'} := ih r (s := { s with seen := (l, ct) :: s.seen }) (T := T') ((grows_seen s _).done hd)
      have e0 (r) {T'} := ih r (s := s) (T := T') hd
      split_ifs <;> simp only [avg_pure, avg_map, e, e0, avg_const]
theorem world_const {v j : ℕ} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {T : Tb L D} {f : Bool} {e : List (ℕ × ℕ)}, Done v j s →
    val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) p (s, T, f, e) =
      indB (decide ((v, j) ∈ e)) := by
  induction p with
  | ret r => intro s T f e hd; simp
  | draw p k ih => intro s T f e hd; simp only [val_draw, ih _ hd, avg_const]
  | ask z k ih =>
    intro s T f e hd
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, world]
    · have e1 (r) {T' f' e'} := ih r (s := s.add l) (T := T') (f := f') (e := e') ((grows_add s l).done hd)
      have e0 (r) {T' f' e'} := ih r (s := s) (T := T') (f := f') (e := e') hd
      split_ifs <;> simp only [avg_pure, avg_map, e1, e0, avg_const]
    · have e0 (r) {T' f' e'} := ih r (s := s) (T := T') (f := f') (e := e') hd
      rcases s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · have e1 (r) (q : K.CT × Key) {T' f' e'} := ih r (s := { s with made := s.made ++ [(l, d, q)] }) (T := T')
            (f := f') (e := e') ((grows_made s _).done hd)
          have ne : (s.keys.idxOf l, s.count l) ≠ (v, j) := fun h => not_place hd g.1 (Prod.mk.inj h)
          simp only [if_pos g, avg_bind', avg_map, e1]
          refine (congrArg _ (funext fun r => (congrArg _ (funext fun m => ?_)).trans (avg_const _ _))).trans (avg_const _ _)
          split_ifs <;> simp [ne.symm]
        · simp only [if_neg g, avg_pure, e0]
      · simp only [avg_pure, e0]
    · have e1 (r) {T' f' e'} := ih r (s := { s with seen := (l, ct) :: s.seen }) (T := T') (f := f') (e := e')
        ((grows_seen s _).done hd)
      have e0 (r) {T' f' e'} := ih r (s := s) (T := T') (f := f') (e := e') hd
      by_cases g : l ∈ s.keys
      · simp only [if_pos g, Bool.false_eq_true, ↓reduceIte, avg_map, e1, avg_const]
      · simp only [if_neg g, avg_pure, e0]
end Rime.Estimates.Repair.Last
