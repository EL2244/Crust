import Faest.Proof.ProbWP
import Faest.Proof.AvgReg
/-! Averages over the completions of a cache on a finite set of points. -/
namespace Faest
open Prog
variable {m : Nat} {α ι D V : Type} [Enum D]

/-- `H`, overridden by the cache. -/
def over (enc : D → Query) (c : Cache m) (H : D → BitVec m) : D → BitVec m :=
  fun x => (c.lookup (enc x)).getD (H x)
/-- `H` agrees with the cache. -/
def Consistent (enc : D → Query) (c : Cache m) (H : D → BitVec m) : Prop :=
  ∀ x a, c.lookup (enc x) = some a → H x = a
noncomputable def avgFun (enc : D → Query) (c : Cache m) (f : (D → BitVec m) → Rat) : Rat :=
  avg fun H => f (over enc c H)

variable {enc : D → Query} {c : Cache m}
omit [Enum D] in
theorem consistent_over (H : D → BitVec m) : Consistent enc c (over enc c H) := by
  intro x a h; simp [over, h]
omit [Enum D] in
theorem over_upd {x : D} (hx : c.lookup (enc x) = none) (H : D → BitVec m) (b : BitVec m) :
    over enc c (upd H x b) = upd (over enc c H) x b := by
  funext y
  by_cases h : y = x
  · subst h; simp [over, hx]
  · simp [over, upd_ne _ _ h]
omit [Enum D] in
theorem over_cons (hi : ∀ x y, enc x = enc y → x = y) {x : D} (hx : c.lookup (enc x) = none)
    (H : D → BitVec m) (b : BitVec m) : over enc ((enc x, b) :: c) H = over enc c (upd H x b) := by
  funext y
  by_cases h : y = x
  · subst h; simp [over, hx]
  · have : enc y ≠ enc x := fun e => h (hi _ _ e)
    simp only [over, lookup_cons_ne this, upd_ne _ _ h]
theorem avgFun_nil (f : (D → BitVec m) → Rat) : avgFun enc [] f = avg f := rfl
theorem avgFun_mono {f g} (h : ∀ H, Consistent enc c H → f H ≤ g H) : avgFun enc c f ≤ avgFun enc c g := 
  avg_mono fun H => h _ (consistent_over H)
theorem avgFun_congr {f g} (h : ∀ H, Consistent enc c H → f H = g H) : avgFun enc c f = avgFun enc c g := 
  avg_congr fun H => h _ (consistent_over H)
@[simp] theorem avgFun_const (x : Rat) : avgFun enc c (fun _ => x) = x := avg_const x
theorem avgFun_le {f} {x : Rat} (h : ∀ H, Consistent enc c H → f H ≤ x) : avgFun enc c f ≤ x := 
  avg_le fun H => h _ (consistent_over H)
theorem le_avgFun {f} {x : Rat} (h : ∀ H, Consistent enc c H → x ≤ f H) : x ≤ avgFun enc c f := 
  le_avg fun H => h _ (consistent_over H)
theorem avgFun_add (f g) : avgFun enc c (fun H => f H + g H) = avgFun enc c f + avgFun enc c g := avg_add _ _
theorem avgFun_mul_left (x : Rat) (f) : avgFun enc c (fun H => x * f H) = x * avgFun enc c f := avg_mul_left _ _
theorem avgFun_lsum (l : List α) (f : (D → BitVec m) → α → Rat) :
    avgFun enc c (fun H => lsum l (f H)) = lsum l fun a => avgFun enc c fun H => f H a := avg_lsum _ _
theorem avgFun_avg_comm [Enum α] (f : (D → BitVec m) → α → Rat) :
    avgFun enc c (fun H => avg (f H)) = avg fun a => avgFun enc c fun H => f H a := avg_comm _
/-- Martingale step: a fresh query at a point of `D`. -/
theorem avgFun_cons_enc (hi : ∀ x y, enc x = enc y → x = y) {x : D} (hx : c.lookup (enc x) = none)
    (f : BitVec m → (D → BitVec m) → Rat) :
    avg (fun a => avgFun enc ((enc x, a) :: c) (f a)) = avgFun enc c fun H => f (H x) H := by
  simp only [avgFun, over_cons hi hx]
  rw [avg_upd x (fun H => f (over enc c H x) (over enc c H)), avg_comm]
  refine avg_congr fun H => avg_congr fun b => ?_
  rw [over_upd hx, upd_same]
/-- A query outside `D`. -/
theorem avgFun_cons_junk {q : Query} (hq : ∀ x, enc x ≠ q) (a : BitVec m) (f) :
    avgFun enc ((q, a) :: c) f = avgFun enc c f := by
  have : over enc ((q, a) :: c) = over enc c := by
    funext H x; simp only [over, lookup_cons_ne (hq x)]
  simp only [avgFun, this]
/-- Either kind of fresh query. -/
theorem avgFun_cons_fresh (hi : ∀ x y, enc x = enc y → x = y) {q : Query} (hq : c.lookup q = none) (f) :
    avg (fun a => avgFun enc ((q, a) :: c) f) = avgFun enc c f := by
  by_cases h : ∃ x, enc x = q
  · obtain ⟨x, rfl⟩ := h
    exact avgFun_cons_enc hi hq fun _ => f
  · have h' : ∀ x, enc x ≠ q := fun x e => h ⟨x, e⟩
    simp only [avgFun_cons_junk h', avg_const]
/-- Distinct unqueried points are uniform and independent of the rest. -/
theorem avgFun_updOn [Enum ι] {pt : ι → D} (hpt : ∀ i j, pt i = pt j → i = j)
    (hx : ∀ i, c.lookup (enc (pt i)) = none) (f) :
    avgFun enc c f = avgFun enc c fun H => avg fun v : ι → BitVec m => f (updOn H pt v) := by
  simp only [avgFun]
  rw [avg_updOn hpt (fun H => f (over enc c H))]
  refine avg_congr fun H => avg_congr fun v => congrArg f (funext fun y => ?_)
  by_cases h : ∃ i, pt i = y
  · obtain ⟨i, rfl⟩ := h
    simp [over, hx, updOn_pt _ hpt]
  · have h' : ∀ i, pt i ≠ y := fun i e => h ⟨i, e⟩
    simp only [over, updOn_ne _ _ h']

/-- Lazy sampling, except that points of `D` are answered by `H`. -/
noncomputable def eagerRO (enc : D → Query) (H : D → BitVec m) (q : Query) (c : Cache m) :
    Prog Sig.empty (BitVec m × Cache m) :=
  open Classical in
  match c.lookup q with
  | some a => .pure (a, c)
  | none => if h : ∃ x, enc x = q then .pure (H (Classical.choose h), (q, H (Classical.choose h)) :: c)
    else (bits m).bind fun a => .pure (a, (q, a) :: c)
omit [Enum D] in
theorem eagerRO_hit (H : D → BitVec m) {q : Query} {a} (h : c.lookup q = some a) :
    eagerRO enc H q c = .pure (a, c) := by simp [eagerRO, h]
omit [Enum D] in
theorem eagerRO_enc (hi : ∀ x y, enc x = enc y → x = y) (H : D → BitVec m) {x : D}
    (h : c.lookup (enc x) = none) : eagerRO enc H (enc x) c = .pure (H x, (enc x, H x) :: c) := by
  have he : ∃ y, enc y = enc x := ⟨x, rfl⟩
  have : Classical.choose he = x := hi _ _ (Classical.choose_spec he)
  simp only [eagerRO, h, dite_eq_left he, this]
omit [Enum D] in
theorem eagerRO_junk (H : D → BitVec m) {q : Query} (h : c.lookup q = none) (hq : ¬∃ x, enc x = q) :
    eagerRO enc H q c = (bits m).bind fun a => .pure (a, (q, a) :: c) := by
  simp only [eagerRO, h, dite_eq_right hq]
theorem wp_avgFun (hi : ∀ x y, enc x = enc y → x = y) (p : Prog (RO m) α) (c : Cache m)
    (g : α × Cache m → (D → BitVec m) → Rat) :
    wp p c (fun r => avgFun enc r.2 (g r)) =
      avgFun enc c fun H => (p.simulate (S := RO m) (eagerRO enc H) c).expect fun r => g r H := by
  induction p generalizing c with
  | pure a => rfl
  | unif n k ih =>
    rw [wp_unif]
    simp only [ih, simulate_unif, expect_unif]
    exact (avgFun_avg_comm _).symm
  | query q k ih =>
    have e : (Prog.query q k : Prog (RO m) α) = (ask (S := RO m) q).bind k := rfl
    have e2 : ∀ H, (Prog.query q k : Prog (RO m) α).simulate (S := RO m) (eagerRO enc H) c =
        (eagerRO enc H q c).bind fun rs => (k rs.1).simulate (S := RO m) (eagerRO enc H) rs.2 :=
      fun _ => rfl
    simp only [e2]
    rw [e, wp_bind]
    simp only [ih]
    cases h : c.lookup q with
    | some a => rw [wp_ask_hit h]; simp only [eagerRO_hit _ h, pure_bind']
    | none =>
      rw [wp_ask_miss h]
      by_cases hq : ∃ x, enc x = q
      · obtain ⟨x, rfl⟩ := hq
        simp only [eagerRO_enc hi _ h, pure_bind']
        exact avgFun_cons_enc hi h fun a H =>
          ((k a).simulate (S := RO m) (eagerRO enc H) ((enc x, a) :: c)).expect fun r => g r H
      · have h' : ∀ x, enc x ≠ q := fun x e => hq ⟨x, e⟩
        simp only [eagerRO_junk _ h hq, avgFun_cons_junk h', bind_assoc', pure_bind', expect_bind,
          expect_bits]
        exact (avgFun_avg_comm _).symm
theorem wp_avgFun_const (hi : ∀ x y, enc x = enc y → x = y) (p : Prog (RO m) α) (c : Cache m) (f) :
    wp p c (fun r => avgFun enc r.2 f) = avgFun enc c f := by
  have := wp_avgFun hi p c fun _ => f
  simpa using this
omit [Enum D] in
theorem eagerRO_consistent (hi : ∀ x y, enc x = enc y → x = y) {H} (p : Prog (RO m) α)
    (hc : Consistent enc c H) :
    All (fun r => Consistent enc r.2 H) (p.simulate (S := RO m) (eagerRO enc H) c) := by
  refine all_simulate (I := fun c => Consistent enc c H) (fun q c hc => ?_) p hc
  cases h : c.lookup q with
  | some a => rw [eagerRO_hit _ h]; exact hc
  | none =>
    by_cases hq : ∃ x, enc x = q
    · obtain ⟨x, rfl⟩ := hq
      rw [eagerRO_enc hi _ h]
      intro y a hy
      by_cases e : enc y = enc x
      · rw [e, lookup_cons_self] at hy
        rw [hi _ _ e]; exact Option.some.inj hy
      · rw [lookup_cons_ne e] at hy; exact hc y a hy
    · rw [eagerRO_junk _ h hq]
      refine all_bind.2 (all_of_forall (fun b => ?_) _)
      intro y a hy
      rw [lookup_cons_ne (fun e => hq ⟨y, e⟩)] at hy; exact hc y a hy

end Faest
