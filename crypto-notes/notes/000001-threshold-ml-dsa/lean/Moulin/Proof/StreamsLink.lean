import Moulin.Statement.Streams
import Moulin.Proof.StreamsTools
/-! # Mask streams: the link between the two games

A state of the ideal game, with uniform noise for all that the environment has not seen, gives the coins of the real game
(`plus`). Each call keeps this link of distributions, but for an event of small chance, which a potential `Φ` pays for. -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

abbrev Noise (n N : ℕ) := Coins n N × (Fin n → Fin N → Digits)
instance : Fintype (Noise n N) := @instFintypeProd _ _ inferInstance inferInstance
/-- The attempt in which party i sent on the digest d. -/
def whose (P : Fin n → Record N) (d : Bits 512) (i : Fin N) : Option (Fin n) := if h : ∃ a, (P a).On i d then some h.choose else none
namespace Ideal
variable (t : Ideal n N) (ν : Noise n N)
def seed (z : Fin n × Fin N) : Bits 512 := if (t.p z.1).Shows z.2 then t.s.ws z else ν.1.1 z
abbrev «at» (d : Bits 512) (i : Fin N) : Option (Fin n) := whose t.p d i
def parts (y : PartIn N) : Bits 256 := (t.at y.1 y.2.1).elim (ν.1.2.2.2 y) fun a => t.s.part (a, y.2.1) y.2.2
/-- The honest places whose stream was not read. -/
def unread (a : Fin n) : Finset (Fin N) := (t.p a).H.filter fun i => t.s.str a i = none
/-- The sum of the streams that were not read. -/
def left (a : Fin n) : Digits := ((t.p a).first.getD 0).2 - ∑ i ∈ (t.p a).H, t.x a i - ∑ i ∈ (t.p a).H, (t.s.str a i).getD 0
def streams (a : Fin n) : Fin N → Digits := fill (t.unread a) (t.left a) (t.s.str a) (ν.2 a)
def Hid (x : MaskIn n N) : Prop := x.2.1 ∈ (t.p x.1).H ∧ (t.p x.1).first.isSome ∧ x.2.2 = t.seed ν (x.1, x.2.1)
def maskOf (x : MaskIn n N) : Mask :=
  if t.Hid ν x then (((t.p x.1).first.getD 0).1 x.2.1, t.streams ν x.1 x.2.1) else (t.s.M x).getD (ν.1.2.1 x)
def gk (a : Fin n) (d : Bits 512) (i : Fin N) : Bits 256 := (((t.p a).sent i).getD 0).2 + ∑ j ∈ (t.p a).guards i, t.parts ν (d, j, i)
def Key (y : GateIn N) : Prop := ∃ a ∈ t.at y.1 y.2.1, y.2.2 = t.gk ν a y.1 y.2.1
def gateOf (y : GateIn N) : Bits 512 := if t.Key ν y then (t.at y.1 y.2.1).elim 0 fun a => t.s.c (a, y.2.1) - t.seed ν (a, y.2.1)
  else (t.s.T y).getD (ν.1.2.2.1 y)
/-- The coins of the real game. -/
def plus : Coins n N := (t.seed ν, t.maskOf ν, t.gateOf ν, t.parts ν)
def avg (F : Coins n N → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Noise n N)) fun ν => F (t.plus ν)

structure Good : Prop where
  began : ∀ a, (t.p a).loaded.isSome → (t.p a).first.isSome
  sent : ∀ a i, ((t.p a).sent i).isSome → i ∈ (t.p a).H ∧ (t.p a).loaded.isSome
  read : ∀ a i, (t.s.str a i).isSome → (t.p a).Shows i
  all : ∀ a, (t.p a).first.isSome → t.unread a = ∅ → t.left a = 0
  own : ∀ a, ∀ i ∈ (t.p a).H, ∀ f ∈ (t.p a).first, ∀ w, ∀ v ∈ t.s.M (a, i, w), v.1 ≠ f.1 i
  apart : ∀ a, ∀ j ∉ (t.p a).H, (t.p a).loaded = none → ∀ w w', ∀ v ∈ t.s.M (a, j, w), ∀ v' ∈ t.s.M (a, j, w'), v.1 = v'.1 → v.2 = v'.2
  fixed : ∀ a, ∀ l ∈ (t.p a).loaded, (∀ i ∈ (t.p a).H, l.2 i = ((t.p a).first.getD 0).1 i) ∧ ∃ e : Fin N → Digits,
    t.rest a = l.1 - ((t.p a).first.getD 0).2 - ∑ j ∈ (t.p a).places \ (t.p a).H, e j ∧
      ∀ j ∉ (t.p a).H, ∀ w, ∀ v ∈ t.s.M (a, j, w), v.1 = l.2 j → v.2 = e j
  fit : ∀ a, ((t.p a).first = none → (t.p a).H = ∅) ∧ ((t.p a).first.isSome → (t.p a).H.Nonempty) ∧ ∀ i ∈ (t.p a).H, i.val < (t.p a).size
  alone : ¬ Clash t.p
theorem at_none {d i} : t.at d i = none ↔ ∀ a, ¬ (t.p a).On i d := by unfold «at» whose; split_ifs with h <;> simpa using h
variable {t}
theorem at_on {d i a} (h : t.at d i = some a) : (t.p a).On i d := by
  unfold «at» whose at h; split_ifs at h with c; cases h; exact c.choose_spec
theorem at_eq (h : ¬ Clash t.p) {d i a} (o : (t.p a).On i d) : t.at d i = some a := by
  rcases e : t.at d i with _ | b
  · exact absurd o (t.at_none.1 e a)
  · exact congrArg some (by_contra fun ne => h ⟨b, a, i, i, d, ne, at_on e, o⟩)
theorem at_congr {t' : Ideal n N} {d i} (h : ∀ a, (t'.p a).On i d ↔ (t.p a).On i d) : t'.at d i = t.at d i := by
  simp only [«at», whose, funext fun a => propext (h a)]
variable (t)

def sM : ℕ := #{x | t.s.M x ≠ none}
def cM : ℕ := #{x | t.s.M x ≠ none ∧ (t.p x.1).first = none}
def cT : ℕ := #{y | t.s.T y ≠ none ∧ t.at y.1 y.2.1 = none}
end Ideal
def ε : ℝ≥0∞ := (Fintype.card (Bits 512) : ℝ≥0∞)⁻¹
def δ : ℝ≥0∞ := (Fintype.card (Bits 256) : ℝ≥0∞)⁻¹
/-- What the next `m` reads can cost, with the credit of earlier reads. -/
def Φ (m : ℕ) (t : Ideal n N) : ℝ≥0∞ :=
  ((m * t.sM + m.choose 2 + 2 * m + 2 * t.cM : ℕ) : ℝ≥0∞) * ε + ((m + t.cT : ℕ) : ℝ≥0∞) * δ

abbrev Recs (n N : ℕ) := Fin n → Record N
/-- The real step `f` and the ideal step `g` keep the link, at the price of `c` reads. -/
def Couples {α : Type} (c : ℕ) (f : Coins n N → Recs n N → α × Recs n N) (g : Ideal n N → PMF (α × Ideal n N)) : Prop :=
  ∀ m t, t.Good → ∀ (V : α → Coins n N → Recs n N → ℝ≥0∞) (V' : α × Ideal n N → ℝ≥0∞), (∀ a ω p, V a ω p ≤ 1) →
    (∀ r ∈ (g t).support, r.2.Good → r.2.avg (fun ω => V r.1 ω r.2.p) ≤ V' r + Φ m r.2) →
    t.avg (fun ω => V (f ω t.p).1 ω (f ω t.p).2) ≤ mean (g t) V' + Φ (m + c) t
/-- The value of a test after an ideal step: its mean over the noise, and 0 if the state is not good. -/
def after {α : Type} (V : α → Coins n N → Recs n N → ℝ≥0∞) (r : α × Ideal n N) : ℝ≥0∞ :=
  if r.2.Good then r.2.avg fun ω => V r.1 ω r.2.p else 0
theorem couples_of {α : Type} {c : ℕ} {f : Coins n N → Recs n N → α × Recs n N} {g : Ideal n N → PMF (α × Ideal n N)}
    (h : ∀ t, t.Good → ∃ ke kd : ℕ, (∀ V : α → Coins n N → Recs n N → ℝ≥0∞, (∀ a ω p, V a ω p ≤ 1) →
      t.avg (fun ω => V (f ω t.p).1 ω (f ω t.p).2) ≤ mean (g t) (after V) + (ke * ε + kd * δ)) ∧
      ∀ m, ∀ r ∈ (g t).support, m * r.2.sM + m.choose 2 + 2 * m + 2 * r.2.cM + ke ≤
        (m + c) * t.sM + (m + c).choose 2 + 2 * (m + c) + 2 * t.cM ∧ m + r.2.cT + kd ≤ m + c + t.cT) :
    Couples c f g := fun m t G V V' V1 hV => by
  obtain ⟨ke, kd, h1, h2⟩ := h t G
  refine (h1 V V1).trans ?_
  rw [← mean_add_const, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have : after V r ≤ V' r + Φ m r.2 := by
    unfold after; split_ifs with g; exacts [hV r hr g, zero_le]
  refine (add_le_add this le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  obtain ⟨a, b⟩ := h2 m r hr
  rw [Φ, Φ, add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
  gcongr
theorem Φ_mono {m m' : ℕ} (h : m ≤ m') (t : Ideal n N) : Φ m t ≤ Φ m' t := by
  unfold Φ; gcongr

/-! ## Lenses into the noise -/
def lSeed : Lens (Noise n N) (Fin n × Fin N → Bits 512) :=
  ⟨fun ν => ν.1.1, fun ν g => ((g, ν.1.2), ν.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def lMask : Lens (Noise n N) (MaskIn n N → Mask) :=
  ⟨fun ν => ν.1.2.1, fun ν g => ((ν.1.1, g, ν.1.2.2), ν.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def lGate : Lens (Noise n N) (GateIn N → Bits 512) :=
  ⟨fun ν => ν.1.2.2.1, fun ν g => ((ν.1.1, ν.1.2.1, g, ν.1.2.2.2), ν.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def lPart : Lens (Noise n N) (PartIn N → Bits 256) :=
  ⟨fun ν => ν.1.2.2.2, fun ν g => ((ν.1.1, ν.1.2.1, ν.1.2.2.1, g), ν.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
def lStr (a : Fin n) : Lens (Noise n N) (Fin N → Digits) :=
  ⟨fun ν => ν.2 a, fun ν g => (ν.1, update ν.2 a g), fun _ _ => update_self .., fun ν => by rw [update_eq_self],
    fun ν _ _ => by simp only [update_idem]⟩
/-- One value of a function in the noise. -/
def Lens.at {A ι X : Type} [DecidableEq ι] (L : Lens A (ι → X)) (x : ι) : Lens A X :=
  ⟨fun a => L.get a x, fun a v => L.set a (update (L.get a) x v), fun a v => by rw [L.get_set, update_self],
    fun a => by rw [update_eq_self, L.set_get], fun a v v' => by rw [L.set_set, L.get_set, update_idem]⟩
theorem avg_congr {t t' : Ideal n N} {F F' : Coins n N → ℝ≥0∞} (h : ∀ ν, F (t.plus ν) = F' (t'.plus ν)) :
    t.avg F = t'.avg F' := congrArg (mean _) (funext h)
theorem avg_le_one (t : Ideal n N) {F : Coins n N → ℝ≥0∞} (h : ∀ ω, F ω ≤ 1) : t.avg F ≤ 1 := mean_le_one _ fun _ => h _

/-! ## Along a whole run -/
def cost (N : ℕ) : Call n N → ℕ | .mask _ | .gate _ => 1 | .check .. => N | _ => 0
def winR (φ : Prop → Prop) (A : Prog (Call n N) Call.Reply Prop) (ω : Coins n N) (p : Recs n N) : ℝ≥0∞ :=
  mean (lawWith (real n N).answer A (ω, p)) fun r => ind (φ r.1)
def winI (φ : Prop → Prop) (A : Prog (Call n N) Call.Reply Prop) (t : Ideal n N) : ℝ≥0∞ :=
  mean (lawWith simulate A t) fun r => ind (φ r.1 ∨ Clash r.2.p)
/-- The call makes a clash. -/
def Clashes : Call n N → Recs n N → Prop
  | .send a i d _, p => (p a).Sends i ∧ ∃ b j, b ≠ a ∧ (p b).On j d | _, _ => False
theorem on_stays (x : Call n N) {t : Ideal n N} {r} (hr : r ∈ (simulate x t).support) {a i d} (o : (t.p a).On i d) : (r.2.p a).On i d := by
  have up {b} {y : Record N} (h : (t.p b).On i d → y.On i d) : (update t.p b y a).On i d := by
    by_cases e : a = b
    · subst e; rw [update_self]; exact h o
    · rwa [update_of_ne e]
  cases x with
  | mask | gate => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact o
  | load =>
    rw [simulate] at hr; split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact up id
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact o
  | loaded => cases (PMF.mem_support_pure_iff ..).1 hr; dsimp only; split_ifs; exacts [up id, o]
  | send b j e k =>
    rw [simulate] at hr; split_ifs at hr with c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine up fun ⟨v, h⟩ => ⟨v, ?_⟩
      rw [Record.send]; dsimp only
      rwa [update_of_ne fun q => by rw [q, c.2.2] at h; cases h]
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact o
  | check b j =>
    rw [simulate] at hr
    cases e : Option.filter (fun _ => ((t.p b).sent j).isSome) (t.p b).loaded <;> rw [e] at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact o
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact o
theorem winI_clash (φ) (A : Prog (Call n N) Call.Reply Prop) : ∀ t : Ideal n N, Clash t.p → winI φ A t = 1 := by
  induction A with
  | ret a => exact fun t h => (mean_pure ..).trans (ind_pos (.inr h))
  | draw d k ih => exact fun t h => (mean_bind ..).trans ((mean_congr _ fun b _ => ih b t h).trans (mean_const ..))
  | ask x k ih =>
    refine fun t ⟨a, b, i, j, d, ne, o, o'⟩ => (mean_bind ..).trans ((mean_congr _ fun r hr => ?_).trans (mean_const ..))
    exact ih r.1 r.2 ⟨a, b, i, j, d, ne, on_stays x hr o, on_stays x hr o'⟩
theorem run_le (φ : Prop → Prop) (all : ∀ x : Call n N, ∃ f g, Couples (cost N x) f g ∧ ∀ t : Ideal n N, ¬ Clashes x t.p →
      (∀ ω, f ω t.p = answer ω x t.p) ∧ g t = simulate x t)
    (A : Prog (Call n N) Call.Reply Prop) : ∀ q M t, A.Calls Call.isOracle q → A.Calls Call.isCheck M → t.Good →
      t.avg (fun ω => winR φ A ω t.p) ≤ winI φ A t + Φ (q + N * M) t := by
  induction A with
  | ret a =>
    intro q M t _ _ _; simp only [winR, winI, lawWith, mean_pure, Ideal.avg, mean_const]
    exact (ind_mono .inl).trans le_self_add
  | draw d k ih =>
    intro q M t h1 h2 G
    simp only [winR, winI, lawWith, mean_bind, Ideal.avg]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b q M t (h1 b) (h2 b) G
  | ask x k ih =>
    intro q M t h1 h2 G
    by_cases c : Clashes x t.p
    · refine (avg_le_one t fun _ => mean_le_one _ fun _ => ind_le_one _).trans (le_trans (le_of_eq ?_) le_self_add)
      refine ((mean_bind ..).trans ((mean_congr _ fun r hr => winI_clash φ _ _ ?_).trans (mean_const ..))).symm
      cases x <;> try exact c.elim
      obtain ⟨s, b, j, ne, o⟩ := c
      have o' := on_stays _ hr o
      rw [simulate, if_pos s] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨b, _, j, _, _, ne, o', _, by dsimp only; rw [update_self]; exact update_self ..⟩
    have e : q - x.isOracle.toNat + N * (M - x.isCheck.toNat) + cost N x = q + N * M := by
      have a := h1.1; have b := h2.1
      cases x <;> simp only [Call.isOracle, Call.isCheck, cost, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, add_zero] at a b ⊢
      · omega
      · omega
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' b
        rw [Nat.add_sub_cancel]; ring
    obtain ⟨f, g, hc, same⟩ := all x
    have := hc _ t G (fun r ω p => winR φ (k r) ω p) (fun r => winI φ (k r.1) r.2)
      (fun _ _ _ => mean_le_one _ fun _ => ind_le_one _) fun r _ g => ih r.1 _ _ r.2 (h1.2 _) (h2.2 _) g
    rw [e, (same t c).2] at this
    simp only [(same t c).1] at this
    simpa only [winR, winI, lawWith, mean_bind, real, mean_pure, PMF.pure_bind] using this
end Moulin.Streams
