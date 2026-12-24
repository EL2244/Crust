import Freshet.Dealing.Proof.Trace
import Common.Tools.Law
import Common.Tools.Mean
import Common.Tools.OracleTable
/-! # The lazy game clashes rarely

The lazy game draws an honest dealer's hidden values at their first use (`hid`, each from a point of the base oracle
that nothing else reads), and then writes its own table at a point that holds the drawn value: a lot's commitment at its
opening, a shown spare's `G_draw` at its seed, `G(master, a)` at the master. The flag `clash` marks a write at a point
that a read had already filled. Each such point holds a value drawn uniformly from `q^17` right before the write, so a
read made earlier meets it with chance `1/q^17`: the potential `Ψ` (the flag, plus the own table's read points whose
hidden value is not drawn yet, over `q^17`) does not rise in the mean at a draw and its write, and rises by at most
`1/q^17` at a read. The invariant `Inv` says that the base points of undrawn values are unread. -/
noncomputable section
namespace Freshet.Dealing.Clash
open Common ShortLived Classical Finset Function Freshet.Dealing
open scoped ENNReal

variable {G : Setting}

/-- The game's random oracles, as a host on their table. -/
abbrev RO (G : Setting) := (Env.random (Point.law (G := G))).answer
/-- The table of the base oracles. -/
abbrev BTab (G : Setting) := (Env.random (Point.law (G := G))).σ

/-- A point of the own table whose hidden value is not drawn yet: a lot's commitment, a dealer's `G(master, a)`, a spare's
`G_draw`. -/
def Hidden (st : LState G) : Point G → Prop
  | .commit e _ => st.lots e.1 e.2.1 e.2.2 = none
  | .list κ i _ _ => st.masters κ i = none
  | .draw e _ => st.seeds e.1 e.2.1 e.2.2 = none
  | _ => False
/-- A point that a read filled and whose hidden value is not drawn yet. -/
def Pending (st : LState G) (z : Point G) : Prop := st.own z ≠ none ∧ Hidden st z
/-- The points whose read can be pending: commitments, `G_draw` and `G(master, a)`. -/
def HidPt : Point G → Bool | .commit .. | .draw .. | .list .. => true | _ => false
/-- The size of the space of a hidden value: `q^17`. -/
def qq : ℝ≥0∞ := (Common.q : ℝ≥0∞) ^ 17
/-- **The potential**: the flag, plus the pending points over `q^17`. -/
def Ψ (st : LState G) : ℝ≥0∞ := ind (st.clash = true) + (∑' z, ind (Pending st z)) / qq

/-- **The invariant**: nothing is given ahead, and the base point of each hidden value that is not drawn is unread. -/
structure Inv (st : LState G) (T : BTab G) : Prop where
  pre : ∀ i, st.pre i = none
  lot : ∀ κ i a, st.lots κ i a = none → T (.draw (κ, i, a) 0) = none
  seed : ∀ κ i a, st.seeds κ i a = none → T (.list κ i 0 a) = none
  master : ∀ κ i (h : 0 < G.Λ), st.masters κ i = none → T (.list κ i 1 ⟨0, h⟩) = none

/-- A program of the lazy game that keeps the invariant and raises the potential `Φ` by at most `k` in the mean. -/
structure Good {α : Type} (Φ : LState G → ℝ≥0∞) (p : LM G α) (k : ℝ≥0∞) : Prop where
  bound : ∀ st T, Inv st T → mean (lawWith (RO G) (p.run st) T) (fun r => Φ r.1.2) ≤ Φ st + k
  inv : ∀ st T, Inv st T → ∀ r ∈ (lawWith (RO G) (p.run st) T).support, Inv r.1.2 r.2

theorem Good.mono {α : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {k k' : ℝ≥0∞} (h : Good Φ p k) (hk : k ≤ k') :
    Good Φ p k' :=
  ⟨fun st T hI => (h.bound st T hI).trans (by gcongr), h.inv⟩

theorem good_pure {α : Type} {Φ : LState G → ℝ≥0∞} (a : α) : Good Φ (pure a : LM G α) 0 := by
  refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
  · show mean (lawWith (RO G) (pure (a, st)) T) (fun r => Φ r.1.2) ≤ Φ st + 0
    rw [mean_lawWith_pure]; simp
  · have : r ∈ (lawWith (RO G) (pure (a, st)) T).support := hr
    rw [mem_lawWith_pure] at this; subst this; exact hI

theorem good_bind {α β : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {f : α → LM G β} {k₁ k₂ : ℝ≥0∞}
    (hp : Good Φ p k₁) (hf : ∀ a, Good Φ (f a) k₂) : Good Φ (p >>= f) (k₁ + k₂) := by
  refine ⟨fun st T hI => ?_, fun st T hI r hr => ?_⟩
  · rw [StateT.run_bind, mean_lawWith_seq]
    calc mean (lawWith (RO G) (p.run st) T) (fun r => mean (lawWith (RO G) ((f r.1.1).run r.1.2) r.2) fun r => Φ r.1.2)
        ≤ mean (lawWith (RO G) (p.run st) T) (fun r => Φ r.1.2 + k₂) :=
          mean_mono _ fun r hr => (hf r.1.1).bound r.1.2 r.2 (hp.inv st T hI r hr)
      _ = mean (lawWith (RO G) (p.run st) T) (fun r => Φ r.1.2) + k₂ := mean_add_const _ _ _
      _ ≤ Φ st + k₁ + k₂ := by gcongr; exact hp.bound st T hI
      _ = Φ st + (k₁ + k₂) := add_assoc _ _ _
  · rw [StateT.run_bind, mem_lawWith_seq] at hr
    obtain ⟨r', hr', hr''⟩ := hr
    exact (hf r'.1.1).inv r'.1.2 r'.2 (hp.inv st T hI r' hr') r hr''

theorem good_get {Φ : LState G → ℝ≥0∞} : Good Φ (get : LM G (LState G)) 0 := by
  refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
  · show mean (lawWith (RO G) (pure (st, st)) T) (fun r => Φ r.1.2) ≤ Φ st + 0
    rw [mean_lawWith_pure]; simp
  · have : r ∈ (lawWith (RO G) (pure (st, st)) T).support := hr
    rw [mem_lawWith_pure] at this; subst this; exact hI

theorem good_modify {Φ : LState G → ℝ≥0∞} {f : LState G → LState G} (hΨ : ∀ st, Φ (f st) ≤ Φ st)
    (hInv : ∀ st T, Inv st T → Inv (f st) T) : Good Φ (modify f : LM G Unit) 0 := by
  refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
  · show mean (lawWith (RO G) (pure (PUnit.unit, f st)) T) (fun r => Φ r.1.2) ≤ Φ st + 0
    rw [mean_lawWith_pure]; simpa using hΨ st
  · have : r ∈ (lawWith (RO G) (pure (PUnit.unit, f st)) T).support := hr
    rw [mem_lawWith_pure] at this; subst this; exact hInv st T hI

theorem good_forM {β : Type} {Φ : LState G → ℝ≥0∞} (l : List β) {f : β → LM G PUnit} {k : ℝ≥0∞}
    (h : ∀ b, Good Φ (f b) k) : Good Φ (l.forM f) (l.length * k) := by
  induction l with
  | nil => simpa using good_pure (G := G) (Φ := Φ) PUnit.unit
  | cons b l ih =>
    simp only [List.forM_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (good_bind (h b) fun _ => ih).mono (by rw [add_comm])

/-! ## Reads of the base oracles away from the hidden points -/
/-- A point of the base oracles that holds no hidden value: neither `G_draw` nor `G(master, a)`. -/
def Far : Point G → Bool | .draw .. | .list .. => false | _ => true

theorem inv_answer {st : LState G} {T : BTab G} (hI : Inv st T) {z : Point G} (hz : Far z = true)
    {r : z.Ans × BTab G} (hr : r ∈ (RO G z T).support) : Inv st r.2 := by
  have hT : r.2 = T ∨ r.2 = update T z (some r.1) := by
    simp only [RO, Env.random] at hr
    split at hr
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; left; rw [hr]
    · simp only [PMF.support_map, Set.mem_image] at hr; obtain ⟨v, _, rfl⟩ := hr; right; rfl
  rcases hT with h | h
  · rw [h]; exact hI
  · rw [h]
    refine ⟨hI.pre, fun κ i a hl => ?_, fun κ i a hl => ?_, fun κ i h0 hl => ?_⟩
    · have hne : (Point.draw (κ, i, a) 0 : Point G) ≠ z := by intro e; subst e; simp [Far] at hz
      simp [update, hne, hI.lot κ i a hl]
    · have hne : (Point.list κ i 0 a : Point G) ≠ z := by intro e; subst e; simp [Far] at hz
      simp [update, hne, hI.seed κ i a hl]
    · have hne : (Point.list κ i 1 ⟨0, h0⟩ : Point G) ≠ z := by intro e; subst e; simp [Far] at hz
      simp [update, hne, hI.master κ i h0 hl]

/-- A program of the base oracles that reads no hidden point keeps the invariant of a fixed state. -/
theorem inv_prog {α : Type} {st : LState G} {m : O G α} (hm : Law.Calls (fun z => !Far z) m 0) {T : BTab G}
    (hI : Inv st T) : ∀ r ∈ (lawWith (RO G) m T).support, Inv st r.2 := by
  induction m generalizing T with
  | ret a =>
    intro r hr
    simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hI
  | draw p k ih => intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, hb, hr⟩ := hr
                   exact ih b (hm b hb) hI r hr
  | ask x k ih =>
    intro r hr
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    have hfar : Far x = true := by
      have := hm.1; cases h : Far x <;> simp_all
    have hx := hm.2 y.1
    simp only [hfar, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at hx
    exact ih y.1 hx (inv_answer hI hfar hy) r hr

theorem good_lift {α : Type} {Φ : LState G → ℝ≥0∞} {m : O G α} (hm : Law.Calls (fun z => !Far z) m 0) :
    Good Φ (StateT.lift m : LM G α) 0 := by
  refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
  · show mean (lawWith (RO G) ((fun a => (a, st)) <$> m) T) (fun r => Φ r.1.2) ≤ Φ st + 0
    rw [mean_lawWith_map]; simp
  · have : r ∈ (lawWith (RO G) ((fun a => (a, st)) <$> m) T).support := hr
    rw [mem_lawWith_map] at this
    obtain ⟨r', hr', rfl⟩ := this
    exact inv_prog hm hI r' hr'

/-! ## Reads of the own table -/
theorem hidden_own (st : LState G) (o : (z : Point G) → Option z.Ans) (z : Point G) :
    Hidden { st with own := o } z = Hidden st z := by
  cases z <;> rfl

theorem hidden_own_late (st : LState G) (o : (z : Point G) → Option z.Ans) (b : Bool) (z : Point G) :
    Hidden { st with own := o, lateHit := b } z = Hidden st z := by
  cases z <;> rfl

/-- A new point in the own table raises the pending count by at most one, and by none if it holds no hidden value. -/
theorem psi_update_own (st : LState G) (z : Point G) (v : z.Ans) (b : Bool) :
    Ψ { st with own := update st.own z (some v), lateHit := b } ≤ Ψ st + (if HidPt z then 1 / qq else 0) := by
  unfold Ψ
  have hle : ∀ z', ind (Pending { st with own := update st.own z (some v), lateHit := b } z') ≤
      ind (Pending st z') + (if z' = z ∧ HidPt z = true then 1 else 0) := by
    intro z'
    by_cases hz : z' = z
    · subst hz
      by_cases hh : HidPt z' = true
      · simp only [hh, and_self, if_true]; exact (ind_le_one _).trans le_add_self
      · have : ¬ Hidden st z' := by
          intro hd; apply hh; cases z' <;> simp_all [Hidden, HidPt]
        simp [Pending, hidden_own_late, this]
    · have : ¬ (z' = z ∧ HidPt z = true) := fun h => hz h.1
      simp only [this, if_false, add_zero]
      unfold Pending
      rw [hidden_own_late]
      simp [update, hz]
  have hsum : (∑' z', ind (Pending { st with own := update st.own z (some v), lateHit := b } z')) ≤
      (∑' z', ind (Pending st z')) + (if HidPt z then 1 else 0) := by
    calc (∑' z', ind (Pending { st with own := update st.own z (some v), lateHit := b } z'))
        ≤ ∑' z', (ind (Pending st z') + (if z' = z ∧ HidPt z = true then 1 else 0)) := ENNReal.tsum_le_tsum hle
      _ = (∑' z', ind (Pending st z')) + ∑' z', (if z' = z ∧ HidPt z = true then (1 : ℝ≥0∞) else 0) := ENNReal.tsum_add
      _ = (∑' z', ind (Pending st z')) + (if HidPt z then 1 else 0) := by
          congr 1
          by_cases hh : HidPt z = true
          · simp only [hh, and_true]; rw [tsum_ite_eq]; simp
          · simp [hh]
  have hdiv : ((∑' z', ind (Pending st z')) + (if HidPt z then 1 else 0)) / qq =
      (∑' z', ind (Pending st z')) / qq + (if HidPt z then 1 / qq else 0) := by
    rw [ENNReal.add_div]; split_ifs <;> simp
  calc ind ({ st with own := update st.own z (some v), lateHit := b }.clash = true) +
        (∑' z', ind (Pending { st with own := update st.own z (some v), lateHit := b } z')) / qq
      ≤ ind (st.clash = true) + ((∑' z', ind (Pending st z')) + (if HidPt z then 1 else 0)) / qq := by gcongr
    _ = _ := by rw [hdiv, add_assoc]

/-- The own points: none is far from the hidden points but those of `tab` and honest roots. -/
theorem far_of_not_own {z : Point G} (h : ¬ z.Own) : Far z = true := by
  cases z <;> simp_all [Point.Own, Far]

/-- **A read** keeps the invariant and raises the potential by at most `1/q^17` at a point that can hold a hidden value. -/
theorem good_lRead (z : Point G) : Good Ψ (lRead z) (if HidPt z then 1 / qq else 0) := by
  refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
  · show mean (lawWith (RO G) (lRead z st) T) (fun r => Ψ r.1.2) ≤ Ψ st + _
    unfold lRead
    by_cases hz : z.Own
    · rw [if_pos hz]
      rcases h : st.own z with _ | v
      · simp only [h]
        rw [mean_lawWith_sample_seq]
        refine mean_le _ fun v _ => ?_
        rw [mean_lawWith_pure]
        exact psi_update_own st z v _
      · simp only [h]
        rw [mean_lawWith_pure]; exact le_self_add
    · rw [if_neg hz, mean_lawWith_map]
      simp only [mean_const]; exact le_self_add
  · have hr' : r ∈ (lawWith (RO G) (lRead z st) T).support := hr
    unfold lRead at hr'
    split_ifs at hr' with hz
    · rcases h : st.own z with _ | v
      · simp only [h, lawWith_sample_seq, PMF.mem_support_bind_iff, lawWith_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hr'
        obtain ⟨v, _, rfl⟩ := hr'
        exact ⟨hI.pre, hI.lot, hI.seed, hI.master⟩
      · simp only [h, lawWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; exact hI
    · rw [mem_lawWith_map] at hr'
      obtain ⟨r', hr'', rfl⟩ := hr'
      have := inv_prog (st := st) (m := read z) ?_ hI r' hr''
      · exact this
      · refine ⟨?_, fun _ => trivial⟩
        simp [far_of_not_own hz]

/-! ## A draw and its write -/
/-- A program kept to one start state: it keeps the invariant and raises the potential by at most `k` from there. -/
def GoodFrom {α : Type} (Φ : LState G → ℝ≥0∞) (st : LState G) (p : LM G α) (k : ℝ≥0∞) : Prop :=
  ∀ T, Inv st T → mean (lawWith (RO G) (p.run st) T) (fun r => Φ r.1.2) ≤ Φ st + k ∧
    ∀ r ∈ (lawWith (RO G) (p.run st) T).support, Inv r.1.2 r.2

theorem good_of_from {α : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {k : ℝ≥0∞} (h : ∀ st, GoodFrom Φ st p k) :
    Good Φ p k :=
  ⟨fun st T hI => (h st T hI).1, fun st T hI => (h st T hI).2⟩

theorem from_get_bind {α : Type} {Φ : LState G → ℝ≥0∞} {st : LState G} {f : LState G → LM G α} {k : ℝ≥0∞}
    (h : GoodFrom Φ st (f st) k) : GoodFrom Φ st (get >>= f) k := by
  intro T hI
  have e : (get >>= f).run st = (f st).run st := by simp [StateT.run_bind, StateT.run_get]
  rw [e]; exact h T hI

theorem from_of_good {α : Type} {Φ : LState G → ℝ≥0∞} {st : LState G} {p : LM G α} {k : ℝ≥0∞} (h : Good Φ p k) :
    GoodFrom Φ st p k :=
  fun T hI => ⟨h.bound st T hI, h.inv st T hI⟩

/-- The size of the space of openings, seeds and masters. -/
theorem card_op : (Fintype.card Op : ℝ≥0∞) = qq := by
  simp [qq, Op, RangeKeys.Op, Fintype.card_fun, ZMod.card]

/-- A commitment point at label `e`. -/
def IsCommitAt (e : Label G) : Point G → Prop | .commit e' _ => e' = e | _ => False

/-- Split a sum of indicators by a second property. -/
theorem tsum_ind_split {β : Type} (P Q : β → Prop) :
    (∑' z, ind (P z)) = (∑' z, ind (P z ∧ ¬ Q z)) + ∑' z, ind (P z ∧ Q z) := by
  rw [← ENNReal.tsum_add]
  congr 1; funext z
  by_cases hq : Q z <;> by_cases hp : P z <;> simp [ind, hp, hq]

/-- The pending commitment points at `e` are the read openings there, when the lot is not drawn. -/
theorem tsum_commit (st : LState G) (e : Label G) (h : st.lots e.1 e.2.1 e.2.2 = none) :
    (∑' z, ind (Pending st z ∧ IsCommitAt e z)) = ∑ op : Op, ind (st.own (.commit e op) ≠ none) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional Op) (fun op : Op => ind (st.own (.commit e op) ≠ none))]
  have hinj : Function.Injective (fun op : Op => (Point.commit e op : Point G)) := by
    intro x y hxy; cases hxy; rfl
  rw [← hinj.tsum_eq]
  · congr 1; funext op
    simp [Pending, IsCommitAt, Hidden, h]
  · intro z hz
    rw [Function.mem_support] at hz
    cases z with
    | commit e' op =>
      have : IsCommitAt e (.commit e' op) := by
        by_contra hc; exact hz (by simp [ind, hc])
      simp only [IsCommitAt] at this; subst this; exact ⟨op, rfl⟩
    | _ => exact absurd (by simp [ind, IsCommitAt]) hz

/-- The mean over a uniform value whose last part is an opening, of that opening's being among some. -/
theorem mean_unif_read {β : Type} [Fintype β] [Nonempty β] (P : Op → Prop) :
    mean (unif (β × Op)) (fun y => ind (P y.2)) = (∑ op : Op, ind (P op)) / qq := by
  rw [mean_unif_prod]
  simp only [mean_const]
  rw [mean_unif, card_op]

/-- The state after a lot's draw and its write. -/
def afterLot (st : LState G) (e : Label G) (y : G.Bits × Op) (w : Dig × RangeKeys.Cover G.toSetting) : LState G :=
  { st with lots := update st.lots e.1 (update (st.lots e.1) e.2.1 (update (st.lots e.1 e.2.1) e.2.2 (some y))),
            own := update st.own (.commit e y.2) (some w),
            clash := st.clash || (st.own (.commit e y.2)).isSome }

theorem pending_afterLot (st : LState G) (e : Label G) (y : G.Bits × Op) (w) (z : Point G) :
    Pending (afterLot st e y w) z ↔ Pending st z ∧ ¬ IsCommitAt e z := by
  obtain ⟨κ, i, a⟩ := e
  cases z with
  | commit e' op =>
    obtain ⟨κ', i', a'⟩ := e'
    by_cases he : (κ', i', a') = (κ, i, a)
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
      simp [afterLot, Pending, Hidden, IsCommitAt, update]
    · have hz : (Point.commit (κ', i', a') op : Point G) ≠ .commit (κ, i, a) y.2 := by
        intro h; cases h; exact he rfl
      have hlots : (update st.lots κ (update (st.lots κ) i (update (st.lots κ i) a (some y)))) κ' i' a' =
          st.lots κ' i' a' := by
        by_cases hκ : κ' = κ
        · subst hκ; by_cases hi : i' = i
          · subst hi; have ha : a' ≠ a := fun ha => he (by rw [ha]); simp [update, ha]
          · simp [update, hi]
        · simp [update, hκ]
      simp only [afterLot, Pending, Hidden, IsCommitAt, he, not_false_eq_true, and_true]
      rw [hlots]; simp [update, hz]
  | _ => simp [afterLot, Pending, Hidden, IsCommitAt, update]

theorem psi_afterLot_mean (st : LState G) (e : Label G) (h : st.lots e.1 e.2.1 e.2.2 = none)
    (w : G.Bits × Op → Dig × RangeKeys.Cover G.toSetting) :
    mean (unif (G.Bits × Op)) (fun y => Ψ (afterLot st e y (w y))) ≤ Ψ st := by
  have hsplit := tsum_ind_split (Pending st) (IsCommitAt e)
  rw [tsum_commit st e h] at hsplit
  have hrest : ∀ y, (∑' z, ind (Pending (afterLot st e y (w y)) z)) = ∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z) := by
    intro y; congr 1; funext z; rw [pending_afterLot]
  simp only [Ψ, hrest]
  rw [mean_add_const]
  have hc : mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true)) ≤
      ind (st.clash = true) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq := by
    calc mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true))
        ≤ mean (unif (G.Bits × Op)) (fun y => ind (st.clash = true) + ind (st.own (.commit e y.2) ≠ none)) := by
          refine mean_mono _ fun y _ => ?_
          have : (afterLot st e y (w y)).clash = true ↔ st.clash = true ∨ st.own (.commit e y.2) ≠ none := by
            simp [afterLot, Option.isSome_iff_ne_none]
          rw [this]; exact ind_or_le _ _
      _ = ind (st.clash = true) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq := by
          rw [mean_add, mean_const, mean_unif_read (β := G.Bits) (fun op => st.own (.commit e op) ≠ none)]
  calc mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true)) +
        (∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z)) / qq
      ≤ ind (st.clash = true) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq +
        (∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z)) / qq := by gcongr
    _ = ind (st.clash = true) + (∑' z, ind (Pending st z)) / qq := by
        rw [hsplit, ENNReal.add_div, add_assoc, add_comm ((∑ op : Op, _) / qq)]

theorem lawWith_read_fresh {β : Type} {z : Point G} {T : BTab G} (hz : T z = none) (f : z.Ans → O G β) :
    lawWith (RO G) (read z >>= f) T = (Point.law z).bind fun v => lawWith (RO G) (f v) (update T z (some v)) := by
  show lawWith (RO G) (Prog.ask z fun v => (Prog.ret v).bind f) T = _
  simp only [lawWith, RO, Env.random, hz, PMF.bind_map]
  rfl

/-- **A lot's draw and its write** keep the invariant and do not raise the potential in the mean. -/
theorem good_ensureLot (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Good Ψ (ensureLot κ A i a) 0 := by
  refine good_of_from fun st => from_get_bind ?_
  split
  · rename_i snt hs hl
    intro T hI
    have hpre := hI.pre (.lot κ i a)
    have hT := hI.lot κ i a hl
    have eh : (hid (G := G) (.lot κ i a)).run st = (fun y => (y, st)) <$> read (Point.draw (κ, i, a) 0) := by
      simp [hid, hidRead, StateT.run, hpre]
    simp only [StateT.run_bind, eh, lWrite, StateT.run_modify, map_eq_bind_pure_comp, bind_assoc, Function.comp,
      pure_bind]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [mean_lawWith_seq, lawWith_read_fresh hT, mean_bind, add_zero]
      refine le_trans (le_of_eq ?_) (psi_afterLot_mean st (κ, i, a) hl
        (fun y => (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1))))
      congr 1; funext y
      simp only [Function.comp]
      erw [mean_lawWith_pure, mean_lawWith_pure]; rfl
    · rw [mem_lawWith_seq] at hr
      obtain ⟨r', hr', hr⟩ := hr
      rw [lawWith_read_fresh hT, PMF.mem_support_bind_iff] at hr'
      obtain ⟨y, _, hr'⟩ := hr'
      simp only [Function.comp] at hr'
      erw [mem_lawWith_pure] at hr'
      subst hr'
      erw [mem_lawWith_pure] at hr
      subst hr
      refine ⟨hI.pre, fun κ' i' a' h' => ?_, fun κ' i' a' h' => ?_, fun κ' i' h0 h' => ?_⟩
      · by_cases he : (κ', i', a') = (κ, i, a)
        · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
          simp [update] at h'
        · have hne : (Point.draw (κ', i', a') 0 : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h; exact he rfl
          have hl' : st.lots κ' i' a' = none := by
            by_cases hκ : κ' = κ
            · subst hκ; by_cases hi : i' = i
              · subst hi; have ha : a' ≠ a := fun ha => he (by rw [ha]); simpa [update, ha] using h'
              · simpa [update, hi] using h'
            · simpa [update, hκ] using h'
          simp [update, hne, hI.lot κ' i' a' hl']
      · have hne : (Point.list κ' i' 0 a' : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.seed κ' i' a' (by simpa using h')]
      · have hne : (Point.list κ' i' 1 ⟨0, h0⟩ : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.master κ' i' h0 (by simpa using h')]
  · exact from_of_good (good_pure _)

/-! ## A spare's seed and its write -/
/-- A `G_draw` point at label `e`. -/
def IsDrawAt (e : Label G) : Point G → Prop | .draw e' _ => e' = e | _ => False

theorem tsum_draw (st : LState G) (e : Label G) (h : st.seeds e.1 e.2.1 e.2.2 = none) :
    (∑' z, ind (Pending st z ∧ IsDrawAt e z)) = ∑ σ : Op, ind (st.own (.draw e σ) ≠ none) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional Op) (fun σ : Op => ind (st.own (.draw e σ) ≠ none))]
  have hinj : Function.Injective (fun σ : Op => (Point.draw e σ : Point G)) := by
    intro x y hxy; cases hxy; rfl
  rw [← hinj.tsum_eq]
  · congr 1; funext σ
    simp [Pending, IsDrawAt, Hidden, h]
  · intro z hz
    rw [Function.mem_support] at hz
    cases z with
    | draw e' σ =>
      have : IsDrawAt e (.draw e' σ) := by
        by_contra hc; exact hz (by simp [ind, hc])
      simp only [IsDrawAt] at this; subst this; exact ⟨σ, rfl⟩
    | _ => exact absurd (by simp [ind, IsDrawAt]) hz

/-- The state after a seed's draw and its write. -/
def afterSeed (st : LState G) (e : Label G) (σ : Op) (y : G.Bits × Op) : LState G :=
  { st with seeds := update st.seeds e.1 (update (st.seeds e.1) e.2.1 (update (st.seeds e.1 e.2.1) e.2.2 (some σ))),
            own := update st.own (.draw e σ) (some y),
            clash := st.clash || (st.own (.draw e σ)).isSome }

theorem pending_afterSeed (st : LState G) (e : Label G) (σ : Op) (y : G.Bits × Op) (z : Point G) :
    Pending (afterSeed st e σ y) z ↔ Pending st z ∧ ¬ IsDrawAt e z := by
  obtain ⟨κ, i, a⟩ := e
  cases z with
  | draw e' σ' =>
    obtain ⟨κ', i', a'⟩ := e'
    by_cases he : (κ', i', a') = (κ, i, a)
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
      simp [afterSeed, Pending, Hidden, IsDrawAt, update]
    · have hz : (Point.draw (κ', i', a') σ' : Point G) ≠ .draw (κ, i, a) σ := by
        intro h; cases h; exact he rfl
      have hseeds : (update st.seeds κ (update (st.seeds κ) i (update (st.seeds κ i) a (some σ)))) κ' i' a' =
          st.seeds κ' i' a' := by
        by_cases hκ : κ' = κ
        · subst hκ; by_cases hi : i' = i
          · subst hi; have ha : a' ≠ a := fun ha => he (by rw [ha]); simp [update, ha]
          · simp [update, hi]
        · simp [update, hκ]
      simp only [afterSeed, Pending, Hidden, IsDrawAt, he, not_false_eq_true, and_true]
      rw [hseeds]; simp [update, hz]
  | _ => simp [afterSeed, Pending, Hidden, IsDrawAt, update]

theorem psi_afterSeed_mean (st : LState G) (e : Label G) (h : st.seeds e.1 e.2.1 e.2.2 = none) (y : G.Bits × Op) :
    mean (unif Op) (fun σ => Ψ (afterSeed st e σ y)) ≤ Ψ st := by
  have hsplit := tsum_ind_split (Pending st) (IsDrawAt e)
  rw [tsum_draw st e h] at hsplit
  have hrest : ∀ σ, (∑' z, ind (Pending (afterSeed st e σ y) z)) = ∑' z, ind (Pending st z ∧ ¬ IsDrawAt e z) := by
    intro σ; congr 1; funext z; rw [pending_afterSeed]
  simp only [Ψ, hrest]
  rw [mean_add_const]
  have hc : mean (unif Op) (fun σ => ind ((afterSeed st e σ y).clash = true)) ≤
      ind (st.clash = true) + (∑ σ : Op, ind (st.own (.draw e σ) ≠ none)) / qq := by
    calc mean (unif Op) (fun σ => ind ((afterSeed st e σ y).clash = true))
        ≤ mean (unif Op) (fun σ => ind (st.clash = true) + ind (st.own (.draw e σ) ≠ none)) := by
          refine mean_mono _ fun σ _ => ?_
          have : (afterSeed st e σ y).clash = true ↔ st.clash = true ∨ st.own (.draw e σ) ≠ none := by
            simp [afterSeed, Option.isSome_iff_ne_none]
          rw [this]; exact ind_or_le _ _
      _ = ind (st.clash = true) + (∑ σ : Op, ind (st.own (.draw e σ) ≠ none)) / qq := by
          rw [mean_add, mean_const, mean_unif, card_op]
  calc mean (unif Op) (fun σ => ind ((afterSeed st e σ y).clash = true)) +
        (∑' z, ind (Pending st z ∧ ¬ IsDrawAt e z)) / qq
      ≤ ind (st.clash = true) + (∑ σ : Op, ind (st.own (.draw e σ) ≠ none)) / qq +
        (∑' z, ind (Pending st z ∧ ¬ IsDrawAt e z)) / qq := by gcongr
    _ = ind (st.clash = true) + (∑' z, ind (Pending st z)) / qq := by
        rw [hsplit, ENNReal.add_div, add_assoc, add_comm ((∑ σ : Op, _) / qq)]

/-- **A spare's lot, seed and writes** keep the invariant and do not raise the potential in the mean. -/
theorem good_showSpare (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : Good Ψ (showSpare κ a i b acc) 0 := by
  unfold showSpare
  refine (good_bind (k₂ := 0) (good_ensureLot κ a.2 i b) fun _ => good_of_from fun st => from_get_bind ?_).mono (by simp)
  split
  · rename_i y hl
    split
    · rename_i σ0 hσ
      exact from_of_good ((good_bind (good_pure σ0) fun _ => good_pure _).mono (by simp))
    · rename_i hσ
      intro T hI
      have hpre := hI.pre (.seed κ i b)
      have hT := hI.seed κ i b hσ
      have eh : (hid (G := G) (.seed κ i b)).run st = (fun σ => (σ, st)) <$> read (Point.list κ i 0 b) := by
        simp [hid, hidRead, StateT.run, hpre]
      simp only [StateT.run_bind, eh, lWrite, StateT.run_modify, map_eq_bind_pure_comp, StateT.run_pure]
      refine ⟨?_, fun r hr => ?_⟩
      · rw [mean_lawWith_seq, lawWith_read_fresh hT, mean_bind, add_zero]
        refine le_trans (le_of_eq ?_) (psi_afterSeed_mean st (κ, i, b) hσ y)
        congr 1; funext σ
        simp only [Function.comp]
        erw [mean_lawWith_pure, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_seq, mean_lawWith_pure,
          mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_pure]; rfl
      · rw [mem_lawWith_seq] at hr
        obtain ⟨r', hr', hr⟩ := hr
        rw [lawWith_read_fresh hT, PMF.mem_support_bind_iff] at hr'
        obtain ⟨σ, _, hr'⟩ := hr'
        simp only [Function.comp] at hr'
        erw [mem_lawWith_pure] at hr'
        subst hr'
        erw [mem_lawWith_seq] at hr
        obtain ⟨r2, hr2, hr⟩ := hr
        erw [mem_lawWith_pure] at hr2; subst hr2
        erw [mem_lawWith_seq] at hr
        obtain ⟨r3, hr3, hr⟩ := hr
        erw [mem_lawWith_pure] at hr3; subst hr3
        erw [mem_lawWith_seq] at hr
        obtain ⟨r4, hr4, hr⟩ := hr
        erw [mem_lawWith_pure] at hr4; subst hr4
        erw [mem_lawWith_pure] at hr; subst hr
        refine ⟨hI.pre, fun κ' i' a' h' => ?_, fun κ' i' a' h' => ?_, fun κ' i' h0 h' => ?_⟩
        · have hne : (Point.draw (κ', i', a') 0 : Point G) ≠ .list κ i 0 b := by intro h; cases h
          simp [update, hne, hI.lot κ' i' a' (by simpa using h')]
        · by_cases he : (κ', i', a') = (κ, i, b)
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
            simp [update] at h'
          · have hne : (Point.list κ' i' 0 a' : Point G) ≠ .list κ i 0 b := by
              intro h; cases h; exact he rfl
            have hs' : st.seeds κ' i' a' = none := by
              by_cases hκ : κ' = κ
              · subst hκ; by_cases hi : i' = i
                · subst hi; have ha : a' ≠ b := fun ha => he (by rw [ha]); simpa [update, ha] using h'
                · simpa [update, hi] using h'
              · simpa [update, hκ] using h'
            simp [update, hne, hI.seed κ' i' a' hs']
        · have hne : (Point.list κ' i' 1 ⟨0, h0⟩ : Point G) ≠ .list κ i 0 b := by
            intro h; injection h with _ _ h3 _
            have := congrFun h3 0; simp at this
          simp [update, hne, hI.master κ' i' h0 (by simpa using h')]
  · exact from_of_good (good_pure _)

/-! ## Potentials with a frozen part, and steps between two potentials -/
/-- The flag or a frozen property `X`, plus the pending points over `q^17`. -/
def PsiX (X : LState G → Prop) (st : LState G) : ℝ≥0∞ := ind (st.clash = true ∨ X st) + (∑' z, ind (Pending st z)) / qq

theorem psi_eq_psiX (st : LState G) : Ψ st = PsiX (fun _ => False) st := by simp [Ψ, PsiX]

/-- A step from one potential to another, from states that meet `P` to states that meet `Q`, keeping the invariant. -/
structure Step {α : Type} (P Q : LState G → Prop) (Φin Φout : LState G → ℝ≥0∞) (p : LM G α) : Prop where
  bound : ∀ st T, Inv st T → P st → mean (lawWith (RO G) (p.run st) T) (fun r => Φout r.1.2) ≤ Φin st
  inv : ∀ st T, Inv st T → P st → ∀ r ∈ (lawWith (RO G) (p.run st) T).support, Inv r.1.2 r.2 ∧ Q r.1.2

theorem step_bind {α β : Type} {P Q R : LState G → Prop} {Φ₁ Φ₂ Φ₃ : LState G → ℝ≥0∞} {p : LM G α} {f : α → LM G β}
    (hp : Step P Q Φ₁ Φ₂ p) (hf : ∀ a, Step Q R Φ₂ Φ₃ (f a)) : Step P R Φ₁ Φ₃ (p >>= f) := by
  refine ⟨fun st T hI hP => ?_, fun st T hI hP r hr => ?_⟩
  · rw [StateT.run_bind, mean_lawWith_seq]
    calc mean (lawWith (RO G) (p.run st) T) (fun r => mean (lawWith (RO G) ((f r.1.1).run r.1.2) r.2) fun r => Φ₃ r.1.2)
        ≤ mean (lawWith (RO G) (p.run st) T) (fun r => Φ₂ r.1.2) :=
          mean_mono _ fun r hr => (hf r.1.1).bound r.1.2 r.2 (hp.inv st T hI hP r hr).1 (hp.inv st T hI hP r hr).2
      _ ≤ Φ₁ st := hp.bound st T hI hP
  · rw [StateT.run_bind, mem_lawWith_seq] at hr
    obtain ⟨r', hr', hr''⟩ := hr
    exact (hf r'.1.1).inv r'.1.2 r'.2 (hp.inv st T hI hP r' hr').1 (hp.inv st T hI hP r' hr').2 r hr''

theorem step_pure {α : Type} {P Q : LState G → Prop} {Φin Φout : LState G → ℝ≥0∞}
    (h : ∀ st, P st → Q st ∧ Φout st ≤ Φin st) (a : α) : Step P Q Φin Φout (pure a : LM G α) := by
  refine ⟨fun st T _ hP => ?_, fun st T hI hP r hr => ?_⟩
  · show mean (lawWith (RO G) (pure (a, st)) T) (fun r => Φout r.1.2) ≤ Φin st
    rw [mean_lawWith_pure]; exact (h st hP).2
  · have : r ∈ (lawWith (RO G) (pure (a, st)) T).support := hr
    rw [mem_lawWith_pure] at this; subst this; exact ⟨hI, (h st hP).1⟩

/-- Steps that depend on the start state. -/
theorem step_get_bind {α : Type} {P Q : LState G → Prop} {Φin Φout : LState G → ℝ≥0∞} {f : LState G → LM G α}
    (h : ∀ st₀, Step (fun st => P st ∧ st = st₀) Q Φin Φout (f st₀)) : Step P Q Φin Φout (get >>= f) := by
  refine ⟨fun st T hI hP => ?_, fun st T hI hP r hr => ?_⟩
  · have e : (get >>= f).run st = (f st).run st := by simp [StateT.run_bind, StateT.run_get]
    rw [e]; exact (h st).bound st T hI ⟨hP, rfl⟩
  · have e : (get >>= f).run st = (f st).run st := by simp [StateT.run_bind, StateT.run_get]
    rw [e] at hr
    exact (h st).inv st T hI ⟨hP, rfl⟩ r hr

/-- A list point at dealer `i` of session `κ`. -/
def IsListAt (κ : Fin G.U) (i : Party G) : Point G → Prop | .list κ' i' _ _ => κ' = κ ∧ i' = i | _ => False

theorem psiX_afterLot_mean (X : LState G → Prop) (st : LState G) (e : Label G) (h : st.lots e.1 e.2.1 e.2.2 = none)
    (w : G.Bits × Op → Dig × RangeKeys.Cover G.toSetting) (hX : ∀ y, X (afterLot st e y (w y)) ↔ X st) :
    mean (unif (G.Bits × Op)) (fun y => PsiX X (afterLot st e y (w y))) ≤ PsiX X st := by
  have hsplit := tsum_ind_split (Pending st) (IsCommitAt e)
  rw [tsum_commit st e h] at hsplit
  have hrest : ∀ y, (∑' z, ind (Pending (afterLot st e y (w y)) z)) = ∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z) := by
    intro y; congr 1; funext z; rw [pending_afterLot]
  simp only [PsiX, hrest]
  rw [mean_add_const]
  have hc : mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true ∨ X (afterLot st e y (w y)))) ≤
      ind (st.clash = true ∨ X st) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq := by
    calc mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true ∨ X (afterLot st e y (w y))))
        ≤ mean (unif (G.Bits × Op)) (fun y => ind (st.clash = true ∨ X st) + ind (st.own (.commit e y.2) ≠ none)) := by
          refine mean_mono _ fun y _ => ?_
          have : ((afterLot st e y (w y)).clash = true ∨ X (afterLot st e y (w y))) ↔
              ((st.clash = true ∨ X st) ∨ st.own (.commit e y.2) ≠ none) := by
            rw [hX y]; simp only [afterLot, Bool.or_eq_true, Option.isSome_iff_ne_none]; tauto
          rw [this]; exact ind_or_le _ _
      _ = ind (st.clash = true ∨ X st) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq := by
          rw [mean_add, mean_const, mean_unif_read (β := G.Bits) (fun op => st.own (.commit e op) ≠ none)]
  calc mean (unif (G.Bits × Op)) (fun y => ind ((afterLot st e y (w y)).clash = true ∨ X (afterLot st e y (w y)))) +
        (∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z)) / qq
      ≤ ind (st.clash = true ∨ X st) + (∑ op : Op, ind (st.own (.commit e op) ≠ none)) / qq +
        (∑' z, ind (Pending st z ∧ ¬ IsCommitAt e z)) / qq := by gcongr
    _ = ind (st.clash = true ∨ X st) + (∑' z, ind (Pending st z)) / qq := by
        rw [hsplit, ENNReal.add_div, add_assoc, add_comm ((∑ op : Op, _) / qq)]

/-- **A lot's draw and its write**, as a step of a potential with a frozen part that the draw leaves alone, on states
that meet a property that it keeps. -/
theorem step_ensureLot (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) (P : LState G → Prop) (X : LState G → Prop)
    (hP : ∀ st e y w, P st → P (afterLot st e y w)) (hX : ∀ st e y w, X (afterLot st e y w) ↔ X st) :
    Step P P (PsiX X) (PsiX X) (ensureLot κ A i a) := by
  refine step_get_bind fun st₀ => ?_
  refine ⟨fun st T hI hst => ?_, fun st T hI hst r hr => ?_⟩ <;> obtain ⟨hPst, rfl⟩ := hst
  · split
    · rename_i snt hs hl
      have hpre := hI.pre (.lot κ i a)
      have hT := hI.lot κ i a hl
      have eh : (hid (G := G) (.lot κ i a)).run st = (fun y => (y, st)) <$> read (Point.draw (κ, i, a) 0) := by
        simp [hid, hidRead, StateT.run, hpre]
      simp only [StateT.run_bind, eh, lWrite, StateT.run_modify, map_eq_bind_pure_comp]
      rw [mean_lawWith_seq, lawWith_read_fresh hT, mean_bind]
      refine le_trans (le_of_eq ?_) (psiX_afterLot_mean X st (κ, i, a) hl
        (fun y => (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1)))
        (fun y => hX st _ y _))
      congr 1; funext y
      simp only [Function.comp]
      erw [mean_lawWith_pure, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_pure]; rfl
    · show mean (lawWith (RO G) (pure (PUnit.unit, st)) T) (fun r => PsiX X r.1.2) ≤ PsiX X st
      rw [mean_lawWith_pure]
  · split at hr
    · rename_i snt hs hl
      have hpre := hI.pre (.lot κ i a)
      have hT := hI.lot κ i a hl
      have eh : (hid (G := G) (.lot κ i a)).run st = (fun y => (y, st)) <$> read (Point.draw (κ, i, a) 0) := by
        simp [hid, hidRead, StateT.run, hpre]
      simp only [StateT.run_bind, eh, lWrite, StateT.run_modify, map_eq_bind_pure_comp] at hr
      rw [mem_lawWith_seq] at hr
      obtain ⟨r', hr', hr⟩ := hr
      rw [lawWith_read_fresh hT, PMF.mem_support_bind_iff] at hr'
      obtain ⟨y, _, hr'⟩ := hr'
      simp only [Function.comp] at hr'
      erw [mem_lawWith_pure] at hr'
      subst hr'
      erw [mem_lawWith_seq] at hr
      obtain ⟨r2, hr2, hr⟩ := hr
      erw [mem_lawWith_pure] at hr2; subst hr2
      erw [mem_lawWith_pure] at hr; subst hr
      refine ⟨⟨hI.pre, fun κ' i' a' h' => ?_, fun κ' i' a' h' => ?_, fun κ' i' h0 h' => ?_⟩,
        hP st (κ, i, a) y (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1)) hPst⟩
      · by_cases he : (κ', i', a') = (κ, i, a)
        · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
          simp [update] at h'
        · have hne : (Point.draw (κ', i', a') 0 : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h; exact he rfl
          have hl' : st.lots κ' i' a' = none := by
            by_cases hκ : κ' = κ
            · subst hκ; by_cases hi : i' = i
              · subst hi; have ha : a' ≠ a := fun ha => he (by rw [ha]); simpa [update, ha] using h'
              · simpa [update, hi] using h'
            · simpa [update, hκ] using h'
          simp [update, hne, hI.lot κ' i' a' hl']
      · have hne : (Point.list κ' i' 0 a' : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.seed κ' i' a' (by simpa using h')]
      · have hne : (Point.list κ' i' 1 ⟨0, h0⟩ : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.master κ' i' h0 (by simpa using h')]
    · have : r ∈ (lawWith (RO G) (pure (PUnit.unit, st)) T).support := hr
      rw [mem_lawWith_pure] at this; subst this; exact ⟨hI, hPst⟩

/-! ## The master's loop -/
section Loop
variable (κ : Fin G.U) (A : Mat) (i : Party G) (m : Op) (snt : Sent G)
/-- The state has drawn master `m` for dealer `i` of session `κ`. -/
def HasMaster (st : LState G) : Prop := st.masters κ i = some m
/-- Some lot of `L`, a nonce lot, has its `G(master, a)` point at `m` read. -/
def XL (L : List (Lot G)) (st : LState G) : Prop := ∃ a ∈ L, G.ks ≤ a.val ∧ st.own (.list κ i m a) ≠ none
/-- The state after a write of `G(master, a)` at `(κ, i, m, a)`. -/
def afterList (st : LState G) (a : Lot G) (v : Op) : LState G :=
  { st with own := update st.own (.list κ i m a) (some v), clash := st.clash || (st.own (.list κ i m a)).isSome }
/-- One turn of the master's loop. -/
def body (a : Lot G) : LM G PUnit := if a.val < G.ks then pure () else do
  ensureLot κ A i a
  let st ← get
  match st.lots κ i a with
  | some y => lWrite (.list κ i m a) (snt.listed a - y.2)
  | none => pure ()

theorem psiX_mono {X Y : LState G → Prop} (h : ∀ st, X st → Y st) (st : LState G) : PsiX X st ≤ PsiX Y st := by
  unfold PsiX; gcongr; exact ind_mono fun h' => h'.elim Or.inl fun hx => Or.inr (h st hx)

theorem step_body (a : Lot G) (L : List (Lot G)) (ha : a ∉ L) :
    Step (HasMaster κ i m) (HasMaster κ i m) (PsiX (XL κ i m (a :: L))) (PsiX (XL κ i m L)) (body κ A i m snt a) := by
  unfold body
  split_ifs with hk
  · exact step_pure (fun st hP => ⟨hP, psiX_mono (fun st ⟨b, hb, h⟩ => ⟨b, List.mem_cons_of_mem _ hb, h⟩) st⟩) _
  · refine step_bind (step_ensureLot κ A i a _ _ (fun st e y w hP => by simpa [HasMaster, afterLot] using hP)
      (fun st e y w => ?_)) fun _ => step_get_bind fun st₀ => ?_
    · unfold XL; apply exists_congr; intro b; apply and_congr_right; intro _; apply and_congr_right; intro _
      simp [afterLot, update]
    · split
      · rename_i y hl
        refine ⟨fun st T _ hst => ?_, fun st T hI hst r hr => ?_⟩ <;> obtain ⟨hP, rfl⟩ := hst
        · simp only [lWrite, StateT.run_modify]
          erw [mean_lawWith_pure]
          show PsiX (XL κ i m L) (afterList κ i m st a (snt.listed a - y.2)) ≤ _
          unfold PsiX
          have hpend : ∀ z, Pending (afterList κ i m st a (snt.listed a - y.2)) z ↔ Pending st z := by
            intro z
            by_cases hz : z = .list κ i m a
            · subst hz; simp only [HasMaster] at hP; simp [Pending, Hidden, afterList, hP]
            · simp only [Pending, afterList, update, hz, dif_neg, dite_false, not_false_eq_true]
              cases z <;> rfl
          simp only [hpend]
          gcongr
          refine ind_mono fun h => ?_
          rcases h with h | ⟨b, hb, hb1, hb2⟩
          · simp only [afterList, Bool.or_eq_true, Option.isSome_iff_ne_none] at h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨a, List.mem_cons_self, by omega, h⟩
          · have hba : b ≠ a := fun e => ha (e ▸ hb)
            have hne : (Point.list κ i m b : Point G) ≠ .list κ i m a := by intro e; cases e; exact hba rfl
            exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb1, by simpa [afterList, update, hne] using hb2⟩
        · simp only [lWrite, StateT.run_modify] at hr
          erw [mem_lawWith_pure] at hr; subst hr
          exact ⟨⟨hI.pre, hI.lot, hI.seed, hI.master⟩, hP⟩
      · exact (step_pure (fun st hst => ⟨hst.1, psiX_mono
          (fun st ⟨b, hb, h⟩ => ⟨b, List.mem_cons_of_mem _ hb, h⟩) st⟩) PUnit.unit)
end Loop

section Loop2
variable (κ : Fin G.U) (A : Mat) (i : Party G) (m : Op) (snt : Sent G)
theorem step_loop (L : List (Lot G)) (hL : L.Nodup) :
    Step (HasMaster κ i m) (HasMaster κ i m) (PsiX (XL κ i m L)) Ψ (L.forM (body κ A i m snt)) := by
  induction L with
  | nil => exact step_pure (fun st hP => ⟨hP, by simp [PsiX, Ψ, XL]⟩) PUnit.unit
  | cons a L ih =>
    exact step_bind (step_body κ A i m snt a L (List.nodup_cons.1 hL).1) fun _ => ih (List.nodup_cons.1 hL).2
end Loop2

/-- The state after a master's draw. -/
def afterMaster (st : LState G) (κ : Fin G.U) (i : Party G) (m : Op) : LState G :=
  { st with masters := update st.masters κ (update (st.masters κ) i (some m)) }

theorem pending_afterMaster (st : LState G) (κ : Fin G.U) (i : Party G) (m : Op) (z : Point G) :
    Pending (afterMaster st κ i m) z ↔ Pending st z ∧ ¬ IsListAt κ i z := by
  cases z with
  | list κ' i' m' a' =>
    by_cases he : κ' = κ ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := he; simp [afterMaster, Pending, Hidden, IsListAt, update]
    · have hm : (update st.masters κ (update (st.masters κ) i (some m))) κ' i' = st.masters κ' i' := by
        by_cases hκ : κ' = κ
        · subst hκ; have hi : i' ≠ i := fun h => he ⟨rfl, h⟩; simp [update, hi]
        · simp [update, hκ]
      simp only [afterMaster, Pending, Hidden, IsListAt, he, not_false_eq_true, and_true]
      rw [hm]
  | _ => simp [afterMaster, Pending, Hidden, IsListAt]

theorem tsum_list (st : LState G) (κ : Fin G.U) (i : Party G) (h : st.masters κ i = none) :
    (∑' z, ind (Pending st z ∧ IsListAt κ i z)) = ∑ p : Op × Lot G, ind (st.own (.list κ i p.1 p.2) ≠ none) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional (Op × Lot G))
    (fun p : Op × Lot G => ind (st.own (.list κ i p.1 p.2) ≠ none))]
  have hinj : Function.Injective (fun p : Op × Lot G => (Point.list κ i p.1 p.2 : Point G)) := by
    intro x y hxy; injection hxy with _ _ h1 h2; exact Prod.ext h1 h2
  rw [← hinj.tsum_eq]
  · congr 1; funext p
    simp [Pending, IsListAt, Hidden, h]
  · intro z hz
    rw [Function.mem_support] at hz
    cases z with
    | list κ' i' m' a' =>
      have : IsListAt κ i (.list κ' i' m' a') := by
        by_contra hc; exact hz (by simp [ind, hc])
      simp only [IsListAt] at this; obtain ⟨rfl, rfl⟩ := this; exact ⟨(m', a'), rfl⟩
    | _ => exact absurd (by simp [ind, IsListAt]) hz

set_option maxRecDepth 20000 in
/-- **A master's draw**: the mean over the master of the loop's potential at the start is at most the potential before. -/
theorem psi_afterMaster_mean (st : LState G) (κ : Fin G.U) (i : Party G) (h : st.masters κ i = none)
    (L : List (Lot G)) :
    mean (unif Op) (fun m => PsiX (XL κ i m L) (afterMaster st κ i m)) ≤ Ψ st := by
  have hsplit := tsum_ind_split (Pending st) (IsListAt κ i)
  rw [tsum_list st κ i h] at hsplit
  have hrest : ∀ m, (∑' z, ind (Pending (afterMaster st κ i m) z)) = ∑' z, ind (Pending st z ∧ ¬ IsListAt κ i z) := by
    intro m; congr 1; funext z; rw [pending_afterMaster]
  simp only [PsiX, hrest]
  rw [mean_add_const]
  have hc : mean (unif Op) (fun m => ind ((afterMaster st κ i m).clash = true ∨ XL κ i m L (afterMaster st κ i m))) ≤
      ind (st.clash = true) + (∑ p : Op × Lot G, ind (st.own (.list κ i p.1 p.2) ≠ none)) / qq := by
    have hpt : ∀ m : Op, ind ((afterMaster st κ i m).clash = true ∨ XL κ i m L (afterMaster st κ i m)) ≤
        ind (st.clash = true) + ∑ a : Lot G, ind (st.own (.list κ i m a) ≠ none) := by
      intro m
      have h2 : ind (XL κ i m L (afterMaster st κ i m)) ≤ ∑ a : Lot G, ind (st.own (.list κ i m a) ≠ none) := by
        have h3 : ind (XL κ i m L (afterMaster st κ i m)) ≤
            ind (∃ a ∈ (univ : Finset (Lot G)), st.own (.list κ i m a) ≠ none) := by
          apply ind_mono
          rintro ⟨a, _, _, ha⟩
          exact ⟨a, mem_univ _, ha⟩
        exact h3.trans (ind_exists_mem_le _ _)
      exact (ind_or_le _ _).trans (add_le_add le_rfl h2)
    calc mean (unif Op) (fun m => ind ((afterMaster st κ i m).clash = true ∨ XL κ i m L (afterMaster st κ i m)))
        ≤ mean (unif Op) (fun m => ind (st.clash = true) + ∑ a : Lot G, ind (st.own (.list κ i m a) ≠ none)) :=
          mean_mono _ fun m _ => hpt m
      _ = ind (st.clash = true) + ∑ a : Lot G, mean (unif Op) (fun m => ind (st.own (.list κ i m a) ≠ none)) := by
          rw [mean_add, mean_const, mean_sum]
      _ = ind (st.clash = true) + (∑ p : Op × Lot G, ind (st.own (.list κ i p.1 p.2) ≠ none)) / qq := by
          refine congrArg (ind (st.clash = true) + ·) ?_
          have h1 : ∀ a : Lot G, mean (unif Op) (fun m => ind (st.own (.list κ i m a) ≠ none)) =
              (∑ m : Op, ind (st.own (.list κ i m a) ≠ none)) / qq := by
            intro a; rw [mean_unif, card_op]
          rw [Finset.sum_congr rfl fun a _ => h1 a]
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  calc mean (unif Op) (fun m => ind ((afterMaster st κ i m).clash = true ∨ XL κ i m L (afterMaster st κ i m))) +
        (∑' z, ind (Pending st z ∧ ¬ IsListAt κ i z)) / qq
      ≤ ind (st.clash = true) + (∑ p : Op × Lot G, ind (st.own (.list κ i p.1 p.2) ≠ none)) / qq +
        (∑' z, ind (Pending st z ∧ ¬ IsListAt κ i z)) / qq := by gcongr
    _ = Ψ st := by
        rw [Ψ, hsplit, ENNReal.add_div, add_assoc, add_comm ((∑ p : Op × Lot G, _) / qq)]

theorem psi_afterMaster_le (st : LState G) (κ : Fin G.U) (i : Party G) (m : Op) : Ψ (afterMaster st κ i m) ≤ Ψ st := by
  unfold Ψ
  exact add_le_add (le_of_eq rfl) (ENNReal.div_le_div_right
    (ENNReal.tsum_le_tsum fun z => ind_mono fun h => ((pending_afterMaster st κ i m z).1 h).1) _)

theorem inv_afterMaster {st : LState G} {T : BTab G} (hI : Inv st T) (κ : Fin G.U) (i : Party G) (m : Op) :
    Inv (afterMaster st κ i m) T :=
  ⟨hI.pre, hI.lot, hI.seed, fun κ' i' h0 h' => hI.master κ' i' h0 (by
    by_cases hκ : κ' = κ
    · subst hκ; by_cases hi : i' = i
      · subst hi; simp [afterMaster, update] at h'
      · simpa [afterMaster, update, hi] using h'
    · simpa [afterMaster, update, hκ] using h')⟩

theorem inv_afterMaster_read {st : LState G} {T : BTab G} (hI : Inv st T) (κ : Fin G.U) (i : Party G) (m : Op)
    (h0 : 0 < G.Λ) : Inv (afterMaster st κ i m) (update T (.list κ i 1 ⟨0, h0⟩) (some m)) := by
  have hI' := inv_afterMaster hI κ i m
  refine ⟨hI'.pre, fun κ' i' a' h' => ?_, fun κ' i' a' h' => ?_, fun κ' i' h0' h' => ?_⟩
  · have hne : (Point.draw (κ', i', a') 0 : Point G) ≠ .list κ i 1 ⟨0, h0⟩ := by intro h; cases h
    simp [update, hne, hI'.lot κ' i' a' h']
  · have hne : (Point.list κ' i' 0 a' : Point G) ≠ .list κ i 1 ⟨0, h0⟩ := by
      intro h; injection h with _ _ h3 _
      have := congrFun h3 0; simp at this
    simp [update, hne, hI'.seed κ' i' a' h']
  · have hne : (Point.list κ' i' 1 ⟨0, h0'⟩ : Point G) ≠ .list κ i 1 ⟨0, h0⟩ := by
      intro h; injection h with h1 h2 _ _; subst h1; subst h2
      simp [afterMaster, update] at h'
    simp [update, hne, hI'.master κ' i' h0' h']

/-- **A master's draw, its nonce lots and its writes** keep the invariant and do not raise the potential in the mean. -/
theorem good_ensureMaster (κ : Fin G.U) (A : Mat) (i : Party G) : Good Ψ (ensureMaster κ A i) 0 := by
  refine good_of_from fun st => from_get_bind ?_
  split
  · rename_i snt hs hm
    intro T hI
    have hpre := hI.pre (.master κ i)
    have hloop := fun m => step_loop κ A i m snt (List.finRange G.Λ) (List.nodup_finRange _)
    by_cases hΛ : 0 < G.Λ
    · have hT := hI.master κ i hΛ hm
      have eh : (hid (G := G) (.master κ i)).run st = (fun m => (m, st)) <$> read (Point.list κ i 1 ⟨0, hΛ⟩) := by
        simp [hid, hidRead, StateT.run, hpre, hΛ]
      simp only [StateT.run_bind, eh, StateT.run_modify, map_eq_bind_pure_comp]
      refine ⟨?_, fun r hr => ?_⟩
      · rw [mean_lawWith_seq, lawWith_read_fresh hT, mean_bind, add_zero]
        refine le_trans (mean_mono _ fun m _ => ?_) (psi_afterMaster_mean st κ i hm (List.finRange G.Λ))
        simp only [Function.comp]
        erw [mean_lawWith_pure, mean_lawWith_seq, mean_lawWith_pure]
        exact (hloop m).bound _ _ (inv_afterMaster_read hI κ i m hΛ) (by simp [HasMaster, afterMaster, update])
      · rw [mem_lawWith_seq] at hr
        obtain ⟨r', hr', hr⟩ := hr
        rw [lawWith_read_fresh hT, PMF.mem_support_bind_iff] at hr'
        obtain ⟨m, _, hr'⟩ := hr'
        simp only [Function.comp] at hr'
        erw [mem_lawWith_pure] at hr'
        subst hr'
        erw [mem_lawWith_seq] at hr
        obtain ⟨r2, hr2, hr⟩ := hr
        erw [mem_lawWith_pure] at hr2; subst hr2
        exact ((hloop m).inv _ _ (inv_afterMaster_read hI κ i m hΛ) (by simp [HasMaster, afterMaster, update]) r hr).1
    · have eh : (hid (G := G) (.master κ i)).run st = pure (0, st) := by
        simp [hid, hidRead, StateT.run, hpre, hΛ]
      have hfin : List.finRange G.Λ = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_finRange]; omega)
      simp only [StateT.run_bind, eh, StateT.run_modify, hfin]
      refine ⟨?_, fun r hr => ?_⟩
      · erw [mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_pure, add_zero]
        exact psi_afterMaster_le st κ i 0
      · erw [mem_lawWith_seq] at hr
        obtain ⟨r1, hr1, hr⟩ := hr
        erw [mem_lawWith_pure] at hr1; subst hr1
        erw [mem_lawWith_seq] at hr
        obtain ⟨r2, hr2, hr⟩ := hr
        erw [mem_lawWith_pure] at hr2; subst hr2
        erw [mem_lawWith_pure] at hr; subst hr
        exact inv_afterMaster hI κ i 0
  · exact from_of_good (good_pure _)

/-! ## Steps that touch no hidden value -/
/-- The potential reads only the own table, the draws and the flag. -/
theorem psi_congr {st st' : LState G} (h1 : st'.own = st.own) (h2 : st'.lots = st.lots) (h3 : st'.masters = st.masters)
    (h4 : st'.seeds = st.seeds) (h5 : st'.clash = st.clash) : Ψ st' = Ψ st := by
  have hh : ∀ z, Hidden st' z ↔ Hidden st z := by intro z; cases z <;> simp [Hidden, h2, h3, h4]
  simp only [Ψ, Pending, h1, h5, hh]

theorem inv_congr {st st' : LState G} {T : BTab G} (hI : Inv st T) (h0 : st'.pre = st.pre) (h2 : st'.lots = st.lots)
    (h3 : st'.masters = st.masters) (h4 : st'.seeds = st.seeds) : Inv st' T :=
  ⟨fun i => h0 ▸ hI.pre i, fun κ i a h => hI.lot κ i a (h2 ▸ h), fun κ i a h => hI.seed κ i a (h4 ▸ h),
    fun κ i h0' h => hI.master κ i h0' (h3 ▸ h)⟩

theorem good_modify' {f : LState G → LState G} (h0 : ∀ st, (f st).pre = st.pre) (h1 : ∀ st, (f st).own = st.own)
    (h2 : ∀ st, (f st).lots = st.lots) (h3 : ∀ st, (f st).masters = st.masters) (h4 : ∀ st, (f st).seeds = st.seeds)
    (h5 : ∀ st, (f st).clash = st.clash) : Good Ψ (modify f : LM G Unit) 0 :=
  good_modify (fun st => le_of_eq (psi_congr (h1 st) (h2 st) (h3 st) (h4 st) (h5 st)))
    (fun st T hI => inv_congr hI (h0 st) (h2 st) (h3 st) (h4 st))

theorem good_foldlM {β γ : Type} {Φ : LState G → ℝ≥0∞} (l : List β) {f : γ → β → LM G γ} {k : ℝ≥0∞}
    (h : ∀ c b, Good Φ (f c b) k) (init : γ) : Good Φ (l.foldlM f init) (l.length * k) := by
  induction l generalizing init with
  | nil => simpa using good_pure (G := G) (Φ := Φ) init
  | cons b l ih =>
    simp only [List.foldlM_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (good_bind (h init b) fun c => ih c).mono (by rw [add_comm])

theorem calls_sample_zero {α : Type} (p : PMF α) : Law.Calls (fun z : Point G => !Far z) (sample p : O G α) 0 :=
  fun _ _ => trivial

theorem good_sample {α : Type} (p : PMF α) : Good Ψ (StateT.lift (sample p) : LM G α) 0 := good_lift (calls_sample_zero p)

theorem good_lRead_zero {z : Point G} (hz : HidPt z = false) : Good Ψ (lRead z) 0 := by
  simpa [hz] using good_lRead (G := G) z

/-- **An honest dealer's rows**, drawn from the coins, touch nothing that the potential reads. -/
theorem good_ensureRows (κ : Fin G.U) (i : Party G) : Good Ψ (ensureRows κ i) 0 := by
  refine good_of_from fun st => from_get_bind ?_
  split
  · rename_i snt hs hr
    refine from_of_good ?_
    refine (good_bind (k₁ := 0) (k₂ := 0) ?_ fun r0 => ?_).mono (by simp)
    swap
    · exact good_modify' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    refine good_of_from fun st' => ?_
    intro T hI
    have e : (hid (G := G) (.rows κ i)).run st' = (fun r => (r, st')) <$> hidRead (.rows κ i) := by
      simp [hid, StateT.run, hI.pre]
    rw [e]
    exact ⟨((good_lift (Φ := Ψ) (m := hidRead (.rows κ i)) (by
      refine ⟨by simp [Far], fun c => ?_⟩; simp [Law.Calls, Prog.bind, Pure.pure])).bound st' T hI),
      (good_lift (Φ := Ψ) (m := hidRead (.rows κ i)) (by
      refine ⟨by simp [Far], fun c => ?_⟩; simp [Law.Calls, Prog.bind, Pure.pure])).inv st' T hI⟩
  · exact from_of_good (good_pure _)

/-! ## A step of the preparation's game, run by the lazy one -/
/-- How the lazy game answers a call of the preparation's game (as in `lRun`). -/
def lHostRun : (z : Point G) → LState G → O G (z.Ans × LState G)
  | .coins κ i, st => pure (⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0,
      fun _ => (0, 0), fun _ => (0, 0)⟩, st)
  | z, st => (lRead z).run st

theorem lRun_eq {α : Type} (p : O G α) (st : LState G) : (lRun p).run st = p.serve lHostRun st := by
  show lRun p st = _
  unfold lRun
  congr 1; funext z st'; cases z <;> rfl

theorem good_lHostRun (z : Point G) : Good Ψ (fun st => lHostRun z st) (if HidPt z then 1 / qq else 0) := by
  cases z with
  | coins κ i =>
    refine ⟨fun st T _ => ?_, fun st T hI r hr => ?_⟩
    · show mean (lawWith (RO G) (lHostRun (.coins κ i) st) T) (fun r => Ψ r.1.2) ≤ _
      erw [mean_lawWith_pure]; simp [HidPt]
    · have : r ∈ (lawWith (RO G) (lHostRun (.coins κ i) st) T).support := hr
      erw [mem_lawWith_pure] at this; subst this; exact hI
  | _ => exact good_lRead _

/-- **A step of the preparation's game** raises the potential by at most `1/q^17` for each of its reads of a point that
can hold a hidden value. -/
theorem good_lRun {α : Type} (p : O G α) {n : ℕ} (hp : Law.Calls (fun z => HidPt z) p n) :
    Good Ψ (lRun p) (n * (1 / qq)) := by
  refine ⟨fun st T hI => ?_, fun st T hI r hr => ?_⟩
  · rw [lRun_eq, mean_lawWith_serve]
    refine mean_lawWith_le_calls (Ψ := fun u : LState G × BTab G => Ψ u.1) (δ := 1 / qq)
      (Inv := fun _ u => Inv u.1 u.2) (c := fun _ => false) (fun x u n _ hu r hr => ?_) (fun x u n _ hu => ?_)
      hp ((Prog.Calls.none p 0).law) hI
    · simp only [under, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      exact (good_lHostRun x).inv u.1 u.2 hu r' hr'
    · simp only [under, mean_map]
      have := (good_lHostRun x).bound u.1 u.2 hu
      refine this.trans (le_of_eq ?_)
      cases HidPt x <;> simp
  · rw [lRun_eq] at hr
    exact lawWith_serve_inv (Inv := fun st T => Inv st T) (fun x s t hst r hr => (good_lHostRun x).inv s t hst r hr) p hI
      r hr

/-! ## The reads of hidden points by the preparation's steps -/
/-- The steps that the lazy game hands to the preparation's game: all but the deal, the spares and an honest dealer's
take, which it plays itself. -/
def HandsOn : Ask G → Prop | .deal => False | .spares => False | .take i => i ∈ G.C | _ => True

section Calls
open Prog.Calls
abbrev oH : Point G → Bool := fun z => HidPt z

theorem c0_bind {α β : Type} {p : O G α} {f : α → O G β} (hp : Prog.Calls oH p 0) (hf : ∀ x, (f x).Calls oH 0) :
    (p >>= f).Calls oH 0 := by simpa using Prog.Calls.bind hp hf
theorem c0_map {α β : Type} {p : O G α} {f : α → β} (hp : Prog.Calls oH p 0) : (f <$> p).Calls oH 0 := Prog.Calls.map hp
theorem c0_read {z : Point G} (hz : HidPt z = false) : (read z).Calls oH 0 := Prog.Calls.call_zero hz 0
theorem c0_each {α : Type} {n : ℕ} {f : Fin n → O G α} (h : ∀ i, (f i).Calls oH 0) : (each n f).Calls oH 0 := by
  simpa using Prog.Calls.each h
theorem c0_h (x : Bytes) : (read (.h x) : O G Out).Calls oH 0 := c0_read rfl
theorem c0_digest (pk : PK) (m : Bytes) : (Common.digest (fun x => read (.h x)) pk m : O G Bytes).Calls oH 0 := by
  simpa using Prog.Calls.digest (fun x => c0_h (G := G) x) pk m
theorem c0_challengeOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (Common.challengeOf (fun x => read (.h x)) mu w1 : O G _).Calls oH 0 := by
  simpa using Prog.Calls.challengeOf (fun x => c0_h (G := G) x) mu w1
theorem c0_ownRow (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    (ownRow s κ l d v k).Calls oH 0 := by
  unfold ownRow; split_ifs
  · exact c0_map (c0_read rfl)
  · exact Prog.Calls.pure _ _

/-- **The preparation's steps that the lazy game hands on** read at most `D` points that can hold a hidden value: those
of the key step's commitments. -/
theorem act_calls (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (hx : HandsOn x) :
    Prog.Calls oH (act s κ l a x) G.D := by
  cases x with
  | deal => exact hx.elim
  | spares => exact hx.elim
  | take i =>
    simp only [HandsOn] at hx
    simp only [act]
    rw [if_neg (by tauto)]
    exact Prog.Calls.pure _ _
  | key k ops =>
    simp only [act]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := G.D * 1) (b := 0) (Prog.Calls.each fun i => Prog.Calls.call_one _) (fun o => ?_)
          (by simp)
        split_ifs <;> exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | give i =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    dsimp only [act]
    split
    · split_ifs
      · refine c0_bind (c0_read rfl) fun _ => c0_bind (c0_read rfl) fun _ => c0_bind ?_ fun _ => Prog.Calls.pure _ _
        exact c0_bind (c0_read rfl) fun _ => c0_read rfl
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | echoDeal d => exact Prog.Calls.pure _ _
  | echoPlan π => exact Prog.Calls.pure _ _
  | openKeys =>
    dsimp only [act]; split
    · split_ifs <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | vouch k =>
    dsimp only [act]; split <;> exact Prog.Calls.pure _ _
  | openMasters =>
    dsimp only [act]; split
    · split_ifs <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | table entries =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    dsimp only [act]; split
    · split_ifs
      · exact c0_bind (c0_read rfl) fun _ => c0_bind (c0_read rfl) fun _ => Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | columns j =>
    dsimp only [act]; split
    · split_ifs <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | decode senders vals =>
    dsimp only [act]; split
    · split_ifs <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | notarize v M =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    dsimp only [act]; split
    · split_ifs
      · refine c0_bind (c0_each fun k => c0_ownRow _ _ _ _ _ _) fun rows => ?_
        split
        · exact c0_bind (c0_read rfl) fun _ => c0_bind (c0_read rfl) fun _ =>
            c0_bind (c0_each fun _ => c0_read rfl) fun _ => c0_bind (c0_read rfl) fun _ => Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | finalize v M φ listed chks =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    dsimp only [act]; split
    · split
      · exact Prog.Calls.pure _ _
      · split_ifs
        · refine c0_bind (c0_read rfl) fun _ => c0_bind (c0_each fun _ => c0_bind (c0_read rfl) fun _ =>
            Prog.Calls.pure _ _) fun _ => ?_
          split_ifs
          · refine c0_bind (c0_ownRow _ _ _ _ _ _) fun row => ?_
            split
            · refine c0_bind (c0_read rfl) fun _ => c0_bind (c0_digest _ _) fun _ => c0_bind (c0_challengeOf _ _) fun _ => ?_
              exact c0_bind (c0_each fun _ => c0_read rfl) fun _ => c0_bind (c0_read rfl) fun _ =>
                c0_bind (c0_read rfl) fun _ => Prog.Calls.pure _ _
            · exact Prog.Calls.pure _ _
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
end Calls

/-! ## The lazy game's steps -/
theorem good_sync (κ : Fin G.U) : Good Ψ (sync κ) 0 := by
  unfold sync
  exact good_modify' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem good_lAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (hx : HandsOn x) :
    Good Ψ (lAct κ a l x) (G.D * (1 / qq)) := by
  unfold lAct
  refine (good_bind (k₁ := 0) (k₂ := G.D * (1 / qq)) (good_sync κ) fun _ => ?_).mono (by simp)
  refine (good_bind (k₁ := 0) (k₂ := G.D * (1 / qq)) good_get fun st0 => ?_).mono (by simp)
  refine (good_bind (k₁ := G.D * (1 / qq)) (k₂ := 0) (good_lRun (act st0.s κ l a x) (act_calls st0.s κ l a x hx).law)
    fun r => ?_).mono (by simp)
  refine (good_bind (k₁ := 0) (k₂ := 0) ?_ fun _ => good_pure _).mono (by simp)
  exact good_modify' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem good_ite {α : Type} {Φ : LState G → ℝ≥0∞} {c : Prop} [Decidable c] {p q : LM G α} {k : ℝ≥0∞}
    (hp : Good Φ p k) (hq : Good Φ q k) : Good Φ (if c then p else q) k := by
  split_ifs; exacts [hp, hq]

theorem good_zero_le {α : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {k : ℝ≥0∞} (h : Good Φ p 0) : Good Φ p k :=
  h.mono (by simp)

theorem good_ensureAllRows (κ : Fin G.U) : Good Ψ (ensureAllRows κ) 0 := by
  unfold ensureAllRows
  simpa using good_forM (Φ := Ψ) (List.finRange G.N) (k := 0) fun i => good_ite (good_pure _) (good_ensureRows κ i)

theorem good_ensureSession (κ : Fin G.U) : Good Ψ (ensureSession κ) 0 := by
  unfold ensureSession
  simpa using good_bind (k₁ := 0) (k₂ := 0) good_get fun st => good_ite (good_ensureAllRows κ) (good_pure _)

theorem good_ensurePlaces (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    Good Ψ (ensurePlaces κ a π w) 0 := by
  unfold ensurePlaces
  simpa using good_forM (Φ := Ψ) (List.finRange G.D) (k := 0) fun i => good_ite (good_pure _) (good_ensureLot _ _ _ _)

theorem good_ensureWhole (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    Good Ψ (ensureWhole κ a π w) 0 := by
  unfold ensureWhole
  split
  · exact (good_bind (k₁ := 0) (k₂ := 0) (good_ensureLot _ _ _ _) fun _ => good_ensurePlaces κ a π w).mono (by simp)
  · exact good_ensurePlaces κ a π w

theorem good_ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) : Good Ψ (ensureKeysAll κ a) 0 := by
  unfold ensureKeysAll
  refine (good_bind (k₁ := 0) (k₂ := 0) good_get fun st => ?_).mono (by simp)
  split
  · simpa using good_forM (Φ := Ψ) (List.finRange G.K) (k := 0) fun k => good_ensureWhole κ a _ _
  · exact good_pure _

theorem good_ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) : Good Ψ (ensureNoncesAll κ a) 0 := by
  unfold ensureNoncesAll
  refine (good_bind (k₁ := 0) (k₂ := 0) good_get fun st => ?_).mono (by simp)
  split
  · refine (good_bind (k₁ := 0) (k₂ := 0) ?_ fun _ => ?_).mono (by simp)
    · simpa using good_forM (Φ := Ψ) (List.finRange G.V) (k := 0) fun v => good_ite (by
        split
        · exact good_ensureLot _ _ _ _
        · exact good_pure _) (good_pure _)
    · simpa using good_forM (Φ := Ψ) (List.finRange G.V) (k := 0) fun v =>
        good_ite (good_ensurePlaces κ a _ _) (good_pure _)
  · exact good_pure _

theorem good_bind0 {α β : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {f : α → LM G β} (hp : Good Φ p 0)
    (hf : ∀ a, Good Φ (f a) 0) : Good Φ (p >>= f) 0 := (good_bind hp hf).mono (by simp)

theorem good_drawHolding : Good Ψ (drawHolding : LM G (Holding G)) 0 := by
  unfold drawHolding
  exact good_bind0 (good_sample _) fun _ => good_pure _

/-- **What an honest dealer sends at the deal**, drawn with no reference to its secrets. -/
theorem good_drawSent (κ : Fin G.U) (l : Party G) : Good Ψ (drawSent κ l) 0 := by
  unfold drawSent
  refine good_bind0 (good_sample _) fun cm => good_bind0 (good_sample _) fun bodies => good_bind0 (good_sample _)
    fun listed0 => ?_
  refine good_bind0 ?_ fun held => good_bind0 (good_sample _) fun masks => good_bind0 (good_sample _) fun hroots => ?_
  · simpa using good_foldlM (Φ := Ψ) (List.finRange G.N) (k := 0) (fun acc j => by
      split
      · exact good_bind0 good_drawHolding fun _ => good_pure _
      · exact good_pure _) _
  refine good_bind0 ?_ fun roots => good_bind0 (good_lRead_zero rfl) fun hd => good_bind0 (good_lRead_zero rfl) fun w =>
    good_bind0 (good_sample _) fun u0 => good_pure _
  simpa using good_foldlM (Φ := Ψ) (List.finRange G.N) (k := 0) (fun acc j => by
    split
    · exact good_bind0 (good_lRead_zero rfl) fun _ => good_bind0 (good_lRead_zero rfl) fun _ => good_pure _
    · exact good_pure _) _

theorem good_then0 {α β : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {f : α → LM G β} {k : ℝ≥0∞} (hp : Good Φ p 0)
    (hf : ∀ a, Good Φ (f a) k) : Good Φ (p >>= f) k := (good_bind hp hf).mono (by simp)

/-- **One step of an honest party in the lazy game** raises the potential by at most `D/q^17`. -/
theorem good_lazyAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) :
    Good Ψ (lazyAct κ a l x) (G.D * (1 / qq)) := by
  have hL := fun y (hy : HandsOn y) => good_lAct κ a l y hy
  cases x with
  | deal =>
    refine good_zero_le (good_then0 good_get fun st => ?_)
    split_ifs
    · exact good_pure _
    · refine good_bind0 (good_drawSent κ l) fun snt => good_bind0 ?_ fun _ => good_pure _
      exact good_modify' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | take i =>
    refine good_then0 good_get fun st => ?_
    dsimp only
    split_ifs with hi h2
    · exact hL _ hi
    · refine good_zero_le ?_
      split
      · refine good_bind0 ?_ fun _ => good_pure _
        exact good_modify' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact good_pure _
    · refine good_zero_le ?_
      split <;> exact good_pure _
  | spares =>
    refine good_zero_le (good_then0 (good_ensureSession κ) fun _ => good_then0 good_get fun st => ?_)
    split
    · split_ifs
      · refine good_bind0 ?_ fun v => good_pure _
        simpa using good_foldlM (Φ := Ψ) (List.finRange G.N) (k := 0) (fun acc i => by
          simpa using good_foldlM (Φ := Ψ) (List.finRange G.Λ) (k := 0) (fun acc b =>
            good_ite (good_showSpare _ _ _ _ _) (good_pure _)) acc) _
      · exact good_pure _
    · exact good_pure _
  | openKeys =>
    exact good_then0 (good_ensureSession κ) fun _ => good_then0 (good_ensureKeysAll κ a) fun _ =>
      hL _ (by simp [HandsOn])
  | key k ops =>
    exact good_then0 (good_ensureSession κ) fun _ => good_then0 (good_ensureKeysAll κ a) fun _ =>
      hL _ (by simp [HandsOn])
  | openMasters =>
    refine good_then0 (good_ensureSession κ) fun _ => good_then0 (good_ensureKeysAll κ a) fun _ =>
      good_then0 (good_ensureNoncesAll κ a) fun _ => good_then0 good_get fun st => ?_
    have hM := hL .openMasters (by simp [HandsOn])
    split
    · split_ifs
      · refine good_then0 ?_ fun _ => hM
        simpa using good_forM (Φ := Ψ) (List.finRange G.N) (k := 0) fun i =>
          good_ite (good_ensureMaster κ a.2 i) (good_pure _)
      · exact hM
    · exact hM
  | table entries =>
    exact good_then0 (good_ensureSession κ) fun _ => good_then0 (good_ensureKeysAll κ a) fun _ =>
      good_then0 (good_ensureNoncesAll κ a) fun _ => hL _ (by simp [HandsOn])
  | columns j => exact good_then0 (good_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | decode senders vals => exact good_then0 (good_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | notarize v M => exact good_then0 (good_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | finalize v M φ listed chks =>
    exact good_then0 (good_ensureSession κ) fun _ => good_then0 (good_ensureKeysAll κ a) fun _ =>
      good_then0 (good_ensureNoncesAll κ a) fun _ => hL _ (by simp [HandsOn])
  | give i => exact hL _ (by simp [HandsOn])
  | echoDeal d => exact hL _ (by simp [HandsOn])
  | echoPlan π => exact hL _ (by simp [HandsOn])
  | vouch k => exact hL _ (by simp [HandsOn])

/-! ## A move of the adversary -/
/-- The rise allowed for a move: `1/q^17` for a call of an oracle, `D/q^17` for any other move. -/
def δ (x : Move G) : ℝ≥0∞ := if Move.isHash x then 1 / qq else G.D * (1 / qq)

theorem one_le_D : (1 : ℝ≥0∞) ≤ G.D := by
  have : 1 ≤ G.D := Nat.succ_le_succ (Nat.zero_le _)
  exact_mod_cast this

theorem good_run_map {α β : Type} {Φ : LState G → ℝ≥0∞} {p : LM G α} {k : ℝ≥0∞} (hp : Good Φ p k) (g : α → β)
    (st : LState G) (T : BTab G) (hI : Inv st T) :
    mean (lawWith (RO G) ((fun r : α × LState G => (g r.1, r.2)) <$> p.run st) T) (fun r => Φ r.1.2) ≤ Φ st + k ∧
      ∀ r ∈ (lawWith (RO G) ((fun r : α × LState G => (g r.1, r.2)) <$> p.run st) T).support, Inv r.1.2 r.2 := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_lawWith_map]; exact hp.bound st T hI
  · rw [mem_lawWith_map] at hr; obtain ⟨r', hr', rfl⟩ := hr; exact hp.inv st T hI r' hr'

/-- **A move of the adversary** keeps the invariant and raises the potential by at most `δ` in the mean. -/
theorem lHost_move (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G) (T : BTab G) (hI : Inv st T) :
    mean (lawWith (RO G) (lHost a sk x st) T) (fun r => Ψ r.1.2) ≤ Ψ st + δ x ∧
      ∀ r ∈ (lawWith (RO G) (lHost a sk x st) T).support, Inv r.1.2 r.2 := by
  have hpure : ∀ (y : x.Reply), mean (lawWith (RO G) (pure (y, st)) T) (fun r => Ψ r.1.2) ≤ Ψ st + δ x ∧
      ∀ r ∈ (lawWith (RO G) (pure (y, st) : O G (x.Reply × LState G)) T).support, Inv r.1.2 r.2 := by
    intro y
    refine ⟨?_, fun r hr => ?_⟩
    · rw [mean_lawWith_pure]; exact le_self_add
    · rw [mem_lawWith_pure] at hr; subst hr; exact hI
  cases x with
  | call z =>
    simp only [lHost]
    split
    · exact hpure _
    · rename_i κ i l
      split_ifs
      · have h := good_run_map (good_lRead_zero (G := G) (z := .salt κ i l) rfl) some st T hI
        exact ⟨h.1.trans (by simp), h.2⟩
      · exact hpure _
    · rename_i hc hs
      have h := good_run_map (good_lRead z) some st T hI
      refine ⟨h.1.trans ?_, h.2⟩
      gcongr
      have hh : Move.isHash (.call z) = true := by
        cases z <;> simp_all [Move.isHash]
      simp only [δ, hh, if_true]
      split_ifs <;> simp
  | submit κ i sub =>
    simp only [lHost]
    split_ifs
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [mean_lawWith_pure]
        exact le_trans (le_of_eq (psi_congr rfl rfl rfl rfl rfl)) le_self_add
      · rw [mem_lawWith_pure] at hr; subst hr; exact inv_congr hI rfl rfl rfl rfl
    · exact hpure _
  | ask κ l y =>
    simp only [lHost]
    split_ifs
    · exact hpure _
    · have h := (good_lazyAct κ a l y)
      refine ⟨(h.bound st T hI).trans (le_of_eq (by simp [δ, Move.isHash])), h.inv st T hI⟩
  | sign i m =>
    simp only [lHost]
    split_ifs
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [mean_lawWith_map]; simp
      · rw [mem_lawWith_map] at hr; obtain ⟨r', hr', rfl⟩ := hr
        refine inv_prog ?_ hI r' hr'
        exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => Prog.Calls.call_zero rfl _)
          (Prog.Calls.none _ 0)).law
    · exact hpure _

/-! ## The adversary's moves, with two budgets -/
/-- A potential that rises by at most `δ₁` at a marked call and `δ₂` at any other, on states of an invariant, rises along
a program by at most its marked calls times `δ₁` plus its other calls times `δ₂`. -/
theorem mean_lawWith_le_two {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (Φ : σ → ℝ≥0∞)
    (I : σ → Prop) (o : Q → Bool) (δ₁ δ₂ : ℝ≥0∞)
    (hh : ∀ x s, I s → mean (h x s) (fun r => Φ r.2) ≤ Φ s + (if o x then δ₁ else δ₂))
    (hi : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2) :
    ∀ (p : Prog Q R β) (n₁ n₂ : ℕ) (s : σ), Law.Calls o p n₁ → Law.Calls (fun x => !o x) p n₂ → I s →
      mean (lawWith h p s) (fun r => Φ r.2) ≤ Φ s + n₁ * δ₁ + n₂ * δ₂ := by
  intro p
  induction p with
  | ret a =>
    intro n₁ n₂ s _ _ _
    show mean (PMF.pure (a, s)) (fun r => Φ r.2) ≤ _
    rw [mean_pure, add_assoc]; exact le_self_add
  | draw q k ih =>
    intro n₁ n₂ s h1 h2 hs
    simp only [lawWith, mean_bind]
    exact mean_le _ fun b hb => ih b n₁ n₂ s (h1 b hb) (h2 b hb) hs
  | ask x k ih =>
    intro n₁ n₂ s h1 h2 hs
    simp only [lawWith, mean_bind]
    calc mean (h x s) (fun r => mean (lawWith h (k r.1) r.2) fun r => Φ r.2)
        ≤ mean (h x s) (fun r => Φ r.2 + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂)) :=
          mean_mono _ fun r hr => by
            rw [← add_assoc]; exact ih r.1 _ _ r.2 (h1.2 r.1) (h2.2 r.1) (hi x s hs r hr)
      _ = mean (h x s) (fun r => Φ r.2) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) :=
          mean_add_const _ _ _
      _ ≤ Φ s + (if o x then δ₁ else δ₂) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) := by
          gcongr; exact hh x s hs
      _ ≤ Φ s + n₁ * δ₁ + n₂ * δ₂ := by
          have key : (if o x then δ₁ else δ₂) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) =
              n₁ * δ₁ + n₂ * δ₂ := by
            cases hox : o x
            · have a2 : 1 ≤ n₂ := by simpa [hox] using h2.1
              obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by omega⟩
              simp only [if_false, Bool.toNat_false, Nat.sub_zero, Bool.not_false, Bool.toNat_true,
                Nat.add_sub_cancel]
              push_cast; ring
            · have a1 : 1 ≤ n₁ := by simpa [hox] using h1.1
              obtain ⟨m, rfl⟩ : ∃ m, n₁ = m + 1 := ⟨n₁ - 1, by omega⟩
              simp only [if_true, Bool.toNat_true, Nat.sub_zero, Bool.not_true, Bool.toNat_false,
                Nat.add_sub_cancel]
              push_cast; ring
          rw [add_assoc, key, ← add_assoc]

/-- **The adversary's moves in the lazy game** raise the potential by at most `1/q^17` for each call of an oracle and
`D/q^17` for each other move, and keep the invariant. -/
theorem serve_moves {β : Type} (a : Rho × Mat) (sk : Party G → G.Γ.SK) (p : Prog (Move G) Move.Reply β) (n₁ n₂ : ℕ)
    (h1 : Law.Calls Move.isHash p n₁) (h2 : Law.Calls (fun x => !Move.isHash x) p n₂) (st : LState G) (tr : Trace G)
    (T : BTab G) (hI : Inv st T) :
    mean (lawWith (RO G) (p.serve (lHostT a sk) (st, tr)) T) (fun r => Ψ r.1.2.1) ≤
        Ψ st + n₁ * (1 / qq) + n₂ * (G.D * (1 / qq)) ∧
      ∀ r ∈ (lawWith (RO G) (p.serve (lHostT a sk) (st, tr)) T).support, Inv r.1.2.1 r.2 := by
  have hmove : ∀ x (u : (LState G × Trace G) × BTab G), Inv u.1.1 u.2 →
      mean (under (RO G) (lHostT a sk) x u) (fun r => Ψ r.2.1.1) ≤ Ψ u.1.1 + (if Move.isHash x then 1 / qq else G.D * (1 / qq)) ∧
      ∀ r ∈ (under (RO G) (lHostT a sk) x u).support, Inv r.2.1.1 r.2.2 := by
    intro x u hu
    have hm := lHost_move a sk x u.1.1 u.2 hu
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [under, mean_map, lHostT, mean_lawWith_map]
      exact hm.1
    · simp only [under, PMF.mem_support_map_iff, lHostT] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      rw [mem_lawWith_map] at hr'
      obtain ⟨r'', hr'', rfl⟩ := hr'
      exact hm.2 r'' hr''
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_lawWith_serve]
    exact mean_lawWith_le_two (under (RO G) (lHostT a sk)) (fun u => Ψ u.1.1) (fun u => Inv u.1.1 u.2) Move.isHash
      (1 / qq) (G.D * (1 / qq)) (fun x u hu => (hmove x u hu).1) (fun x u hu => (hmove x u hu).2) p n₁ n₂ ((st, tr), T)
      h1 h2 hI
  · exact lawWith_serve_inv (Inv := fun s T => Inv s.1 T) (fun x s t hst r hr => by
      have := (hmove x (s, t) hst).2 (r.1.1, r.1.2, r.2) (by
        simp only [under, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩)
      exact this) p hI r hr

/-! ## The reads at the end -/
/-- A value of the random oracles, once in the table, stays. -/
theorem ro_keep {α : Type} (p : O G α) : ∀ (T : BTab G), ∀ r ∈ (lawWith (RO G) p T).support,
    ∀ z v, T z = some v → r.2 z = some v := by
  induction p with
  | ret a => intro T r hr z v h; simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
  | draw q k ih =>
    intro T r hr z v h
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, _, hr⟩ := hr; exact ih b T r hr z v h
  | ask x k ih =>
    intro T r hr z v h
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    refine ih r1.1 r1.2 r hr z v ?_
    simp only [RO, Env.random] at hr1
    split at hr1
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr1; rw [hr1]; exact h
    · rename_i hx
      simp only [PMF.support_map, Set.mem_image] at hr1
      obtain ⟨w, _, rfl⟩ := hr1
      have hne : z ≠ x := by intro e; subst e; rw [h] at hx; cases hx
      simp [update, hne, h]

/-- A read at a point that the table holds gives that value. -/
theorem ro_read_val {z : Point G} {T : BTab G} {v : z.Ans} (h : T z = some v) :
    ∀ r ∈ (lawWith (RO G) (read z) T).support, r.1 = v := by
  intro r hr
  have e : lawWith (RO G) (read z) T = PMF.pure (v, T) := by
    show lawWith (RO G) (Prog.ask z Prog.ret) T = _
    simp only [lawWith, RO, Env.random, h, PMF.pure_bind]; rfl
  rw [e, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]

/-- Each value that `each` collects is a result of its action from a table that extends the first. -/
theorem ro_each_val {β : Type} : ∀ (n : ℕ) (f : Fin n → O G β) (T : BTab G), ∀ r ∈ (lawWith (RO G) (each n f) T).support,
    ∀ j, ∃ T' : BTab G, (∀ z v, T z = some v → T' z = some v) ∧ ∃ r' ∈ (lawWith (RO G) (f j) T').support, r'.1 = r.1 j
  | 0, f, T, r, hr, j => j.elim0
  | n + 1, f, T, r, hr, j => by
    simp only [each] at hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r2, hr2, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    subst hr
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact ⟨T, fun _ _ h => h, r1, hr1, rfl⟩
    · obtain ⟨T', hT', r', hr', e⟩ := ro_each_val n (fun i => f i.succ) r1.2 r2 hr2 j'
      exact ⟨T', fun z v h => hT' z v (ro_keep (f 0) T r1 hr1 z v h), r', hr', by simpa using e⟩


theorem ro_each3_draw (T : BTab G) (κ : Fin G.U) (i : Party G) (a : Lot G) (v : G.Bits × Op)
    (h : T (.draw (κ, i, a) 0) = some v) :
    ∀ r ∈ (lawWith (RO G) (each G.U fun κ => each G.N fun i => each G.Λ fun a => read (.draw (κ, i, a) 0)) T).support,
      r.1 κ i a = v := by
  intro r hr
  obtain ⟨T1, h1, r1, hr1, e1⟩ := ro_each_val G.U _ T r hr κ
  obtain ⟨T2, h2, r2, hr2, e2⟩ := ro_each_val G.N _ T1 r1 hr1 i
  obtain ⟨T3, h3, r3, hr3, e3⟩ := ro_each_val G.Λ _ T2 r2 hr2 a
  rw [← e1, ← e2, ← e3]
  exact ro_read_val (h3 _ _ (h2 _ _ (h1 _ _ h))) r3 hr3

theorem ro_each3_list0 (T : BTab G) (κ : Fin G.U) (i : Party G) (a : Lot G) (v : Op)
    (h : T (.list κ i 0 a) = some v) :
    ∀ r ∈ (lawWith (RO G) (each G.U fun κ => each G.N fun i => each G.Λ fun a => read (.list κ i 0 a)) T).support,
      r.1 κ i a = v := by
  intro r hr
  obtain ⟨T1, h1, r1, hr1, e1⟩ := ro_each_val G.U _ T r hr κ
  obtain ⟨T2, h2, r2, hr2, e2⟩ := ro_each_val G.N _ T1 r1 hr1 i
  obtain ⟨T3, h3, r3, hr3, e3⟩ := ro_each_val G.Λ _ T2 r2 hr2 a
  rw [← e1, ← e2, ← e3]
  exact ro_read_val (h3 _ _ (h2 _ _ (h1 _ _ h))) r3 hr3

theorem ro_each2_master (T : BTab G) (κ : Fin G.U) (i : Party G) (h0 : 0 < G.Λ) (v : Op)
    (h : T (.list κ i 1 ⟨0, h0⟩) = some v) :
    ∀ r ∈ (lawWith (RO G) (each G.U fun κ => each G.N fun i =>
      if h : 0 < G.Λ then read (.list κ i 1 ⟨0, h⟩) else (pure 0 : O G Op)) T).support, r.1 κ i = v := by
  intro r hr
  obtain ⟨T1, h1, r1, hr1, e1⟩ := ro_each_val G.U _ T r hr κ
  obtain ⟨T2, h2, r2, hr2, e2⟩ := ro_each_val G.N _ T1 r1 hr1 i
  rw [← e1, ← e2]
  simp only [h0, dif_pos] at hr2
  exact ro_read_val (h2 _ _ (h1 _ _ h)) r2 hr2

/-- The components of the end reads, where the table holds a value. -/
theorem endReads_vals (T : BTab G) : ∀ r ∈ (lawWith (RO G) (endReads (G := G)) T).support,
    (∀ κ i a v, T (.draw (κ, i, a) 0) = some v → r.1.1 κ i a = v) ∧
    (∀ κ i a v, T (.list κ i 0 a) = some v → r.1.2.1 κ i a = v) ∧
    (∀ κ i (h0 : 0 < G.Λ) v, T (.list κ i 1 ⟨0, h0⟩) = some v → r.1.2.2.1 κ i = v) := by
  intro r hr
  unfold endReads at hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r1, hr1, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r2, hr2, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r3, hr3, hr⟩ := hr
  rw [mem_lawWith_seq] at hr; obtain ⟨r4, hr4, hr⟩ := hr
  rw [mem_lawWith_pure] at hr; subst hr
  refine ⟨fun κ i a v h => ro_each3_draw T κ i a v h r1 hr1, fun κ i a v h => ?_, fun κ i h0 v h => ?_⟩
  · exact ro_each3_list0 r1.2 κ i a v (ro_keep _ T r1 hr1 _ _ h) r2 hr2
  · exact ro_each2_master r2.2 κ i h0 v (ro_keep _ r1.2 r2 hr2 _ _ (ro_keep _ T r1 hr1 _ _ h)) r3 hr3

section EndMarg
variable {st : LState G} {T : BTab G}

theorem end_commit (hI : Inv st T) (κ : Fin G.U) (i : Party G) (a : Lot G) :
    mean (lawWith (RO G) (endReads (G := G)) T)
        (fun r => ind (st.lots κ i a = none ∧ st.own (.commit (κ, i, a) (r.1.1 κ i a).2) ≠ none)) ≤
      (∑ op : Op, ind (Pending st (.commit (κ, i, a) op))) / qq := by
  by_cases hl : st.lots κ i a = none
  · have hT := hI.lot κ i a hl
    refine (le_of_eq (ro_early Point.law (Point.draw (κ, i, a) 0) endReads T hT
      (φ := fun r => ind (st.lots κ i a = none ∧ st.own (.commit (κ, i, a) (r.1.1 κ i a).2) ≠ none))
      (fun _ _ _ => rfl))).trans ?_
    calc mean (Point.law (Point.draw (κ, i, a) 0 : Point G)) (fun v => mean (lawWith (RO G) endReads
          (update T (Point.draw (κ, i, a) 0) (some v))) fun r =>
            ind (st.lots κ i a = none ∧ st.own (.commit (κ, i, a) (r.1.1 κ i a).2) ≠ none))
        ≤ mean (unif (G.Bits × Op)) (fun v => ind (st.own (.commit (κ, i, a) v.2) ≠ none)) := by
          refine mean_mono _ fun v _ => mean_le _ fun r hr => ?_
          have e := (endReads_vals _ r hr).1 κ i a v (by simp [update])
          rw [e]; exact ind_mono fun h => h.2
      _ = (∑ op : Op, ind (Pending st (.commit (κ, i, a) op))) / qq := by
          rw [mean_unif_read (β := G.Bits) (fun op => st.own (.commit (κ, i, a) op) ≠ none)]
          refine congrArg (· / qq) (Finset.sum_congr rfl fun op _ => ?_)
          simp [Pending, Hidden, hl]
  · refine le_trans (le_of_eq ?_) bot_le
    simp [hl, ind]

theorem end_seed (hI : Inv st T) (κ : Fin G.U) (i : Party G) (a : Lot G) :
    mean (lawWith (RO G) (endReads (G := G)) T)
        (fun r => ind (st.seeds κ i a = none ∧ st.own (.draw (κ, i, a) (r.1.2.1 κ i a)) ≠ none)) ≤
      (∑ σ : Op, ind (Pending st (.draw (κ, i, a) σ))) / qq := by
  by_cases hs : st.seeds κ i a = none
  · have hT := hI.seed κ i a hs
    refine (le_of_eq (ro_early Point.law (Point.list κ i 0 a) endReads T hT
      (φ := fun r => ind (st.seeds κ i a = none ∧ st.own (.draw (κ, i, a) (r.1.2.1 κ i a)) ≠ none))
      (fun _ _ _ => rfl))).trans ?_
    calc mean (Point.law (Point.list κ i 0 a : Point G)) (fun v => mean (lawWith (RO G) endReads
          (update T (Point.list κ i 0 a) (some v))) fun r =>
            ind (st.seeds κ i a = none ∧ st.own (.draw (κ, i, a) (r.1.2.1 κ i a)) ≠ none))
        ≤ mean (unif Op) (fun v => ind (st.own (.draw (κ, i, a) v) ≠ none)) := by
          refine mean_mono _ fun v _ => mean_le _ fun r hr => ?_
          have e := (endReads_vals _ r hr).2.1 κ i a v (by simp [update])
          rw [e]; exact ind_mono fun h => h.2
      _ = (∑ σ : Op, ind (Pending st (.draw (κ, i, a) σ))) / qq := by
          rw [mean_unif, card_op]
          refine congrArg (· / qq) (Finset.sum_congr rfl fun σ _ => ?_)
          simp [Pending, Hidden, hs]
  · refine le_trans (le_of_eq ?_) bot_le
    simp [hs, ind]

theorem end_master (hI : Inv st T) (κ : Fin G.U) (i : Party G) :
    mean (lawWith (RO G) (endReads (G := G)) T)
        (fun r => ind (st.masters κ i = none ∧ ∃ a, st.own (.list κ i (r.1.2.2.1 κ i) a) ≠ none)) ≤
      (∑ p : Op × Lot G, ind (Pending st (.list κ i p.1 p.2))) / qq := by
  by_cases hm : st.masters κ i = none
  · by_cases h0 : 0 < G.Λ
    · have hT := hI.master κ i h0 hm
      refine (le_of_eq (ro_early Point.law (Point.list κ i 1 ⟨0, h0⟩) endReads T hT
        (φ := fun r => ind (st.masters κ i = none ∧ ∃ a, st.own (.list κ i (r.1.2.2.1 κ i) a) ≠ none))
        (fun _ _ _ => rfl))).trans ?_
      calc mean (Point.law (Point.list κ i 1 ⟨0, h0⟩ : Point G)) (fun v => mean (lawWith (RO G) endReads
            (update T (Point.list κ i 1 ⟨0, h0⟩) (some v))) fun r =>
              ind (st.masters κ i = none ∧ ∃ a, st.own (.list κ i (r.1.2.2.1 κ i) a) ≠ none))
          ≤ mean (unif Op) (fun v => ∑ a : Lot G, ind (st.own (.list κ i v a) ≠ none)) := by
            refine mean_mono _ fun v _ => mean_le _ fun r hr => ?_
            have e := (endReads_vals _ r hr).2.2 κ i h0 v (by simp [update])
            rw [e]
            calc ind (st.masters κ i = none ∧ ∃ a, st.own (.list κ i v a) ≠ none)
                ≤ ind (∃ a ∈ (univ : Finset (Lot G)), st.own (.list κ i v a) ≠ none) :=
                  ind_mono fun ⟨_, a, ha⟩ => ⟨a, mem_univ _, ha⟩
              _ ≤ _ := ind_exists_mem_le _ _
        _ = (∑ p : Op × Lot G, ind (Pending st (.list κ i p.1 p.2))) / qq := by
            rw [mean_sum]
            have h1 : ∀ a : Lot G, mean (unif Op) (fun m => ind (st.own (.list κ i m a) ≠ none)) =
                (∑ m : Op, ind (st.own (.list κ i m a) ≠ none)) / qq := by
              intro a; rw [mean_unif, card_op]
            rw [Finset.sum_congr rfl fun a _ => h1 a]
            simp only [div_eq_mul_inv]
            rw [← Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
            refine congrArg (· * qq⁻¹) (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_)
            simp [Pending, Hidden, hm]
    · refine le_trans (le_of_eq ?_) bot_le
      have : IsEmpty (Lot G) := ⟨fun a => by have := a.isLt; omega⟩
      simp [ind]
  · refine le_trans (le_of_eq ?_) bot_le
    simp [hm, ind]
end EndMarg

/-- The pending points of the three kinds are among all pending points. -/
theorem pend_sum (st : LState G) :
    (∑ p : Label G, ∑ op : Op, ind (Pending st (.commit p op))) + (∑ p : Label G, ∑ σ : Op, ind (Pending st (.draw p σ))) +
      (∑ q : Fin G.U × Party G, ∑ r : Op × Lot G, ind (Pending st (.list q.1 q.2 r.1 r.2))) ≤
      ∑' z, ind (Pending st z) := by
  let f : ((Label G × Op) ⊕ (Label G × Op)) ⊕ ((Fin G.U × Party G) × (Op × Lot G)) → Point G
    | .inl (.inl x) => .commit x.1 x.2
    | .inl (.inr x) => .draw x.1 x.2
    | .inr x => .list x.1.1 x.1.2 x.2.1 x.2.2
  have hf : Function.Injective f := by
    rintro ((⟨p, o⟩ | ⟨p, o⟩) | ⟨⟨κ, i⟩, ⟨m, a⟩⟩) ((⟨p', o'⟩ | ⟨p', o'⟩) | ⟨⟨κ', i'⟩, ⟨m', a'⟩⟩) h <;>
      simp only [f] at h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · injection h with h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
  have hl : (∑ x, ind (Pending st (f x))) ≤ ∑' z, ind (Pending st z) := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact ENNReal.tsum_comp_le_tsum_of_injective hf fun z => ind (Pending st z)
  refine le_trans (le_of_eq ?_) hl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [f, Fintype.sum_prod_type]

/-- **The end**: the chance of the hidden clauses over the end reads is at most the potential of the last state. -/
theorem end_bound (e : LEndingT G) (T : BTab G) (hI : Inv e.last T) :
    mean (lawWith (RO G) (endReads (G := G)) T) (fun r => ind (hidBad e r.1)) ≤ Ψ e.last := by
  set st := e.last with hst
  have hpt : ∀ r : EndVals G, ind (hidBad e r) ≤ ind (st.clash = true) +
      ((∑ p : Label G, ind (st.lots p.1 p.2.1 p.2.2 = none ∧ st.own (.commit p (r.1 p.1 p.2.1 p.2.2).2) ≠ none)) +
       (∑ p : Label G, ind (st.seeds p.1 p.2.1 p.2.2 = none ∧ st.own (.draw p (r.2.1 p.1 p.2.1 p.2.2)) ≠ none)) +
       (∑ q : Fin G.U × Party G, ind (st.masters q.1 q.2 = none ∧ ∃ a, st.own (.list q.1 q.2 (r.2.2.1 q.1 q.2) a) ≠ none))) := by
    intro r
    unfold hidBad
    refine (ind_or_le _ _).trans (add_le_add le_rfl ?_)
    refine (ind_or_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add ?_ ((ind_or_le _ _).trans (add_le_add ?_ ?_))
    · refine le_trans (ind_mono fun ⟨κ, i, a, _, _, h1, h2⟩ => ⟨(κ, i, a), mem_univ _, h1, h2⟩) (ind_exists_mem_le _ _)
    · refine le_trans (ind_mono fun ⟨κ, i, a, _, _, h1, h2⟩ => ⟨(κ, i, a), mem_univ _, h1, h2⟩) (ind_exists_mem_le _ _)
    · refine le_trans (ind_mono fun ⟨κ, i, a, _, _, h1, h2⟩ => ⟨(κ, i), mem_univ _, h1, a, h2⟩) (ind_exists_mem_le _ _)
  calc mean (lawWith (RO G) endReads T) (fun r => ind (hidBad e r.1))
      ≤ mean (lawWith (RO G) endReads T) (fun r => ind (st.clash = true) +
        ((∑ p : Label G, ind (st.lots p.1 p.2.1 p.2.2 = none ∧ st.own (.commit p (r.1.1 p.1 p.2.1 p.2.2).2) ≠ none)) +
         (∑ p : Label G, ind (st.seeds p.1 p.2.1 p.2.2 = none ∧ st.own (.draw p (r.1.2.1 p.1 p.2.1 p.2.2)) ≠ none)) +
         (∑ q : Fin G.U × Party G,
            ind (st.masters q.1 q.2 = none ∧ ∃ a, st.own (.list q.1 q.2 (r.1.2.2.1 q.1 q.2) a) ≠ none)))) :=
        mean_mono _ fun r _ => hpt r.1
    _ = ind (st.clash = true) +
        ((∑ p : Label G, mean (lawWith (RO G) endReads T) (fun r =>
            ind (st.lots p.1 p.2.1 p.2.2 = none ∧ st.own (.commit p (r.1.1 p.1 p.2.1 p.2.2).2) ≠ none))) +
         (∑ p : Label G, mean (lawWith (RO G) endReads T) (fun r =>
            ind (st.seeds p.1 p.2.1 p.2.2 = none ∧ st.own (.draw p (r.1.2.1 p.1 p.2.1 p.2.2)) ≠ none))) +
         (∑ q : Fin G.U × Party G, mean (lawWith (RO G) endReads T) (fun r =>
            ind (st.masters q.1 q.2 = none ∧ ∃ a, st.own (.list q.1 q.2 (r.1.2.2.1 q.1 q.2) a) ≠ none)))) := by
        rw [mean_add, mean_const, mean_add, mean_add, mean_sum, mean_sum, mean_sum]
    _ ≤ ind (st.clash = true) +
        ((∑ p : Label G, (∑ op : Op, ind (Pending st (.commit p op))) / qq) +
         (∑ p : Label G, (∑ σ : Op, ind (Pending st (.draw p σ))) / qq) +
         (∑ q : Fin G.U × Party G, (∑ r : Op × Lot G, ind (Pending st (.list q.1 q.2 r.1 r.2))) / qq)) := by
        gcongr with p _ p _ q _
        · exact end_commit hI p.1 p.2.1 p.2.2
        · exact end_seed hI p.1 p.2.1 p.2.2
        · exact end_master hI q.1 q.2
    _ ≤ Ψ st := by
        unfold Ψ
        gcongr
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
        gcongr
        exact pend_sum st

/-! ## The run -/
theorem readh_far (x : Bytes) : (read (.h x) : O G Out).Calls (fun z : Point G => !Far z) 0 :=
  Prog.Calls.call_zero (x := Point.h x) rfl 0

theorem keys_calls :
    Law.Calls (fun z : Point G => !Far z) (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x)) 0 := by
  have h : Prog.Calls (fun z : Point G => !Far z) (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x)) 0 := by
    simpa using Prog.Calls.each (n := G.N) (a := 0) fun _ =>
      Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by simpa using readh_far x) (Prog.Calls.none _ 0)
  exact h.law

theorem passes_calls (a : Rho × Mat) (pub : Keys G) (F : Forgery G) :
    Law.Calls (fun z : Point G => !Far z) (passes a pub F) 0 := by
  unfold passes
  refine (Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) ?_
    (fun _ => Prog.Calls.pure _ _) (by simp)) (by simp)).law
  · simpa using Prog.Calls.each (n := G.D) (a := 0) fun _ =>
      Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by simpa using readh_far x) (Prog.Calls.none _ 0)
  · simpa using Prog.Calls.accepts (k := 0) (o := fun z : Point G => !Far z) (fun x => readh_far x) 55 F.pk _ F.sig

theorem psi_empty : Ψ (LState.empty : LState G) = 0 := by
  simp [Ψ, Pending, LState.empty, ind]

theorem inv_empty : Inv (LState.empty : LState G) (fun _ => none) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The run of the lazy game**: the potential at its end is at most `(qh + qm D)/q^17` in the mean, and the invariant
holds there. -/
theorem run_bound (𝒜 : Adversary G) (qh qm : ℕ) (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh)
    (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (a : Rho × Mat) :
    mean (lawWith (RO G) (lPlayT a 𝒜) (fun _ => none)) (fun r => Ψ r.1.last) ≤ qh * (1 / qq) + qm * (G.D * (1 / qq)) ∧
      ∀ r ∈ (lawWith (RO G) (lPlayT a 𝒜) (fun _ => none)).support, Inv r.1.last r.2 := by
  unfold lPlayT
  constructor
  · erw [mean_lawWith_seq]
    refine mean_le _ fun k hk => ?_
    have hI1 : Inv LState.empty k.2 := inv_prog keys_calls inv_empty k hk
    erw [mean_lawWith_seq]
    have hs := serve_moves a (fun i => (k.1 i).2) (𝒜 (a, fun i => (k.1 i).1)) qh qm (h1 _).law (h2 _).law
      LState.empty [] k.2 hI1
    refine le_trans (mean_mono _ fun r _ => ?_) (hs.1.trans (by rw [psi_empty, zero_add]))
    erw [mean_lawWith_seq]
    refine mean_le _ fun x _ => ?_
    erw [mean_lawWith_pure]
  · intro r hr
    erw [mem_lawWith_seq] at hr; obtain ⟨k, hk, hr⟩ := hr
    have hI1 : Inv LState.empty k.2 := inv_prog keys_calls inv_empty k hk
    erw [mem_lawWith_seq] at hr; obtain ⟨r2, hr2, hr⟩ := hr
    have hs := (serve_moves a (fun i => (k.1 i).2) (𝒜 (a, fun i => (k.1 i).1)) qh qm (h1 _).law (h2 _).law
      LState.empty [] k.2 hI1).2 r2 hr2
    erw [mem_lawWith_seq] at hr; obtain ⟨r3, hr3, hr⟩ := hr
    erw [mem_lawWith_pure] at hr; subst hr
    exact inv_prog (passes_calls _ _ _) hs r3 hr3
end Freshet.Dealing.Clash
