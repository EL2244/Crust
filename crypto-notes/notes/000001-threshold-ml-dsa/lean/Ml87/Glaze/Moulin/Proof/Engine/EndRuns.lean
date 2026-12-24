import Ml87.Glaze.Moulin.Proof.Engine.EndRel
-- A copy of `Moulin.Proof.Engine.EndRuns`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι : Type} {κ : Dist → ℝ≥0∞} {m : Bool} {b : ℝ≥0∞}

def Still (p : PartyProg G α) : Prop := p.Calls (· matches .send _) 0
theorem Still.bind {p : PartyProg G α} {f : α → PartyProg G β} (hp : Still p) (hf : ∀ a, Still (f a)) : Still (p >>= f) :=
  Shared.Circuit.Calls.bind (m := 0) (m' := 0) hp fun a _ => hf a
theorem Still.pure (a : α) : Still (G := G) (Pure.pure a) := trivial
theorem Still.map {p : PartyProg G α} (hp : Still p) (f : α → β) : Still (f <$> p) := hp.bind fun _ => .pure _
theorem Still.each {n : ℕ} {p : Fin n → PartyProg G α} (hp : ∀ i, Still (p i)) : Still (Common.each n p) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hp 0).bind fun _ => (ih fun i => hp i.succ).bind fun _ => .pure _
theorem Still.family [Fintype ι] {p : ι → PartyProg G α} (hp : ∀ i, Still (p i)) : Still (Engine.family p) :=
  (Still.each fun _ => hp _).map _
theorem Still.elt {p : PartyProg G ℤ} (hp : Still p) (d : ℕ) : Still (Engine.elt d p) := (Still.each fun _ => hp).map _
theorem Still.draw (l : Dist) : Still (Engine.draw (G := G) l) := ⟨le_rfl, fun _ => trivial⟩
theorem Still.below (N : ℕ) : Still (G := G) (Engine.below N) := fun _ => trivial
attribute [local irreducible] Engine.elt Engine.family Still in
theorem Still.drawn (j : Party G) : Still (Engine.drawn j) := by
  have one (d : ℕ) (p : Prop) : Still (if p then Engine.elt d (Engine.draw (G := G) .small) else Pure.pure 0) := by
    split
    exacts [(Still.draw _).elt _, .pure _]
  have e (l : Dist) : Still (Engine.elt 1 (Engine.draw (G := G) l)) := (Still.draw l).elt 1
  refine Still.bind (((Still.family fun _ => one _ _).bind fun _ => (Still.family fun _ => one _ _).bind fun _ => .pure _) :
    Still (secrets j .small)) fun _ => (Still.family fun _ => e _).bind fun _ => (Still.family fun _ => e _).bind fun _ =>
    (Still.family fun _ => e _).bind fun _ => (Still.family fun _ => .family fun _ => .draw _).bind fun _ =>
    (Still.family fun _ => .family fun _ => (Still.below _).map _).bind fun _ =>
    (Still.family fun _ => .family fun _ => .draw _).bind fun _ => (Still.family fun _ => (Still.below _).elt _).bind fun _ =>
    Still.bind (Still.bind ?_ fun _ => (Still.family fun _ => .draw _).bind fun _ => .pure _) fun _ => .pure _
  unfold Still; exact fun _ => trivial

def rest (κ : Dist → ℝ≥0∞) (r : α ⊕ Sent G × (Got G → PartyProg G α)) : ℝ≥0∞ := r.elim 0 fun y => ⨆ g, cost κ (y.2 g)
theorem advance_paid (p : PartyProg G α) (e : ℝ≥0∞) (hb : cost κ p + e ≤ b) :
    Rel κ m (fun r b' => rest κ r + e ≤ b' ∧ (Still p → r.isLeft)) b (advance (F := F) m p) (advance true p) := by
  suffices ∀ (q : Prop), (q → Still p) →
    Rel κ m (fun r b' => rest κ r + e ≤ b' ∧ (q → r.isLeft)) b (advance (F := F) m p) (advance true p) from this _ id
  intro q hq
  induction p generalizing b with
  | ret a => exact .ret ⟨hb, fun _ => rfl⟩
  | coin n k ih => exact .coin fun i => ih i (le_trans (by gcongr; exact le_iSup (fun i => cost κ (k i)) i) hb) (hq · i)
  | ask x k ih =>
    cases x with
    | draw l =>
      exact .paid (b' := (⨆ z, cost κ (k z)) + e) (by rwa [← add_assoc]) fun z =>
        ih z (by gcongr; exact le_iSup (fun z => cost κ (k z)) z) fun h => (hq h).2 z
    | send x => exact .ret ⟨hb, fun h => absurd (hq h).1 (by simp)⟩
theorem advance_free {e : Bool} (he : ¬ (m ∧ e)) (p : PartyProg G α) : Quiet κ m (advance (F := F) e p) := by
  induction p with
  | ret a => exact .pure _
  | coin n k ih => exact fun b => .coin fun i => ih i b
  | ask x k ih =>
    cases x with
    | draw l => exact (Quiet.call (x := .draw e l) he).bind ih
    | send x => exact .pure _

variable (κ) (paid : Finset ℕ) (B : ℝ≥0∞)
def left (a : Run G) : ℝ≥0∞ := if a.Leads then a.wait.elim 0 fun y => ⨆ r, cost κ (y.2 r).run else 0
def owed (l : List (Run G)) : ℝ≥0∞ := ∑ c ∈ paid, l[c]?.elim B (left κ)
variable {κ paid B}
theorem owed_split (l : List (Run G)) (c : ℕ) :
    owed κ paid B l = (if c ∈ paid then l[c]?.elim B (left κ) else 0) + owed κ (paid.erase c) B l := by
  unfold owed; split
  · exact (add_sum_erase _ (fun c => l[c]?.elim B (left κ)) ‹_›).symm
  · rw [erase_eq_of_notMem ‹_›, zero_add]
theorem owed_set {l : List (Run G)} {c : ℕ} (hc : c < l.length) (a : Run G) :
    owed κ paid B (l.set c a) = (if c ∈ paid then left κ a else 0) + owed κ (paid.erase c) B l := by
  rw [owed_split _ c, List.getElem?_set_self hc]
  congr 1
  exact sum_congr rfl fun d hd => by rw [List.getElem?_set_ne (ne_of_mem_erase hd).symm]
theorem owed_drop {l : List (Run G)} {c : ℕ} (hc : c < l.length) (a : Run G) :
    owed κ paid B (l.set c { a with wait := none }) ≤ owed κ paid B l := by
  rw [owed_set hc, owed_split (paid := paid) l c]; gcongr; simp [left]
theorem owed_append (l : List (Run G)) (a : Run G) :
    owed κ (paid.erase l.length) B (l ++ [a]) = owed κ (paid.erase l.length) B l := sum_congr rfl fun d hd => by
  rcases (ne_of_mem_erase hd).lt_or_gt with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none h.le]

variable {ρ : Rules G} {μ : Mode F} {exact : ℕ → Bool}
def Flags (m : Bool) (paid : Finset ℕ) (ρ : Rules G) (μ : Mode F) (exact : ℕ → Bool) : Prop :=
  ∀ c < ρ.nb, if c ∈ paid then μ.exact c = m ∧ exact c else exact c = μ.exact c ∧ ¬ (m ∧ μ.exact c)
theorem Flags.advance (hf : Flags m paid ρ μ exact) {c : ℕ} (hc : c < ρ.nb) (h : Prop) {d : Decidable h} (p : PartyProg G α) (e : ℝ≥0∞)
    (hb : (if c ∈ paid ∧ h then cost κ p else 0) + e ≤ b) :
    Rel κ m (fun r b' => (if c ∈ paid ∧ h then rest κ r else 0) + e ≤ b' ∧ (c ∈ paid ∧ h → Still p → r.isLeft) ∧
      (¬ (c ∈ paid ∧ h) → b' = b)) b (Engine.advance (F := F) (@decide h d && μ.exact c) p) (Engine.advance (@decide h d && exact c) p) := by
  have hf := hf c hc
  by_cases hp : c ∈ paid ∧ h
  · rw [if_pos hp.1] at hf
    simp only [hp, hf, and_self, if_true, decide_true, Bool.true_and, true_imp_iff, not_true, false_imp_iff, and_true] at hb ⊢
    exact advance_paid p e hb
  · have : (@decide h d && exact c) = (@decide h d && μ.exact c) ∧ ¬ (m ∧ (@decide h d && μ.exact c)) := by
      by_cases hh : h
      · rw [if_neg fun h' => hp ⟨h', hh⟩] at hf; simpa [hh] using hf
      · simp [hh]
    rw [this.1]; rw [if_neg hp] at hb
    exact (advance_free this.2 p b).imp fun _ _ h => ⟨by rwa [if_neg hp, h], fun h' => absurd h' hp, fun _ => h⟩
def Funded (κ : Dist → ℝ≥0∞) (paid : Finset ℕ) (B : ℝ≥0∞) (ρ : Rules G) (w : World G) (b : ℝ≥0∞) : Prop :=
  w.runs.length ≤ ρ.nb ∧ owed κ paid B w.runs ≤ b
theorem Flags.settle (hf : Flags m paid ρ μ exact) {w : World G} (hw : w.runs.length ≤ ρ.nb) {c : ℕ}
    (hc : c < w.runs.length) (a : Run G) (p : Steps G (Kept G))
    (hb : (if c ∈ paid ∧ a.Leads then cost κ p.run else 0) + owed κ (paid.erase c) B w.runs ≤ b) :
    Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (w.settle μ c a p) (w.settle { μ with exact := exact } c a p) := by
  refine (hf.advance (hc.trans_le hw) a.Leads p.run _ hb).bind ?_
  have stop (a' : Run G) (ha : a'.wait = none) (τ : List (Tag G)) {b' x} (h : x + owed κ (paid.erase c) B w.runs ≤ b') :
      Funded κ paid B ρ { w with runs := w.runs.set c a', tags := τ } b' :=
    ⟨by simpa using hw, by
      rw [owed_set hc]; refine le_trans ?_ h; gcongr; simp [left, ha]⟩
  rintro ((_ | kept) | ⟨x, k⟩) b' ⟨h, -⟩
  · exact .ret (stop _ rfl _ h)
  · refine .ret ?_
    dsimp only; split <;> exact stop _ rfl _ h
  · refine .ret ⟨by simpa using hw, ?_⟩
    rw [owed_set hc]; refine le_trans (le_of_eq ?_) h
    congr 1
    by_cases h1 : c ∈ paid <;> by_cases h2 : a.Leads <;> simp only [h1, h2, left, and_self, and_true, and_false, if_true, if_false]
    · exact if_pos h2
    · exact if_neg h2
theorem four_rel (w : World G) (d : Digest G) :
    Rel κ m (fun r b' => b' = b ∧ r.2.runs = w.runs) b (w.four μ d) (w.four { μ with exact := exact } d) := by
  unfold World.four; split
  · exact .ret ⟨rfl, rfl⟩
  · exact (Quiet.inTop _ b).map fun _ _ h => ⟨h, rfl⟩
end Moulin.Engine.End
