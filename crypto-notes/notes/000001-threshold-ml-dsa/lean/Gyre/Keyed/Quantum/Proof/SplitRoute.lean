import Gyre.Keyed.Quantum.Proof.SplitTools
import Gyre.Keyed.Quantum.Proof.Sound
/-! # One table is many, on a partition of the inputs -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

abbrev Pair (p : Setup) := (Party p → Key) × (Party p → Key)
abbrev One (p : Setup) (π : Primitives) := Prog (In p π ⊕ Address p) (Two In.Out fun _ => Pair p)
abbrev law₁ : (x : In p π ⊕ Address p) → PMF (Two In.Out (fun _ => Pair p) x) := Late.both In.law fun _ => unif _
abbrev Cell (p : Setup) (π : Primitives) := Late.In (kinds p π) ⊕ Side p π
abbrev Cell.Out : Cell p π → Type := Two Late.In.Out Side.Out
abbrev Aux (p : Setup) := Bool × Digest × Party p × Party p
abbrev Col (p : Setup) := Option Key × Digest × Digest × Fin (p.N + 1) × Party p × Party p
variable (z : Seeds p.N π) (ν : ℕ → Digest) (K : Address p → Pair p) (h : Aux p → Key)
def spread' : (y : In p π ⊕ Address p) → Tabs p π (Two In.Out (fun _ => Pair p) y)
  | .inl (.nonce n i t e) => pub (.nonce n i t e) | .inl x => look z ν True False .empty x | .inr a => drawn a
def keys₁ : Route (Two (In.Out (p := p) (π := π)) fun _ : Address p => Pair p) (In.Out (p := p) (π := π)) fun _ : Address p => Pair p := fun y => ⟨y, id⟩
def keys₂ : Route (Cell.Out (p := p) (π := π)) (Cell.Out (p := p) (π := π)) fun _ : Address p => Pair p
  | .inr (.inr (.inr a)) => ⟨.inr a, id⟩ | y => ⟨.inl y, id⟩
def Mine (k : Key) (sid : Digest) (i l : Party p) : Prop := i ∉ p.C ∧ (K (sid, i)).1 l = k
def aux₁ : Route (In.Out (p := p) (π := π)) (In.Out (p := p) (π := π)) fun _ : Aux p => Key
  | .half k sid i l => if Mine K k sid i l then ⟨.inr (true, sid, i, l), id⟩ else ⟨.inl (.half k sid i l), id⟩
  | .tagKey k sid i l => if Mine K k sid i l then ⟨.inr (false, sid, i, l), id⟩ else ⟨.inl (.tagKey k sid i l), id⟩
  | y => ⟨.inl y, id⟩
def aux₂ : Route (Cell.Out (p := p) (π := π)) (Cell.Out (p := p) (π := π)) fun _ : Aux p => Key
  | .inr (.inr (.inl (.half k sid i l))) => if Mine K k sid i l then ⟨.inr (true, sid, i, l), id⟩ else ⟨.inl (.inr (.inr (.inl (.half k sid i l)))), id⟩
  | .inr (.inr (.inl (.tagKey k sid i l))) =>
    if Mine K k sid i l then ⟨.inr (false, sid, i, l), id⟩ else ⟨.inl (.inr (.inr (.inl (.tagKey k sid i l)))), id⟩
  | y => ⟨.inl y, id⟩
def pads₂ : Route (Cell.Out (p := p) (π := π)) (Cell.Out (p := p) (π := π)) fun _ : Col p × Fin (2 ^ 25) => Fq
  | .inl (.pad k sid d u i l) => ⟨.inr ((k, sid, d, u.1, i, l), u.2), id⟩ | y => ⟨.inl y, id⟩
def pads₁ : Route (In.Out (p := p) (π := π)) (Cell.Out (p := p) (π := π)) fun _ : Col p => Long :=
  let hid (x : In p π) : (c : Cell p π ⊕ Col p) × (Two Cell.Out (fun _ => Long) c → x.Out) := ⟨.inl (.inr (.inr (.inl x))), id⟩
  let opn (x : In p π) : (c : Cell p π ⊕ Col p) × (Two Cell.Out (fun _ => Long) c → x.Out) := ⟨.inl (.inr (.inl x)), id⟩
  fun
  | .mask b k ct sid i l κ => if b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some k then hid _ else opn _
  | .kappa k sid i l => if Mine K k sid i l then hid _ else ⟨.inl (.inl (.kappa k sid i l)), id⟩
  | .stream k sid i l => if Mine K k sid i l then hid _ else ⟨.inl (.inl (.stream k sid i l)), id⟩
  | .tag k sid i l y => if i ∉ p.C ∧ k = h (false, sid, i, l) then ⟨.inl (.inr (.inr (.inl (.tag 0 sid i l y)))), id⟩ else opn _
  | .pad k sid i l d b => if e : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ k = h (true, sid, i, l) + h (true, sid, l, i) then
      ⟨.inr (none, sid, d, ⟨b, e.1⟩, i, l), id⟩ else if e : b < p.N + 1 ∧ (i ∈ p.C ∨ l ∈ p.C) then ⟨.inr (some k, sid, d, ⟨b, e.1⟩, i, l), id⟩ else opn _
  | .coin d => ⟨.inl (.inl (.challenge d)), id⟩ | .hash x => ⟨.inl (.inl (.hash x)), id⟩
  | x => opn x
theorem keys₂_inj : Injective fun y : Cell p π => (keys₂ y).1 := by
  rintro (a | a | a | a) (b | b | b | b) e <;> simp_all [keys₂]
theorem aux₁_inj : Injective fun y : In p π => (aux₁ K y).1 := by
  intro a b e
  cases a <;> cases b <;> simp only [aux₁] at e <;> (try split_ifs at e) <;> simp_all [Mine]
theorem aux₂_inj : Injective fun y : Cell p π => (aux₂ K y).1 := by
  have back (y : Cell p π) : (aux₂ K y).1 = .inl y ∨ ∃ x, y = .inr (.inr (.inl x)) ∧ ∃ a, (aux₁ K x).1 = .inr a ∧ (aux₂ K y).1 = .inr a := by
    rcases y with a | a | a | a <;> try exact .inl rfl
    cases a <;> try exact .inl rfl
    all_goals simp only [aux₂]; split_ifs with c; exacts [.inr ⟨_, rfl, _, by simp [aux₁, c], rfl⟩, .inl rfl]
  intro a b e
  rcases back a with u | ⟨x, rfl, c, u, u'⟩ <;> rcases back b with v | ⟨y, rfl, d, v, v'⟩ <;> simp_all
  exact aux₁_inj K (u.trans v.symm)
theorem pads₂_inj : Injective fun y : Cell p π => (pads₂ y).1 := by
  rintro (a | a) (b | b) e
  · cases a <;> cases b <;> simp_all [pads₂, Prod.ext_iff]
  · cases a <;> simp_all [pads₂]
  · cases b <;> simp_all [pads₂]
  · simp_all [pads₂]
theorem pads₁_inj : Injective fun y : In p π => (pads₁ z K h y).1 := by
  intro a b e
  cases a <;> cases b <;> simp only [pads₁] at e <;> (try split_ifs at e) <;> simp_all
variable (G : Col p → Long)
def thrice (c : Tabs p π α) : Tabs p π α := ((c.via (keys₂.read K)).via ((aux₂ K).read h)).via (pads₂.read fun a => G a.1 a.2)
theorem thrice_ite (c : Prop) [Decidable c] (a b : Tabs p π α) : thrice K h G (if c then a else b) = if c then thrice K h G a else thrice K h G b :=
  apply_ite _ _ _ _
theorem thrice_drawn {β : Type} (a) (f : _ → Tabs p π β) : thrice K h G (drawn a >>= f) = thrice K h G (f (K a)) := rfl
theorem thrice_aux {β : Type} (x : In p π) (f : _ → Tabs p π β) (v) (e : spot h (aux₂ K (.inr (.inr (.inl x)))) = pure v) :
    thrice K h G (priv x >>= f) = thrice K h G (f v) := by
  have : ((priv x).via (keys₂.read K)).via ((aux₂ K).read h) = pure v := by
    refine Eq.trans ?_ e
    cases x <;> exact bind_pure (spot h (aux₂ K _))
  simp only [thrice, via_bind, this, via_pure, pure_bind]
theorem thrice_column (k sid d b i l) : thrice K h G (column (π := π) k sid d b i l) = pure (G (k, sid, d, b, i, l)) := by
  simp only [thrice, column, via_each]; exact each_pure _
theorem first_two (x : In p π) : (keys₁.read K (.inl x)).via ((aux₁ K).read h) = spot h (aux₁ K x) := bind_pure (spot h (aux₁ K x))
theorem reads_eq (y : In p π ⊕ Address p) :
    (((keys₁.read K y).via ((aux₁ K).read h)).via ((pads₁ z K h).read G)) = thrice K h G (spread' z ν y) := by
  rcases y with x | a
  swap; · rfl
  rw [first_two]
  have last (x : In p π) : (spot h (⟨.inl x, id⟩ : (y : In p π ⊕ Aux p) × (Two In.Out (fun _ => Key) y → x.Out))).via ((pads₁ z K h).read G) =
    spot G (pads₁ z K h x) := bind_pure (spot G (pads₁ z K h x))
  cases x
  case nonce | coin | hash => rfl
  case mask b k ct sid i l κ =>
    refine (last _).trans ?_
    simp only [spread', look, true_and, pads₁, spot_ite, thrice_ite]; rfl
  case kappa k sid i l | stream k sid i l =>
    refine (last _).trans ?_
    simp only [spread', look, true_or, and_true, if_false, pads₁, spot_ite, thrice_ite, thrice_drawn, Mine]
    by_cases c : i ∈ p.C <;> simp only [c, not_true, not_false_eq_true, false_and, true_and, if_false, if_true]
    · rfl
    · split <;> rfl
  case half k sid i l =>
    simp only [spread', look, true_or, and_true, aux₁, spot_ite, via_ite, thrice_ite, thrice_drawn]
    by_cases c : Mine K k sid i l
    · rw [if_pos c, if_pos c.1, if_pos c.2]
      exact (thrice_aux K h G (.half k sid i l) (fun v => pure v) (h (true, sid, i, l)) (congrArg (spot h) (if_pos c))).symm
    · rw [if_neg c]
      by_cases c₁ : i ∉ p.C
      · rw [if_pos c₁, if_neg fun e => c ⟨c₁, e⟩]; rfl
      · rw [if_neg c₁]; rfl
  case tagKey k sid i l =>
    simp only [spread', look, true_or, and_true, aux₁, spot_ite, via_ite, thrice_ite, thrice_drawn]
    by_cases c : Mine K k sid i l
    · rw [if_pos c, if_pos c.1, if_pos c.2]
      exact (thrice_aux K h G (.tagKey k sid i l) (fun v => pure v) (h (false, sid, i, l)) (congrArg (spot h) (if_pos c))).symm
    · rw [if_neg c]
      by_cases c₁ : i ∉ p.C
      · rw [if_pos c₁, if_neg fun e => c ⟨c₁, e⟩]; rfl
      · rw [if_neg c₁]; rfl
  case tag k sid i l y =>
    refine (last _).trans ?_
    simp only [spread', look, true_or, and_true, pads₁, spot_ite, thrice_ite, thrice_drawn]
    by_cases c : i ∈ p.C
    · simp only [c, not_true, false_and, if_false]; rfl
    · rw [if_pos c, thrice_aux K h G _ _ (h (false, sid, i, l)) (congrArg _ (if_pos ⟨c, rfl⟩)), thrice_ite]
      simp only [c, not_false_eq_true, true_and]; rfl
  case pad k sid i l d b =>
    refine (last _).trans ?_
    have pb : ¬ (b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ k = h (true, sid, i, l) + h (true, sid, l, i)) →
        spot G (pads₁ z K h (.pad k sid i l d b)) = thrice K h G (pub (.pad k sid i l d b)) := fun c => by
      simp only [pads₁, pub, dif_neg c]
      split
      · exact (thrice_column ..).symm
      · rfl
    simp only [spread', look, true_or, and_true]
    split
    · rename_i c
      rw [thrice_drawn, thrice_aux K h G _ _ (h (true, sid, i, l)) (congrArg _ (if_pos ⟨c.2.2.1, rfl⟩)), thrice_drawn,
        thrice_aux K h G _ _ (h (true, sid, l, i)) (congrArg _ (if_pos ⟨c.2.2.2, rfl⟩)), thrice_ite]
      split
      · rename_i e
        simp only [pads₁]
        rw [dif_pos ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, e⟩]
        exact (thrice_column ..).symm
      · rename_i e; exact pb fun a => e a.2.2.2.2
    · rename_i c; exact pb fun a => c ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩
theorem route (c : One p π α) (φ : α → ℝ≥0∞) :
    mean (lazy law₁ c fun _ => none) φ = mean (lazy law₂ (c.via (spread' z ν)) fun _ => none) φ := by
  rw [split_off law₁ In.law keys₁ (fun _ _ e => e) (fun _ => PMF.map_id _),
    split_off law₂ law₂ keys₂ keys₂_inj (by rintro (a | a | a | a) <;> exact PMF.map_id _)]
  refine congrArg _ (funext fun K => ?_)
  rw [split_off In.law In.law (aux₁ K) (aux₁_inj K) (fun y => by cases y <;> first | exact PMF.map_id _ | exact .ite (PMF.map_id _) (PMF.map_id _)),
    split_off law₂ law₂ (aux₂ K) (aux₂_inj K) (by
      rintro (a | a | a | a) <;> try exact PMF.map_id _
      cases a <;> first | exact PMF.map_id _ | exact .ite (PMF.map_id _) (PMF.map_id _))]
  refine congrArg _ (funext fun h => ?_)
  rw [split_off In.law law₂ (pads₁ z K h) (pads₁_inj z K h) (fun y => by
      cases y
      case pad => simp only [pads₁]; split; exact PMF.map_id _; split <;> exact PMF.map_id _
      all_goals first | exact PMF.map_id _ | exact .ite (PMF.map_id _) (PMF.map_id _)),
    split_off law₂ law₂ pads₂ pads₂_inj (by
      rintro (a | a) <;> try exact PMF.map_id _
      cases a <;> exact PMF.map_id _)]
  refine Eq.trans (congrArg _ (funext fun G => ?_)) (by convert mean_unif_congr (Equiv.curry (Col p) (Fin (2 ^ 25)) Fq).symm _)
  simp only [via_via]
  congr 3; funext y
  have := reads_eq z ν K h G y
  simp only [thrice, via_via] at this
  exact this
end Gyre.Keyed.Typed.Lifted
