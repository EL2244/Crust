import ExactSeeds.Prep.Statement.Wiring
/-! # The values of wires and gates

A *world* fixes the runs, what is public in them, and all gates of the program. A wire *holds* a signal if it has this value after each
round from its own on. `Builds p Q` says that the result of `p` meets `Q` where its gates are those of the world, and that its gates have
short factors. `Costs` counts gates and products. -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

structure World (V A : Type) where
  Ω : Type
  view : ℕ → Ω → V
  input : A → Ω → Bit
  enters : A → ℕ
  F : ℕ → Gate V A
  cap : ℕ
variable {V A α β γ ι : Type}
namespace World
variable (W : World V A)
def level : A ⊕ ℕ → ℕ := Sum.elim W.enters fun i => (W.F i).round
/-- The value of a wire after round `τ`, on the values `s` of gates. -/
def evalOn (s : ℕ → Bit) (τ : ℕ) (ω : W.Ω) (w : Wire V A) : Bit :=
  (((w.terms (W.view τ ω)).filter (W.level · ≤ τ)).map (Sum.elim (W.input · ω) s)).sum + w.const (W.view τ ω)
def gateOn (s : ℕ → Bit) (τ : ℕ) (ω : W.Ω) (g : Gate V A) : Bit :=
  (g.prods.map fun t => W.evalOn s τ ω t.1 * W.evalOn s τ ω t.2).sum + W.evalOn s τ ω g.lin
def thru (ω : W.Ω) : ℕ → ℕ → Bit
  | 0 => 0
  | ρ + 1 => fun i => if (W.F i).round = ρ + 1 then W.gateOn (thru ω ρ) ρ ω (W.F i) else thru ω ρ i
/-- The value of a gate. -/
def val (ω : W.Ω) (i : ℕ) : Bit := W.thru ω (W.F i).round i
def ev (τ : ℕ) (ω : W.Ω) (w : Wire V A) : Bit := W.evalOn (W.val ω) τ ω w
theorem thru_eq (ω : W.Ω) {ρ i : ℕ} (h : (W.F i).round ≤ ρ) : W.thru ω ρ i = W.val ω i := by
  induction ρ, h using Nat.le_induction with
  | base => rfl
  | succ ρ h ih => exact (if_neg (by omega)).trans ih
theorem evalOn_congr {s s' : ℕ → Bit} {τ : ℕ} (h : ∀ i, (W.F i).round ≤ τ → s i = s' i) (ω w) :
    W.evalOn s τ ω w = W.evalOn s' τ ω w := by
  refine congrArg (fun x : Multiset Bit => x.sum + _) (Multiset.map_congr rfl fun y hy => ?_)
  rcases y with a | i
  exacts [rfl, h i (Multiset.mem_filter.1 hy).2]
theorem val_eq (ω : W.Ω) {i ρ : ℕ} (h : (W.F i).round = ρ + 1) : W.val ω i = W.gateOn (W.val ω) ρ ω (W.F i) := by
  rw [val, h, thru]
  simp only [if_pos h, gateOn, W.evalOn_congr (fun i hi => W.thru_eq ω hi)]
/-- From round `τ` on, the function of the public values gives `c`. -/
def Reads (τ : ℕ) (p : V → γ) (c : W.Ω → γ) : Prop := ∀ t, τ ≤ t → ∀ ω, p (W.view t ω) = c ω
end World

variable {W : World V A} {τ τ' m m' : ℕ} {a b : Wire V A} {f g : W.Ω → Bit}
/-- The wire is ready after round `τ`, has at most `m` terms, and has the value `g`. -/
structure Holds (W : World V A) (τ m : ℕ) (w : Wire V A) (g : W.Ω → Bit) : Prop where
  ready : w.ready ≤ τ
  few : ∀ v, (w.terms v).card ≤ m
  value : ∀ t, w.ready ≤ t → ∀ ω, W.ev t ω w = g ω
namespace Holds
theorem le (h : Holds W τ m a f) (le : τ ≤ τ' ∧ m ≤ m' := by omega) : Holds W τ' m' a f :=
  ⟨h.ready.trans le.1, fun v => (h.few v).trans le.2, h.value⟩
theorem congr (h : Holds W τ m a f) (e : ∀ ω, g ω = f ω) : Holds W τ m a g := (funext e : g = f) ▸ h
theorem zero : Holds W τ m 0 fun _ => 0 := ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => add_zero (0 : Bit)⟩
theorem of_zero (e : ∀ ω, g ω = 0) : Holds W τ m 0 g := zero.congr e
theorem one : Holds W τ m 1 fun _ => 1 := ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => zero_add (1 : Bit)⟩
theorem input (x : A) {e : ℕ} (he : W.enters x = e) : Holds W e 1 (.input e x) (W.input x) :=
  ⟨le_rfl, fun _ => le_rfl, fun t ht ω => by
    have : W.level (.inl x) ≤ t := he.le.trans ht
    simp [World.ev, World.evalOn, Wire.input, Multiset.filter_singleton, this]⟩
theorem add (ha : Holds W τ m a f) (hb : Holds W τ' m' b g) : Holds W (max τ τ') (m + m') (a + b) fun ω => f ω + g ω :=
  ⟨max_le_max ha.ready hb.ready, fun v => (Multiset.card_add ..).trans_le (Nat.add_le_add (ha.few v) (hb.few v)), fun t ht ω => by
    rw [← ha.value t (le_of_max_le_left ht), ← hb.value t (le_of_max_le_right ht)]
    change (((a.terms _ + b.terms _).filter _).map _).sum + (a.const _ + b.const _) = _
    simp only [Multiset.filter_add, Multiset.map_add, Multiset.sum_add, World.ev, World.evalOn]
    ring⟩
theorem one_add (h : Holds W τ m a f) : Holds W τ m (1 + a) fun ω => 1 + f ω := ((one (τ := 0) (m := 0)).add h).le
theorem sum (s : Finset ι) {w : ι → Wire V A} {f : W.Ω → ι → Bit} (h : ∀ i ∈ s, Holds W τ m (w i) (f · i)) :
    Holds W τ (#s * m) (.sum s w) fun ω => ∑ i ∈ s, f ω i := by
  refine ⟨Finset.sup_le fun i hi => (h i hi).ready, fun v => ?_, fun t ht ω => ?_⟩
  · simp only [Wire.sum, Finset.sum_apply, Multiset.card_sum]
    exact (sum_le_card_nsmul _ _ m fun i hi => (h i hi).few v).trans_eq (smul_eq_mul ..)
  · rw [← sum_congr rfl fun i hi => (h i hi).value t ((le_sup (f := fun i => (w i).ready) hi).trans ht) ω]
    simp only [World.ev, World.evalOn, Wire.sum, Finset.sum_apply, sum_add_distrib]
    refine congrArg (· + _) ?_
    clear h ht
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons i s hi ih => rw [sum_cons, sum_cons, Multiset.filter_add, Multiset.map_add, Multiset.sum_add, ih]
/-- A choice that reads no run. -/
theorem cond {p : Prop} [Decidable p] (ha : p → Holds W τ m a f) (hb : ¬ p → Holds W τ m b g) :
    Holds W τ m (if p then a else b) fun ω => if p then f ω else g ω := by
  split_ifs with h
  exacts [ha h, hb h]
theorem when {p : V → Prop} [DecidablePred p] {c : W.Ω → Prop} [∀ ω, Decidable (c ω)] (h : Holds W τ m a f) (hp : W.Reads τ' p c) :
    Holds W (max τ' τ) m (a.when τ' p) fun ω => if c ω then f ω else 0 := by
  refine ⟨max_le_max le_rfl h.ready, fun v => ?_, fun t ht ω => ?_⟩
  · simp only [Wire.when]
    split_ifs
    exacts [h.few v, Nat.zero_le _]
  · rw [← h.value t (le_of_max_le_right ht)]
    simp only [World.ev, World.evalOn, Wire.when, hp t (le_of_max_le_left ht) ω]
    split_ifs <;> simp
theorem route {n : ℕ} {o : V → Option ℕ} {c : W.Ω → Option ℕ} {w : Row V A} {f : W.Ω → ℕ → Bit} (ho : W.Reads τ' o c)
    (hn : ∀ ω l, c ω = some l → l < n) (h : ∀ l < n, Holds W τ m (w l) (f · l)) :
    Holds W (max τ' τ) m (.route τ' n o w) fun ω => (c ω).elim 0 (f ω) := by
  refine ⟨max_le_max le_rfl (Finset.sup_le fun l hl => (h l (mem_range.1 hl)).ready), fun v => ?_, fun t ht ω => ?_⟩
  · simp only [Wire.route]
    rcases e : (o v).filter (· < n) with _ | l
    exacts [Nat.zero_le _, (h l (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2)).few v]
  · simp only [World.ev, World.evalOn, Wire.route, ho t (le_of_max_le_left ht) ω]
    rcases e : c ω with _ | l
    · simp
    · have lt := hn ω l e
      rw [Option.filter_some, if_pos (decide_eq_true lt)]
      exact (h l lt).value t ((le_sup (f := fun l => (w l).ready) (mem_range.2 lt)).trans (le_of_max_le_right ht)) ω
end Holds
/-- All digits of a row hold after round `τ`. -/
abbrev Flat (W : World V A) (τ m : ℕ) (x : Row V A) (g : W.Ω → ℕ → Bit) : Prop := ∀ i, Holds W τ m (x i) (g · i)
/-- Digit `i` of a row holds after round `τ + i`. -/
abbrev Skew (W : World V A) (τ m : ℕ) (x : Row V A) (g : W.Ω → ℕ → Bit) : Prop := ∀ i, Holds W (τ + i) m (x i) (g · i)
theorem Flat.le {x y} (h : Flat W τ m x y) (le : τ ≤ τ' ∧ m ≤ m' := by omega) : Flat W τ' m' x y := fun i => (h i).le le
theorem Flat.skew {x y} (h : Flat W τ m x y) : Skew W τ m x y := fun i => (h i).le
theorem Skew.le {x y} (h : Skew W τ m x y) (le : τ ≤ τ' ∧ m ≤ m' := by omega) : Skew W τ' m' x y := fun i => (h i).le

/-! ## Programs -/

def Gate.Short (cap : ℕ) (g : Gate V A) : Prop :=
  ∀ v, (g.lin.terms v).card ≤ cap ∧ ∀ t ∈ g.prods, (t.1.terms v).card ≤ cap ∧ (t.2.terms v).card ≤ cap
/-- The gates `l` are those of the world from number `n` on. -/
def At (W : World V A) (n : ℕ) (l : List (Gate V A)) : Prop := ∀ i (h : i < l.length), W.F (n + i) = l[i]
def Builds (W : World V A) (p : Build V A α) (Q : α → Prop) : Prop :=
  ∀ n, At W n (p n).2 → (∀ g ∈ (p n).2, g.Short W.cap) ∧ Q (p n).1
namespace Builds
variable {p : Build V A α} {Q Q' : α → Prop} {R : β → Prop}
theorem pure {x : α} (h : Q x) : Builds W (pure x) Q := fun _ _ => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
theorem imp (h : Builds W p Q) (f : ∀ x, Q x → Q' x) : Builds W p Q' := fun n a => ⟨(h n a).1, f _ (h n a).2⟩
theorem bind {k : α → Build V A β} (h : Builds W p Q) (f : ∀ x, Q x → Builds W (k x) R) : Builds W (p >>= k) R := fun n a => by
  change At W n ((p n).2 ++ (k (p n).1 (n + (p n).2.length)).2) at a
  obtain ⟨s, q⟩ := h n fun i hi => (a i (by rw [List.length_append]; omega)).trans (List.getElem_append_left hi)
  obtain ⟨s', r⟩ := f _ q (n + (p n).2.length) fun i hi => by
    rw [add_assoc, a _ (by rw [List.length_append]; omega), List.getElem_append_right (Nat.le_add_right ..)]
    simp
  exact ⟨fun g hg => (List.mem_append.1 hg).elim (s g) (s' g), r⟩
theorem each [Inhabited α] [DecidableEq ι] {f : ι → Build V A α} {Q : ι → α → Prop} (l : List ι) (h : ∀ i ∈ l, Builds W (f i) (Q i)) :
    Builds W (each f l) fun r => (∀ i ∈ l, Q i (r i)) ∧ ∀ i ∉ l, r i = default := by
  induction l with
  | nil => exact pure ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons j l ih =>
    refine (ih fun i hi => h i (List.mem_cons_of_mem _ hi)).bind fun r hr => (h j List.mem_cons_self).bind fun x hx =>
      pure ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases e : i = j
      · subst e
        rwa [update_self]
      · rw [update_of_ne e]
        exact hr.1 i ((List.mem_cons.1 hi).resolve_left e)
    · rw [List.mem_cons, not_or] at hi
      exact (update_of_ne hi.1 ..).trans (hr.2 i hi.2)
theorem all [Inhabited α] [DecidableEq ι] {f : ι → Build V A α} {Q : ι → α → Prop} {l : List ι} (hl : ∀ i, i ∈ l)
    (h : ∀ i, Builds W (f i) (Q i)) : Builds W (Wiring.each f l) fun r => ∀ i, Q i (r i) :=
  (each _ fun i _ => h i).imp fun _ a i => a.1 i (hl i)
theorem upTo' [Inhabited α] {f : ℕ → Build V A α} {Q : ℕ → α → Prop} (n : ℕ) (h : ∀ i < n, Builds W (f i) (Q i)) :
    Builds W (upTo n f) fun r => (∀ i < n, Q i (r i)) ∧ ∀ i, n ≤ i → r i = default :=
  (each _ fun i hi => h i (List.mem_range.1 hi)).imp fun _ a =>
    ⟨fun i hi => a.1 i (List.mem_range.2 hi), fun i hi => a.2 i fun c => (List.mem_range.1 c).not_ge hi⟩
theorem upTo [Inhabited α] {f : ℕ → Build V A α} {Q : ℕ → α → Prop} (n : ℕ) (h : ∀ i < n, Builds W (f i) (Q i)) :
    Builds W (upTo n f) fun r => ∀ i < n, Q i (r i) := (upTo' n h).imp fun _ => And.left
/-- One gate, whose products are numbered by a list. -/
theorem gate (s : List ι) {x y : ι → Wire V A} {f g : W.Ω → ι → Bit} {c : Wire V A} {k : W.Ω → Bit}
    (hx : ∀ i ∈ s, Holds W τ W.cap (x i) (f · i)) (hy : ∀ i ∈ s, Holds W τ W.cap (y i) (g · i)) (hc : Holds W τ W.cap c k) :
    Builds W (gate (s.map fun i => (x i, y i)) c) (Holds W (τ + 1) 1 · fun ω => (s.map fun i => f ω i * g ω i).sum + k ω) := by
  intro n a
  have e : W.F n = ⟨s.map fun i => (x i, y i), c⟩ := a 0 Nat.one_pos
  obtain ⟨ρ, hρ, le⟩ : ∃ ρ, (W.F n).round = ρ + 1 ∧ ∀ t, ρ ≤ t ↔ c.ready ≤ t ∧ ∀ i ∈ s, (x i).ready ≤ t ∧ (y i).ready ≤ t := by
    refine ⟨_, congrArg Gate.round e, fun t => ?_⟩
    clear hx hy e a
    induction s <;> simp_all [and_assoc, and_left_comm]
  refine ⟨fun g hg v => ?_, ?_, fun _ => le_rfl, fun t ht ω => ?_⟩
  · cases List.mem_singleton.1 hg
    refine ⟨hc.few v, fun t ht => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    exact ⟨(hx i hi).few v, (hy i hi).few v⟩
  · exact (e ▸ hρ).trans_le (Nat.succ_le_succ ((le τ).2 ⟨hc.ready, fun i hi => ⟨(hx i hi).ready, (hy i hi).ready⟩⟩))
  · have lt : W.level (.inr n) ≤ t := (congrArg Gate.round e).trans_le ht
    obtain ⟨r, r'⟩ := (le ρ).1 le_rfl
    have : W.ev t ω (Wiring.gate (s.map fun i => (x i, y i)) c n).1 = W.val ω n := by
      simp [World.ev, World.evalOn, Wiring.gate, Multiset.filter_singleton, lt]
    rw [this, W.val_eq ω hρ, e, World.gateOn, List.map_map, ← hc.value ρ r ω]
    exact congrArg (fun l : List Bit => l.sum + _) (List.map_congr_left fun i hi =>
      congrArg₂ (· * ·) ((hx i hi).value ρ (r' i hi).1 ω) ((hy i hi).value ρ (r' i hi).2 ω))
end Builds

/-! ## Costs -/

def cost (l : List (Gate V A)) : ℕ × ℕ := (l.length, (l.map (·.prods.length)).sum)
def Costs (p : Build V A α) (c : ℕ × ℕ) : Prop := ∀ n, cost (p n).2 ≤ c
namespace Costs
variable {p : Build V A α} {c c' : ℕ × ℕ}
theorem pure {x : α} : Costs (pure x : Build V A α) 0 := fun _ => le_rfl
theorem mono (h : Costs p c) (le : c ≤ c') : Costs p c' := fun n => (h n).trans le
theorem bind {k : α → Build V A β} (h : Costs p c) (f : ∀ x, Costs (k x) c') : Costs (p >>= k) (c + c') := fun n => by
  refine le_trans (le_of_eq ?_) (add_le_add (h n) (f (p n).1 (n + (p n).2.length)))
  change cost ((p n).2 ++ _) = _
  simp [cost]
/-- A last step that builds no gate. -/
theorem last {k : α → β} (h : Costs p c) : Costs (p >>= fun x => Pure.pure (k x)) c := (h.bind fun _ => pure).mono (add_zero c).le
theorem each [Inhabited α] [DecidableEq ι] {f : ι → Build V A α} {c : ι → ℕ × ℕ} (l : List ι) (h : ∀ i, Costs (f i) (c i)) :
    Costs (each f l) (l.map c).sum := by
  induction l with
  | nil => exact pure
  | cons j l ih => exact (ih.bind fun _ => (h j).last).mono (by rw [List.map_cons, List.sum_cons, add_comm])
theorem all [Inhabited α] [Fintype ι] [DecidableEq ι] {f : ι → Build V A α} {c : ι → ℕ × ℕ} {l : List ι} (hl : (∀ i, i ∈ l) ∧ l.Nodup)
    (h : ∀ i, Costs (f i) (c i)) : Costs (Wiring.each f l) (∑ i, c i) := (each _ h).mono (by
  rw [← List.sum_toFinset _ hl.2, eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hl.1 i)])
theorem below [Inhabited α] {f : ℕ → Build V A α} {c : ℕ → ℕ × ℕ} (n : ℕ) (h : ∀ i, Costs (f i) (c i)) :
    Costs (upTo n f) (∑ i ∈ range n, c i) := each _ h
theorem upTo [Inhabited α] {f : ℕ → Build V A α} (n : ℕ) (h : ∀ i, Costs (f i) c) : Costs (upTo n f) (n • c) :=
  (below n h).mono (by simp)
theorem gate {l : List (Wire V A × Wire V A)} {x : Wire V A} : Costs (gate l x) (1, l.length) := fun _ => le_rfl
theorem mul : Costs (mul a b) (1, 1) := gate
theorem fullCarry {c : Wire V A} : Costs (fullCarry a b c) (1, 1) := gate
theorem dot {n : ℕ} {x y : Row V A} : Costs (dot n x y) (1, n) := gate.mono (by simp)
end Costs
end ExactSeeds.Prep.Wiring
