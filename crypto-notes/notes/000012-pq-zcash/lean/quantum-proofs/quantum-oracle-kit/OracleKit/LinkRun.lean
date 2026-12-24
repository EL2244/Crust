import OracleKit.LinkPrice
import OracleKit.Compressed
import OracleKit.Games
/-! (W) and (F) in K4d, for events that follow links into lower classes. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Links
variable {Dg : Type} {h m μ : ℕ} (k : Links X Y Dg h) {R : X → X → Prop} {g : X → DB X Y → Prop} {A : Finset X} {j : Fin h}
  {Γ₀ Γ Γ' : DB X Y} {z : X} {p : ℝ}
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Reach.le {x} (r : k.Reach Γ z x) : x = z ∨ k.cls x < k.cls z := by
  induction r with
  | top => exact .inl rfl
  | down _ a b _ ih => exact .inr (ih.elim (fun e => e ▸ k.low _ _ a _ b) (k.low _ _ a _ b).trans)
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- The walk carries over if every input that it enters keeps the digest sought. -/
theorem Reach.copy {P : X → Prop} (up : ∀ x x', P x → k.cls x < k.cls x' → P x')
    (keep : ∀ x' l x, k.Reach Γ z x' → k.Reach Γ' z x' → l ∈ k.lnk x' → x ∈ l.2 → P x → In (k.dig · = l.1) (Γ x) →
      In (k.dig · = l.1) (Γ' x)) {x} (r : k.Reach Γ z x) : P x → k.Reach Γ' z x := by
  induction r with
  | top => exact fun _ => .top
  | down r a b c ih => exact fun q => have i := ih (up _ _ q (k.low _ _ a _ b)); .down i a b (keep _ _ _ r i a b q c)
omit [Fintype Y] [AddCommGroup Y] in
theorem mem_met {l} : l ∈ k.met Γ z ↔ ∃ x, k.Reach Γ z x ∧ l ∈ k.lnk x := by simp [met]
omit [Fintype Y] [AddCommGroup Y] in
theorem Full.local (f : k.Full g) : k.Local g := ⟨f.entry, fun z Γ Γ' e => f.reads z Γ Γ' (e z (.inl .top)) fun l a x b => by
  obtain ⟨w, r, a⟩ := k.mem_met.1 a
  have r' := r.copy k (Γ' := Γ') (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ x r _ a b _ c => e x (.inl (.down r a b c)) ▸ c) trivial
  exact ⟨fun c => e x (.inl (.down r a b c)) ▸ c, fun c => (e x (.inr (.down r' a b c))).symm ▸ c⟩⟩

variable (cl : ∀ x ∈ A, k.cls x = j)
include cl
omit [Fintype Y] [AddCommGroup Y] in
/-- The links into A do not depend on the cells of A. -/
theorem met_off (o : Off A Γ₀ Γ) (o' : Off A Γ₀ Γ') {l x} (a : l ∈ k.met Γ z) (b : x ∈ l.2) (c : x ∈ A) : l ∈ k.met Γ' z := by
  obtain ⟨x', r, a⟩ := k.mem_met.1 a
  refine k.mem_met.2 ⟨x', r.copy k (P := fun y => j < k.cls y) (fun _ _ => lt_trans) (fun _ _ y _ _ _ _ q i => ?_)
    (cl x c ▸ k.low _ _ a _ b), a⟩
  have n : y ∉ A := fun m => (cl y m ▸ q).false
  rwa [o' y n, ← o y n]
/-- The links into A that satisfy q. -/
def into (A : Finset X) (Γ : DB X Y) (z : X) (q : Dg × Finset X → Prop) : Finset (Dg × Finset X) :=
  (k.met Γ z).filter fun l => (∃ x ∈ l.2, x ∈ A) ∧ q l
omit cl [Fintype Y] [AddCommGroup Y] in
theorem mem_into {q l} : l ∈ k.into A Γ z q ↔ l ∈ k.met Γ z ∧ (∃ x ∈ l.2, x ∈ A) ∧ q l := mem_filter
/-- They are the slots. -/
def slots (A : Finset X) (Γ : DB X Y) (z : X) (q : Dg × Finset X → Prop) :
    Slots X Y Dg (k.into A Γ z q) := ⟨k.dig, (·.1.1), fun l => l.1.2 ∩ A⟩
omit [Fintype Y] [AddCommGroup Y] in
theorem slots_count (bd : k.Bounded R m μ) (n : ¬ Collide k.dig R Γ) (q : Dg × Finset X → Prop) :
    Fintype.card (k.into A Γ z q) ≤ m ∧
    ∑ b, (#((k.slots A Γ z q).El b) : ℝ) ≤ μ * #A := by
  refine ⟨(Fintype.card_coe _).trans_le (le_trans (card_le_card fun l a => ?_) (bd.slots Γ z j n)), ?_⟩
  · obtain ⟨a, ⟨x, b, c⟩, -⟩ := k.mem_into.1 a
    exact mem_filter.2 ⟨a, x, b, cl x c⟩
  rw [show ∑ b, (#((k.slots A Γ z q).El b) : ℝ) = ∑ l ∈ k.into A Γ z q, (#(l.2 ∩ A) : ℝ) from
    sum_coe_sort (k.into A Γ z q) fun l => (#(l.2 ∩ A) : ℝ)]
  norm_cast
  simp only [← filter_mem_eq_inter, inter_comm _ A, card_filter]
  rw [sum_comm, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun x _ => le_trans ?_ (bd.share Γ z x n)
  rw [← card_filter]
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))
omit cl [Fintype Y] [AddCommGroup Y] in
theorem slots_Q (bd : k.Bounded R m μ) (n : ¬ Collide k.dig R Γ') (q) : (k.slots A Γ z q).Q Γ' :=
  fun b x x' ⟨a, y, e, d⟩ ⟨a', y', e', d'⟩ => by_contra fun ne => by
    obtain ⟨w, -, i⟩ := k.mem_met.1 (k.mem_into.1 b.2).1
    exact n ⟨x, x', y, y', ne, bd.cover w _ i x (mem_inter.1 a).1 x' (mem_inter.1 a').1, e, e', d.trans d'.symm⟩

variable (χ : X → AddChar Y ℂ) (bd : k.Bounded R m μ) (flat : Flat k.dig p) (p0 : 0 ≤ p) (hz : z ∉ A)
include bd flat p0 hz
theorem price_defaults (small : p ≤ 1 / 2 ^ 11) (lo : k.Local g) :
    Lk (fun Γ => g z Γ ∧ ¬ Collide k.dig R Γ) (block A χ) (fun Γ => (¬ g z Γ ∧ ¬ Collide k.dig R Γ) ∧ Off A Γ₀ Γ)
      √(13 * m * μ * #A * p) := by
  by_cases ex : ∃ Γ₁, ¬ Collide k.dig R Γ₁ ∧ Off A Γ₀ Γ₁
  swap; · exact (lk_zero fun _ Γ _ q => absurd ⟨Γ, q.1.2, q.2⟩ ex).le (Real.sqrt_nonneg _)
  obtain ⟨Γ₁, n, o₁⟩ := ex
  let s := k.slots A Γ₁ z fun _ => True
  have half : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → s.Same Γ Γ' → ∀ x, k.Reach Γ z x → Γ x = Γ' x := fun Γ Γ' o o' e x r => by
    by_cases c : x ∈ A
    swap; · rw [o x c, o' x c]
    cases r with
    | top => exact absurd c hz
    | down r a b i =>
      exact e.2 ⟨_, k.mem_into.2 ⟨k.met_off cl o o₁ (k.mem_met.2 ⟨_, r, a⟩) b c, ⟨x, b, c⟩, trivial⟩⟩ x ⟨mem_inter.2 ⟨b, c⟩, i⟩
  have c := k.slots_count (z := z) cl bd n fun _ => True
  refine (price_of_patterns (fun Γ _ n => k.slots_Q bd n _) (fun _ _ _ => Iff.rfl)
    (links_defaults χ s flat p0 small (fun _ => inter_subset_right) fun Γ Γ' o o' _ _ e => lo.reads z Γ Γ' fun x r =>
      r.elim (half Γ Γ' o o' e x) fun r => (half Γ' Γ o' o ⟨fun b x => (e.1 b x).symm, fun b x f =>
        (e.2 b x ((e.1 b x).2 f)).symm⟩ x r).symm)).le (Real.le_sqrt_of_sq_le ?_)
  refine (link_squares s.El (fun _ => inter_subset_right) p0).1.trans (mul_le_mul_of_nonneg_right ?_ p0)
  rw [mul_assoc _ (μ : ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.2 c.1) (show (0 : ℝ) ≤ 13 by norm_num)) c.2
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
theorem price_full (fu : k.Full g) :
    Lk (fun Γ => g z Γ ∧ ¬ Collide k.dig R Γ) (block A χ) (fun Γ => (¬ g z Γ ∧ ¬ Collide k.dig R Γ) ∧ Off A Γ₀ Γ)
      √(24 * μ * #A * p) := by
  by_cases ex : ∃ Γ₁, ¬ Collide k.dig R Γ₁ ∧ Off A Γ₀ Γ₁
  swap; · exact (lk_zero fun _ Γ _ q => absurd ⟨Γ, q.1.2, q.2⟩ ex).le (Real.sqrt_nonneg _)
  obtain ⟨Γ₁, n, o₁⟩ := ex
  let q : Dg × Finset X → Prop := fun l => ∀ x ∈ l.2, x ∉ A → ¬ In (k.dig · = l.1) (Γ₀ x)
  let s := k.slots A Γ₁ z q
  have half : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → ¬ Collide k.dig R Γ → s.SameCells Γ Γ' → ∀ w l x, k.Reach Γ z w →
      l ∈ k.lnk w → x ∈ l.2 → In (k.dig · = l.1) (Γ x) → In (k.dig · = l.1) (Γ' x) := fun Γ Γ' o o' n e w l x r a b i => by
      by_cases c : x ∈ A
      swap; · rwa [o' x c, ← o x c]
      refine ((e ⟨l, k.mem_into.2 ⟨k.met_off cl o o₁ (k.mem_met.2 ⟨_, r, a⟩) b c, ⟨x, b, c⟩, fun x' b' c' ⟨y', e', d'⟩ => ?_⟩⟩ x).1
        ⟨mem_inter.2 ⟨b, c⟩, i⟩).2
      obtain ⟨y, e, d⟩ := i
      exact n ⟨x, x', y, y', fun ne => c' (ne ▸ c), bd.cover w l a x b x' b', e, (o x' c').trans e', d.trans d'.symm⟩
  have c := (k.slots_count (z := z) cl bd n q).2
  refine (price_of_patterns (G := fun Γ => ∃ Γ', Off A Γ₀ Γ' ∧ ¬ Collide k.dig R Γ' ∧ s.SameCells Γ' Γ ∧ g z Γ')
    (fun Γ _ n => k.slots_Q bd n _) (fun Γ o n => ⟨fun a => ⟨Γ, o, n, fun _ _ => Iff.rfl, a⟩, fun ⟨Γ', o', n', e, a⟩ =>
      fu.reads z Γ' Γ ((o' z hz).trans (o z hz).symm) (fun l i x b => (k.mem_met.1 i).elim fun w r =>
        ⟨half _ _ o' o n' e w l x r.1 r.2 b, half _ _ o o' n (fun b x => (e b x).symm) w l x (r.1.copy k (P := fun _ => True)
          (fun _ _ _ _ => trivial) (fun w l x r _ a b _ => half _ _ o' o n' e w l x r a b) trivial) r.2 b⟩) a⟩)
    (full_openings χ s flat p0 (fun _ => inter_subset_right) (fun Γ _ _ ⟨Γ', o', _, e, a⟩ b => ?_)
      (fun Γ Γ' _ _ _ _ e ⟨Γ'', o, n, e', a⟩ => ⟨Γ'', o, n, fun b x => (e' b x).trans (e b x), a⟩) rfl)).le
    ((min_le_right _ _).trans (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left c p0])))
  obtain ⟨i, ⟨x₀, b₀, c₀⟩, nq⟩ := k.mem_into.1 b.2
  obtain ⟨x, m, f⟩ := fu.full z Γ' a _ (k.met_off cl o₁ o' i b₀ c₀)
  exact ⟨x, (e b x).1 ⟨mem_inter.2 ⟨m, by_contra fun c => nq x m c (o' x c ▸ f)⟩, f⟩⟩
omit bd flat p0 hz in
theorem price_self (lo : k.Local g) (hz : z ∈ A) (o : Off A Γ₀ Γ) : g z Γ ↔ In (fun y => g z (Function.update Γ₀ z (some y))) (Γ z) := by
  have e : ∀ y, Γ z = some y → ∀ x, k.Reach Γ z x ∨ k.Reach (Function.update Γ₀ z (some y)) z x →
      Γ x = Function.update Γ₀ z (some y) x := fun y e x r => by
    rcases r.elim (·.le k) (·.le k) with rfl | lt
    · simp [e]
    · rw [Function.update_of_ne fun c => (c ▸ lt).false, o x fun c => (cl x c ▸ cl z hz ▸ lt).false]
  refine ⟨fun a => ?_, fun ⟨y, c, a⟩ => lo.reads z _ _ (fun x r => (e y c x r.symm).symm) a⟩
  obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 (lo.entry z Γ a)
  exact ⟨y, c, lo.reads z _ _ (e y c) a⟩
omit bd flat p0 hz cl [Fintype Y] [AddCommGroup Y] in
theorem filled_full (J : Y → Prop) : k.Full (k.Filled J) := by
  refine ⟨fun z Γ ⟨⟨y, e, _⟩, _⟩ => by simp [e], fun z Γ Γ' e h a => ⟨e ▸ a.1, fun l i => ?_⟩, fun _ _ a => a.2⟩
  obtain ⟨w, r, i⟩ := k.mem_met.1 i
  have m := k.mem_met.2 ⟨w, r.copy k (Γ' := Γ) (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun w l x _ r a b _ => (h l (k.mem_met.2 ⟨w, r, a⟩) x b).2) trivial, i⟩
  exact (a.2 l m).imp fun x b => ⟨b.1, (h l m x b.1).1 b.2⟩
end Links

omit [AddCommGroup Y] in
theorem ladder_bounded {Dg : Type} [Fintype Dg] (dig : Y → Dg) (h : ℕ) : (ladder dig h).Bounded (fun x x' => x.1 = x'.1) 1 1 := by
  have ml : ∀ x l, l ∈ (ladder dig h).lnk x → l = (x.2, univ.filter fun y => y.1.1 + 1 = x.1.1) := fun x l a => by
    simp only [ladder] at a
    split_ifs at a
    exacts [absurd a (notMem_empty _), mem_singleton.1 a]
  have uq : ∀ Γ z, ¬ Collide dig (fun x x' => x.1 = x'.1) Γ → ∀ x, (ladder dig h).Reach Γ z x →
      ∀ x', (ladder dig h).Reach Γ z x' → x.1 = x'.1 → x = x' := fun Γ z n x r => by
    induction r with
    | top => exact fun x' r' e => ((r'.le _).resolve_right fun lt => (show x'.1 < z.1 from lt).ne' e).symm
    | @down w l x r a b c ih =>
      intro x' r' e
      cases r' with
      | top => exact (((Links.Reach.down r a b c).le _).resolve_right fun lt => (show x.1 < z.1 from lt).ne e)
      | @down w' l' _ r' a' b' c' =>
        obtain rfl := ml _ _ a
        obtain rfl := ml _ _ a'
        obtain rfl := ih w' r' (Fin.ext (by rw [← (mem_filter.1 b).2, ← (mem_filter.1 b').2, e]))
        obtain ⟨y, i, d⟩ := c
        obtain ⟨y', i', d'⟩ := c'
        exact by_contra fun ne => n ⟨_, _, y, y', ne, e, i, i', d.trans d'.symm⟩
  have one : ∀ Γ z (j : Fin h), ¬ Collide dig (fun x x' => x.1 = x'.1) Γ →
      #{l ∈ (ladder dig h).met Γ z | ∃ x ∈ l.2, (ladder dig h).cls x = j} ≤ 1 := fun Γ z j n => card_le_one.2 fun l a l' a' => by
    obtain ⟨⟨w, r, i⟩, x, b, c⟩ := (mem_filter.1 a).imp_left (Links.mem_met _).1
    obtain ⟨⟨w', r', i'⟩, x', b', c'⟩ := (mem_filter.1 a').imp_left (Links.mem_met _).1
    obtain rfl := ml _ _ i
    obtain rfl := ml _ _ i'
    rw [uq Γ z n w r w' r' (Fin.ext (by rw [← (mem_filter.1 b).2, ← (mem_filter.1 b').2, show x.1 = x'.1 from c.trans c'.symm]))]
  refine ⟨fun x l i a b a' b' => ?_, one, fun Γ z x n => le_trans (card_le_card fun l a => ?_) (one Γ z x.1 n)⟩
  · obtain rfl := ml _ _ i
    exact Fin.ext (by have := (mem_filter.1 b).2; have := (mem_filter.1 b').2; omega)
  · simp only [mem_filter] at a ⊢
    exact ⟨a.1, x, a.2, rfl⟩

theorem links_in_run [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y) {Dg : Type} {h m μ D : ℕ}
    (k : Links X Y Dg h) {R : X → X → Prop} (bd : k.Bounded R m μ) {p γ : ℝ} (flat : Flat k.dig p) (p0 : 0 ≤ p)
    (g : C → X → DB X Y → Prop) (ε : Fin h → ℝ) (ε0 : ∀ j, 0 ≤ ε j)
    (thin : ∀ a z Γ, Thin (fun y => g a z (Function.update Γ z (some y))) (ε (k.cls z)))
    (kind : (p ≤ 1 / 2 ^ 11 ∧ (∀ a, k.Local (g a)) ∧ γ = 13 * m * μ) ∨ ((∀ a, k.Full (g a)) ∧ γ = 24 * μ)) (depth : P.Depth D) :
    √(P.cpr H' fun a _ Γ => Collide k.dig R Γ ∨ ∃ z, g a z Γ)
      ≤ √(min D T * T * ∑ j, (12 * T * p + 6 * ε j + γ * T * p)) + √(P.eta H' fun a Γ => Collide k.dig R Γ ∨ ∃ z, g a z Γ) := by
  have lo : ∀ a, k.Local (g a) := kind.elim (·.2.1) fun f a => (f.1 a).local k
  have γ0 : 0 ≤ γ := kind.elim (fun a => by rw [a.2.2]; positivity) fun a => by rw [a.2]; positivity
  have a0 : ∀ j, 0 ≤ 12 * T * p + 6 * ε j + γ * T * p := fun j => by have := ε0 j; positivity
  refine (k4d P H' _ (ι := Unit) (fun _ => ()) k.cls (fun a _ Γ => Collide k.dig R Γ ∨ ∃ z, g a z Γ) (fun _ _ => by simp)
    (fun _ _ Γ Γ' k => (funext fun x => k x rfl : Γ = Γ') ▸ id) (fun _ j => 12 * T * p + 6 * ε j + γ * T * p) (fun _ => a0)
    (sum_nonneg fun j _ => a0 j) (fun _ => le_rfl) (fun a _ j A χ cl => ?_)
    (fun b => b.elim (fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e) fun ⟨z, b⟩ => (lo _).entry z _ b rfl) depth).2
  have cl := fun x m => (cl x m).2
  refine class_price flat p0 (ε0 j) γ0 R (g a) (lo a).entry χ T
    (fun Γ₀ z hz => ⟨_, cl z hz ▸ thin a z Γ₀, fun Γ o _ => k.price_self cl (lo a) hz o⟩) fun Γ₀ z hz => ?_
  rcases kind with ⟨s, l, rfl⟩ | ⟨f, rfl⟩
  exacts [k.price_defaults cl χ bd flat p0 hz s (l a), k.price_full cl χ bd flat p0 hz (f a)]

end OracleKit
