import Refine.ChainLocked.Proof.Chains.Parts
/-! # Chains of blocks: which are locked, what a leader builds, and what the store gives back -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite quorum epochOf IsLast)
open Refine.Freshet.Spec (Oracles)
variable (S : Suite) (O : Oracles) (L : ℕ)

abbrev epochAt (y : Block) : ℕ := epochOf L y.header.height
/-- The block y of the chain l recorded a card for epoch E, and no turn has dropped it. -/
def CardFor (l : List Block) (E : ℕ) (y : Block) : Prop := epochAt L y + 1 = E ∧ y.payload.head? = some 1 ∧
  ∀ z ∈ l, epochAt L z = epochAt L y → IsLast L z.header.height → ¬ z.header.IsTurn
/-- The bytes are the head of the card in y, vouched for epoch E. -/
def HeadOf (E : ℕ) (y : Block) (x : Bytes) : Prop :=
  ∃ r ∈ vouched S O y.seats y.header.domain E (quorum y.seats.length) y.payload.tail, x = y.payload.tail.take r.1
/-- The board b after the chain l, for a block of height H. -/
structure Tells (l : List Block) (H : ℕ) (b : Board) : Prop where
  below : ∀ y ∈ l, y.header.height.val < H
  next : b.next ≠ [] ↔ ∃ y ∈ l, epochAt L y = epochOf L H ∧ y.payload.head? = some 1
  nextIs : ∀ y ∈ l, epochAt L y = epochOf L H → y.payload.head? = some 1 → HeadOf S O (epochOf L H + 1) y b.next
  retired : b.retired = true ↔ ∃ y ∈ l, epochAt L y = epochOf L H ∧ y.payload.head? = some 2
  running : b.running ≠ [] ↔ ∃ y ∈ l, CardFor L l (epochOf L H) y
  runningIs : ∀ y ∈ l, CardFor L l (epochOf L H) y → HeadOf S O (epochOf L H) y b.running
  once : ∀ y ∈ l, y.payload.head? ≠ some 0 → ¬ IsLast L y.header.height ∧
    ∀ z ∈ l, epochAt L z = epochAt L y → z.payload.head? = y.payload.head? → z.header.height = y.header.height
variable {S O L} {l : List Block} {x : Block} {a b : Board}

theorem cardFor_cons {E} (hx : epochAt L x = E) {y : Block} : CardFor L (x :: l) E y ↔ CardFor L l E y := by
  simp only [CardFor, List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, fun e => by have := h.1; omega, h.2.2⟩⟩
theorem exists_cardFor {E} (hx : epochAt L x = E) : (∃ y ∈ x :: l, CardFor L (x :: l) E y) ↔ ∃ y ∈ l, CardFor L l E y := by
  simp only [List.exists_mem_cons_iff, cardFor_cons hx]
  exact or_iff_right fun h => by have := h.1; omega

/-- A block that is not the last of its epoch. -/
theorem Tells.inside (hL : 2 ≤ L) (h : Tells S O L l x.header.height a) (c : ¬ IsLast L x.header.height)
    (e : a.apply S O x.seats x.header.domain (epochAt L x) x.payload = some b) :
    b.running = a.running ∧ Tells S O L (x :: l) (x.header.height + 1) b := by
  have E : epochOf L (x.header.height + 1) = epochAt L x := by rw [epoch_succ hL, if_neg c]; rfl
  have below : ∀ y ∈ x :: l, y.header.height.val < x.header.height.val + 1 :=
    List.forall_mem_cons.2 ⟨Nat.lt_succ_self _, fun y hy => (h.below y hy).trans (Nat.lt_succ_self _)⟩
  have runs (r : b.running = a.running) : (b.running ≠ [] ↔ ∃ y ∈ x :: l, CardFor L (x :: l) (epochAt L x) y) ∧
      ∀ y ∈ x :: l, CardFor L (x :: l) (epochAt L x) y → HeadOf S O (epochAt L x) y b.running := by
    refine ⟨by rw [r, exists_cardFor rfl]; exact h.running, List.forall_mem_cons.2 ⟨fun f => ?_, fun y hy f => ?_⟩⟩
    · have := f.1; omega
    · exact r ▸ h.runningIs y hy ((cardFor_cons rfl).1 f)
  have once (none : ∀ y ∈ l, epochAt L y = epochAt L x → y.payload.head? = x.payload.head? → x.payload.head? = some 0) :
      ∀ y ∈ x :: l, y.payload.head? ≠ some 0 → ¬ IsLast L y.header.height ∧ ∀ z ∈ x :: l, epochAt L z = epochAt L y →
        z.payload.head? = y.payload.head? → z.header.height = y.header.height :=
    List.forall_mem_cons.2 ⟨fun n => ⟨c, List.forall_mem_cons.2 ⟨fun _ _ => rfl, fun z hz e1 e2 => absurd (none z hz e1 e2) n⟩⟩,
      fun y hy n => ⟨(h.once y hy n).1, List.forall_mem_cons.2
        ⟨fun e1 e2 => absurd (e2 ▸ none y hy e1.symm e2.symm) n, (h.once y hy n).2⟩⟩⟩
  rcases apply_cases e with ⟨p, rfl⟩ | ⟨p, n, r, hr, rfl, ne⟩ | ⟨p, n, rfl⟩
  · refine ⟨rfl, below, ?_, ?_, ?_, E ▸ (runs rfl).1, E ▸ (runs rfl).2, once fun _ _ _ _ => p⟩ <;> rw [E]
    · rw [List.exists_mem_cons_iff, p, h.next]; simp
    · exact List.forall_mem_cons.2 ⟨fun _ f => (by rw [p] at f; cases f), h.nextIs⟩
    · rw [List.exists_mem_cons_iff, p, h.retired]; simp
  · have free : ∀ y ∈ l, epochAt L y = epochAt L x → y.payload.head? ≠ some 1 := fun y hy e1 e2 => h.next.2 ⟨y, hy, e1, e2⟩ n
    refine ⟨rfl, below, ?_, ?_, ?_, E ▸ (runs rfl).1, E ▸ (runs rfl).2,
      once fun y hy e1 e2 => absurd (e2.trans p) (free y hy e1)⟩ <;> rw [E]
    · exact iff_of_true ne ⟨x, List.mem_cons_self, rfl, p⟩
    · exact List.forall_mem_cons.2 ⟨fun _ _ => ⟨r, hr, rfl⟩, fun y hy e1 e2 => absurd e2 (free y hy e1)⟩
    · rw [List.exists_mem_cons_iff, p, h.retired]; simp
  · have free : ∀ y ∈ l, epochAt L y = epochAt L x → y.payload.head? ≠ some 2 := fun y hy e1 e2 => by
      have := h.retired.2 ⟨y, hy, e1, e2⟩
      rw [n] at this; cases this
    refine ⟨rfl, below, ?_, ?_, ?_, E ▸ (runs rfl).1, E ▸ (runs rfl).2,
      once fun y hy e1 e2 => absurd (e2.trans p) (free y hy e1)⟩ <;> rw [E]
    · rw [List.exists_mem_cons_iff, p, h.next]; simp
    · exact List.forall_mem_cons.2 ⟨fun _ f => (by rw [p] at f; cases f), h.nextIs⟩
    · exact iff_of_true rfl ⟨x, List.mem_cons_self, rfl, p⟩

/-- The last block of an epoch. -/
theorem Tells.last (hL : 2 ≤ L) (h : Tells S O L l x.header.height a) (c : IsLast L x.header.height) (p : x.payload.head? = some 0) :
    Tells S O L (x :: l) (x.header.height + 1) (if x.header.IsTurn then .empty else ⟨a.next, false, []⟩) := by
  have E : epochOf L (x.header.height + 1) = epochAt L x + 1 := by rw [epoch_succ hL, if_pos c]
  have below : ∀ y ∈ x :: l, y.header.height.val < x.header.height.val + 1 :=
    List.forall_mem_cons.2 ⟨Nat.lt_succ_self _, fun y hy => (h.below y hy).trans (Nat.lt_succ_self _)⟩
  have old : ∀ y ∈ x :: l, epochAt L y ≠ epochAt L x + 1 := fun y hy e => by
    have : epochAt L y ≤ epochAt L x := epoch_mono (Nat.le_of_lt_succ (below y hy))
    omega
  have card {y} (hy : y ∈ x :: l) : CardFor L (x :: l) (epochAt L x + 1) y ↔
      y ∈ l ∧ epochAt L y = epochAt L x ∧ y.payload.head? = some 1 ∧ ¬ x.header.IsTurn := by
    refine ⟨fun ⟨e1, e2, e3⟩ => ⟨(List.mem_cons.1 hy).resolve_left ?_, by omega, e2, e3 x List.mem_cons_self (by omega) c⟩,
      fun ⟨_, e1, e2, e3⟩ => ⟨by omega, e2, List.forall_mem_cons.2 ⟨fun _ _ => e3, fun z hz f g => ?_⟩⟩⟩
    · rintro rfl; rw [p] at e2; cases e2
    · exact absurd (last_once (f.trans e1) g c) (h.below z hz).ne
  refine ⟨below, ?_, ?_, ?_, ?_, ?_, List.forall_mem_cons.2 ⟨fun n => absurd p n, fun y hy n =>
    ⟨(h.once y hy n).1, List.forall_mem_cons.2 ⟨fun _ e => absurd (e ▸ p) n, (h.once y hy n).2⟩⟩⟩⟩ <;> rw [E]
  · exact iff_of_false (by split_ifs <;> simp [Board.empty]) fun ⟨y, hy, e, _⟩ => old y hy e
  · exact fun y hy e => absurd e (old y hy)
  · exact iff_of_false (by split_ifs <;> simp [Board.empty]) fun ⟨y, hy, e, _⟩ => old y hy e
  · split_ifs with t
    · exact iff_of_false (by simp [Board.empty]) fun ⟨y, hy, e⟩ => ((card hy).1 e).2.2.2 t
    · refine h.next.trans ⟨fun ⟨y, hy, e1, e2⟩ => ⟨y, List.mem_cons_of_mem _ hy, (card (List.mem_cons_of_mem _ hy)).2 ⟨hy, e1, e2, t⟩⟩,
        fun ⟨y, hy, e⟩ => ?_⟩
      obtain ⟨e0, e1, e2, -⟩ := (card hy).1 e
      exact ⟨y, e0, e1, e2⟩
  · intro y hy e
    obtain ⟨e0, e1, e2, t⟩ := (card hy).1 e
    rw [if_neg t]
    exact h.nextIs y e0 e1 e2

theorem after_cases {k} (h : a.after S O L x.seats x.header x.payload = some (b, k)) :
    (¬ IsLast L x.header.height ∧ a.apply S O x.seats x.header.domain (epochAt L x) x.payload = some b ∧
      (k = true ↔ b.running ≠ [] ∧ b.retired = false)) ∨
    IsLast L x.header.height ∧ x.payload.head? = some 0 ∧ k = false ∧ b = if x.header.IsTurn then .empty else ⟨a.next, false, []⟩ := by
  rw [Board.after] at h
  by_cases c : IsLast L x.header.height
  · rw [if_neg (not_not.2 c)] at h
    by_cases p : x.payload.head? = some 0
    · rw [if_neg (not_not.2 p)] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inr ⟨c, p, e2.symm, e1.symm⟩
    · rw [if_pos p] at h; cases h
  · rw [if_pos c] at h
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inl ⟨c, hy, decide_eq_true_iff⟩
theorem tells (hL : 2 ≤ L) : ∀ (l : List Block) (x : Block) b k, Rising (x :: l) → along S O L l = some (b, k) →
    Tells S O L l x.header.height b
  | [], x, b, k, _, h => by
    cases h
    constructor <;> simp [Board.empty]
  | y :: l, x, b, k, r, h => by
    obtain ⟨r1, r2⟩ := List.isChain_cons_cons.1 r
    obtain ⟨⟨a, j⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    have t := tells hL l y a j r2 ha
    rw [r1]
    rcases after_cases h with ⟨c, e, -⟩ | ⟨c, p, -, rfl⟩
    · exact (t.inside hL c e).2
    · exact t.last hL c p

theorem lockedBlocks (S O) : LockedBlocks S O := by
  intro L x l b locked hL r h epoch Cards
  obtain ⟨⟨a, j⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  have t := tells hL l x a j r ha
  rcases after_cases h with ⟨c, e, k⟩ | ⟨c, p, rfl, rfl⟩
  · obtain ⟨runs, u⟩ := t.inside hL c e
    have E : epochOf L (x.header.height + 1) = epochAt L x := by rw [epoch_succ hL, if_neg c]; rfl
    refine ⟨?_, fun _ y hy f => runs ▸ t.runningIs y hy f, u.once⟩
    have := u.retired
    rw [E] at this
    rw [k, runs, t.running, ← Bool.not_eq_true, this]
    exact ⟨fun ⟨m, n⟩ => ⟨c, fun z hz e1 e2 => n ⟨z, hz, e1, e2⟩, m⟩, fun ⟨_, n, m⟩ => ⟨m, fun ⟨z, hz, e1, e2⟩ => n z hz e1 e2⟩⟩
  · exact ⟨iff_of_false (by simp) fun f => f.1 c, fun f => (by cases f), (t.last hL c p).once⟩
theorem built (S O) : Built S O := built' S O
theorem durable : Durable := durable'

end Refine.ChainLocked
