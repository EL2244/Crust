import Refine.Yedoma.Proof.Layout.Loose
import Refine.Yedoma.Proof.Sets
/-! # Gates and powers return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program
open _root_.seed_engine.program (Wire Public Picks Ring Family)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net}

/-- Ten sources of c bits, whose values holder j knows if p j holds. -/
def Ten (n : Net) (c : ℕ) (p : ℕ → Prop) (l : List Wire) : Prop := l.length = 10 ∧ ∀ w ∈ l, n.Is .Bit c 0 .drawn w ∧
  ∀ x ∈ n.node w, ∀ j < n.terms.n.val, x.known.val.testBit j ↔ p j
theorem Ten.grow {c p l} (h : Ten n c p l) (a : n.Within n') : Ten n' c p l := by
  refine ⟨h.1, fun w m => ⟨(h.2 w m).1.grow a, fun x e j hj => ?_⟩⟩
  obtain ⟨y, e', -⟩ := (h.2 w m).1
  obtain ⟨o, e'', -⟩ := a.node e'
  cases Option.mem_unique e e''
  exact (h.2 w m).2 y e' j (a.terms ▸ hj)
theorem GateRun.Stands.grow {g : GateRun} {f t c} (h : g.Stands n f t c) (a : n.Within n') : g.Stands n' f t c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨a.parties ▸ h1, h2, h3, fun i hi => Ten.grow (h4 i hi) a, h5.grow a, a.sum h6, a.shown h7, h8.grow a, h9.trans a.last⟩
def GateRun.Tied (g : GateRun) (n : Net) (f : ℕ) : Prop := ∃ t, n.tie t = some ([g.side], g.senders.zip (g.bits.take f))
theorem GateRun.Tied.grow {g : GateRun} {f} (h : g.Tied n f) (a : n.Within n') : g.Tied n' f := h.imp fun _ h => a.tie h
theorem PowersStand.grow {bits c r l} (h : PowersStand n bits c r l) (a : n.Within n') : PowersStand n' bits c r l := by
  unfold PowersStand at *
  split
  · simpa [*] using h
  · rw [if_neg ‹_›] at h
    exact ⟨h.1, h.2.1.trans a.last, fun w m => (h.2.2.1 w m).grow a, fun w m => by
      obtain ⟨k, h1, h2⟩ := h.2.2.2 w m; exact ⟨k, h1.trans a.last, h2.grow a⟩⟩
theorem knows_one {U : U32} {j} (hn : n.terms.n.val ≤ 31) (hj : j < n.terms.n.val) : (n.knows (.One U)).val.testBit j ↔ ¬ U.val.testBit j := by
  have : 2 ^ n.terms.n.val - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right (n := 2) (by omega) hn; omega
  have e : (~~~U).val.testBit j = !U.val.testBit j := by
    have : (~~~U).val = 2 ^ 32 - (U.val + 1) := by
      show (~~~U.bv).toNat = _
      rw [BitVec.toNat_not]; show 2 ^ 32 - 1 - U.val = _; omega
    rw [this, Nat.testBit_two_pow_sub_succ (show U.val < 2 ^ 32 from U.bv.isLt)]; simp; omega
  simp [Net.knows, Net.holders, word32_val this, Nat.testBit_and, e, Nat.testBit_two_pow_sub_one, hj]
theorem knows_known {i j V} (hi : i < 32) : (n.knows (.Known (word i) V)).val.testBit j ↔ j = i := by
  have : (word i).val = i := word_val (by have := lanes_le; simp [lanes] at this; omega)
  simp only [Net.knows, this, Nat.mod_eq_of_lt hi, word32_val (Nat.pow_lt_pow_right (by omega) hi), Nat.testBit_two_pow]
  simp [eq_comm]

variable (B : Builds E) (C : Clear Builder.gates (loose E V))
include B C
theorem ten_gives {family c p} (hc' : c ≤ 98304) (hp : ∀ n : Net, n.terms = u.net.terms → ∀ j < n.terms.n.val, (n.knows family).val.testBit j ↔ p j) :
    (loose E V).Gives 16000 u ((List.range 10).mapM fun _ => on (Build.source family .Bit c)) fun l u' => Ten u'.net c p l := by
  have hc : c < lanes := hc'.trans_lt (by decide)
  have := C.mapM (k := 1600) (u := u) (l := List.range 10) (g := fun _ => on (Build.source family .Bit c))
    (fun _ w u' => Ten u'.net c p (.replicate 10 w)) (fun _ _ _ _ _ a h => h.grow a.grows.within) fun _ _ u' a =>
      ((loosen (gives_source B hc (.inl rfl))).more (by simp [span]; omega)).imp fun w u'' b h => ⟨by simp, fun v m => by
        cases List.eq_of_mem_replicate m
        refine ⟨⟨_, h.1.node, rfl, rfl, hc, rfl, rfl⟩, fun x e j hj => ?_⟩
        cases Option.mem_unique e h.1.node
        exact hp _ a.grows.within.terms j (b.grows.within.terms ▸ hj)⟩
  refine (this.more (by simp)).imp fun l _ _ h => ⟨by simpa using h.1, fun w m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  exact (h.2 i hi).2 _ (by simp)
theorem gateRun_gives {f t c} (hf : f ≤ 12) (hc' : c ≤ 98304) (hn : u.net.terms.n.val ≤ 31) :
    (loose E V).Gives 511000 u (gateRun f t c) fun g u' => g.Stands u'.net f t c ∧ g.Tied u'.net f := by
  have hc : c < lanes := hc'.trans_lt (by decide)
  refine loose_sound fun s _ _ => get_bind ?_
  dsimp only
  generalize hs : inTurn u.state.preparers t (f + 1) = senders
  have len : senders.length = f + 1 := by rw [← hs, inTurn_length]
  have lt : ∀ j ∈ senders, j < 32 := fun j m => (mem_listed.1 (mem_inTurn s.sets.2.1 (hs ▸ m))).1
  refine C.bind (C.mapM (k := 16000) (fun i l u => Ten u.net c (· = senders[i]!) l) (fun _ _ _ _ _ a h => h.grow a.grows.within)
    fun i hi u₁ _ => ?_) (by simp; omega) fun led u₁ a₁ h₁ => ?_
  · simp only [List.getElem_range]
    exact ten_gives B C hc' fun _ _ j _ => knows_known (lt _ (by simp at hi; simp [show i < senders.length by omega]))
  refine C.bind (ten_gives B C (p := fun j => ¬ (setOf (senders.take f)).val.testBit j) hc' fun n e j hj =>
    knows_one (by rw [e, a₁.grows.within.terms]; exact hn) hj) (by simp; omega) fun last u₂ a₂ h₂ => ?_
  refine C.bind ((loosen (gives_source B hc (.inr (.inl rfl)))).more (k' := 98368) (by simp [span]; omega)) (by simp; omega) fun mu u₃ a₃ h₃ => ?_
  refine C.bind (loosen (gives_sum B hc (by omega))) (by simp; omega) fun sum u₄ a₄ h₄ => ?_
  refine C.bind (loosen (gives_given B hc (by decide) (.inr (.inl rfl)))) (by simp; omega) fun side u₅ a₅ h₅ => ?_
  have w₅ := ((a₂.grows.trans a₃.grows).trans a₄.grows).trans a₅.grows
  have hl : led.length = f := by simpa using h₁.1
  rw [← bind_assoc]
  refine C.bind ((loosen (gives_tied B (.inr ⟨side, rfl, rfl⟩) (by simp [lanes]) (by simpa using Net.has_of h₅.1.node) fun x m => ?_)).more
    (k' := 105300) (by simp [Net.count_of h₅.1.node]; omega)) (by simp; omega) fun _ u₆ a₆ h₆ => C.pure ?_
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.of_mem_zip m).2
    have h2 := e ▸ h₁.2 i hi
    exact ⟨lt _ (List.of_mem_zip m).1, by rintro e; simp [Ten, e] at h2, by rw [h2.1]; omega, fun w m => ((h2.grow w₅.within).2 w m).1.has⟩
  have w₁ := w₅.trans a₆.grows
  have g : Grows V u₆ u₆ := .refl _
  have w₀ := (a₁.grows.trans w₁).trans g
  refine ⟨⟨by rw [w₀.within.parties, ← s.sets.1, hs], rfl, by simp [hl], fun i hi => ?_,
    Net.Is.grow ⟨_, h₃.1.node, rfl, rfl, hc, rfl, rfl⟩ (((a₄.grows.trans a₅.grows).trans a₆.grows).trans g).within,
    ((a₅.grows.trans a₆.grows).trans g).within.sum h₄.1.1, ((a₅.grows.trans a₆.grows).trans g).within.shown h₄.1.2.1,
    Net.Is.grow ⟨_, h₅.1.node, rfl, rfl, hc, rfl, rfl⟩ (a₆.grows.trans g).within,
    le_trans (by rw [h₄.1.2.2]; omega) ((a₅.grows.trans a₆.grows).trans g).within.last⟩, by simpa [GateRun.Tied, ← hl] using h₆⟩
  by_cases c' : i < f
  · have := (h₁.2 i (by omega)).grow (w₁.trans g).within
    simpa [Ten, c', List.getElem?_append_left (show i < led.length by omega), List.getElem?_eq_getElem (show i < led.length by omega)] using this
  · have := h₂.grow ((((a₃.grows.trans a₄.grows).trans a₅.grows).trans a₆.grows).trans g).within
    obtain rfl : i = led.length := by omega
    simpa [Ten, c', hl] using this
theorem gateRuns_gives {f count} (hf : f ≤ 12) (hc : count ≤ 64) (hn : u.net.terms.n.val ≤ 31) (hs : 0 < u.net.terms.slots.val) :
    (loose E V).Gives 16400000 u (gateRuns f count) fun l u' => let m := card u.net.parties.preparers
      l.length = (if count * 1536 = 0 then 0 else m) ∧ ∀ t (h : t < l.length), l[t].Stands u'.net f t (Pieces.size (count * 1536) m t) ∧
        l[t].Tied u'.net f := by
  refine loose_sound fun s _ _ => get_bind ?_
  refine C.bind (loosen (gives_turnTo B hs)) (by omega) fun _ u₁ a₁ _ => ?_
  have := card_le u.state.preparers
  have h0 := s.sets.2.1
  rw [← s.sets.1]
  split
  · exact C.pure (by simp [*])
  refine ((C.mapM (k := 511000) (fun t g v => g.Stands v.net f t (Pieces.size (count * 1536) (card u.state.preparers) t) ∧ g.Tied v.net f)
    (fun _ _ _ _ _ a h => ⟨h.1.grow a.grows.within, h.2.grow a.grows.within⟩) fun t ht u₂ a₂ => ?_).more (by simp; omega)).imp fun l _ _ h => ⟨by simpa [*] using h.1, h.2⟩
  simp only [List.getElem_range]
  refine gateRun_gives B C hf ?_ (by rw [(a₁.grows.trans a₂.grows).within.terms]; exact hn)
  have : count * 1536 * (t + 1) / card u.state.preparers ≤ count * 1536 :=
    Nat.div_le_of_le_mul (by simp at ht; rw [mul_comm (card _)]; exact Nat.mul_le_mul_left _ ht)
  exact ((Nat.sub_le _ _).trans this).trans (by omega)

/-- The given digits and their kept powers so far. -/
def Raised (n : Net) (c r : ℕ) (l : List Wire) : Prop := l ≠ [] ∧ (∀ w ∈ l.head?, n.Is .Short c r .given w) ∧
  ∀ w ∈ l.tail, ∃ k ≤ n.last, r ≤ k ∧ n.Is .Short c k .kept w
omit B C in
/-- On true replies, vector i of l holds the power i + 1 of w on c lanes. -/
def Powers (V : Values) (n : Net) (c : ℕ) (w : Wire) (l : List Wire) : Prop :=
  V.Agree n → ∀ i (h : i < l.length), ∀ k < c, V.short l[i] k = V.short w k ^ (i + 1)
theorem powers_gives {bits c r} (hb : 4 ≤ bits ∧ bits ≤ 6) (hc' : c ≤ 8352) (hr : r ≤ u.net.last + 1) :
    (loose E V).Gives 1600000 u (powers bits c r) fun l u' => PowersStand u'.net bits c r l ∧ Powers V u'.net c l[0]! l := by
  have hc : c < lanes := hc'.trans_lt (by decide)
  have sum : ∀ b ≤ 6, ∑ j ∈ Finset.range b, 2 ^ j * 25122 ≤ 1590000 := by decide
  unfold powers PowersStand
  split
  · exact C.pure ⟨rfl, fun _ _ h => by simp at h⟩
  refine loose_sound fun s _ _ => C.bind (loosen (gives_given B hc (by have := s.last_lt; omega) (.inr (.inr rfl)))) (by omega)
    fun w u₁ a₁ h₁ => ?_
  have two : 16 ≤ 2 ^ bits ∧ 2 ^ bits ≤ 64 := ⟨Nat.pow_le_pow_right (n := 2) (by omega) hb.1, Nat.pow_le_pow_right (n := 2) (by omega) hb.2⟩
  refine ((C.foldlM' (fun i l u => l.length = min (2 ^ i) (2 ^ bits - 1) ∧ r ≤ u.net.last + 1 ∧ (l[0]! = w ∧ Powers V u.net c w l) ∧ Raised u.net c r l)
    (2 ^ · * 25122)
    ⟨by simp; omega, hr.trans (by have := a₁.grows.within.last; omega), ⟨rfl, fun _ i h k _ => by
      obtain rfl : i = 0 := by simpa using h
      simp⟩, by simp,
      by simpa using ⟨_, h₁.1.node, rfl, rfl, hc, rfl, rfl⟩, by simp⟩ ?_).more ((sum _ (by simp; omega)).trans (by omega))).imp ?_
  · rintro i hi out u₂ - ⟨h1, h2, ⟨p0, p1⟩, h3, h4, h5⟩
    have all : ∀ (n : Net), u₂.net.Within n → ∀ w ∈ out, ∃ x ∈ n.node w, x.ring = .Short ∧ x.count = c ∧ x.ready ≤ n.last + 1 ∧
        (w = out[out.length - 1]! → r ≤ x.ready) := fun n a w m => by
      have := a.last
      obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil h3
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨x, e1, e2, e3, -, e4, -⟩ := (h4 w rfl).grow a; exact ⟨x, e1, e2, e3, by omega, by omega⟩
      · obtain ⟨k, e0, e0', e⟩ := h5 w m
        obtain ⟨x, e1, e2, e3, -, e4, -⟩ := e.grow a; exact ⟨x, e1, e2, e3, by omega, by omega⟩
    have lastIn : out[out.length - 1]! ∈ out := by
      have := List.length_pos_iff.2 h3; simp [show out.length - 1 < out.length by omega]
    refine C.bind (C.mapM (k := 25122) (fun j v u => (∃ k ≤ u.net.last, r ≤ k ∧ u.net.Is .Short c k .kept v) ∧
        (V.Agree u.net → ∀ k < c, V.short v k = V.short w k ^ (out.length + j + 1)))
      (fun _ _ _ _ _ a ⟨⟨k, e1, e2, e3⟩, e4⟩ => ⟨⟨k, e1.trans a.grows.within.last, e2, e3.grow a.grows.within⟩, fun g => e4 (a.agrees g)⟩) fun j hj u₃ a₃ => ?_)
      (by simp; omega) fun more u₃ a₃ h => C.pure ⟨?_, h2.trans (by have := a₃.grows.within.last; omega), ⟨?_, fun g j hj k hk => ?_⟩, by simp [h3], ?_, ?_⟩
    · refine loose_sound fun s₃ _ _ => get_bind ?_
      obtain ⟨x, x1, x2, x3, x4, x5⟩ := all _ a₃.grows.within _ lastIn
      obtain ⟨y, y1, -, -, y4, -⟩ := all _ a₃.grows.within _ (List.mem_of_mem_take (List.getElem_mem hj))
      have pos := List.length_pos_iff.2 h3
      have hj' : j < out.length := by simp at hj; omega
      have val : V.Agree u₃.net → ∀ k < c, V.short out[out.length - 1]! k * V.short (out.take (2 ^ bits - 1 - out.length))[j] k =
          V.short w k ^ (out.length + j + 1) := fun g k hk => by
        rw [getElem!_pos out _ (by omega), List.getElem_take, p1 (a₃.agrees g) _ _ k hk, p1 (a₃.agrees g) _ _ k hk, ← pow_add]
        congr 1; omega
      generalize (out.take _)[j] = v at y1 val ⊢
      generalize out[out.length - 1]! = a at x1 x5 val ⊢
      have k : u₃.net.kept [(a, v)] none = ⟨.Short, c, max x.ready y.ready + 1, .kept, .form [(a, v)] none, 0#u32, false⟩ := by
        simp [Net.kept, Net.wires, Net.ring, Net.count, Net.ready, show u₃.net.node a = some x from x1, show u₃.net.node v = some y from y1, x2, x3]
      refine ((loosen (gives_keep B ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using ⟨Net.has_of x1, Net.has_of y1⟩⟩
        (by rw [k]; have := s₃.small; simp; omega))).more (by rw [k]; simp [Node.price, span]; omega)).imp fun w' u₄ a₄ h => ?_
      rw [k] at h
      refine ⟨⟨_, by rw [h.1.2]; simp [Net.sends, Net.tick], by have := x5 rfl; show r ≤ max x.ready y.ready + 1; omega, _, h.1.node, rfl, rfl,
        hc, rfl, rfl⟩, fun g i hi => ?_⟩
      rw [(g.1 _ _ h.1.node i hi).2.2 rfl, ← val (a₄.agrees g) i hi]
      simp [Rule.at, formAt]
    · rw [List.length_append, h.1, List.length_take, h1, pow_succ]; omega
    · obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil h3
      simpa using p0
    · by_cases c' : j < out.length
      · rw [List.getElem_append_left c']; exact p1 (a₃.agrees g) j c' k hk
      · rw [List.getElem_append_right (not_lt.1 c'), (h.2 _ _).2 g k hk]
        congr 1; omega
    · obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil h3
      simpa using (h4 v rfl).grow a₃.grows.within
    · intro w m
      rw [List.tail_append_of_ne_nil h3] at m
      rcases List.mem_append.1 m with m | m
      · obtain ⟨k, e1, e2, e3⟩ := h5 w m; exact ⟨k, e1.trans a₃.grows.within.last, e2, e3.grow a₃.grows.within⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m; exact (h.2 j hj).1
  · rintro l u₂ - ⟨h1, -, ⟨p0, p1⟩, -, h4, h5⟩
    simp only [List.length_range] at h1
    refine ⟨⟨by omega, ?_, h4, fun w m => by obtain ⟨k, e1, -, e3⟩ := h5 w m; exact ⟨k, e1, e3⟩⟩, p0 ▸ p1⟩
    obtain ⟨w, m⟩ := List.exists_mem_of_length_pos (l := l.tail) (by simp; omega)
    obtain ⟨k, e1, e2, -⟩ := h5 w m; omega
omit B C in
/-- Both facts on powers. -/
def Powered (V : Values) (n : Net) (bits c r : ℕ) (l : List Wire) : Prop := PowersStand n bits c r l ∧ Powers V n c l[0]! l
omit B C in
theorem Powered.grow {bits c r l} (h : Powered V u.net bits c r l) (a : Grows V u u') : Powered V u'.net bits c r l :=
  ⟨h.1.grow a.within, fun g => h.2 (a.agree g)⟩
omit B C in
theorem Powered.raised {bits c r l} (h : Powered V n bits c r l) (g : V.Agree n) : V.Raised n l := fun i hi k hk => by
  have := h.1
  unfold PowersStand at this
  split at this
  · simp [this] at hi
  have e : n.count l[i] = c := by
    cases l with
    | nil => simp at hi
    | cons v l =>
      cases i with
      | zero => obtain ⟨x, e1, -, e2, -⟩ := this.2.2.1 v rfl; exact (Net.count_of e1).trans e2
      | succ i => obtain ⟨_, -, x, e1, -, e2, -⟩ := this.2.2.2 _ (List.getElem_mem (by simpa using hi : i < l.length)); exact (Net.count_of e1).trans e2
  rw [h.2 g i hi k (e ▸ hk), getElem!_pos l 0 (by omega)]
theorem allPowers_gives {counts : List (List ℕ)} {r} (hs : counts.length ≤ u.net.terms.slots.val)
    (hc : ∀ s b : ℕ, (counts[s]!)[b]! ≤ 8352) (hr : r ≤ u.net.last + 1) :
    (loose E V).Gives (counts.length * 4800064) u (allPowers counts r) fun l u' => l.length = counts.length ∧
      ∀ s < counts.length, l[s]!.length = 3 ∧ ∀ b < 3, Powered V u'.net (b + 4) (counts[s]!)[b]! r (l[s]!)[b]! := by
  refine ((C.mapM (k := 4800064) (fun s (l : List (List Wire)) u => l.length = 3 ∧ ∀ b < 3, Powered V u.net (b + 4) (counts[s]!)[b]! r l[b]!)
    (fun _ _ _ _ _ a h => ⟨h.1, fun b hb => (h.2 b hb).grow a.grows⟩) fun s hs' u₁ a₁ => ?_).more (by simp)).imp
    fun l _ _ h => ⟨by simpa using h.1, fun s hs => by have := h.1; simp at this; simpa [show s < l.length by omega] using h.2 s (by omega)⟩
  simp only [List.length_zipIdx] at hs'
  simp only [List.getElem_zipIdx, zero_add]
  refine C.bind (loosen (gives_turnTo B (by rw [a₁.grows.within.terms]; omega))) (by omega) fun _ u₂ a₂ _ => ?_
  refine ((C.mapM (k := 1600000) (fun b l u => Powered V u.net (b + 4) (counts[s]!)[b]! r l) (fun _ _ _ _ _ a h => h.grow a.grows)
    fun b hb u₃ a₃ => ?_).more (by simp)).imp fun l _ _ h => ⟨by have := h.1; simpa using this, fun b hb => by
      have : b < l.length := by rw [h.1]; exact hb
      simpa [this] using h.2 b this⟩
  have e : [4, 5, 6][b] = b + 4 := by simp at hb; interval_cases b <;> rfl
  have := ((a₁.grows.trans a₂.grows).trans a₃.grows).within.last
  simpa [e, hs', Powered] using powers_gives B C (u := u₃) (bits := b + 4) (by simp at hb; omega) (hc s b) (hr.trans (by omega))

end Refine.Yedoma
