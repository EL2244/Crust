import Refine.MoulinMajorityFull.Proof.CircuitSteps
open Refine.MoulinMajorityFull Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Program
variable {α : Type}

def joinSize (l : List α) : ℕ := if l = [] then 1 else 2
def facs : List (α × α) → List (α × α)
  | x :: y :: l => (x.2, y.1) :: (if l = [] then [] else [(x.2, y.2)]) ++ facs l
  | _ => []
def joinCount (n : ℕ) : ℕ := n / 2 + n / 2 - if 2 ≤ n ∧ n % 2 = 0 then 1 else 0
theorem facs_length : ∀ l : List (α × α), (facs l).length = joinCount l.length
  | [] => by simp [facs, joinCount]
  | [_] => by simp [facs, joinCount]
  | [_, _] => by simp [facs, joinCount]
  | x :: y :: z :: l => by
    have := facs_length (z :: l)
    simp only [facs, List.length_cons, List.length_append, reduceCtorEq, if_false, List.length_nil, joinCount] at this ⊢
    rw [this]; split_ifs <;> omega
theorem facs_cons (x y : α × α) (l) : (facs (x :: y :: l)).length = joinSize l + (facs l).length := by
  by_cases e : l = [] <;> simp [facs, joinSize, e]
  omega
def joinV : List (Fp × Fp) → List (Fp × Fp) → List (Fp × Fp)
  | x :: _ :: l, r => (x.1 + (r.getD 0 0).2, ((r.take (joinSize l)).getD 1 0).2) :: joinV l (r.drop (joinSize l))
  | l, _ => l
def product (z : Fp × Fp) : Relation Fp := ⟨[z], 0, some false⟩
theorem round_facts : ∀ l : List (Fp × Fp), (mergeRound l).Live ∧ (mergeRound l).first = (facs l).map product ∧
    ((mergeRound l).Flies ∨ mergeRound l = done l ∧ l.length ≤ 1) ∧ ∀ r, r.length = (facs l).length → (mergeRound l).next r = done (joinV l r)
  | [] => ⟨trivial, rfl, .inr ⟨rfl, by simp⟩, fun _ _ => rfl⟩
  | [_] => ⟨trivial, rfl, .inr ⟨rfl, by simp⟩, fun _ _ => rfl⟩
  | x :: y :: l => by
    obtain ⟨h1, h2, -, h4⟩ := round_facts l
    set p := mulShared (if l = [] then 1 else 2) (fun _ => x.2) fun i => if i = 0 then y.1 else y.2 with hp
    have lp : p.Live := trivial
    have fp : p.first = ((x.2, y.1) :: (if l = [] then [] else [(x.2, y.2)])).map product := by
      by_cases e : l = [] <;> simp only [hp, e, if_true, if_false] <;> rfl
    have np : p.first.length = joinSize l := by by_cases e : l = [] <;> simp [fp, e, joinSize]
    rw [mergeRound, ← hp]
    refine ⟨by simpa using live_par lp h1, by rw [first_map, first_par lp h1, fp, h2, facs, List.map_append],
      .inl (by simpa using flies_par lp h1 (.inl trivial)), fun r hr => ?_⟩
    rw [facs_cons] at hr
    rw [next_map, next_par lp h1 (by rw [np, h2, List.length_map, hr]), np, h4 _ (by simp only [List.length_drop]; omega), par_done]
    have : (r.take (joinSize l)).getD 0 0 = r.getD 0 0 := by
      by_cases e : l = [] <;> cases r <;> simp [joinSize, e]
    rw [joinV, ← this]; rfl
theorem rounds_short (n : ℕ) {l : List (Fp × Fp)} (h : mergeRound l = done l) : mergeRounds n l = done l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mergeRounds, h, bind_done'', ih]
theorem rounds_facts (n : ℕ) (l : List (Fp × Fp)) : (mergeRounds (n + 1) l).Live ∧ (mergeRounds (n + 1) l).first = (facs l).map product ∧
    ∀ r, r.length = (facs l).length → (mergeRounds (n + 1) l).next r = mergeRounds n (joinV l r) := by
  obtain ⟨-, h2, h3, h4⟩ := round_facts l
  rcases h3 with h | ⟨h, e⟩
  · obtain ⟨a, b, c⟩ := h.bind (mergeRounds n)
    exact ⟨a.live, b.trans h2, fun r hr => by rw [mergeRounds, c, h4 r hr, bind_done'']⟩
  · have j (r) : joinV l r = l := by match l, e with | [], _ => rfl | [_], _ => rfl
    rw [rounds_short _ h]
    exact ⟨trivial, by rw [← h2, h], fun r _ => by rw [j, rounds_short _ h]; rfl⟩
def roundAll : List (List (Fp × Fp)) → List (Fp × Fp) → List (List (Fp × Fp))
  | [], _ => []
  | l :: L, r => joinV l (r.take (facs l).length) :: roundAll L (r.drop (facs l).length)
theorem nexts_rounds (n : ℕ) : ∀ (L : List (List (Fp × Fp))) (r), r.length = (L.flatMap facs).length →
    nexts (L.map (mergeRounds (n + 1))) r = (roundAll L r).map (mergeRounds n)
  | [], _, _ => rfl
  | l :: L, r, h => by
    obtain ⟨-, b, c⟩ := rounds_facts n l
    rw [List.flatMap_cons, List.length_append] at h
    rw [List.map_cons, nexts, b, List.length_map, c _ (by simp only [List.length_take]; omega),
      nexts_rounds n L _ (by simp only [List.length_drop]; omega), roundAll, List.map_cons]

namespace Tie.Prog
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {n : ℕ}
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.rounds {L : List (List (Fp × Fp))} (h : Prog.Boards pts ys m m' ((L.flatMap facs).map product)) (n : ℕ) :
    Prog.Steps pts ys m m' (L.map (mergeRounds (n + 1))) ((roundAll L (Prog.reply pts ys m ((L.flatMap facs).map product))).map (mergeRounds n)) := by
  have e : (L.map (mergeRounds (n + 1))).flatMap Program.first = (L.flatMap facs).map product := by
    rw [List.flatMap_map, List.map_flatMap]; exact List.flatMap_congr fun l _ => (rounds_facts n l).2.1
  refine ⟨fun p hp => ?_, e ▸ h, by rw [e, nexts_rounds n L _ (by rw [Prog.reply_length, List.length_map])]⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hp
  exact (rounds_facts n l).1

def _root_.Refine.MoulinMajorityFull.Prog.SegAt (m : Prog) (ys : Ys) : List (ℕ × ℕ) → List (Fp × Fp) → Prop
  | [], k => k = []
  | z :: l, k => ∃ x k', k = x :: k' ∧ (z.1 < m.wires ∧ m.val ys z.1 = x.1) ∧ (l ≠ [] → z.2 < m.wires ∧ m.val ys z.2 = x.2) ∧ SegAt m ys l k'
def _root_.Refine.MoulinMajorityFull.Prog.SegFree (m : Prog) : List (ℕ × ℕ) → Prop
  | [] => True
  | z :: l => (z.1 < m.wires ∧ m.wait z.1 = false) ∧ (l ≠ [] → z.2 < m.wires ∧ m.wait z.2 = false) ∧ SegFree m l
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAt.length : ∀ {l k}, Prog.SegAt m ys l k → k.length = l.length
  | [], _, h => by rw [show _ = [] from h]; rfl
  | _ :: _, _, ⟨_, _, e, _, _, h⟩ => by rw [e, List.length_cons, h.length, List.length_cons]
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAt.grows (g : m.Grows m' n) : ∀ {l k}, Prog.SegAt m ys l k → Prog.SegAt m' ys l k
  | [], _, h => h
  | _ :: _, _, ⟨x, k, e, a, b, h⟩ => ⟨x, k, e, ⟨a.1.trans_le g.wires.1, ((g.old _ a.1).2 ys).trans a.2⟩,
    fun c => ⟨(b c).1.trans_le g.wires.1, ((g.old _ (b c).1).2 ys).trans (b c).2⟩, h.grows g⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SegFree.grows (g : m.Grows m' n) : ∀ {l}, Prog.SegFree m l → Prog.SegFree m' l
  | [], h => h
  | _ :: _, ⟨a, b, h⟩ => ⟨⟨a.1.trans_le g.wires.1, (g.old _ a.1).1.trans a.2⟩,
    fun c => ⟨(b c).1.trans_le g.wires.1, (g.old _ (b c).1).1.trans (b c).2⟩, h.grows g⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAt.land (s : List Fp) : ∀ {l k}, Prog.SegAt m ys l k → Prog.SegAt (m.land s) ys l k ∧ Prog.SegFree (m.land s) l
  | [], _, h => ⟨h, trivial⟩
  | _ :: _, _, ⟨x, k, e, a, b, h⟩ => ⟨⟨x, k, e, a, b, (h.land s).1⟩, ⟨a.1, rfl⟩, fun c => ⟨(b c).1, rfl⟩, (h.land s).2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAt.facs : ∀ {l k}, Prog.SegAt m ys l k → (facs l).map (fun z => (m.val ys z.1, m.val ys z.2)) = facs k
  | [], _, h => by rw [show _ = [] from h]; rfl
  | [_], _, ⟨_, _, e, _, _, h⟩ => by rw [e, show _ = [] from h]; rfl
  | _ :: _ :: l, _, ⟨_, _, e, _, b, _, k, e', a', b', h⟩ => by
    have := h.facs
    have n : l = [] ↔ k = [] := by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length]
    subst e e'
    by_cases c : l = []
    · simp [MoulinMajority.facs, c, n.1 c, (b (by simp)).2, a'.2]
    · simp [MoulinMajority.facs, c, mt n.2 c, (b (by simp)).2, a'.2, (b' c).2, this]
theorem _root_.Refine.MoulinMajorityFull.Prog.SegFree.facs : ∀ {l}, Prog.SegFree m l → ∀ z ∈ facs l, (z.1 < m.wires ∧ m.wait z.1 = false) ∧ z.2 < m.wires ∧ m.wait z.2 = false
  | [], _ => by simp [MoulinMajority.facs]
  | [_], _ => by simp [MoulinMajority.facs]
  | _ :: _ :: l, ⟨_, b, a', b', h⟩ => by
    have := h.facs
    have := b (by simp)
    by_cases c : l = []
    · simp [MoulinMajority.facs, *]
    · have := b' c
      simp only [MoulinMajority.facs, if_neg c, List.cons_append, List.nil_append, List.mem_cons]
      rintro z (rfl | rfl | hz) <;> [exact ⟨‹_›, a'⟩; exact ⟨‹_›, ‹_›⟩; exact h.facs z hz]
end Tie.Prog
end MoulinMajority
