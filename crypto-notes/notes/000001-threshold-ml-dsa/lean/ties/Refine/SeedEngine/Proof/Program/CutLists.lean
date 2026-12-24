import Refine.SeedEngine.Proof.Program.Parts
import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Statement.Spread
/-! # Parts of rounds: the lightest part, arcs, and what a cut changes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set vec card word_val set_val vec_val)

theorem fold_lt (l : List ℕ) (t : List ℕ) (ht : ∀ i ∈ t, i < l.length) (k : ℕ) (hk : k < l.length) :
    t.foldl (fun k i => if l[i]! < l[k]! then i else k) k < l.length := by
  induction t generalizing k with
  | nil => exact hk
  | cons i t ih =>
    refine ih (fun j hj => ht j (List.mem_cons_of_mem _ hj)) _ ?_
    dsimp only; split
    exacts [ht i List.mem_cons_self, hk]
theorem lightest_lt {l : List ℕ} (h : 0 < l.length) : lightest l < l.length :=
  fold_lt l _ (fun i hi => by have := List.mem_range'_1.1 hi; omega) 0 h

/-! ## Arcs -/
theorem arc_succ (all : List ℕ) (first d : ℕ) : arc all first (d + 1) = arc all first d ||| 2 ^ all[(first + d) % all.length]! := by
  unfold arc; rw [List.range_succ, List.foldl_append]; rfl
theorem arc_bit (all : List ℕ) (first d j : ℕ) : (arc all first d).testBit j ↔ ∃ i < d, all[(first + i) % all.length]! = j := by
  induction d with
  | zero => simp [arc]
  | succ d ih =>
    rw [arc_succ, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      exacts [⟨i, by omega, e⟩, ⟨d, by omega, e⟩]
    · rintro ⟨i, hi, e⟩
      by_cases x : i = d
      exacts [.inr (x ▸ e), .inl ⟨i, by omega, e⟩]
section
variable {U : ℕ} (h0 : 0 < (listed U).length)
include h0
theorem at_mem (i : ℕ) : (listed U)[i % (listed U).length]! ∈ listed U := by
  have := Nat.mod_lt i h0
  rw [getElem!_pos (listed U) _ this]; exact List.getElem_mem _
theorem arc_lt (first d : ℕ) : arc (listed U) first d < 2 ^ 32 := by
  induction d with
  | zero => simp [arc]
  | succ d ih => rw [arc_succ]; exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by norm_num) (mem_listed.1 (at_mem h0 _)).1)
theorem at_ne {a b : ℕ} (h : a < b) (hb : b < a + (listed U).length) : (listed U)[a % (listed U).length]! ≠ (listed U)[b % (listed U).length]! := by
  rw [getElem!_pos (listed U) _ (Nat.mod_lt a h0), getElem!_pos (listed U) _ (Nat.mod_lt b h0)]
  intro e
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).1 ((listed_nodup U).getElem_inj_iff.1 e))
  omega
theorem arc_within (first d : ℕ) : arc (listed U) first d &&& U = arc (listed U) first d := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and]
  by_cases x : (arc (listed U) first d).testBit j
  · obtain ⟨i, -, e⟩ := (arc_bit ..).1 x
    simp [x, (mem_listed.1 (e ▸ at_mem h0 _)).2]
  · simp [x]
theorem arc_card (first : ℕ) {d : ℕ} (hd : d ≤ (listed U).length) : (members (arc (listed U) first d)).card = d := by
  have : members (arc (listed U) first d) = (Finset.range d).image fun i => (listed U)[(first + i) % (listed U).length]! := by
    ext j
    simp only [mem_members, arc_bit, Finset.mem_image, Finset.mem_range]
    exact and_iff_right_of_imp fun ⟨i, _, e⟩ => (mem_listed.1 (e ▸ at_mem h0 _)).1
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  have ha := Finset.mem_range.1 ha
  have hb := Finset.mem_range.1 hb
  rcases Nat.lt_trichotomy a b with x | x | x
  exacts [absurd e (at_ne h0 (by omega) (by omega)), x, absurd e.symm (at_ne h0 (by omega) (by omega))]
theorem arc_apart {a b d : ℕ} (h : a + d ≤ b) (hb : b + d ≤ a + (listed U).length) : arc (listed U) a d &&& arc (listed U) b d = 0 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_imp, arc_bit, ← Bool.not_eq_true, arc_bit]
  rintro ⟨i, hi, e⟩ ⟨i', hi', e'⟩
  exact at_ne h0 (by omega) (by omega) (e.trans e'.symm)
end

/-! ## The places of the parts -/
def pickStep (P : Plan) (x : List ℕ × List (ℕ × ℕ)) (p : ℕ) : List ℕ × List (ℕ × ℕ) :=
  if MayHide P p then (x.1.set (lightest x.1) (x.1[lightest x.1]! + size (step P p)), x.2 ++ [(p, lightest x.1)]) else x
def pickOn (P : Plan) (count : ℕ) (l : List ℕ) : List ℕ × List (ℕ × ℕ) := l.foldl (pickStep P) (List.replicate count 0, [])
theorem picked_on (P : Plan) (r count : ℕ) : picked P r count = pickOn P count (places P r) := rfl
theorem pickOn_snoc (P : Plan) (count : ℕ) (l : List ℕ) (p : ℕ) : pickOn P count (l ++ [p]) = pickStep P (pickOn P count l) p := by
  unfold pickOn; rw [List.foldl_append]; rfl
theorem pickOn_facts (P : Plan) {count : ℕ} (hc : 0 < count) (l : List ℕ) (B : ℕ) (hB : ∀ p ∈ l, MayHide P p → size (step P p) ≤ B) :
    (pickOn P count l).1.length = count ∧ ((pickOn P count l).2.map (·.1)).Sublist l ∧
      (∀ y ∈ (pickOn P count l).2, MayHide P y.1 ∧ y.2 < count) ∧ ∀ b ∈ (pickOn P count l).1, b ≤ l.length * B := by
  induction l using List.reverseRecOn with
  | nil => simp [pickOn]
  | append_singleton l p ih =>
    obtain ⟨a, b, d, e⟩ := ih fun q hq => hB q (List.mem_append_left _ hq)
    have lt := lightest_lt (a ▸ hc)
    have m : l.length * B + B = (l ++ [p]).length * B := by simp [Nat.add_mul]
    rw [pickOn_snoc, pickStep]
    split <;> rename_i x
    · refine ⟨by simpa using a, by simpa using b.append (.refl [p]), fun y hy => ?_, fun z hz => ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        exacts [d y hy, List.mem_singleton.1 hy ▸ ⟨x, lt.trans_eq a⟩]
      · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · have := e z hz; omega
        · have := e _ (List.getElem_mem lt)
          have := hB p (by simp) x
          rw [getElem!_pos (pickOn P count l).1 _ lt]; omega
    · exact ⟨a, b.trans (List.sublist_append_left ..), d, fun z hz => by have := e z hz; omega⟩

/-! ## What a cut changes -/
def mark (V : ℕ → U32) (l : List Step) (y : ℕ × ℕ) : List Step := l.set y.1 { l[y.1]! with unseen := V y.2, part := word y.2 }
theorem marks_length (V : ℕ → U32) (ys : List (ℕ × ℕ)) (L : List Step) : (ys.foldl (mark V) L).length = L.length := by
  induction ys generalizing L with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, ih, mark, List.length_set]
theorem marks_at (V : ℕ → U32) (ys : List (ℕ × ℕ)) (L : List Step) {p : ℕ} (hp : p < L.length) :
    (ys.foldl (mark V) L)[p]! = L[p]! ∨ ∃ y ∈ ys, y.1 = p ∧ (ys.foldl (mark V) L)[p]! = { L[p]! with unseen := V y.2, part := word y.2 } := by
  induction ys using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton ys y ih =>
    have l := marks_length V ys L
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ys.foldl (mark V) L = M at *
    by_cases e : y.1 = p
    · refine .inr ⟨y, by simp, e, ?_⟩
      rw [mark, e, getElem!_pos _ p (by simpa [l] using hp), List.getElem_set_self]
      rcases ih with a | ⟨_, -, -, a⟩ <;> rw [a]
    · have : (mark V M y)[p]! = M[p]! := by
        rw [mark, getElem!_pos _ p (by simpa [l] using hp), List.getElem_set_ne e, getElem!_pos M p (l ▸ hp)]
      rw [this]
      exact ih.imp id fun ⟨z, hz, a⟩ => ⟨z, List.mem_append_left _ hz, a⟩

/-- The number of parts of a round, and the set of part k of round r. -/
def partCount (P : Plan) : ℕ := (listed (preparers P)).length / P.terms.f.val
def setOf (P : Plan) (r k : ℕ) : ℕ := arc (listed (preparers P)) ((r * partCount P + k) * P.terms.f.val) P.terms.f.val
/-- P' is P with some places in parts. -/
structure Parted (P P' : Plan) : Prop where
  rest : P' = { P with steps := P'.steps }
  length : P'.steps.val.length = P.steps.val.length
  steps : ∀ p < P.steps.val.length, step P' p = step P p ∨ MayHide P p ∧ ∃ k < partCount P,
    step P' p = { step P p with unseen := set (setOf P (step P p).round.val k), part := word k }
/-- What cut_rounds needs. -/
structure Filed (P : Plan) : Prop where
  terms : Valid P.terms
  many : 2 * P.terms.f.val < card P.parties.preparers
  steps : P.steps.val.length + 1 < 2 ^ 32 ∧ ∀ s ∈ P.steps.val, s.count.val < 2 ^ 32 ∧ ∀ w ∈ s.out, w.val < P.nodes.val.length
  weighed : P.weighed.val ≤ rounds P ∧ P.weighed.val < 2 ^ 32
  places : ∀ r, 1 ≤ r → r ≤ rounds P → places P r = (List.range P.steps.val.length).filter fun p => (step P p).round.val = r
variable {P P' : Plan}
theorem Parted.refl (P : Plan) : Parted P P := ⟨rfl, rfl, fun _ _ => .inl rfl⟩
theorem Parted.bare (h : Parted P P') {p : ℕ} (hp : p < P.steps.val.length) :
    step P' p = { step P p with unseen := (step P' p).unseen, part := (step P' p).part } := by
  rcases h.steps p hp with e | ⟨-, k, -, e⟩ <;> rw [e]
theorem Parted.hide (h : Parted P P') {p : ℕ} (hp : p < P.steps.val.length) : MayHide P' p ↔ MayHide P p := by
  have e : node P' = node P := by rw [h.rest]; rfl
  unfold MayHide
  rw [h.bare hp, e]
theorem Filed.count (h : Filed P) : 2 ≤ partCount P ∧ partCount P ≤ 32 ∧ partCount P * P.terms.f.val ≤ (listed (preparers P)).length ∧
    0 < (listed (preparers P)).length := by
  have a := h.many
  have b := h.terms.1
  have d := listed_le (preparers P)
  rw [card, ← listed_length] at a
  exact ⟨(Nat.le_div_iff_mul_le b).2 a.le, (Nat.div_le_self ..).trans d, Nat.div_mul_le_self .., Nat.zero_lt_of_lt a⟩
theorem Filed.parted (h : Filed P) (k : Parted P P') : Filed P' := by
  have r := k.rest
  refine ⟨by rw [r]; exact h.terms, by rw [r]; exact h.many, ⟨k.length ▸ h.steps.1, fun s hs => ?_⟩, by rw [r]; exact h.weighed, fun x a b => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
    have hp' := k.length ▸ hp
    have e : P'.steps.val[p] = step P' p := (getElem!_pos _ p hp).symm
    have := h.steps.2 (step P p) (by rw [step, getElem!_pos _ p hp']; exact List.getElem_mem _)
    rw [e, k.bare hp', show P'.nodes = P.nodes by rw [r]]; exact this
  · rw [show Batch.places P' x = Batch.places P x by rw [r]; rfl, h.places x a (by rw [r] at b; exact b), k.length]
    exact List.filter_congr fun p hp => by rw [k.bare (List.mem_range.1 hp)]
theorem hide_size {p : ℕ} (x : MayHide P p) : size (step P p) = ((step P p).count.val + 7) / 8 := by
  unfold size; rw [x.1, x.2.1]; rfl
theorem Filed.picks (h : Filed P) {l : List ℕ} (hl : ∀ p ∈ l, p < P.steps.val.length) :
    ∀ p ∈ l, MayHide P p → size (step P p) ≤ 2 ^ 30 := fun p hp x => by
  have := (h.steps.2 (step P p) (by rw [step, getElem!_pos _ p (hl p hp)]; exact List.getElem_mem _)).1
  rw [hide_size x]; omega
theorem cutRound_eq' (c : Program) (r : ℕ) : cutRound c r = (let x := pickOn c.plan (partCount c.plan) (places c.plan r)
    if 64 < x.1[lightest x.1]! then { c with plan.steps := vec (x.2.foldl (mark fun k => set (setOf c.plan r k)) c.plan.steps.val) } else c) := rfl
theorem cutRound_parted {c : Program} (h : Filed P) (k : Parted P c.plan) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) :
    Parted P (cutRound c r).plan ∧ cutRound c r = { c with plan := (cutRound c r).plan } := by
  have g := h.parted k
  have er := k.rest
  rw [cutRound_eq']
  dsimp only
  split
  swap
  · exact ⟨k, rfl⟩
  have pl := g.places r h1 (by rw [er]; exact h2)
  have f := pickOn_facts c.plan (count := partCount c.plan) (by have := g.count; omega) (places c.plan r) _ (g.picks (l := places c.plan r) fun p hp => by
    rw [pl] at hp; exact List.mem_range.1 (List.mem_filter.1 hp).1)
  generalize pickOn c.plan (partCount c.plan) (places c.plan r) = x at *
  have v : (vec (x.2.foldl (mark fun k => set (setOf c.plan r k)) c.plan.steps.val)).val = _ :=
    vec_val (by rw [marks_length]; have := g.steps.1; omega)
  refine ⟨⟨by dsimp only; rw [er], by dsimp only; rw [v, marks_length, k.length], fun p hp => ?_⟩, rfl⟩
  have e1 : partCount c.plan = partCount P := by rw [er]; rfl
  have e2 : setOf c.plan = setOf P := by rw [er]; rfl
  rcases marks_at (fun k => set (setOf c.plan r k)) x.2 c.plan.steps.val (k.length ▸ hp) with a | ⟨y, hy, rfl, a⟩
  · have := k.steps p hp
    simp only [step, v, a] at this ⊢
    exact this
  · have m := f.2.1.subset (List.mem_map_of_mem (f := (·.1)) hy)
    rw [pl] at m
    have rr : (step P y.1).round.val = r := by
      have := of_decide_eq_true (List.mem_filter.1 m).2
      rwa [k.bare hp] at this
    refine .inr ⟨(k.hide hp).1 (f.2.2.1 y hy).1, y.2, e1 ▸ (f.2.2.1 y hy).2, ?_⟩
    have b := k.bare hp
    rw [rr, ← e2]
    simp only [step, v, a] at b ⊢
    rw [b]
theorem cuts_parted {c : Program} (h : Filed c.plan) (k : ℕ) (hk : k ≤ rounds c.plan) :
    Parted c.plan ((List.range' 1 k).foldl cutRound c).plan ∧
      (List.range' 1 k).foldl cutRound c = { c with plan := ((List.range' 1 k).foldl cutRound c).plan } := by
  induction k with
  | zero => exact ⟨.refl _, rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨x, y⟩ := cutRound_parted h a (r := 1 + 1 * k) (by omega) (by omega)
    exact ⟨x, by rw [y, b]⟩
/-- cutRounds changes the plan alone, as Parted says. -/
theorem cutRounds_parted {c : Program} (h : Filed c.plan) :
    Parted c.plan (cutRounds c).plan ∧ cutRounds c = { c with plan := (cutRounds c).plan } := by
  unfold cutRounds; split
  exacts [cuts_parted h _ h.weighed.1, ⟨.refl _, rfl⟩]

/-! ## The rules of parts -/
section
variable (h : Filed P)
include h
theorem Filed.set_val (r k : ℕ) : (set (setOf P r k)).val = setOf P r k := Build.set_val (arc_lt h.count.2.2.2 ..)
theorem Filed.set_card (r k : ℕ) : setOf P r k &&& preparers P = setOf P r k ∧ (members (setOf P r k)).card = P.terms.f.val := by
  obtain ⟨a, -, b, d⟩ := h.count
  exact ⟨arc_within d .., arc_card d _ ((Nat.le_mul_of_pos_left _ (by omega)).trans b)⟩
theorem Filed.set_apart (r : ℕ) {k k' : ℕ} (lt : k < k') (hk : k' < partCount P) : setOf P r k &&& setOf P r k' = 0 := by
  obtain ⟨-, -, b, d⟩ := h.count
  have x := Nat.mul_le_mul_right P.terms.f.val (show k + 1 ≤ k' from lt)
  have y := Nat.mul_le_mul_right P.terms.f.val (show k' + 1 ≤ partCount P from hk)
  refine arc_apart d ?_ ?_ <;> simp only [Nat.add_mul, Nat.one_mul] at * <;> omega
variable (k : Parted P P') (z : ∀ s ∈ P.steps.val, s.unseen.val = 0)
include k z
theorem Parted.of_unseen {p : ℕ} (hp : p < P'.steps.val.length) (x : (step P' p).unseen.val ≠ 0) : MayHide P p ∧ ∃ i < partCount P,
    (step P' p).unseen.val = setOf P (step P' p).round.val i ∧ (step P' p).part.val = i ∧ (step P' p).kind = .Kept ∧ (step P' p).ring = .Bit := by
  have hp' := k.length ▸ hp
  have c := h.count
  rcases k.steps p hp' with e | ⟨m, i, hi, e⟩
  · exact absurd (e ▸ z _ (by rw [step, getElem!_pos _ p hp']; exact List.getElem_mem _)) x
  · rw [e]; exact ⟨m, i, hi, h.set_val .., word_val (by omega), m.1, m.2.1⟩
theorem Parted.partsOk : PartsOk P' := by
  intro p hp
  dsimp only
  intro x
  obtain ⟨-, i, hi, a1, a2, a3, a4⟩ := k.of_unseen h z hp x
  have c := h.count
  refine ⟨a3, a4, by omega, fun p' hp' x' e1 e2 => ?_⟩
  obtain ⟨-, i', -, b1, b2, -⟩ := k.of_unseen h z hp' x'
  exact UScalar.eq_of_val_eq (by rw [a1, b1, e1, ← a2, ← b2, e2])
/-- Each set of a part lies in the preparers and has f members, and two parts of one round have disjoint sets. -/
theorem Parted.sets {p : ℕ} (hp : p < P'.steps.val.length) (x : (step P' p).unseen.val ≠ 0) :
    MayHide P p ∧ (step P' p).unseen.val &&& preparers P = (step P' p).unseen.val ∧ (members (step P' p).unseen.val).card = P.terms.f.val ∧
      ∀ p' < P'.steps.val.length, (step P' p').round = (step P' p).round → (step P' p').part ≠ (step P' p).part →
        (step P' p').unseen.val &&& (step P' p).unseen.val = 0 := by
  obtain ⟨m, i, hi, a1, a2, -⟩ := k.of_unseen h z hp x
  refine ⟨m, a1 ▸ (h.set_card ..).1, a1 ▸ (h.set_card ..).2, fun p' hp' e1 e2 => ?_⟩
  by_cases x' : (step P' p').unseen.val = 0
  · simp [x']
  obtain ⟨-, i', hi', b1, b2, -⟩ := k.of_unseen h z hp' x'
  rw [a1, b1, e1]
  rcases Nat.lt_trichotomy i i' with y | y | y
  · rw [Nat.and_comm]; exact h.set_apart _ y hi'
  · exact absurd (UScalar.eq_of_val_eq (by omega)) e2
  · exact h.set_apart _ y hi
end

end Refine.SeedEngine.Batch.Spread
