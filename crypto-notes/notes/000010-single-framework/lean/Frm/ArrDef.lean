namespace Frm.Arr

/-- What a node provides, needs or excludes. -/
inductive Feat
  | once | reusable | depthOne | masked | vectorSpace | finiteValues | solvable
  | opens | quorumOpens | sums | claims | resets
  deriving DecidableEq
/-- The program and its values: one-time slots, one opening only, masked middle steps, values in
a vector space over a finite field, values in a finite group, opened maps with computable preimages. -/
structure Cls where
  once : Bool
  depthOne : Bool
  masked : Bool
  vectorSpace : Bool
  finiteValues : Bool
  solvable : Bool
/-- Shamir shares from a dealer, opened under tags, under tags with quorum delivery, under pairwise MACs (lam coordinates, n
deliveries), as sums under pads, or as sums under pads with masks for the claims. -/
inductive Eng | tags | quorumTags | macs (lam n : Nat) | pads | covers
  deriving DecidableEq
/-- Echo and verified openings; signers named online, with resets; the same with quorums of v; one sum; sums and a conditional release. -/
inductive Form | echo | late | quorum (v : Nat) | sum | gated
  deriving DecidableEq
/-- N parties, sets of T or more, degree deg, f corrupt, e resettable, at most m holders of a slot. -/
structure Arr where
  cls : Cls
  form : Form
  eng : Eng
  N : Nat
  T : Nat
  deg : Nat
  f : Nat
  e : Nat
  m : Nat
  /-- the honest members of a set of T form a quorum -/
  output : Bool := false

def Cls.is (c : Cls) : Feat → Bool
  | .once => c.once | .reusable => !c.once | .depthOne => c.depthOne | .masked => c.masked
  | .vectorSpace => c.vectorSpace | .finiteValues => c.finiteValues
  | .solvable => c.solvable | _ => false
def Cls.provides (c : Cls) : List Feat :=
  [.once, .reusable, .depthOne, .masked, .vectorSpace, .finiteValues, .solvable].filter c.is
def Eng.provides : Eng → List Feat
  | .tags => [.opens] | .quorumTags => [.quorumOpens] | .macs .. => [.opens] | .pads => [.sums] | .covers => [.claims]
def Eng.needs : Eng → List Feat
  | .tags => [] | .quorumTags => [] | .macs .. => [.vectorSpace] | .pads => [.finiteValues] | .covers => [.finiteValues]
def Form.needs : Form → List Feat
  | .echo => [.opens] | .late => [.opens] | .quorum _ => [.quorumOpens]
  | .sum => [.sums, .once, .depthOne] | .gated => [.claims, .once, .masked]
def Form.excludes : Form → List Feat
  | .late => [] | .quorum _ => [] | _ => [.resets]
def Arr.has (a : Arr) : List Feat := a.cls.provides ++ a.eng.provides ++ (if a.e = 0 then [] else [.resets])
def Eng.numbers (a : Arr) : Eng → Bool
  | .tags => a.deg + 1 + a.f ≤ a.T
  | .quorumTags => match a.form with | .quorum v => a.deg + 1 + a.f ≤ v | _ => false
  | .covers => 2 * a.deg + 1 ≤ a.T
  | .macs lam _ => 0 < lam && a.deg + 1 ≤ a.T
  | _ => a.deg + 1 ≤ a.T
def Form.numbers (a : Arr) : Form → Bool
  | .late => (!a.cls.once || a.m + a.f + a.e < 2 * a.T) && !a.output
  | .quorum v => (!a.cls.once || a.m + a.f + a.e < 2 * v) && v ≤ a.T && (!a.output || v + a.f ≤ a.T)
  | _ => !a.output
/-- **The test.** -/
def Arr.valid (a : Arr) : Bool :=
  (a.eng.needs ++ a.form.needs).all (· ∈ a.has) && a.form.excludes.all (· ∉ a.has) &&
  decide (a.f ≤ a.deg) && a.eng.numbers a && a.form.numbers a && decide (a.T ≤ a.m ∧ a.m ≤ a.N ∧ a.e ≤ a.N)

/-- For one-time slots, two sets of t among the holders share an honest party that cannot be reset. -/
def Arr.Count (a : Arr) (t : Nat) : Prop := a.cls.once = true → a.m + a.f + a.e < 2 * t
/-- Shamir openings, or MAC openings in a vector space. -/
def Arr.Opens (a : Arr) : Prop :=
  (a.eng = .tags ∧ a.deg + a.f + 1 ≤ a.T) ∨ ((∃ lam q, a.eng = .macs lam q) ∧ a.cls.vectorSpace = true ∧ a.deg < a.T)
/-- **The conditions on which the realization rests.** -/
def Arr.Secure (a : Arr) : Prop := a.f ≤ a.deg ∧ match a.form with
  | .echo => a.Opens
  | .late => a.Opens ∧ a.Count a.T
  | .quorum v => a.eng = .quorumTags ∧ a.deg + a.f + 1 ≤ v ∧ a.Count v
  | .sum => a.eng = .pads ∧ a.cls.once = true ∧ a.cls.finiteValues = true ∧ a.deg < a.T
  | .gated => a.eng = .covers ∧ a.cls.once = true ∧ a.cls.finiteValues = true ∧ a.cls.masked = true
/-- The other conditions of the test. -/
def Arr.Rest (a : Arr) : Prop := a.T ≤ a.m ∧ a.m ≤ a.N ∧ a.e ≤ a.N ∧ (∀ q, a.eng ≠ .macs 0 q) ∧ match a.form with
  | .echo => a.e = 0 ∧ a.output = false
  | .late => a.output = false
  | .quorum v => v ≤ a.T ∧ (a.output = true → v + a.f ≤ a.T)
  | .sum => a.cls.depthOne = true ∧ a.e = 0 ∧ a.output = false
  | .gated => 2 * a.deg + 1 ≤ a.T ∧ a.e = 0 ∧ a.output = false

/-- The test under adaptive corruption of up to deg parties. -/
def Arr.validAdaptive (a : Arr) : Bool :=
  a.valid && a.form == .echo && a.eng == .tags && decide (.solvable ∈ a.has) && decide (2 * a.deg + 1 ≤ a.T)

structure Valid (a : Arr) : Prop where
  eng : ∀ x ∈ a.eng.needs, x ∈ a.has
  form : ∀ x ∈ a.form.needs, x ∈ a.has
  few : a.f ≤ a.deg
  engN : a.eng.numbers a = true
  formN : a.form.numbers a = true
theorem Arr.valid_spec {a : Arr} (h : a.valid = true) : Valid a := by
  simp only [Arr.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at h
  exact ⟨fun x k => h.1.1.1.1.1 x (.inl k), fun x k => h.1.1.1.1.1 x (.inr k), h.1.1.1.2, h.1.1.2, h.1.2⟩
/-- The test is the conjunction of the two groups of conditions. -/
theorem valid_split (a : Arr) : a.valid = true ↔ a.Secure ∧ a.Rest := by
  obtain ⟨⟨o, d1, mk, vs, fv, so⟩, form, eng, N, T, g, f, e, m, out⟩ := a
  by_cases he : e = 0 <;> cases form <;> cases eng <;>
    simp [Arr.valid, Arr.Secure, Arr.Rest, Arr.Opens, Arr.Count, Arr.has, Eng.needs, Form.needs, Form.excludes, Eng.provides,
      Cls.provides, Cls.is, Eng.numbers, Form.numbers, he] <;> grind
theorem Arr.secure {a : Arr} (h : a.valid = true) : a.Secure := ((valid_split a).1 h).1
theorem count_in {α : Type} {p : α → Bool} {W l : List α} (h : W.Nodup) (hp : ∀ i, p i = true → i ∈ l) :
    (W.filter p).length ≤ l.length := by
  classical
  induction l generalizing W p with
  | nil => rw [List.filter_eq_nil_iff.2 fun i _ k => nomatch hp i k]; exact Nat.le_refl _
  | cons x l ih =>
    have a := ih (p := fun i => p i && decide (i ≠ x)) h fun i k => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k; exact (List.mem_cons.1 (hp i k.1)).resolve_left k.2
    have b := List.length_eq_countP_add_countP (fun i => decide (i ≠ x)) (l := W.filter p)
    have c : (W.filter p).countP (fun i => decide ¬ decide (i ≠ x) = true) ≤ 1 := by
      have := List.nodup_iff_count.1 (h.filter p) x
      rw [List.count_eq_countP] at this
      exact Nat.le_trans (Nat.le_of_eq (List.countP_congr fun i _ => by simp)) this
    rw [List.countP_eq_length_filter, List.filter_filter] at b
    have e : W.filter (fun i => decide (i ≠ x) && p i) = W.filter fun i => p i && decide (i ≠ x) := by simp only [Bool.and_comm]
    rw [e] at b; simp only [List.length_cons]; omega
theorem honest_count {α : Type} {p : α → Bool} {W l : List α} (h : W.Nodup) (hp : ∀ i, p i = true → i ∈ l) :
    W.length ≤ (W.filter fun i => !p i).length + l.length := by
  have a := count_in h hp
  have b := List.length_eq_countP_add_countP p (l := W)
  simp only [List.countP_eq_length_filter, decide_not, Bool.decide_eq_true] at b
  omega

end Frm.Arr
