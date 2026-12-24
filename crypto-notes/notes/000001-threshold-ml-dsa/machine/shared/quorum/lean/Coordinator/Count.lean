/-! The count of failures on the rule by which the coordinator names, leaves out as late and takes back parties. -/
namespace Threshold.Count

/-- The number of parties below N with the property p. -/
def num (N : Nat) (p : Nat → Bool) : Nat := (List.range N).countP p
/-- The named parties and the parties left out as late, the failures so far, and the returns after a wait or on approval. -/
structure Ledger where
  (named leftOut : Nat → Bool := fun _ => false)
  (fails backs : Nat := 0)
def Ledger.out (b : Ledger) (i : Nat) : Bool := b.named i || b.leftOut i
/-- A run or phase with its findings, where r returns if it fails and nobody goes out; or the return of r. -/
inductive Event where
  | run (failed : Bool) (names late : List Nat) (r : Nat)
  | back (r : Nat)
/-- More than room late parties at once leave out nobody, and more than f names erase all names. -/
def Ledger.step (N f room : Nat) (b : Ledger) : Event → Ledger
  | .back r => { b with leftOut := fun i => b.leftOut i && i != r, backs := b.backs + 1 }
  | .run failed names late r =>
    let named := fun i => b.named i || names.contains i
    let late := if num N late.contains ≤ room then late else []
    let went := names.any (!b.named ·) || late.any fun i => !named i && !b.leftOut i
    { named := if f < num N named then fun _ => false else named
      leftOut := fun i => (b.leftOut i || late.contains i) && !named i && !(failed && !went && i == r)
      fails := b.fails + failed.toNat, backs := b.backs }
/-- Only corrupt parties are named, only faulty ones are late, and a failure has a finding on a party that was not out. -/
def Ledger.fair (N : Nat) (bad faulty : List Nat) (b : Ledger) : Event → Bool
  | .back _ => true
  | .run failed names late _ => names.all bad.contains && late.all faulty.contains && (!failed || (names ++ late).any fun i => i < N && !b.out i)
def Ledger.plays (N f room : Nat) (bad faulty : List Nat) : Ledger → List Event → Bool
  | _, [] => true
  | b, e :: l => b.fair N bad faulty e && (b.step N f room e).plays N f room bad faulty l
/-- **The count.** With at most f corrupt and chi ≤ room faulty parties, at most chi + R runs or phases fail, all that are out are faulty,
and N - chi good parties are not out. -/
def Counts : Prop := ∀ N f room (bad faulty : List Nat) (l : List Event), bad ⊆ faulty → bad.length ≤ f → faulty.length ≤ room →
  Ledger.plays N f room bad faulty {} l = true → let b := l.foldl (Ledger.step N f room) {}
  b.fails ≤ faulty.length + b.backs ∧ (∀ i, b.out i = true → i ∈ faulty) ∧ N - faulty.length ≤ num N fun i => !b.out i && !faulty.contains i

theorem num_succ (N : Nat) (p : Nat → Bool) : num (N + 1) p = num N p + (p N).toNat := by
  unfold num; rw [List.range_succ, List.countP_append]; cases h : p N <;> simp [h]
theorem num_mono {p q : Nat → Bool} (h : ∀ i, p i = true → q i = true) (N : Nat) : num N p ≤ num N q := List.countP_mono_left fun i _ => h i
theorem num_one {p q : Nat → Bool} {r : Nat} (h : ∀ i, i ≠ r → p i = true → q i = true) : ∀ N, num N p ≤ num N q + if r < N then 1 else 0
  | 0 => Nat.zero_le _
  | N + 1 => by
    have a := num_one h N; have c := h N
    rw [num_succ, num_succ]
    cases e : p N <;> cases e' : q N <;> simp only [e, e', Bool.toNat_true, Bool.toNat_false] at c ⊢ <;> grind
theorem num_lt {p q : Nat → Bool} {r : Nat} (h : ∀ i, p i = true → q i = true) (a : p r = false) (c : q r = true) : ∀ N, r < N → num N p < num N q
  | N + 1, lt => by
    have m := num_mono h N; have k := num_lt h a c N; have z := h N
    rw [num_succ, num_succ]
    cases e : p N <;> cases e' : q N <;> simp only [e, e', Bool.toNat_true, Bool.toNat_false] at z ⊢ <;> grind
theorem num_list (N : Nat) : ∀ (l : List Nat) {p : Nat → Bool}, (∀ i, p i = true → i ∈ l) → num N p ≤ l.length
  | [], _, h => Nat.le_of_eq (List.countP_eq_zero.2 fun i _ c => nomatch h i c)
  | r :: l, p, h => by
    have a := num_one (p := p) (q := fun i => p i && i != r) (r := r) (fun i n c => by simp [c, n]) N
    have c := num_list N l (p := fun i => p i && i != r) fun i c => by have := h i; grind
    rw [List.length_cons]; split at a <;> omega
theorem num_not (p : Nat → Bool) : ∀ N, num N p + num N (!p ·) = N
  | 0 => rfl
  | N + 1 => by have := num_not p N; rw [num_succ, num_succ]; cases p N <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega
def Inv (N : Nat) (bad faulty : List Nat) (b : Ledger) : Prop :=
  (∀ i, b.named i = true → i ∈ bad) ∧ (∀ i, b.leftOut i = true → i ∈ faulty) ∧ b.fails ≤ num N b.out + b.backs
theorem keeps {N f room : Nat} {bad faulty : List Nat} (hf : bad.length ≤ f) (hr : faulty.length ≤ room) {b : Ledger} (I : Inv N bad faulty b) :
    ∀ e, b.fair N bad faulty e = true → Inv N bad faulty (b.step N f room e)
  | .back r, _ => by
    have a := num_one (p := b.out) (q := (b.step N f room (.back r)).out) (r := r) (fun i n c => by simpa [Ledger.out, Ledger.step, n] using c) N
    refine ⟨I.1, fun i c => I.2.1 i (Bool.and_eq_true_iff.1 c).1, ?_⟩
    have := I.2.2
    show b.fails ≤ _ + (b.backs + 1)
    split at a <;> omega
  | .run failed names late r, h => by
    simp only [Ledger.fair, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, List.any_eq_true, List.mem_append,
      decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have n1 : ∀ i, (b.named i || names.contains i) = true → i ∈ bad := fun i c => by have := I.1 i; have := h1 i; grind
    have c1 := Nat.not_lt.2 (Nat.le_trans (num_list N bad n1) hf)
    have c2 : num N late.contains ≤ room := Nat.le_trans (num_list N faulty fun i c => h2 i (List.contains_iff_mem.1 c)) hr
    have go : (failed && !(names.any (!b.named ·) || late.any fun i => !(b.named i || names.contains i) && !b.leftOut i)) = false := by
      rcases h3 with h3 | ⟨i, m, -, z⟩
      · rw [h3]; rfl
      · simp only [Ledger.out, Bool.or_eq_false_iff] at z
        by_cases y : i ∈ names
        · rw [List.any_eq_true.2 ⟨i, y, by rw [z.1]; rfl⟩]; simp
        · rw [List.any_eq_true.2 (⟨i, m.resolve_left y, by simp [z.1, z.2, y]⟩ : ∃ i ∈ late, _)]; simp
    have out : ∀ i, (b.step N f room (.run failed names late r)).out i = (b.out i || names.contains i || late.contains i) := fun i => by
      simp only [Ledger.step, Ledger.out, if_neg c1, if_pos c2, go]
      cases b.named i <;> cases names.contains i <;> simp
    refine ⟨fun i c => n1 i (by simpa only [Ledger.step, if_neg c1] using c), fun i c => ?_, ?_⟩
    · simp only [Ledger.step, if_pos c2, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at c
      exact c.1.1.elim (I.2.1 i) (h2 i)
    · have up : ∀ i, b.out i = true → (b.step N f room (.run failed names late r)).out i = true := fun i c => by rw [out, c]; rfl
      have a := I.2.2
      show b.fails + failed.toNat ≤ _ + b.backs
      rcases h3 with h3 | ⟨i, m, lt, z⟩
      · have := num_mono up N; subst h3; rw [Bool.toNat_false]; omega
      · have := num_lt up z (by rw [out]; rcases m with m | m <;> simp [m]) N lt; have := Bool.toNat_le failed; omega
theorem counts : Counts := by
  intro N f room bad faulty l hs hf hr h
  have all : ∀ (l : List Event) (b : Ledger), Inv N bad faulty b → b.plays N f room bad faulty l = true →
      Inv N bad faulty (l.foldl (Ledger.step N f room) b) := fun l => by
    induction l with
    | nil => exact fun _ I _ => I
    | cons e l ih => exact fun b I c => ih _ (keeps hf hr I e (Bool.and_eq_true_iff.1 c).1) (Bool.and_eq_true_iff.1 c).2
  have I := all l {} ⟨nofun, nofun, Nat.zero_le _⟩ h
  intro b
  have o : ∀ i, b.out i = true → i ∈ faulty := fun i c => (Bool.or_eq_true_iff.1 c).elim (fun c => hs (I.1 i c)) (I.2.1 i)
  refine ⟨Nat.le_trans I.2.2 (Nat.add_le_add_right (num_list N faulty o) _), o, ?_⟩
  have a := num_not (fun i => !b.out i && !faulty.contains i) N
  have c := num_list N faulty (p := fun i => !(!b.out i && !faulty.contains i)) fun i c => by have := o i; grind
  omega
/-- The bound is met: five parties, one corrupt, one late that returns once, and three failures. -/
theorem counts_met : let l := [Event.run true [0] [] 0, .run true [] [1] 0, .run false [] [] 0, .back 1, .run true [] [1] 0]
    Ledger.plays 5 1 2 [0] [0, 1] {} l = true ∧ (l.foldl (Ledger.step 5 1 2) {}).fails = 2 + (l.foldl (Ledger.step 5 1 2) {}).backs ∧
      (l.foldl (Ledger.step 5 1 2) {}).backs = 1 := by decide
end Threshold.Count
