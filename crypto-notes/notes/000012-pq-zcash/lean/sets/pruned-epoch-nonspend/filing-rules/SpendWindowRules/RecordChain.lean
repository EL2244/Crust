import SpendWindowRules.EpochTree
import SpendWindowRules.TwoWordRule
/-! The chain of records, runs of reads, and parts (i) and (iii) of Theorem 1. -/
namespace SpendWindowRules

/-- The page's table. Record k names lo k and hangs on record lo k - 1. An anchor of epoch x holds record start x - 1,
and start x is the least birth epoch that owes nothing. -/
structure Spine where
  lo : Nat → Nat
  start : Nat → Nat
  down : ∀ k, lo k ≤ k
def oneSpine : Spine := ⟨id, id, Nat.le_refl⟩
def twoSpine : Spine := ⟨fun k => k - k % 2, (· - 1), fun _ => Nat.sub_le _ _⟩

variable (h : Call → Word) (Z : Spine)

/-- chain n is the record c_(n-1), with c_(-1) = 0, from the top nodes of the closed trees. -/
def chain (tops : List Quad) : Nat → Word
  | 0 => 0
  | k+1 => match tops[k]? with
    | some t => h (.record (chain tops (Z.lo k)) t (.ofNat 24 k) (.ofNat 24 (Z.lo k)))
    | none => 0
decreasing_by exact Nat.lt_succ_of_le (Z.down k)

/-- A read opens a record, a path and a leaf. -/
structure Read where
  prev : Word
  top : Quad
  (f lo : BitVec 24)
  path : List Quad
  leaf : Quad
def Read.record (r : Read) : Call := .record r.prev r.top r.f r.lo
def Read.calls (r : Read) : List Call := r.record :: .leaf r.leaf :: r.path.map .node

/-- A run from the record c for a note with nullifiers nf and birth epoch b. It ends at a record with lo ≤ b. -/
def passes (nf : Nat → Word) (b : Nat) : Word → Nat → List Read → Bool
  | _, lo, [] => decide (lo ≤ b)
  | c, _, r :: rs => decide (h r.record = c) && opens h r.top r.path r.leaf && between r.leaf (nf r.f.toNat) &&
      passes nf b r.prev r.lo.toNat rs

/-- Validators keep the top nodes of each closed tree. -/
def tops (_ : Nat) (F : List Word) : Quad := top h F

/-- The calls that validators make: the trees of the closed sets, and their records. -/
def Honest (S : Rule) (s : St Word Quad) (y : Call) : Prop := ∃ k t, s.recs[k]? = some t ∧
  (TreeCall h (file S s.store k) y ∨ y = .record (chain h Z s.recs (Z.lo k)) t (.ofNat 24 k) (.ofNat 24 (Z.lo k)))

/-- Positions below cov n lie in the sets below n. -/
def cov (S : Rule) : Nat → Nat | 0 => 0 | k+1 => S.high k
structure Spine.OK (S : Rule) : Prop where
  start : ∀ x, S.need x ≤ cov S (Z.start x)
  join : ∀ k, S.low k ≤ cov S (Z.lo k)
  mono : ∀ {a b}, a ≤ b → cov S a ≤ cov S b
  avail : ∀ a k, Z.start (S.idx a) = k + 1 → S.cl k ≤ a

variable {h Z} {S : Rule} {s : St Word Quad} {nf : Nat → Word} {b : Nat}

/-- The trees that a run from record n - 1 has to read for a note born in epoch b. -/
def Spine.owed (Z : Spine) (b : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if k + 1 ≤ b then [] else k :: Z.owed b (Z.lo k)
decreasing_by exact Nat.lt_succ_of_le (Z.down k)

/-- Lemma 3: a run from a true record shows the nullifiers absent from the owed sets, or one of its calls clashes. -/
theorem run_sound (I : Inv S (tops h) s) (small : s.recs.length ≤ 2^24) :
    ∀ (rs : List Read) (n : Nat), passes h nf b (chain h Z s.recs n) n rs = true →
      (∀ f ∈ Z.owed b n, nf f ∉ file S s.store f) ∨ ∃ x ∈ rs.flatMap Read.calls, Clash h (Honest h Z S s) x
  | [], n, p => .inl (by
    have p : n ≤ b := of_decide_eq_true p
    cases n <;> simp [Spine.owed, p])
  | r :: rs, n, p => by
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at p
    obtain ⟨⟨⟨e, o⟩, g⟩, p⟩ := p
    have here : Clash h (Honest h Z S s) r.record → ∃ x ∈ (r :: rs).flatMap Read.calls, Clash h (Honest h Z S s) x :=
      fun c => ⟨_, by simp [Read.calls], c⟩
    cases n with
    | zero => exact .inr (here (.inl (by rw [e, chain])))
    | succ k =>
      rw [chain] at e
      cases q : s.recs[k]? with
      | none => exact .inr (here (.inl (by rw [e, q])))
      | some t =>
        simp only [q] at e
        by_cases c : r.record = .record (chain h Z s.recs (Z.lo k)) t (.ofNat 24 k) (.ofNat 24 (Z.lo k))
        · have lt : k < s.recs.length := (List.getElem?_eq_some_iff.1 q).1
          have := Z.down k
          obtain ⟨c1, c2, c3, c4⟩ := Call.record.inj c
          rw [c3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
          rw [c1, c4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at p
          rw [c2, I.rcd k t q] at o
          rcases read_sound o g with a | ⟨x, m, a⟩
          · rcases run_sound I small rs _ p with u | ⟨x, m, u⟩
            · refine .inl ?_
              rw [Spine.owed]; split
              · nofun
              · exact List.forall_mem_cons.2 ⟨a, u⟩
            · exact .inr ⟨x, by simp only [List.flatMap_cons, List.mem_append]; exact .inr m, u⟩
          · exact .inr ⟨x, by simp only [List.flatMap_cons, List.mem_append]; exact .inl (List.mem_cons_of_mem _ m),
              a.imp_right fun ⟨y, u, v⟩ => ⟨y, ⟨k, t, q, .inl u⟩, v⟩⟩
        · exact .inr (here (.inr ⟨_, ⟨k, t, q, .inr rfl⟩, fun z => c z.symm, e.symm⟩))

/-- The chain of records lists the sets that each rule owes. -/
theorem oneWord_owed {C : Clock} {f : Nat} : ∀ x, f ∈ oneSpine.owed b x ↔ f ∈ (oneWordOn C).req x ∧ b ≤ f
  | 0 => by simp [Spine.owed, oneWordOn]
  | k+1 => by
    have := oneWord_owed (C := C) (f := f) k
    rw [Spine.owed]; split
    · simp only [oneWordOn, List.mem_range, List.not_mem_nil, false_iff]; omega
    · simp only [List.mem_cons, show oneSpine.lo k = k from rfl, this, oneWordOn, List.mem_range]; omega
theorem twoSpine_owed {f : Nat} (n : Nat) : f ∈ twoSpine.owed b n ↔ b ≤ f ∧ f < n ∧ (f % 2 = 1 ∨ f + 1 = n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [Spine.owed]
    | succ k =>
      have := ih (k - k % 2) (by omega)
      rw [Spine.owed]; split
      · simp only [List.not_mem_nil, false_iff]; omega
      · simp only [List.mem_cons, show twoSpine.lo k = k - k % 2 from rfl, this]; omega
theorem twoWord_owed {E L f : Nat} (x : Nat) : f ∈ twoSpine.owed b (x - 1) ↔ f ∈ (twoWord E L).req x ∧ b ≤ f := by
  simp only [twoSpine_owed, twoWord, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem clear_owed (ok : S.OK) (zk : Z.OK S) (I : Inv S (tops h) s) (n : Nat) (a : ∀ f ∈ Z.owed b n, nf f ∉ file S s.store f) :
    Clear S nf (cov S b) (cov S n) s.store := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact fun x t _ v => absurd v (Nat.not_lt_zero _)
    | succ k =>
      rw [Spine.owed] at a; split at a
      · next c => exact fun x t u v => by have := zk.mono c; omega
      · have a := List.forall_mem_cons.1 a
        exact (ih _ (Nat.lt_succ_of_le (Z.down k)) a.2).join (clear_of_notMem ok (fun e he => (I.ent e he).2) a.1) (zk.join k)

theorem second_spend (ok : S.OK) (zk : Z.OK S) {p q : List (Op Word)} {a1 a2 : Act Word} {s' : St Word Quad} {rs : List Read}
    (r1 : run S (tops h) init (p ++ .act a1 :: q) = some s) (r2 : step S (tops h) s (.act a2) = some s')
    (s1 : Shows S nf a1) (s2 : Shows S nf a2) (hb : cov S b ≤ S.born a1.h) (small : s.recs.length ≤ 2^24)
    (ps : passes h nf b (chain h Z s.recs (Z.start (S.idx a2.h))) (Z.start (S.idx a2.h)) rs = true) :
    ∃ x ∈ rs.flatMap Read.calls, Clash h (Honest h Z S s) x :=
  (run_sound (inv_run ok r1) small rs _ ps).resolve_left fun c =>
    single_spend ok r1 r2 s1 s2 (Nat.le_refl _) fun x t u v => clear_owed ok zk (inv_run ok r1) _ c x t (Nat.le_trans hb u) (Nat.lt_of_lt_of_le v (zk.start _))

/-- The honest read of g in the tree of F. -/
def readOf (h : Call → Word) (prev : Word) (F : List Word) (f lo : Nat) (g : Word) : Read :=
  let ks := sorted F; let p := rank g ks / 3
  ⟨prev, top h F, .ofNat 24 f, .ofNat 24 lo, pathTo h ks p (level ks), leafAt ks p⟩
/-- The honest run from record n - 1: a function of the nullifiers and the closed sets. -/
def runOf (h : Call → Word) (Z : Spine) (S : Rule) (s : St Word Quad) (nf : Nat → Word) (b : Nat) : Nat → List Read
  | 0 => []
  | k+1 => if k + 1 ≤ b then [] else
      readOf h (chain h Z s.recs (Z.lo k)) (file S s.store k) k (Z.lo k) (nf k) :: runOf h Z S s nf b (Z.lo k)
decreasing_by exact Nat.lt_succ_of_le (Z.down k)

theorem runOf_passes (I : Inv S (tops h) s) (small : s.recs.length ≤ 2^24) (n : Nat) (l : n ≤ s.recs.length)
    (free : ∀ f, b ≤ f → f < n → nf f ∉ file S s.store f ∧ nf f ≠ 0 ∧ nf f ≠ .allOnes 256) :
    passes h nf b (chain h Z s.recs n) n (runOf h Z S s nf b n) = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [runOf, passes]
    | succ k =>
      rw [runOf]; split
      · next c => exact decide_eq_true c
      · have := Z.down k
        have q := List.getElem?_eq_getElem (l := s.recs) (i := k) l
        have ⟨f1, f2, f3⟩ := free k (by omega) (by omega)
        have ⟨o, g⟩ := read_complete (h := h) f2 f3 f1
        have := ih (Z.lo k) (by omega) (by omega) fun f u v => free f u (by omega)
        rw [chain, q]
        simp only [passes, readOf, Read.record, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^24 by omega),
          Nat.mod_eq_of_lt (show Z.lo k < 2^24 by omega), o, g, this, I.rcd k _ q, tops, decide_true, Bool.and_self]

/-- At most one read for each epoch of age, each with one node for each level of its tree. -/
theorem runOf_size (n : Nat) : (runOf h Z S s nf b n).length ≤ n - b ∧
    ∀ r ∈ runOf h Z S s nf b n, ∃ f < n, r.path.length = level (sorted (file S s.store f)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [runOf]
    | succ k =>
      rw [runOf]; split
      · simp
      · have := Z.down k
        have ⟨a, c⟩ := ih (Z.lo k) (by omega)
        refine ⟨by simp only [List.length_cons]; omega, List.forall_mem_cons.2 ⟨⟨k, by omega, length_pathTo _ _ _⟩, fun r m => ?_⟩⟩
        obtain ⟨f, u, v⟩ := c r m; exact ⟨f, by omega, v⟩

/-- Under the two-word rule, one read for two epochs. -/
theorem twoWord_reads (n : Nat) : 2 * (runOf h twoSpine S s nf b n).length ≤ n - b + 1 + n % 2 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [runOf]
    | succ k =>
      rw [runOf]; split
      · simp
      · have := ih (k - k % 2) (by omega)
        rcases Nat.lt_or_ge b (k - k % 2) with c | c
        · simp only [List.length_cons, twoSpine] at *; omega
        · have := (runOf_size (h := h) (Z := twoSpine) (S := S) (s := s) (nf := nf) (b := b) (k - k % 2)).1
          simp only [List.length_cons, twoSpine] at *; omega

/-- A note that was never shown can be spent at every age: its run passes and the window accepts. -/
theorem first_spend (ok : S.OK) (zk : Z.OK S) (I : Inv S (tops h) s) (small : s.recs.length ≤ 2^24) {a : Nat}
    (l1 : a < s.ht) (l2 : s.ht ≤ S.exp (S.idx a)) (fresh : ∀ e ∈ s.store, e.v ≠ nf e.w)
    (mid : ∀ f, nf f ≠ 0 ∧ nf f ≠ .allOnes 256) : let n := Z.start (S.idx a)
    passes h nf b (chain h Z s.recs n) n (runOf h Z S s nf b n) = true ∧
    (step S (tops h) s (.act ⟨a, nf (S.idx a), nf (S.idx a + 1)⟩)).isSome = true := by
  intro n
  refine ⟨runOf_passes I small n ?_ fun f _ _ => ⟨fun m => ?_, mid f⟩,
    accept l1 l2 fun e he => ⟨fun k => k ▸ fresh e he, fun k => k ▸ fresh e he⟩⟩
  · cases q : n with
    | zero => omega
    | succ k => exact (I.len k).2 (Nat.lt_of_le_of_lt (zk.avail a k q) l1)
  · simp only [file, List.mem_map, List.mem_filter, inFile, Bool.and_eq_true, decide_eq_true_eq] at m
    obtain ⟨e, ⟨m, ⟨w, _⟩, _⟩, v⟩ := m
    exact fresh e m (w ▸ v)

theorem cov_one (C : Clock) (n : Nat) : cov (oneWordOn C) n = 2*n - 1 := by cases n <;> simp only [cov, oneWordOn] <;> omega
theorem cov_two (E L n : Nat) : cov (twoWord E L) n = n := by cases n <;> rfl
theorem oneSpine_ok {C : Clock} (ok : C.OK) : oneSpine.OK (oneWordOn C) where
  start x := by rw [cov_one]; exact Nat.le_refl _
  join k := by rw [cov_one]; exact Nat.le_refl _
  mono l := by rw [cov_one, cov_one]; omega
  avail a k e := (oneWordOn_ok ok).avail (List.mem_range.2 (by simp only [oneSpine, id] at e; omega))
theorem twoSpine_ok {E L : Nat} (l : L < E) : twoSpine.OK (twoWord E L) where
  start x := by rw [cov_two]; exact Nat.le_refl _
  join k := by rw [cov_two]; simp only [twoWord, twoSpine]; omega
  mono l := by rwa [cov_two, cov_two]
  avail a k e := (twoWord_ok l).avail (by simp only [twoWord, twoSpine] at e ⊢; simp; omega)

/-- Theorem 1(i), one-word rule, on any clock. -/
theorem oneWord_second_spend {C : Clock} (ok : C.OK) {p q : List (Op Word)} {a1 a2 : Act Word} {s' : St Word Quad} {rs : List Read}
    (r1 : run (oneWordOn C) (tops h) init (p ++ .act a1 :: q) = some s) (r2 : step (oneWordOn C) (tops h) s (.act a2) = some s')
    (s1 : Shows (oneWordOn C) nf a1) (s2 : Shows (oneWordOn C) nf a2) (hb : b ≤ C.ep a1.h) (small : s.recs.length ≤ 2^24)
    (ps : passes h nf b (chain h oneSpine s.recs (C.idx a2.h)) (C.idx a2.h) rs = true) :
    ∃ x ∈ rs.flatMap Read.calls, Clash h (Honest h oneSpine (oneWordOn C) s) x :=
  second_spend (oneWordOn_ok ok) (oneSpine_ok ok) r1 r2 s1 s2 (by rw [cov_one]; simp only [oneWordOn]; omega) small ps

/-- Theorem 1(i), two-word rule. -/
theorem twoWord_second_spend {E L : Nat} (l : L < E) {p q : List (Op Word)} {a1 a2 : Act Word} {s' : St Word Quad} {rs : List Read}
    (r1 : run (twoWord E L) (tops h) init (p ++ .act a1 :: q) = some s) (r2 : step (twoWord E L) (tops h) s (.act a2) = some s')
    (s1 : Shows (twoWord E L) nf a1) (s2 : Shows (twoWord E L) nf a2) (hb : b ≤ a1.h / E) (small : s.recs.length ≤ 2^24)
    (ps : passes h nf b (chain h twoSpine s.recs (a2.h / E - 1)) (a2.h / E - 1) rs = true) :
    ∃ x ∈ rs.flatMap Read.calls, Clash h (Honest h twoSpine (twoWord E L) s) x :=
  second_spend (twoWord_ok l) (twoSpine_ok l) r1 r2 s1 s2 (by rw [cov_two]; exact hb) small ps

end SpendWindowRules
