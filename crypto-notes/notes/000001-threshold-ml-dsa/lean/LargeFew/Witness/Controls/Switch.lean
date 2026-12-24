import LargeFew.Proof.Use.Once

/-! # The code of helpers and signers with one rule dropped

The code of Book.act and Book.Lets is written once more, with a switch for each rule. With no rule dropped it is the code of the statement, and then no item is used
twice. -/
noncomputable section
namespace LargeFew.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position)
variable {p : Profile}

/-- The rules: a helper hands a group or wire once, a masked kit is marked, a showing is tested, a showing frees later positions only, and Take asks for the newest salt. -/
inductive Rule | once | masked | showing | final | newest
variable (r : Option Rule) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (B : Book p)
/-- The rule x is kept. -/
abbrev On (x : Rule) : Prop := r ≠ some x

/-- Book.act with the rule r dropped. -/
def actBy (gate : Prop) (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .hand a x => pure (if Fits x ∧ B.Matches .attempts x.attempts x ∧ B.Matches .kits x.kits x ∧ bundles x ⊆ B.stock a ∧ #(B.begun ∪ x.allAttempts) ≤ Q then
      (True, { B with
        stock := if On r .once then update B.stock a (B.stock a \ bundles x) else B.stock, handed := insert (a, x) B.handed, begun := B.begun ∪ x.allAttempts })
    else (False, B))
  | .take j x w => pure (if j ∈ x.signers ∧ Sized x ∧ (On r .newest → ∃ y ∈ B.newest j, y.1 = x.salt j) ∧ ∀ a ∈ p.self j, a ∈ x.helpers → (a, x) ∈ B.handed then
      let coins := {n : Coin p | n.1 = x ∧ ∃ y ∈ B.newest j, n.2 < y.2}; let B := { B with newest := update B.newest j none }
      if gate then (True, { B.setMarks j fun y => if x.Has y then .free else B.mark j y with
        coins := update B.coins j (B.coins j ∪ coins), took := update B.took j fun a => if a ∈ x.allAttempts then w a else B.took j a })
      else (False, B)
    else (False, B))
  | .step j n numbers count said => (B.lists j n).elim (pure (False, B)) fun v => match v.seeds with
    | some e => let m := v.picks.length
      if gate ∧ v.told.length + numbers.length = m ∧ count ≤ 16 ∧ m + count ≤ v.list.positions.length ∧ (v.answered < m ∨ 0 < count) then do
        let picks ← (List.range' m count).mapM (pick k v.list e)
        if none ∈ picks then pure (False, B.close j n) else
          pure (True, (B.setMarks j fun y => if On r .masked ∧ ∃ i < count, y = .kit (v.list.at (m + i)).kit then .masked n else B.mark j y).send j
            { v with steps := v.steps ++ [⟨numbers, picks.filterMap id, said⟩] })
      else pure (False, B.close j n)
    | none => pure (False, B.close j n)
  | .show j n i => pure (B.onList j n fun v => if p.chain ∧ i < v.answered ∧ gate then
      some (B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ v.list.positions.drop (if On r .final then i + 1 else i), y = .attempt x.attempt ∨ y = .kit x.kit)
    else none)
  | x => B.act C Cs Q gate k x
/-- Book.Lets with the rule r dropped. -/
def letsBy : Call p → Prop
  | .show j n i => On r .showing → B.Lets C (.show j n i)
  | x => B.Lets C x
def stepBy (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => actBy r C Cs Q B (letsBy r C B x) k x
  | none => Book.step C Cs Q (B.Lets C x) x B
/-- The adversary with the changed book around it. -/
def aroundBy {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun o => (o, o.2)) <$> stepBy r C Cs Q x B) {}

theorem actBy_none (gate : Prop) (k : Public) (x : Call p) : actBy none C Cs Q B gate k x = B.act C Cs Q gate k x := by
  cases x <;> simp [actBy, Book.act, Book.Takes] <;> rfl
theorem letsBy_none (x : Call p) : letsBy none C B x = B.Lets C x := by cases x <;> simp [letsBy]
/-- With no rule dropped, the code is that of the statement. -/
theorem aroundBy_none {α : Type} (A : Adversary p α) : aroundBy none C Cs Q A = around C Cs Q A := by
  unfold aroundBy around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x =>
    refine congrArg (_ <$> ·) ?_
    unfold stepBy
    split
    · next k e => rw [actBy_none, letsBy_none]; simp only [Book.step, e]
    · rfl

/-! ## Double use -/
/-- An attempt or a kit stands in two complete lists, and in neither after a position that has passed. -/
def TwoLive : Prop := ∃ n n' s s' i i' y, n ≠ n' ∧ B.records n = some s ∧ B.records n' = some s' ∧ s.list.At i y ∧ s'.list.At i' y ∧
  (∀ k < i, s.passed ≠ some k) ∧ ∀ k < i', s'.passed ≠ some k
/-- Two lists have a release on one attempt. -/
def TwoReleases : Prop := ∃ n n' s s' i i', n ≠ n' ∧ B.records n = some s ∧ B.records n' = some s' ∧ s.passed = some i ∧ s'.passed = some i' ∧
  (s.list.at i).attempt = (s'.list.at i').attempt
/-- One kit has shown a number on two lists. -/
def TwoNumbers : Prop := ∃ n n' s s' i i', n ≠ n' ∧ B.records n = some s ∧ B.records n' = some s' ∧ s.numbers i ≠ none ∧ s'.numbers i' ≠ none ∧
  (s.list.at i).kit = (s'.list.at i').kit
/-- **With all rules kept, no adversary gets any of these,** on a profile and corrupt sets in bounds, under each function in place of the hash and each key. -/
theorem kept {α : Type} (A : Adversary p α) (H : Bytes → Out) (key : Key) (ok : Bounded C Cs) :
    ∀ e ∈ (fixed H ((aroundBy none C Cs Q A).serve (keeper key) {})).support, ¬ TwoLive e.1.2 ∧ ¬ TwoReleases e.1.2 ∧ ¬ TwoNumbers e.1.2 := fun e he => by
  have h := (sure_of_leaves (around_inv ok A) {}).fixed e (aroundBy_none C Cs Q A ▸ he)
  have live : ¬ TwoLive e.1.2 := fun ⟨n, n', s, s', i, i', y, ne, a, b, c, d, u, w⟩ => by
    have F := h.records n s a; have F' := h.records n' s' b
    refine (h.live_once ok F.complete F'.complete (fun z => ne (by rw [← F.coin, z, F'.coin])) c d).elim (fun z => ?_) fun z => ?_
    exacts [let ⟨k, lt, z⟩ := z.passed (F.coin ▸ a); u k lt z, let ⟨k, lt, z⟩ := z.passed (F'.coin ▸ b); w k lt z]
  have within {n s i} (a : e.1.2.records n = some s) (c : s.passed = some i) : i < s.list.positions.length := by
    have F := h.records n s a
    obtain ⟨v, u, w, lt, -⟩ := F.asked i (by have := F.passed i c; omega)
    obtain ⟨j, m⟩ := (h.sized F.complete).2.1
    have := (h.views j v (w j (u ▸ m))).2.1
    exact u ▸ (lt.trans_le this.answered_le).trans_le this.short
  refine ⟨live, fun ⟨n, n', s, s', i, i', ne, a, b, c, d, z⟩ => live ⟨n, n', s, s', i, i', _, ne, a, b, Listing.at_attempt (within a c),
    z ▸ Listing.at_attempt (within b d), fun k lt w => by simp [c, lt.ne'] at w, fun k lt w => by simp [d, lt.ne'] at w⟩,
    fun ⟨n, n', s, s', i, i', ne, a, b, c, d, z⟩ => ?_⟩
  obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c; obtain ⟨y', d⟩ := Option.ne_none_iff_exists'.1 d
  exact ne (h.one_number ok a ((h.records n s a).numbers i y c) b d z).1.symm

end LargeFew.Controls
