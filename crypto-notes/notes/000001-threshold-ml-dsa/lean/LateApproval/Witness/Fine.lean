import LateApproval.MainFine

/-! # The count by signing moves parts from the count by all moves -/
noncomputable section
namespace LateApproval.Three.Witness
open Common Common.KeyOnly MoulinTables
variable {p : Profile}

/-- Calls of `H₊` at `n` points. -/
def reader (κ : Toss) (l : Listing p) (r : Bytes × Sig) : ℕ → Adversary p (Bytes × Sig)
  | 0 => .ret r
  | n + 1 => .ask (.inr (.plus κ l n)) fun _ => reader κ l r n
/-- An adversary that asks for the key, calls `H₊` at `n` points and does nothing else. -/
def keyReader (κ : Toss) (l : Listing p) (r : Bytes × Sig) (n : ℕ) : Adversary p (Bytes × Sig) := .ask (.inr .key) fun _ => reader κ l r n
/-- **Calls of `H₊` cost the forger no call of the hash.** The adversary has `n + 1` moves and no fewer, so `ForgerCalls` gives `544 (n + 1)` calls, and the forger makes none. -/
theorem reads_free (C C' : Finset p.Party) (Q m n : ℕ) (κ : Toss) (l : Listing p) (r : Bytes × Sig) : let A := door.shut (door.prompt (keyReader κ l r n))
    (∀ k, Adversary.Calls A 0 k ↔ n + 1 ≤ k) ∧ Asks (forger C C' Q m A) 0 := by
  have none {o : Bytes ⊕ Call p → Bool} (e : ∀ i, o (.inr (.plus κ l i)) = false) : Law.Calls o (reader κ l r n) 0 := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨by rw [e]; rfl, fun _ => by rw [Nat.zero_sub]; exact ih⟩
  have all (k) : Law.Calls Sum.isRight (reader κ l r n) k ↔ n ≤ k := by
    clear none
    induction n generalizing k with
    | zero => exact iff_of_true trivial (Nat.zero_le _)
    | succ n ih => exact ⟨fun h => by have := (ih _).1 (h.2 0); have : 1 ≤ k := h.1; simp at *; omega, fun h => ⟨show 1 ≤ k by omega, fun _ => (ih _).2 (by simp; omega)⟩⟩
  have e := transparent _ _ _ _ door (keyReader κ l r n)
  refine ⟨fun k => ?_, MainFine.fineCalls p C C' Q m _ 0 0 (e.symm ▸ ⟨le_rfl, fun _ => none fun _ => rfl⟩) (e.symm ▸ ⟨le_rfl, fun _ => none fun _ => rfl⟩)⟩
  rw [e]
  refine ⟨fun h => ?_, fun h => ⟨⟨le_rfl, fun _ => none fun _ => rfl⟩, show 1 ≤ k by omega, fun _ => (all (k - 1)).2 (by omega)⟩⟩
  have a : n ≤ k - 1 := (all _).1 (h.2.2 .none)
  have b : 1 ≤ k := h.2.1
  omega
/-- An adversary that asks for the key, makes a nonce and commits it. -/
def committer (split : Split p) (r : Bytes × Sig) : Adversary p (Bytes × Sig) :=
  .ask (.inr .key) fun _ => .ask (.inr (.nonce 0 0)) fun _ => .ask (.inr (.commit 0 split)) fun _ => .ret r
/-- **Control: a Commit has to count.** The adversary calls no hash, its one signing move is a Commit, and the forger calls the hash. -/
theorem commit_counts (C C' : Finset p.Party) (Q m : ℕ) (split : Split p) (r : Bytes × Sig) (hQ : 0 < Q) (sums : split.Sums C 0) :
    let A := door.shut (door.prompt (committer split r))
    Law.Calls Sum.isLeft A 0 ∧ Law.Calls (Sum.elim (fun _ => false) Call.signs) A 1 ∧ ¬ Asks (forger C C' Q m A) 0 := by
  intro A
  rw [show A = committer split r from transparent _ _ _ _ door _]
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun h => ?_⟩
  have k : Public := Key.pub (0, 0)
  have e : around C C' Q (committer split r) = .ask (.inr .key) fun y => y.elim (.ret (r, { keyed := True })) fun k =>
      .ask (.inr (.nonce 0 0)) fun _ => .ask (.inr (.commit 0 C split)) fun _ =>
        .ret (r, { key := some k, keyed := True, made := insert (.attempt 0) ∅, committed := insert 0 ∅, tries := 1 }) := by
    have a : Book.step C C' Q .key {} = (fun k => (k, { key := k, keyed := True })) <$> vault .key := if_neg not_false
    have b (k) : Book.step C C' Q (.nonce 0 0) { key := some k, keyed := True } =
      (fun e => (some e, { key := some k, keyed := True, made := insert (.attempt 0) ∅ })) <$> vault (.nonce 0 0) := if_neg (Set.notMem_empty _)
    have c (k) : Book.step C C' Q (.commit 0 split) { key := some k, keyed := True, made := insert (.attempt 0) ∅ } =
      (fun e => (some e, { key := some k, keyed := True, made := insert (.attempt 0) ∅, committed := insert 0 ∅, tries := 1 })) <$> vault (.commit 0 C split) :=
      if_pos ⟨Set.mem_insert .., Set.notMem_empty _, hQ, sums⟩
    refine (congrArg (· >>= _) a).trans (congrArg (Prog.ask _) (funext fun y => ?_))
    cases y with
    | none => rfl
    | some k => exact (congrArg (· >>= _) (b k)).trans (congrArg (Prog.ask _) (funext fun _ => (congrArg (· >>= _) (c k)).trans rfl))
  have h := h k
  rw [forger, e] at h
  obtain ⟨b, hb⟩ := (biased (.ofReal (most .three))).support_nonempty
  exact Nat.not_succ_le_zero 0 (h 0 (PMF.mem_support_uniformOfFintype _) b hb 0 (PMF.mem_support_uniformOfFintype _)).1
/-- **The counts in numbers.** Up to `2^128` calls of the hash and `2^100` signing moves each count by signing moves is under `2^128 + 2^111`. At the caps of `EngineNumbers` the count
on the engine is under `2^131`, also if all `2^120` moves sign, and the count by all moves, `544 m' + 544 · 33 m'`, is over `2^136` with no call of the hash. -/
theorem fine_figures : (∀ h s w : ℕ, h ≤ 2 ^ 128 → s ≤ 2 ^ 100 → w ∈ [544, 1088, 1632] → h + w * s < 2 ^ 128 + 2 ^ 111) ∧
    (∀ h s : ℕ, h ≤ 2 ^ 128 → s ≤ 2 ^ 120 → h + 1088 * s < 2 ^ 131) ∧
    let m' := 2 ^ 120 + 6 * 2 ^ 120; 2 ^ 136 < 544 * m' + 544 * (33 * m') := by
  refine ⟨fun h s w a b c => ?_, fun h s a b => by omega, by norm_num⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at c
  rcases c with rfl | rfl | rfl <;> omega

end LateApproval.Three.Witness
