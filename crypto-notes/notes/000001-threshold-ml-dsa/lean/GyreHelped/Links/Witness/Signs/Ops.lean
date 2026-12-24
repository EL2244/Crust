import GyreHelped.Links.Witness.Signs.Defs
import GyreHelped.Links.Witness.PlaySteps
/-! # The calls of the parties' code on a table whose pair keys meet -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p} {B : Wires p L κ}
  {a : Role p}

/-! ## Counts -/
section Tame
variable {α β : Type} {m n : ℕ}
theorem Tame.pure (a : α) (n) : Tame (pure a : Prg p L κ α) n := ⟨trivial, trivial⟩
theorem Tame.play {mv : Move p L κ} (h : odd mv = false) : Tame (play mv) 1 := ⟨.call_zero h _, .call_one _⟩
theorem Tame.hashOf (x : Node p) : Tame (hashOf x : Prg p L κ _) 1 := Tame.play (mv := .oracle (.hash x)) rfl
theorem Tame.mono {c : Prg p L κ α} (h : Tame c m) (e : m ≤ n) : Tame c n := ⟨h.1, h.2.mono e⟩
theorem Tame.bind {c : Prg p L κ α} {f : α → Prg p L κ β} (h : Tame c m) (hf : ∀ a, Tame (f a) n) : Tame (c >>= f) (m + n) :=
  ⟨h.1.bind fun a => (hf a).1, h.2.bind fun a => (hf a).2⟩
theorem Tame.map {c : Prg p L κ α} (f : α → β) (h : Tame c m) : Tame (f <$> c) m := ⟨h.1.map, h.2.map⟩
theorem Tame.each {k : ℕ} {f : Fin k → Prg p L κ α} (h : ∀ i, Tame (f i) m) : Tame (each k f) (k * m) :=
  ⟨(Prog.Calls.each fun i => (h i).1).mono (by simp), .each fun i => (h i).2⟩
theorem Tame.forEach {k : ℕ} {f : Fin k → Prg p L κ α} (T a) (h : ∀ i, Tame (f i) m) : Tame (forEach T f a) (k * m) :=
  Tame.each fun i => by split; exacts [h i, .pure ..]
end Tame

/-! ## Keys -/
theorem Choice.Meets.symm (h : C.Meets σ r) (f : Bool) (a b : Role p) :
    C.key σ r f (party a) (party b) = C.key σ r f (party b) (party a) := by
  unfold Choice.key
  by_cases e : party b = party a
  · rw [e]
  · rw [if_neg e, if_neg (Ne.symm e), h _ a b (Ne.symm e)]
theorem Choice.Tied.up (h : C.Tied σ r B a) : Up B r a := let ⟨l, k, e, _⟩ := h; ⟨l, k, e⟩
theorem Choice.Tied.key (h : C.Tied σ r B a) (b : Role p) (x) :
    B.1.key r (party a) (party b) x = some (C.key σ r ((net p L).lasting x) (party a) (party b)) := by
  obtain ⟨l, k, e, h⟩ := h
  simp only [Net.Ends.key, e]
  erw [if_pos (party_mem b)]
  cases (net p L).lasting x
  · exact congrArg some (h b).2
  · exact congrArg some (h b).1

/-! ## Calls -/
theorem run_hash (x) : exec (op C) (hash x) B = (C.digest x, B) := rfl
theorem run_signal (x) : exec (op C) (signal x) B = (x.own, B) := rfl
theorem run_use (hm : C.Meets σ r) (h : C.Tied σ r B a) (b) (out : Bool) (y) : exec (op C) (use r a b out y) B =
    (C.value σ r (if out then a else b) (if out then b else a) y, B) := by
  refine (op_links _ _).trans ?_
  simp only [Net.real]
  erw [h.key b]
  cases out
  · exact Prod.ext (congrArg (fun k => C.raw (.use k (party b) (party a) y)) (hm.symm _ a b)) rfl
  · rfl
theorem run_tag (h : C.Tied σ r B a) (b t) : exec (op C) (tag r a b t) B = (C.mac σ r a b t, B) := by
  rw [tag_eq, h.key]; rfl
theorem run_nonce (h : C.Tied σ r B a) (x) : exec (op C) (links (.nonce r (party a) x)) B = (C.nonce r a x, B) := by
  obtain ⟨l, k, e, h⟩ := h
  rw [op_links]
  simp only [Net.real]
  erw [e]
  have : l (party a) = (C.own r (party a)).1 := (h a).1.trans (by simp [Choice.key])
  exact Prod.ext (congrArg (fun k => C.raw (.nonce k (party a) (unif Key).support_nonempty.some x)) this) rfl
/-- A test of MACs passes on the MACs that the helpers make. -/
theorem run_tested (hm : C.Meets σ r) (h : C.Tied σ r B a) {z τ} (e : ∀ b, .inl b ≠ a → τ b = C.mac σ r (.inl b) a (z b)) :
    exec (op C) (tested r a z τ) B = (True, B) := by
  rw [tested, exec_map, exec_each (v := fun _ => True) fun b => ?_]
  · simp
  split
  · rfl
  · next ne =>
    erw [test_eq C h.up, sum_singleton, h.key, e b ne]
    exact Prod.ext (eq_true (congrArg (fun k => C.raw (.tag k (party (.inl b)) (party a) (z b))) (hm.symm _ (.inl b) a))) rfl
/-- The test of a label passes on the XOR of the MACs that the senders make. -/
theorem run_label (hm : C.Meets σ r) (h : C.Tied σ r B a) (T : Finset (Fin p.M)) (z) :
    exec (op C) (links (.test r (party a) (T.image fun b => party (.inl b)) (fun _ => z) (∑ b ∈ T, C.mac σ r (.inl b) a z))) B =
      (True, B) := by
  erw [test_eq C h.up, sum_image fun _ _ _ _ => party_inl_inj]
  refine Prod.ext (eq_true (sum_congr rfl fun b _ => ?_)) rfl
  erw [h.key]
  exact congrArg (fun k => C.raw (.tag k (party (.inl b)) (party a) z)) (hm.symm _ (.inl b) a)
theorem chain_snoc {k : ℕ} (node : Digest → Input k → Node p) (d V i) : C.chain node d (V ++ [i]) =
    if i matches .coin _ then C.chain node d V else C.digest (node (C.chain node d V) i) := by
  rw [Choice.chain, List.foldl_append]; cases i <;> rfl

/-! ## The adversary's moves -/
variable {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}
theorem run_play (mv : Move p L κ) (u) : exec (step C cap H E sl) (play mv) u = step C cap H E sl mv u := rfl
theorem run_hashOf (x) (u) : exec (step C cap H E sl) (hashOf x) u = (C.digest x, u) := rfl
end GyreHelped.Links.Witness
