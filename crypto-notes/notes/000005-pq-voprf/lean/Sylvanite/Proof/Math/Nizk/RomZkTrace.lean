import Sylvanite.Spec.Lemmas.Math.Nizk.RomZkTrace
import Sylvanite.Proof.Math.Nizk.RomZkDefs
import Sylvanite.Proof.Math.Oracle.Basic
/-! The calls that the prover makes on a tape. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α β : Type}

theorem trace_seq (H : ∀ q, R q) (c : Comp Q R α) (f : α → Comp Q R β) :
    (c >>= f).trace H =
      (((f (c.trace H).1).trace H).1, ((f (c.trace H).1).trace H).2 ++ (c.trace H).2) := by
  show (c.bind f).trace H = _
  induction c with
  | pure a => simp [bind, trace]
  | query q k ih => simp [bind, trace, ih]
  | sample p k ih => simp [bind, trace, ih]

theorem trace_pure (H : ∀ q, R q) (a : α) : (Pure.pure a : Comp Q R α).trace H = (a, []) := rfl
end Comp

namespace Nizk
variable {St Wit Coins Msg Part Leaf X D : Type}

theorem trace_hash (H : ∀ q, Ans St Msg Leaf D X q) (q : HQ St Msg Leaf D) :
    ((romOracle (X := X)).hash q).trace H = (H (.inl q), [⟨.inl q, H (.inl q)⟩]) := rfl
namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X) [Inhabited D] [Inhabited X]

theorem trace_hashLeaves (t : P.Tape D) (f : ℕ → Leaf) :
    (P.hashLeaves romOracle f).trace (P.ans t) =
      ((List.range (2 ^ P.logN)).map fun x => at' t.1 (2 ^ P.logN + x),
       ((List.range (2 ^ P.logN)).map fun x => P.leafEntry t x (f x)).reverse) := by
  unfold hashLeaves
  induction List.range (2 ^ P.logN) with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, Comp.trace_seq, Comp.trace_seq, ih, trace_hash, Comp.trace_pure]
    simp [ans, leafEntry]

theorem getD_leafDigests (t : P.Tape D) :
    (fun x => ((List.range (2 ^ P.logN)).map fun x => at' t.1 (2 ^ P.logN + x)).getD x default)
      = fun x => at' t.1 (2 ^ P.logN + x) := by
  funext x
  by_cases h : x < 2 ^ P.logN
  · simp [List.getD, h]
  · rw [List.getD_eq_default _ _ (by simpa using h), at', dif_neg (by omega)]

/-- The query is neither `init` nor a leaf, and holds the digest of the tape that belongs to its place. -/
def Key (t : P.Tape D) : Q St Msg Leaf D → Prop
  | .inl (.node i a _) => 2 * i < 2 * 2 ^ P.logN ∧ a = at' t.1 (2 * i)
  | .inl (.root _ rt) => rt = at' t.1 1
  | .inl (.absorb i h _) => i < P.n + 1 ∧ h = at' t.2.1 i
  | .inr (.chal i h) => i < P.n + 1 ∧ h = at' t.2.1 i
  | .inr (.query h _) => h = at' t.2.1 P.n
  | _ => False

theorem trace_build (t : P.Tape D) :
    let o := (Merkle.build (fun i a b => (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)
      (X := X)).hash (.node i a b)) P.logN fun x => at' t.1 (2 ^ P.logN + x)).trace (P.ans t)
    o.1 1 = at' t.1 1 ∧ (∀ e ∈ o.2, P.Key t e.1) ∧ o.2.length = 2 ^ P.logN - 1 := by
  have hN : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  have key : ∀ k, k ≤ 2 ^ P.logN - 1 →
      let o := ((List.range k).foldlM (m := Comp _ (Ans St Msg Leaf D X)) (fun (u : ℕ → D) k => do
        let i := 2 ^ P.logN - 1 - k
        let d ← (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash
          (.node i (u (2 * i)) (u (2 * i + 1)))
        pure (Function.update u i d))
        (fun i => at' t.1 (2 ^ P.logN + (i - 2 ^ P.logN)))).trace (P.ans t)
      (∀ j, 2 ^ P.logN - k ≤ j → o.1 j = at' t.1 j) ∧ (∀ e ∈ o.2, P.Key t e.1) ∧
        o.2.length = k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj => ?_, by simp, rfl⟩
      show at' t.1 _ = _
      congr 1; omega
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.range_succ, List.foldlM_append]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Comp.trace_seq, trace_hash,
        Comp.trace_pure, List.nil_append] at h1 h2 h3 ⊢
      refine ⟨fun j hj => ?_, fun e he => ?_, by
        rw [List.length_append, h3, List.length_singleton, Nat.add_comm]⟩
      · by_cases e : j = 2 ^ P.logN - 1 - k
        · subst e; simp [ans]
        · rw [Function.update_of_ne e]; exact h1 j (by omega)
      · rcases List.mem_append.1 he with he | he
        · obtain rfl := List.mem_singleton.1 he
          exact ⟨by omega, h1 _ (by omega)⟩
        · exact h2 e he
  obtain ⟨h1, h2, h3⟩ := key _ le_rfl
  exact ⟨h1 1 (by omega), h2, h3⟩

theorem trace_rounds_succ (t : P.Tape D) (st w c) (r : ℕ) (h : D) (ms : List Msg) (xs : List X) :
    (P.rounds romOracle st w c (r + 1) h ms xs).trace (P.ans t) =
      let x := at' t.2.2.1 xs.length
      let mi := P.msg st w c (xs ++ [x])
      let o := (P.rounds romOracle st w c r (at' t.2.1 (xs.length + 1)) (ms ++ [mi])
        (xs ++ [x])).trace (P.ans t)
      if P.ok st (ms ++ [mi]) (xs ++ [x]) then
        (o.1, o.2 ++ [⟨.inl (.absorb xs.length h mi), at' t.2.1 (xs.length + 1)⟩] ++
          [⟨.inr (.chal xs.length h), x⟩])
      else (none, [⟨.inr (.chal xs.length h), x⟩]) := by
  extract_lets x mi o
  show (fun o : _ × Log _ (Ans St Msg Leaf D X) => (o.1, o.2 ++ [⟨.inr (.chal xs.length h), x⟩]))
    (Comp.trace (P.ans t) (if P.ok st (ms ++ [mi]) (xs ++ [x]) then
      romOracle.hash (.absorb xs.length h mi) >>= fun h' =>
        P.rounds romOracle st w c r h' (ms ++ [mi]) (xs ++ [x]) else pure none)) = _
  split_ifs <;> rfl

theorem trace_findNonce_succ (t : P.Tape D) (h : D) (r s : ℕ) :
    (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h (r + 1) s).trace (P.ans t) =
      let x := at' t.2.2.2 s
      let o := (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r (s + 1)).trace
        (P.ans t)
      if P.grind x then (some (s, x), [⟨.inr (.query h s), x⟩])
      else (o.1, o.2 ++ [⟨.inr (.query h s), x⟩]) := by
  extract_lets x o
  show (fun o : _ × Log _ (Ans St Msg Leaf D X) => (o.1, o.2 ++ [⟨.inr (.query h s), x⟩]))
    (Comp.trace (P.ans t) (if P.grind x then pure (some (s, x)) else
      P.findNonce romOracle h r (s + 1))) = _
  split_ifs <;> rfl

theorem trace_rounds_key (t : P.Tape D) (st w c) (r : ℕ) (ms : List Msg) (xs : List X)
    (hr : xs.length + r = P.n) :
    let o := (P.rounds romOracle st w c r (at' t.2.1 xs.length) ms xs).trace (P.ans t)
    (∀ y, o.1 = some y → y.1 = at' t.2.1 P.n) ∧ (∀ e ∈ o.2, P.Key t e.1) ∧ o.2.length ≤ 2 * r := by
  induction r generalizing ms xs with
  | zero =>
    simp only [rounds, Comp.trace_pure]
    refine ⟨fun y hy => ?_, by simp, by simp⟩
    cases hy; simp [← hr]
  | succ r ih =>
    rw [trace_rounds_succ]
    dsimp only
    split_ifs
    · have := ih (ms ++ [P.msg st w c (xs ++ [at' t.2.2.1 xs.length])])
        (xs ++ [at' t.2.2.1 xs.length]) (by simp; omega)
      simp only [List.length_append, List.length_singleton] at this
      refine ⟨this.1, fun e he => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (he | rfl) | rfl
        · exact this.2.1 e he
        · exact ⟨by omega, rfl⟩
        · exact ⟨by omega, rfl⟩
      · have := this.2.2
        simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ (Nat.succ_le_succ this)
    · refine ⟨by simp, fun e he => ?_, by simp; omega⟩
      obtain rfl : e = _ := by simpa using he
      exact ⟨by omega, rfl⟩

theorem trace_findNonce (t : P.Tape D) (h h' : D) (r s : ℕ) :
    let o := (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace (P.ans t)
    o.1 = ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h' r s).trace
      (P.ans t)).1 ∧ (∀ e ∈ o.2, ∃ s, e.1 = .inr (.query h s)) ∧ o.2.length ≤ r := by
  induction r generalizing s with
  | zero => simp [findNonce]
  | succ r ih =>
    rw [trace_findNonce_succ, trace_findNonce_succ]
    dsimp only
    split_ifs
    · simp
    · obtain ⟨h1, h2, h3⟩ := ih (s + 1)
      refine ⟨h1, fun e he => ?_, by simpa using h3⟩
      rcases List.mem_append.1 he with he | he
      · exact h2 e he
      · obtain rfl := List.mem_singleton.1 he
        exact ⟨s, rfl⟩

/-- After the leaves, every query holds a digest of the tape. -/
theorem trace_afterLeaves_key (t : P.Tape D) (st w c) (h₀ : D) (parts) :
    let o := (P.afterLeaves romOracle st w c h₀ (fun x => at' t.1 (2 ^ P.logN + x)) parts).trace
      (P.ans t)
    (∀ e ∈ o.2, P.Key t e.1) ∧ o.2.length ≤ 2 ^ P.logN + 2 * P.n + P.maxNonce := by
  have hN : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  obtain ⟨b1, b2, b3⟩ := P.trace_build (St := St) (Msg := Msg) (Leaf := Leaf) t
  obtain ⟨r1, r2, r3⟩ := P.trace_rounds_key t st w c P.n [] [] (by simp)
  simp only [afterLeaves, Comp.trace_seq, trace_hash]
  simp only [List.length_nil] at r1 r2 r3
  have e0 : P.ans t (.inl (.root h₀ ((Comp.trace (P.ans t) (Merkle.build (fun i a b =>
      (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash (.node i a b)) P.logN
      fun x => at' t.1 (2 ^ P.logN + x))).1 1))) = at' t.2.1 0 := rfl
  simp only [e0]
  have fin : ∀ E : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X), (∀ e ∈ E, P.Key t e.1) → E.length ≤ P.maxNonce →
      ∀ {E1 E2 : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)} {rt : D}, (∀ e ∈ E1, P.Key t e.1) → E1.length ≤ 2 * P.n →
      (∀ e ∈ E2, P.Key t e.1) → E2.length = 2 ^ P.logN - 1 → rt = at' t.1 1 →
      (∀ e ∈ E ++ E1 ++ [(⟨.inl (.root h₀ rt), at' t.2.1 0⟩ : Σ q, Ans St Msg Leaf D X q)] ++ E2, P.Key t e.1) ∧
      (E ++ E1 ++ [(⟨.inl (.root h₀ rt), at' t.2.1 0⟩ : Σ q, Ans St Msg Leaf D X q)] ++ E2).length
        ≤ 2 ^ P.logN + 2 * P.n + P.maxNonce := by
    intro E a1 a2 E1 E2 rt a3 a4 a5 a6 a7
    refine ⟨fun e he => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((he | he) | rfl) | he
    exacts [a1 e he, a3 e he, a7, a5 e he]
  refine fin _ ?_ ?_ r2 r3 b2 b3 b1
  all_goals
    split
    · simp
    · rename_i h ms xs hy
      obtain rfl : h = _ := r1 _ hy
      obtain ⟨-, n2, n3⟩ := P.trace_findNonce (St := St) (Msg := Msg) (Leaf := Leaf) t
        (at' t.2.1 P.n) default P.maxNonce 0
      have n4 : ∀ e ∈ (Comp.trace (P.ans t) (P.findNonce (romOracle (St := St) (Msg := Msg)
          (Leaf := Leaf)) (at' t.2.1 P.n) P.maxNonce 0)).2, P.Key t e.1 := fun e he => by
        obtain ⟨s, hs⟩ := n2 e he
        rw [hs]; rfl
      simp only [Comp.trace_seq]
      split
      · simpa
      · split <;> simpa

/-- Grinding and opening. -/
def lastSteps (tr : ℕ → D) (parts : List ℕ → List Part) : Option (D × List Msg × List X) →
    Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) (Option (Proof Msg Part D))
  | none => pure none
  | some (h, ms, _) => do
    match ← P.findNonce romOracle h P.maxNonce 0 with
    | none => pure none
    | some (nonce, x) =>
      match P.pos x with
      | none => pure none
      | some S => pure (some
          { rt := tr 1, msgs := ms, nonce := nonce, parts := parts S
            sibs := Merkle.siblings P.logN tr S })

theorem trace_afterLeaves (t : P.Tape D) (st w c) (h₀ : D) (ds parts) :
    (P.afterLeaves romOracle st w c h₀ ds parts).trace (P.ans t) =
      let b := (Merkle.build (fun i a b => (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)
        (X := X)).hash (.node i a b)) P.logN ds).trace (P.ans t)
      let r := (P.rounds romOracle st w c P.n (at' t.2.1 0) [] []).trace (P.ans t)
      let f := (P.lastSteps b.1 parts r.1).trace (P.ans t)
      (f.1, f.2 ++ r.2 ++ [⟨.inl (.root h₀ (b.1 1)), at' t.2.1 0⟩] ++ b.2) := by
  simp only [afterLeaves, Comp.trace_seq, trace_hash]
  rfl

theorem trace_lastSteps (t : P.Tape D) (tr : ℕ → D) (parts o) :
    (P.lastSteps (St := St) (Leaf := Leaf) tr parts o).trace (P.ans t) =
      (P.lastSteps tr (fun _ => parts (P.tapePos t)) o).trace (P.ans t) := by
  rcases o with _ | ⟨h, ms, xs⟩
  · rfl
  · have := (P.trace_findNonce (St := St) (Msg := Msg) (Leaf := Leaf) t h default P.maxNonce 0).1
    simp only [lastSteps, Comp.trace_seq]
    unfold tapePos
    rw [← this]
    rcases (Comp.trace (P.ans t) (P.findNonce romOracle h P.maxNonce 0)).1 with _ | ⟨s, x⟩
    · rfl
    · dsimp only
      cases P.pos x <;> rfl

variable [Inhabited Msg] [Inhabited Leaf]

theorem findNonce_script (M : List Msg) (h : D) (r s : ℕ) :
    (P.script M).findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s
      = P.findNonce romOracle h r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp only [findNonce, ih]; rfl

theorem trace_rounds_script (t : P.Tape D) (st w c) (r : ℕ) (h : D) (ms : List Msg) (xs : List X)
    (hr : xs.length + r = P.n) (hx : xs = (P.tapeXs t).take xs.length) :
    ((P.script (P.transcript st w c (P.tapeXs t))).rounds romOracle st () () r h ms xs).trace
      (P.ans t) = (P.rounds romOracle st w c r h ms xs).trace (P.ans t) := by
  induction r generalizing h ms xs with
  | zero => rfl
  | succ r ih =>
    have hl : xs.length < P.n := by omega
    have hx' : xs ++ [at' t.2.2.1 xs.length] = (P.tapeXs t).take (xs.length + 1) := by
      rw [List.take_add_one, ← hx]
      simp [tapeXs, at', hl]
    have hm : (P.script (P.transcript st w c (P.tapeXs t))).msg st () ()
        (xs ++ [at' t.2.2.1 xs.length]) = P.msg st w c (xs ++ [at' t.2.2.1 xs.length]) := by
      rw [hx']
      simp [script, transcript, tapeXs, List.getD, hl]
    have := (P.script (P.transcript st w c (P.tapeXs t))).trace_rounds_succ t st () () r h ms xs
    rw [trace_rounds_succ]
    refine this.trans ?_
    have hok : (P.script (P.transcript st w c (P.tapeXs t))).ok = P.ok := rfl
    dsimp only
    rw [← ih _ _ _ (by simp; omega) (by simpa using hx'), ← hm]
    rfl

/-- The honest prover on a tape is the scripted prover on the honest view. -/
theorem trace_afterLeaves_script (t : P.Tape D) (st w c) (h₀ : D) (ds) :
    (P.afterLeaves romOracle st w c h₀ ds fun S => S.map fun i => P.part (P.leaf st w c i)).trace
      (P.ans t) =
    ((P.script (P.view st w (P.tapeXs t) (P.tapePos t) c).1).afterLeaves romOracle st () () h₀ ds
      fun _ => (P.view st w (P.tapeXs t) (P.tapePos t) c).2.map P.part).trace (P.ans t) := by
  have hs := P.trace_rounds_script t st w c P.n (at' t.2.1 0) [] [] (by simp) (by simp)
  have h2 := (P.script (P.transcript st w c (P.tapeXs t))).trace_afterLeaves t st () () h₀ ds
    fun _ => ((P.tapePos t).map (P.leaf st w c)).map P.part
  rw [trace_afterLeaves]
  refine Eq.trans ?_ h2.symm
  have hf : ∀ M (tr : ℕ → D) parts o, (P.script M).lastSteps tr parts o = P.lastSteps tr parts o := by
    intro M tr parts o
    rcases o with _ | ⟨h, ms, xs⟩
    · rfl
    · simp only [lastSteps, findNonce_script]; rfl
  dsimp only
  rw [hf, ← hs, trace_lastSteps, List.map_map]
  rfl

end Iop
end Nizk
end Sylvanite
