import Sylvanite.Proof.Impl.NizkDecsFinish
import Sylvanite.Proof.Math.Nizk.RomZkTrace
/-! The simulator's output on a tape whose streams come from an oracle, for three rounds. -/
namespace Sylvanite.Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)
  [Inhabited D] [Inhabited X] (O : Oracle Id St Msg Leaf D X) (td hs : ℕ → D)

def tapeOf : P.Tape D :=
  (fun i => td i, fun i => hs i, fun i => O.xof (.chal i (hs i)), fun s => O.xof (.query (hs P.n) s))

theorem trace_build' (t : P.Tape D) :
    let o := (Merkle.build (fun i a b => (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)
      (X := X)).hash (.node i a b)) P.logN fun x => at' t.1 (2 ^ P.logN + x)).trace (P.ans t)
    (∀ j, 1 ≤ j → o.1 j = at' t.1 j) ∧ ∀ e, e ∈ o.2 ↔ ∃ i, 1 ≤ i ∧ i < 2 ^ P.logN ∧
      e = ⟨.inl (.node i (at' t.1 (2 * i)) (at' t.1 (2 * i + 1))), at' t.1 i⟩ := by
  have hN : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  have key : ∀ k, k ≤ 2 ^ P.logN - 1 →
      let o := ((List.range k).foldlM (m := Comp _ (Ans St Msg Leaf D X)) (fun (u : ℕ → D) k => do
        let i := 2 ^ P.logN - 1 - k
        let d ← (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash
          (.node i (u (2 * i)) (u (2 * i + 1)))
        pure (Function.update u i d))
        (fun i => at' t.1 (2 ^ P.logN + (i - 2 ^ P.logN)))).trace (P.ans t)
      (∀ j, 2 ^ P.logN - k ≤ j → o.1 j = at' t.1 j) ∧ ∀ e, e ∈ o.2 ↔ ∃ i, 2 ^ P.logN - k ≤ i ∧
        i < 2 ^ P.logN ∧ e = ⟨.inl (.node i (at' t.1 (2 * i)) (at' t.1 (2 * i + 1))), at' t.1 i⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj => ?_, fun e => ⟨by simp, fun ⟨i, h1, h2, _⟩ => by omega⟩⟩
      show at' t.1 _ = _
      congr 1; omega
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldlM_append]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Comp.trace_seq, trace_hash,
        Comp.trace_pure, List.nil_append] at h1 h2 ⊢
      refine ⟨fun j hj => ?_, fun e => ?_⟩
      · by_cases e : j = 2 ^ P.logN - 1 - k
        · subst e; simp [ans]
        · rw [Function.update_of_ne e]; exact h1 j (by omega)
      · rw [List.mem_append, List.mem_singleton, h2, h1 _ (by omega), h1 _ (by omega)]
        constructor
        · rintro (rfl | ⟨i, a, b, rfl⟩)
          exacts [⟨_, by omega, by omega, rfl⟩, ⟨i, by omega, b, rfl⟩]
        · rintro ⟨i, a, b, rfl⟩
          by_cases e : i = 2 ^ P.logN - 1 - k
          · subst e; exact .inl rfl
          · exact .inr ⟨i, by omega, b, rfl⟩
  obtain ⟨h1, h2⟩ := key _ le_rfl
  refine ⟨fun j hj => h1 j (by omega), fun e => (h2 e).trans ?_⟩
  rw [show 2 ^ P.logN - (2 ^ P.logN - 1) = 1 by omega]

theorem trace_nonce (h : D) (r s : ℕ) (hr : s + r ≤ P.maxNonce) :
    let o := (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace
      (P.ans (P.tapeOf O td hs))
    o.1 = P.findNonce (m := Id) O (hs P.n) r s ∧
      ∀ e ∈ o.2, ∃ s, e = ⟨.inr (.query h s), O.xof (.query (hs P.n) s)⟩ := by
  induction r generalizing s with
  | zero => exact ⟨rfl, by simp [findNonce]⟩
  | succ r ih =>
    have e : at' (P.tapeOf O td hs).2.2.2 s = O.xof (.query (hs P.n) s) := dif_pos (by omega)
    obtain ⟨i1, i2⟩ := ih (s + 1) (by omega)
    rw [trace_findNonce_succ]
    dsimp only
    rw [e]
    change _ = (if P.grind (O.xof (.query (hs P.n) s)) then some (s, O.xof (.query (hs P.n) s))
      else P.findNonce (m := Id) O (hs P.n) r (s + 1)) ∧ _
    split_ifs
    · exact ⟨rfl, fun e he => ⟨s, List.mem_singleton.1 he⟩⟩
    · exact ⟨i1, fun e he => (List.mem_append.1 he).elim (i2 e) fun he => ⟨s, List.mem_singleton.1 he⟩⟩

theorem tapePos_tapeOf : P.tapePos (P.tapeOf O td hs) =
    (Option.bind (P.findNonce (m := Id) O (hs P.n) P.maxNonce 0) fun nx => P.pos nx.2).getD [] := by
  unfold tapePos
  rw [(P.trace_nonce O td hs default _ 0 (by omega)).1]
  rcases P.findNonce (m := Id) O (hs P.n) P.maxNonce 0 with _ | ⟨s, x⟩ <;> rfl

omit [Inhabited D] [Inhabited X] in
theorem tapeXs_tapeOf (hn : P.n = 3) : P.tapeXs (P.tapeOf O td hs) =
    [O.xof (.chal 0 (hs 0)), O.xof (.chal 1 (hs 1)), O.xof (.chal 2 (hs 2))] := by
  apply List.ext_getElem (by simp [tapeXs, hn])
  intro i h1 h2
  simp only [tapeXs, List.getElem_ofFn, tapeOf]
  match i, h2 with
  | 0, _ | 1, _ | 2, _ => rfl

/-- The hash calls that the simulator sets. -/
def SetCalls (h₀ : D) (m₀ m₁ m₂ : Msg) (lv : ℕ → Leaf) (S : List ℕ) (q : HQ St Msg Leaf D) (d : D) : Prop :=
  (q = .root h₀ (td 1) ∧ d = hs 0) ∨ (q = .absorb 0 (hs 0) m₀ ∧ d = hs 1) ∨
  (q = .absorb 1 (hs 1) m₁ ∧ d = hs 2) ∨ (q = .absorb 2 (hs 2) m₂ ∧ d = hs 3) ∨
  (∃ i, 1 ≤ i ∧ i < 2 ^ P.logN ∧ q = .node i (td (2 * i)) (td (2 * i + 1)) ∧ d = td i) ∨
  ∃ i ∈ S, q = .leaf (2 ^ P.logN + i) (lv i) ∧ d = td (2 ^ P.logN + i)

omit [Inhabited D] [Inhabited X] in
theorem SetCalls.fn {h₀ m₀ m₁ m₂ lv S q d d'} (h : P.SetCalls td hs h₀ m₀ m₁ m₂ lv S q d)
    (h' : P.SetCalls td hs h₀ m₀ m₁ m₂ lv S q d') : d = d' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, -, -, rfl, rfl⟩ | ⟨i, -, rfl, rfl⟩ <;>
  rcases h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, -, -, e, rfl⟩ | ⟨j, -, e, rfl⟩ <;>
  first | rfl | (simp at e; done) | (simp only [HQ.node.injEq, HQ.leaf.injEq] at e; rw [e.1])

theorem after_three (hn : P.n = 3) (hpos : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN)
    (st w c) (h₀ : D) {m₀ m₁ m₂ : Msg} (lv : ℕ → Leaf) (parts) {x₀ x₁ x₂ : X} (e₀ : x₀ = O.xof (.chal 0 (hs 0)))
    (e₁ : x₁ = O.xof (.chal 1 (hs 1))) (e₂ : x₂ = O.xof (.chal 2 (hs 2))) (g₀ : P.msg st w c [x₀] = m₀)
    (g₁ : P.msg st w c [x₀, x₁] = m₁) (g₂ : P.msg st w c [x₀, x₁, x₂] = m₂) :
    let r := (P.afterLeaves romOracle st w c h₀ (fun i => at' (P.tapeOf O td hs).1 (2 ^ P.logN + i)) parts).trace
      (P.ans (P.tapeOf O td hs))
    r.1 = (if P.ok st [m₀] [x₀] ∧ P.ok st [m₀, m₁] [x₀, x₁] ∧ P.ok st [m₀, m₁, m₂] [x₀, x₁, x₂] then
      Option.bind (P.findNonce (m := Id) O (hs 3) P.maxNonce 0) fun nx => (P.pos nx.2).map fun S =>
        ⟨td 1, [m₀, m₁, m₂], nx.1, parts S, Merkle.siblings P.logN td S⟩ else none) ∧
    (r.1.isSome → (∀ q d, ⟨.inl q, d⟩ ∈ r.2 ↔ P.SetCalls td hs h₀ m₀ m₁ m₂ lv [] q d) ∧
      ∀ q x, ⟨.inr q, x⟩ ∈ r.2 → x = O.xof q) := by
  set t := P.tapeOf O td hs with ht
  have hN : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  have a1 : ∀ i < 2 * 2 ^ P.logN, at' t.1 i = td i := fun i hi => dif_pos hi
  have a2 : ∀ i < 4, at' t.2.1 i = hs i := fun i hi => dif_pos (by omega)
  have a3 : ∀ i < 3, at' t.2.2.1 i = O.xof (.chal i (hs i)) := fun i hi => dif_pos (by omega)
  obtain ⟨b1, b2⟩ := P.trace_build' (St := St) (Msg := Msg) (Leaf := Leaf) t
  obtain ⟨n1, n2⟩ := P.trace_nonce O td hs (hs 3) P.maxNonce 0 (by omega)
  rw [← ht, hn] at n1 n2
  rw [trace_afterLeaves]
  generalize Comp.trace (P.ans t) (Merkle.build _ P.logN _) = b at b1 b2 ⊢
  have hr : ∃ L, (P.rounds romOracle st w c P.n (at' t.2.1 0) [] []).trace (P.ans t) =
      if P.ok st [m₀] [x₀] ∧ P.ok st [m₀, m₁] [x₀, x₁] ∧ P.ok st [m₀, m₁, m₂] [x₀, x₁, x₂] then
      (some (hs 3, [m₀, m₁, m₂], [x₀, x₁, x₂]), [⟨.inl (.absorb 2 (hs 2) m₂), hs 3⟩, ⟨.inr (.chal 2 (hs 2)), x₂⟩,
        ⟨.inl (.absorb 1 (hs 1) m₁), hs 2⟩, ⟨.inr (.chal 1 (hs 1)), x₁⟩,
        ⟨.inl (.absorb 0 (hs 0) m₀), hs 1⟩, ⟨.inr (.chal 0 (hs 0)), x₀⟩]) else (none, L) := by
    rw [show P.rounds romOracle st w c P.n = P.rounds romOracle st w c 3 by rw [hn]]
    simp only [trace_rounds_succ, List.length_nil, List.nil_append, zero_add,
      List.cons_append, List.length_cons, Nat.reduceAdd]
    rw [a3 0 (by omega), a3 1 (by omega), a3 2 (by omega), a2 0 (by omega), a2 1 (by omega), a2 2 (by omega),
      a2 3 (by omega), ← e₀, ← e₁, ← e₂, g₀, g₁, g₂]
    by_cases c0 : P.ok st [m₀] [x₀] <;> by_cases c1 : P.ok st [m₀, m₁] [x₀, x₁] <;>
      by_cases c2 : P.ok st [m₀, m₁, m₂] [x₀, x₁, x₂] <;> simp [c0, c1, c2, rounds]
  obtain ⟨L, hr⟩ := hr
  dsimp only
  rw [hr]
  split_ifs with c
  swap; · exact ⟨rfl, fun h => by cases h⟩
  simp only [lastSteps, Comp.trace_seq, n1]
  rcases P.findNonce (m := Id) O (hs 3) P.maxNonce 0 with _ | ⟨s, x⟩
  · exact ⟨rfl, fun h => by cases h⟩
  dsimp only [Option.bind_some]
  rcases hS : P.pos x with _ | S
  · exact ⟨rfl, fun h => by cases h⟩
  have lt := hpos x S hS
  refine ⟨?_, fun _ => ⟨fun q d => ?_, fun q y => ?_⟩⟩
  · simp only [Comp.trace_pure, Option.map_some, b1 1 le_rfl, a1 1 (by omega)]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have := Impl.openFrom_lt (N := 2 ^ P.logN) _ _ (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      exact ⟨Nat.le_add_right _ _, by have := lt x hx; omega⟩) j hj
    rw [b1 j this.1, a1 j this.2]
  · have nq : (⟨.inl q, d⟩ : Σ q, Ans St Msg Leaf D X q) ∉ (Comp.trace (P.ans t)
        (P.findNonce romOracle (hs 3) P.maxNonce 0)).2 := fun h => by
      obtain ⟨_, e⟩ := n2 _ h; cases e
    have inj : ∀ q' (d' : D), (⟨.inl q, d⟩ : Σ q, Ans St Msg Leaf D X q) = ⟨.inl q', d'⟩ ↔ q = q' ∧ d = d' :=
      fun q' d' => ⟨fun e => by cases e; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => by subst e e'; rfl⟩
    have no : ∀ q' (d' : X), ¬ (⟨.inl q, d⟩ : Σ q, Ans St Msg Leaf D X q) = ⟨.inr q', d'⟩ :=
      fun _ _ e => by cases e
    simp only [List.mem_append, b2, nq, Comp.trace_pure, List.mem_cons, List.not_mem_nil, inj, no,
      b1 1 le_rfl, a1 1 (by omega), a2 0 (by omega), SetCalls, false_or, or_false, false_and, exists_false]
    have u : (∃ i, 1 ≤ i ∧ i < 2 ^ P.logN ∧ q = .node i (at' t.1 (2 * i)) (at' t.1 (2 * i + 1)) ∧ d = at' t.1 i) ↔
        ∃ i, 1 ≤ i ∧ i < 2 ^ P.logN ∧ q = .node i (td (2 * i)) (td (2 * i + 1)) ∧ d = td i :=
      exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => by
        rw [a1 _ (by omega), a1 _ (by omega), a1 _ (by omega)]
    rw [u]
    generalize (∃ i, 1 ≤ i ∧ i < 2 ^ P.logN ∧ _) = A
    generalize (q = .root .. ∧ _) = A0
    generalize (q = .absorb 0 .. ∧ _) = A1
    generalize (q = .absorb 1 .. ∧ _) = A2
    generalize (q = .absorb 2 .. ∧ _) = A3
    tauto
  · intro h
    simp only [List.mem_append, b2, Comp.trace_pure, List.mem_cons, List.not_mem_nil, false_or, or_false] at h
    rcases h with ((h | h) | h) | ⟨_, -, -, h⟩
    · obtain ⟨_, e⟩ := n2 _ h; cases e; rfl
    · rcases h with h | h | h | h | h | h <;> cases h <;> assumption
    all_goals cases h

theorem assemble_three [Inhabited Msg] [Inhabited Leaf] (hn : P.n = 3)
    (hpos : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN)
    (st : St) (h₀ : D) (m₀ m₁ m₂ : Msg) (lv : ℕ → Leaf) {x₀ x₁ x₂ : X} (e₀ : x₀ = O.xof (.chal 0 (hs 0)))
    (e₁ : x₁ = O.xof (.chal 1 (hs 1))) (e₂ : x₂ = O.xof (.chal 2 (hs 2))) {r}
    (hr : r = P.assemble st h₀ (P.tapeOf O td hs) ([m₀, m₁, m₂], (P.tapePos (P.tapeOf O td hs)).map lv)) :
    r.1 = (if P.ok st [m₀] [x₀] ∧ P.ok st [m₀, m₁] [x₀, x₁] ∧ P.ok st [m₀, m₁, m₂] [x₀, x₁, x₂] then
      Option.bind (P.findNonce (m := Id) O (hs 3) P.maxNonce 0) fun nx => (P.pos nx.2).map fun S =>
        ⟨td 1, [m₀, m₁, m₂], nx.1, S.map fun i => P.part (lv i), Merkle.siblings P.logN td S⟩ else none) ∧
    (r.1.isSome → ∃ nx S, P.findNonce (m := Id) O (hs 3) P.maxNonce 0 = some nx ∧ P.pos nx.2 = some S ∧
      (∀ q d, ⟨.inl q, d⟩ ∈ r.2 ↔ P.SetCalls td hs h₀ m₀ m₁ m₂ lv S q d) ∧
      ∀ q x, ⟨.inr q, x⟩ ∈ r.2 → x = O.xof q) := by
  have fn : ∀ r s, (P.script [m₀, m₁, m₂]).findNonce (m := Id) O (hs 3) r s = P.findNonce (m := Id) O (hs 3) r s := by
    intro r; induction r with
    | zero => intro; rfl
    | succ r ih => intro s; simp only [findNonce, ih]; rfl
  obtain ⟨k1, k2⟩ := (P.script [m₀, m₁, m₂]).after_three O td hs hn hpos st () () h₀ lv
    (fun _ => ((P.tapePos (P.tapeOf O td hs)).map lv).map P.part) e₀ e₁ e₂ rfl rfl rfl
  have hp := P.tapePos_tapeOf O td hs
  rw [fn] at k1
  rw [hn] at hp
  generalize ho : Comp.trace _ _ = o at k1 k2
  have e : r = (o.1, o.2 ++ ((P.tapePos (P.tapeOf O td hs)).zip ((P.tapePos (P.tapeOf O td hs)).map lv)).map
      fun iv => P.leafEntry (P.tapeOf O td hs) iv.1 iv.2) := by rw [hr, ← ho]; rfl
  subst e
  replace k1 : o.1 = if P.ok st [m₀] [x₀] ∧ P.ok st [m₀, m₁] [x₀, x₁] ∧ P.ok st [m₀, m₁, m₂] [x₀, x₁, x₂] then
      Option.bind (P.findNonce (m := Id) O (hs 3) P.maxNonce 0) fun nx => (P.pos nx.2).map fun S =>
        ⟨td 1, [m₀, m₁, m₂], nx.1, ((P.tapePos (P.tapeOf O td hs)).map lv).map P.part,
          Merkle.siblings P.logN td S⟩ else none := k1
  dsimp only
  generalize P.findNonce (m := Id) O (hs 3) P.maxNonce 0 = F at k1 hp ⊢
  rcases F with _ | nx
  · exact ⟨k1, fun h => by simp [k1] at h⟩
  rcases hS : P.pos nx.2 with _ | S
  · exact ⟨by simp [k1, hS], fun h => by simp [k1, hS] at h⟩
  simp only [Option.bind_some, hS, Option.getD_some] at hp k1 ⊢
  rw [hp] at k1 ⊢
  refine ⟨by simpa [Function.comp_def] using k1, fun h => ⟨nx, S, rfl, hS, fun q d => ?_, fun q x hx => ?_⟩⟩
  · have z : (⟨.inl q, d⟩ : Σ q, Ans St Msg Leaf D X q) ∈ (S.zip (S.map lv)).map
        (fun iv => P.leafEntry (P.tapeOf O td hs) iv.1 iv.2) ↔
        ∃ i ∈ S, q = .leaf (2 ^ P.logN + i) (lv i) ∧ d = td (2 ^ P.logN + i) := by
      rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map, List.mem_map]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      have a : at' (P.tapeOf O td hs).1 (2 ^ P.logN + i) = td (2 ^ P.logN + i) :=
        dif_pos (by have := hpos _ _ hS i hi; omega)
      change (⟨_, at' _ (2 ^ P.logN + i)⟩ : Σ q, Ans St Msg Leaf D X q) = _ ↔ _
      rw [a]
      exact ⟨fun e => by cases e; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => by subst e e'; rfl⟩
    rw [List.mem_append, z, (k2 h).1]
    simp only [SetCalls, List.not_mem_nil, false_and, exists_false, or_false, or_assoc]
    rfl
  · rcases List.mem_append.1 hx with hx | hx
    · exact (k2 h).2 q x hx
    · obtain ⟨_, -, e⟩ := List.mem_map.1 hx; cases e

end Sylvanite.Nizk.Iop
