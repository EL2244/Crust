import Sylvanite.Proof.Math.Nizk.RomComplete
/-! Prover and verifier depend on the oracle only at the calls that have an encoding, and on the
stream of a nonce only through the grinding test and the positions. -/
namespace Sylvanite.Nizk
open Merkle

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

section Merkle
variable {D : Type} {f g : ℕ → D → D → Id D} {N : ℕ} (h : ∀ i < N, f i = g i)
include h

theorem parent_near {i : ℕ} (hi : i < N) (a c : D) :
    parent (m := Id) f i a c = parent (m := Id) g i a c := by
  unfold parent; rw [h (i / 2) (by omega)]

theorem rootLevel_near (cur : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    rootLevel (m := Id) f cur s = rootLevel (m := Id) g cur s ∧
      ∀ o, rootLevel (m := Id) g cur s = some o → ∀ x ∈ o.1, x.1 < N := by
  fun_induction rootLevel (m := Id) f cur s with
  | case1 s => exact ⟨rfl, fun o e => by cases e; simp⟩
  | case2 => exact ⟨rfl, fun o e => by cases e⟩
  | case3 x c s =>
    have := hc x (by simp)
    refine ⟨by rw [parent_near h this]; rfl, fun o e => ?_⟩
    cases e; simp; omega
  | case4 x y r s hx ih =>
    have := hc x (by simp)
    obtain ⟨e1, e2⟩ := ih fun z hz => hc z (by simp [hz])
    rw [rootLevel.eq_def g]; dsimp only; rw [if_pos hx, h (x.1 / 2) (by omega), e1]
    refine ⟨rfl, fun o e => ?_⟩
    obtain ⟨o', e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [List.forall_mem_cons]; exact ⟨by omega, e2 _ e'⟩
  | case5 x y r hx => rw [rootLevel.eq_def g]; dsimp only; rw [if_neg hx]; exact ⟨rfl, fun o e => by cases e⟩
  | case6 x y r hx c s ih =>
    have := hc x (by simp)
    obtain ⟨e1, e2⟩ := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [rootLevel, if_neg hx, parent_near h this, e1]
    refine ⟨rfl, fun o e => ?_⟩
    obtain ⟨o', e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [List.forall_mem_cons]; exact ⟨by omega, e2 _ e'⟩

theorem climb_near (k : ℕ) (cur : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    climb (m := Id) f k cur s = climb (m := Id) g k cur s := by
  induction k generalizing cur s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨e1, e2⟩ := rootLevel_near h cur s hc
    simp only [climb]; rw [e1]
    cases e : rootLevel (m := Id) g cur s with
    | none => rfl
    | some o => exact ih _ _ (e2 o e)

theorem root_near (logN : ℕ) (o : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ o, 2 ^ logN + x.1 < N) :
    root (m := Id) f logN o s = root (m := Id) g logN o s := by
  unfold root; rw [climb_near h _ _ _ (by simp only [List.forall_mem_map]; exact hc)]

theorem build_near (logN : ℕ) (hN : 2 ^ logN ≤ N) (leaf : ℕ → D) :
    build (m := Id) f logN leaf = build (m := Id) g logN leaf := by
  unfold build; congr 1; funext t k; dsimp only
  rw [h _ (by have := Nat.one_le_two_pow (n := logN); omega)]
end Merkle

variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

/-- The oracles agree where it matters. `enc i m` says that `m` is a message of round `i`. -/
structure Near (grind : X → Bool) (pos : X → Option (List ℕ)) (enc : ℕ → Msg → Prop)
    (O O' : Oracle Id St Msg Leaf D X) : Prop where
  init : ∀ s, O.hash (.init s) = O'.hash (.init s)
  root : ∀ a b, O.hash (.root a b) = O'.hash (.root a b)
  leaf : ∀ i < 2 ^ 32, ∀ v, O.hash (.leaf i v) = O'.hash (.leaf i v)
  node : ∀ i < 2 ^ 32, ∀ a b, O.hash (.node i a b) = O'.hash (.node i a b)
  absorb : ∀ i < 2 ^ 32, ∀ h m, enc i m → O.hash (.absorb i h m) = O'.hash (.absorb i h m)
  chal : ∀ i < 2 ^ 32, ∀ h, O.xof (.chal i h) = O'.xof (.chal i h)
  query : ∀ h, ∀ n < 2 ^ 32, grind (O.xof (.query h n)) = grind (O'.xof (.query h n)) ∧
    pos (O.xof (.query h n)) = pos (O'.xof (.query h n))

/-- The sizes under which all calls have encodings. -/
structure Iop.Fit (enc : ℕ → Msg → Prop) : Prop where
  logN : 2 ^ (P.logN + 1) ≤ 2 ^ 32
  n : P.n ≤ 2 ^ 32
  nonce : P.maxNonce ≤ 2 ^ 32
  pos : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN
  msg : ∀ st w k (xs : List X) i, xs.length = i + 1 → i < P.n →
    P.ok st (P.transcript st w k xs) xs = true → enc i (P.msg st w k xs)

variable {P} {enc : ℕ → Msg → Prop} {O O' : Oracle Id St Msg Leaf D X}
  (h : Near P.grind P.pos enc O O') (hf : P.Fit enc)
include h

include hf in
theorem Near.rounds (st w c r h₀ xs) (hr : xs.length + r ≤ P.n) :
    P.rounds O st w c r h₀ (P.transcript st w c xs) xs =
      P.rounds O' st w c r h₀ (P.transcript st w c xs) xs := by
  induction r generalizing h₀ xs with
  | zero => rfl
  | succ r ih =>
    have := hf.n
    simp only [Iop.rounds, id_bind]
    rw [h.chal _ (by omega)]
    split
    · rename_i hk
      rw [← P.transcript_concat] at hk ⊢
      rw [h.absorb _ (by omega) _ _ (hf.msg _ _ _ _ _ (by simp) (by omega) hk)]
      exact ih _ _ (by simp; omega)
    · rfl

theorem Near.findNonce (h₀ r s) (hr : s + r ≤ 2 ^ 32) :
    Option.map (fun o : ℕ × X => (o.1, P.pos o.2)) (P.findNonce O h₀ r s) =
      Option.map (fun o : ℕ × X => (o.1, P.pos o.2)) (P.findNonce O' h₀ r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    obtain ⟨e1, e2⟩ := h.query h₀ s (by omega)
    simp only [Iop.findNonce, id_bind]
    rw [e1]
    split
    · exact congrArg (fun p => some (s, p)) e2
    · exact ih _ (by omega)

theorem Near.replay (h₀ xs ms) (hl : xs.length + ms.length ≤ 2 ^ 32)
    (hm : ∀ i m, ms[i]? = some m → enc (xs.length + i) m) :
    Iop.replay O h₀ xs ms = Iop.replay O' h₀ xs ms := by
  induction ms generalizing h₀ xs with
  | nil => rfl
  | cons mi ms ih =>
    simp only [List.length_cons] at hl
    simp only [Iop.replay, id_bind]
    rw [h.chal _ (by omega), h.absorb xs.length (by omega) _ _ (hm 0 _ rfl)]
    exact ih _ _ (by simp; omega) fun i m e => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hm (i + 1) m e

include hf

theorem Near.prove [Inhabited D] (st w c) : P.prove O st w c = P.prove O' st w c := by
  have hN := hf.logN
  have e1 : P.hashLeaves O (P.leaf st w c) = P.hashLeaves O' (P.leaf st w c) :=
    (mapM_id _ _).trans ((List.map_congr_left fun i hi =>
      h.leaf _ (by have := List.mem_range.1 hi; omega) _).trans (mapM_id _ _).symm)
  have e2 := fun l => build_near (f := fun i a b => O.hash (.node i a b))
    (g := fun i a b => O'.hash (.node i a b)) (N := 2 ^ 32)
    (fun i hi => by funext a b; exact h.node i hi a b) P.logN (by omega) l
  have e3 : ∀ h₀, P.rounds O st w c P.n h₀ [] [] = P.rounds O' st w c P.n h₀ [] [] :=
    fun h₀ => h.rounds hf st w c P.n h₀ [] (by simp)
  simp only [Iop.prove, id_bind]
  rw [h.init, e1, e2, h.root, e3]
  generalize P.rounds O' st w c P.n _ _ _ = o
  rcases o with _ | ⟨h₁, ms, xs⟩
  · rfl
  have e4 := h.findNonce h₁ P.maxNonce 0 (by simpa using hf.nonce)
  dsimp only
  generalize P.findNonce O h₁ _ _ = a at e4 ⊢
  generalize P.findNonce O' h₁ _ _ = a' at e4 ⊢
  rcases a with _ | ⟨n, x⟩ <;> rcases a' with _ | ⟨n', x'⟩ <;> try cases e4
  · rfl
  obtain ⟨rfl, e5⟩ := Prod.mk.inj (Option.some.inj e4)
  dsimp only at e5 ⊢
  rw [e5]

theorem Near.verify [DecidableEq D] (st) {π : Proof Msg Part D} (hl : π.msgs.length = P.n)
    (hm : ∀ i m, π.msgs[i]? = some m → enc i m) (hn : π.nonce < 2 ^ 32) :
    P.verify O st π = P.verify O' st π := by
  have hN := hf.logN
  simp only [Iop.verify, id_bind]
  rw [h.init, h.root, h.replay _ [] _ (by simpa [hl] using hf.n) (by simpa using hm),
    (h.query _ _ hn).1, (h.query _ _ hn).2]
  split
  · rfl
  rename_i S hS
  have hp := hf.pos _ S hS
  generalize Iop.replay O' _ _ _ = hx
  have e1 : ((S.zip π.parts).mapM (m := Id) fun ip => (ip.1, O.hash (.leaf (2 ^ P.logN + ip.1)
      (P.derive st π.msgs hx.2 ip.1 ip.2)))) = (S.zip π.parts).map fun ip => (ip.1,
      O'.hash (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs hx.2 ip.1 ip.2))) :=
    (mapM_id _ _).trans (List.map_congr_left fun ip hi => congrArg (Prod.mk _)
      (h.leaf _ (by have := hp _ (List.of_mem_zip hi).1; omega) _))
  have e2 := mapM_id (fun ip : ℕ × Part => (pure (ip.1, O'.hash (.leaf (2 ^ P.logN + ip.1)
    (P.derive st π.msgs hx.2 ip.1 ip.2))) : Id (ℕ × D))) (S.zip π.parts)
  simp only [Id.run] at e2
  erw [e1, e2]
  rw [root_near (f := fun i a b => O.hash (.node i a b)) (g := fun i a b => O'.hash (.node i a b))
    (N := 2 ^ 32) (fun i hi => by funext a b; exact h.node i hi a b) _ _ _ (by
      simp only [List.forall_mem_map]
      intro ip hi; have := hp _ (List.of_mem_zip hi).1; omega)]
  rfl

end Sylvanite.Nizk
