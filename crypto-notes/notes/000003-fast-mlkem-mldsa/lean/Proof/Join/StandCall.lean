import Proof.Join.StandRun
/-! # The external call of a stand-in -/
namespace PQ.Join
open NistP.Edge Top

def passed : Kind → List Val → Option (String × List Val)
  | .aim _, [o, p, _] => some ("spoil", [o, p, .int 512])
  | .hintC _, [o, p, _, s] => some ("spoil", [o, p, .int 1600, s])
  | .verifyC, [o, _, _, s, t] => some ("verify_c", [o, s, t])
  | _, _ => none

/-- The external call that a stand-in makes. -/
def helper (k : Kind) (i : Nat) (a : List Val) (m : Mem) : Option (String × List Val × Mem) :=
  match a[1]?, a[2]? with
  | some (Val.ptr p), some (Val.ptr q) => (passed k a).map fun c => (c.1, c.2, m.push (record i p q))
  | _, _ => none

/-- The arguments as far as the trace of a stand-in determines them, and how it does. -/
def shown : Kind → List Val → List Val
  | .copy _, [.ptr d, .ptr s, .int n] => [.int d.blk, .int d.off, .int s.blk, .int s.off, .int n]
  | k, a => ((passed k a).map (·.2)).getD []

def callee : Event → Option (List Val)
  | .call _ a => some a
  | _ => none

def told : Kind → List Event → List Val
  | .copy _, [.touch b o n, .touch b' o' _, _, _] => [.int b, .int o, .int b', .int o', .int n]
  | .copy _, _ => []
  | _, l => (l.findSome? callee).getD []

def Gives (k : Kind) (i : Nat) (X : Outside) (a : List Val) (m : Mem) (r : Val × Mem) : Prop :=
  ∃ l, Ev ⟨[("", k.func i)], []⟩ X (fun _ _ _ => []) (.call "" a) #[] m (.ok [r.1]) #[] r.2 l

/-- The results of a stand-in when external calls have results in `E`. -/
def Through (k : Kind) (i : Nat) (E : Results) (a : List Val) (m : Mem) (r : Val × Mem) : Prop :=
  ∃ X : Outside, (∀ f a m r, X f a m = some r → E f a m r) ∧ Gives k i X a m r

theorem helper_some {k i a m c} (h : helper k i a m = some c) :
    ∃ p q, a[1]? = some (.ptr p) ∧ a[2]? = some (.ptr q) ∧ passed k a = some (c.1, c.2.1) ∧ c.2.2 = m.push (record i p q) := by
  unfold helper at h
  split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
  obtain ⟨_, e, rfl⟩ := h
  exact ⟨_, _, ‹_›, ‹_›, e, rfl⟩

theorem passed_name {k a c} (h : passed k a = some c) : c.1 = "spoil" ∨ c.1 = "verify_c" := by
  unfold passed at h; split at h <;> cases h <;> simp

theorem helper_name {k i a m c} (h : helper k i a m = some c) : c.1 = "spoil" ∨ c.1 = "verify_c" :=
  let ⟨_, _, _, _, e, _⟩ := helper_some h; passed_name e

theorem helper_inj {k k' i i' a a' m m' c} (h : helper k i a m = some c) (h' : helper k' i' a' m' = some c) : i = i' ∧ (k = k' → a = a' ∧ m = m') := by
  obtain ⟨p, q, h1, h2, e, w⟩ := helper_some h
  obtain ⟨p', q', k1, k2, e', w'⟩ := helper_some h'
  obtain ⟨r, rfl⟩ := Array.push_eq_push.1 (w.symm.trans w')
  simp only [record, parts, List.range_succ, List.range_zero, Block.mk.injEq] at r
  have l := congrArg Array.size r.1
  have r1 := congrArg (·[0]?) r.1
  have r2 := congrArg (·[8]?) r.1
  simp at l r1 r2
  refine ⟨l, ?_⟩
  rintro rfl
  subst r1 r2
  unfold passed at e e'
  split at e <;> split at e' <;> grind

def rest : Kind → Code
  | .aim τ => addresses τ 1
  | .hintC τ => addresses τ 2
  | _ => .store 8 (.step 8 u64 (.get 0) (.num 128)) (.get 2)

theorem simple_rest (k : Kind) : simple (rest k) = true := by
  have (s : Int) (l : List Nat) : simple (l.foldr (fun n => .seq (.store 8 (.step 8 u64 (.get 0) (.num n))
      (.step s u64 (.get 2) (.load 2 (.step 2 u64 (.get 1) (.num n)))))) .unset) = true := by induction l <;> simp_all [simple]
  cases k <;> first | rfl | exact this ..

theorem kind_iff {Q X Λ f k i a v m e v' m' l} (hf : Q.funcs.lookup f = some (Kind.func i k)) (h1 : Q.funcs.lookup "spoil" = none)
    (h2 : Q.funcs.lookup "verify_c" = none) (hk : ∀ b, k ≠ .copy b) : Ev Q X Λ (.call f a) v m e v' m' l ↔
    ∃ p q h b r x m1 l1, a[1]? = some (.ptr p) ∧ a[2]? = some (.ptr q) ∧ passed k a = some (h, b) ∧ Storable m p ∧ Storable m q ∧ .unset ∉ b ∧
      X h b (m.push (record i p q)) = some r ∧ Str (a.map (·.outlive m.size) ++ [Val.unset]).toArray (rest k) (r.2.shrink m.size) x m1 l1 ∧
      e = .ok [.unset] ∧ v' = v ∧ m' = m1.shrink m.size ∧ l = l1 ++ (Λ h b (m.push (record i p q)) ++
        [.call h b, .touch m.size 8 8, .touch m.size 0 8, .word (16 + i)]) ++ [.call f []] := by
  cases k with
  | copy => exact (hk _ rfl).elim
  | aim τ =>
    rw [noted_iff hf h1 (by omega) rfl (simple_rest (.aim τ))]
    rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [passed, chain_get, chain_num, chain_nil, rest]
    grind
  | hintC τ =>
    rw [noted_iff hf h1 (by omega) rfl (simple_rest (.hintC τ))]
    rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp [passed, chain_get, chain_num, chain_nil, rest]
    grind
  | verifyC =>
    rw [noted_iff hf h2 (by omega) rfl (simple_rest .verifyC)]
    rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> simp [passed, chain_get, chain_nil, rest]
    grind

theorem calm_list {l : List Event} (h : l.countP mark = 0) : l.findSome? callee = none ∧ ∀ g b, .call g b ∉ l := by
  rw [List.countP_eq_zero] at h
  exact ⟨List.findSome?_eq_none_iff.2 fun e he => by have := h e he; cases e <;> simp_all [mark, callee], fun g b k => h _ k rfl⟩

theorem stand_run {Q X Λ f k i a v m e v' m' l} (hf : Q.funcs.lookup f = some (Kind.func i k)) (h1 : Q.funcs.lookup "spoil" = none)
    (h2 : Q.funcs.lookup "verify_c" = none) (hΛ : ∀ f a m, (Λ f a m).countP mark = 0) (D : Ev Q X Λ (.call f a) v m e v' m' l) :
    ∃ r l₀, e = .ok [r] ∧ v' = v ∧ l = l₀ ++ [.call f []] ∧ l₀.countP mark = 1 ∧ told k l₀ = shown k a ∧
      (∀ g b, .call g b ∈ l₀ → g = "spoil" ∨ g = "verify_c") ∧ (∀ c, helper k i a m = some c → (X c.1 c.2.1 c.2.2).isSome) ∧
      ∀ Y : Outside, (∀ c, helper k i a m = some c → Y c.1 c.2.1 c.2.2 = X c.1 c.2.1 c.2.2) → Gives k i Y a m (r, m') := by
  by_cases hk : ∀ b, k ≠ .copy b
  · obtain ⟨p, q, h, b, r, x, m1, l1, a1, a2, ps, s1, s2, u, hx, S, rfl, rfl, rfl, rfl⟩ := (kind_iff hf h1 h2 hk).1 D
    have hc : helper k i a m = some (h, b, m.push (record i p q)) := by simp [helper, a1, a2, ps]
    have c1 := calm_list S.calm
    have c2 := calm_list (hΛ h b (m.push (record i p q)))
    refine ⟨_, _, rfl, rfl, rfl, by simp [S.calm, hΛ, mark, List.countP_cons], ?_, fun g c k => ?_, fun c k => ?_, fun Y k => ?_⟩
    · cases k <;> first | exact (hk _ rfl).elim | simp [told, shown, ps, List.findSome?_append, c1.1, c2.1, List.findSome?_cons, callee]
    · simp only [List.mem_append, c1.2, c2.2, List.mem_cons, Event.call.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at k
      exact k.1 ▸ passed_name ps
    · cases hc.symm.trans k; simp [hx]
    · exact ⟨_, (kind_iff rfl rfl rfl hk).2 ⟨p, q, h, b, r, x, m1, l1, a1, a2, ps, s1, s2, u, (k _ hc).trans hx, S, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨b, rfl⟩ : ∃ b, k = .copy b := Classical.byContradiction fun c => hk fun b e => c ⟨b, e⟩
    obtain ⟨len, le, _, r, _, _, _, C, hr, rfl, rfl, rfl, rfl⟩ := (call_iff hf).1 D
    have C' := copying_iff.1 C
    obtain ⟨d, s, n, h0, h1, h2, -, -, -, -, -, rfl, -, -, rfl⟩ := copying_iff.1 C
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := a <;> try cases len
    simp [Kind.func, copying] at h0 h1 h2
    subst h0 h1 h2
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simp, fun c k => by simp [helper] at k,
      fun Y _ => ⟨_, (call_iff rfl).2 ⟨rfl, le, _, _, _, _, _, copying_iff.2 C', hr, rfl, rfl, rfl, rfl⟩⟩⟩

end PQ.Join
