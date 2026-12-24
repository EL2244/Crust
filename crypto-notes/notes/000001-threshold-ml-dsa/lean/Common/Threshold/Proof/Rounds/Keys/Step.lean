import Common.Threshold.Statement.Rounds.Keys
import Common.Threshold.Proof.Rounds.Obey
/-! # The toy of keys: one step, as a function -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {φ : Flaw}

section
variable {Id M : Type}
/-- The messages that have been delivered to `i`, and the others. -/
def arrived (q : List (Id × Id × M)) (i : Id) : List (Id × M) := q.filterMap fun e => if e.2.1 = i then some (e.1, e.2.2) else none
def others (q : List (Id × Id × M)) (i : Id) : List (Id × Id × M) := q.filter (·.2.1 ≠ i)
theorem mem_arrived {q : List (Id × Id × M)} {i d m} : (d, m) ∈ arrived q i ↔ (d, i, m) ∈ q := by
  simp only [arrived, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, e⟩
    split_ifs at e with hb
    cases e; cases hb; exact h
  · exact fun h => ⟨_, h, by simp⟩
theorem mem_others {q : List (Id × Id × M)} {i e} : e ∈ others q i ↔ e ∈ q ∧ e.2.1 ≠ i := by simp [others]
/-- A call of the channels by the network or a corrupt party: a message of a corrupt sender goes in flight, a corrupt
party reads its messages, or messages in flight are delivered. -/
theorem ideal_cases {O : Type} {RO : O → Type} {g : (x : O) → RO x} {bad : Id → Prop} {who : Option Id} {x : Channel Id M}
    {q : List (Id × Id × M) × List (Id × Id × M)} {r : x.Ans × List (Id × Id × M) × List (Id × Id × M)}
    (hw : ∀ i ∈ who, bad i) (h : r ∈ (fixed g ((Resource.channels (RO := RO) true).serve bad who x q)).support) :
    (∀ e, e ∈ r.2.1 ∨ e ∈ r.2.2 → e ∈ q.1 ∨ e ∈ q.2 ∨ bad e.1) ∧
      ∀ e, ¬ bad e.2.1 → (e ∈ q.1 → e ∈ r.2.1 ∨ e ∈ r.2.2) ∧ (e ∈ q.2 → e ∈ r.2.2) := by
  obtain ⟨q₁, q₂⟩ := q
  have pure' : ∀ {v}, r ∈ (fixed g (Prog.ret v : Prog O RO _)).support → r.2 = v.2 := fun h => congrArg _ (by simpa using h)
  have same : r.2 = (q₁, q₂) → (∀ e, e ∈ r.2.1 ∨ e ∈ r.2.2 → e ∈ q₁ ∨ e ∈ q₂ ∨ bad e.1) ∧
      ∀ e, ¬ bad e.2.1 → (e ∈ q₁ → e ∈ r.2.1 ∨ e ∈ r.2.2) ∧ (e ∈ q₂ → e ∈ r.2.2) := fun e => by
    rw [e]; exact ⟨fun _ h => h.imp_right .inl, fun _ _ => ⟨.inl, id⟩⟩
  rcases x with ⟨j, m⟩ | _ | _ | k | _ <;> rcases who with _ | i <;> have e := pure' h <;> clear pure' h <;> try exact same e
  · rw [show r.2 = (q₁ ++ [(i, j, m)], q₂) from e]
    refine ⟨fun e h => ?_, fun e _ => ⟨fun h => .inl (List.mem_append_left _ h), id⟩⟩
    rcases h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · rw [List.mem_singleton.1 h]; exact .inr (.inr (hw _ rfl))
    · exact .inr (.inl h)
  · rw [show r.2 = (q₁, others q₂ i) from e]
    exact ⟨fun e h => h.imp_right fun h => .inl (mem_others.1 h).1,
      fun e hb => ⟨.inl, fun h => mem_others.2 ⟨h, fun q => hb (q ▸ hw _ rfl)⟩⟩⟩
  · dsimp only at e
    cases hk : q₁[k]? with
    | none => rw [hk] at e; exact same e
    | some v =>
      rw [hk] at e
      rw [show r.2 = (q₁.eraseIdx k, q₂ ++ [v]) from e]
      refine ⟨fun a h => ?_, fun a _ => ⟨fun h => ?_, fun h => List.mem_append_left _ h⟩⟩
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h | h
        exacts [.inl (List.mem_of_mem_eraseIdx h), .inr (.inl h), .inl (h ▸ List.mem_of_getElem? hk)]
      · by_cases hv : a = v
        · simp [hv]
        · left
          obtain ⟨n, hn, en⟩ := List.getElem_of_mem h
          refine List.mem_eraseIdx_iff_getElem.2 ⟨n, hn, fun q => hv ?_, en⟩
          subst q; rw [List.getElem?_eq_getElem hn, en] at hk; exact Option.some.inj hk
  · rw [show r.2 = ([], q₂ ++ q₁) from e]; simp only [List.mem_append]; constructor <;> intros <;> tauto
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}
/-- The state of the game after a step. -/
def afterStep (c : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (y : S.Out × List (Note τ)) (st : S.State) (z : S.Shared) :
    Config S := ⟨c.log.add (.step i run x y.1 y.2), update c.state i st, z⟩
theorem afterStep_self (c : Config S) (i run x y st z) : (afterStep c i run x y st z).state i = st := by simp [afterStep]
theorem afterStep_ne (c : Config S) {i j} (h : j ≠ i) (run x y st z) : (afterStep c i run x y st z).state j = c.state j := by
  simp [afterStep, h]
end
variable (g : Hash G → F)
/-- The challenge of a step. -/
def hashOf (run : ℕ) (x : Command (types F G N) ⊕ In G N) (s : Store F G N) : F := match x, s.job run with
  | .inr (.challenge R), some (.sign r) => g (query r R)
  | _, _ => 0
variable (Φ φ)
/-- What the step of `i` gives, from its store `s` and the delivered messages `q`. -/
def result (i : Fin N) (run : ℕ) (x : Command (types F G N) ⊕ In G N) (a : ℕ → F) (s : Store F G N) (q : Queue F G N) : Result F G N :=
  react Φ φ i run x a (hashOf g run x s) { s with inbox := s.inbox ++ arrived q i }
variable {Φ φ}
theorem serve_sends (bad : Fin N → Prop) (i : Fin N) (l : List (Fin N × Letter F G N)) (q : Queue F G N × Queue F G N) :
    (sendAll l).serve ((scheme Φ φ).link bad i) q = pure ((), q.1 ++ l.map (fun m => (i, m)), q.2) := by
  induction l generalizing q with
  | nil => exact congrArg (fun x => Prog.ret ((), x, q.2)) (List.append_nil _).symm
  | cons m l ih =>
    refine Eq.trans (ih (q.1 ++ [(i, m.1, m.2)], q.2)) (congrArg (fun x => Prog.ret ((), x, q.2)) ?_)
    simp
theorem fixed_hashing {α : Type} (bad : Fin N → Prop) (i : Fin N) (run x) (s : Store F G N) (q) (k : F → Acts F G N α) :
    fixed g ((hashing x (s.job run) >>= k).serve ((scheme Φ φ).link bad i) q) =
      fixed g ((k (hashOf g run x s)).serve ((scheme Φ φ).link bad i) q) := by
  unfold hashOf
  generalize s.job run = y
  rcases x with x | (_ | _ | _ | _) <;> try rfl
  rcases y with _ | (_ | _ | _ | _ | _) <;> rfl
/-- A step at fixed oracles. -/
theorem fixed_step (bad : Fin N → Prop) (i : Fin N) (run x a) (s : Store F G N) (q : Queue F G N × Queue F G N) :
    fixed g (((scheme Φ φ).step i run x a s).serve ((scheme Φ φ).link bad i) q) =
      let y := result Φ φ g i run x a s q.2
      .pure ((y.1, y.2.1), q.1 ++ y.2.2.map (fun m => (i, m)), others q.2 i) := by
  refine Eq.trans (fixed_hashing (Φ := Φ) (φ := φ) g bad i run x s (q.1, others q.2 i) fun e =>
    let y := react Φ φ i run x a e { s with inbox := s.inbox ++ arrived q.2 i }
    sendAll y.2.2 >>= fun _ => pure (y.1, y.2.1)) ?_
  refine (congrArg (fixed g) (Pg.serve_bind _ _ _ _)).trans ?_
  rw [serve_sends]; rfl
variable {g}
/-- The state after a step of `i` with the result `y`. -/
def stepped (c : Config (scheme Φ φ)) (i : Fin N) (run : ℕ) (x : Command (types F G N) ⊕ In G N) (y : Result F G N) :
    Config (scheme Φ φ) := afterStep c i run x y.1 y.2.1 (c.shared.1 ++ y.2.2.map (fun m => (i, m)), others c.shared.2 i)
theorem steps_result {c c' : Config (scheme Φ φ)} {i : Fin N} {run x y} (h : Steps g c i run x y c') :
    ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) ∧ ∃ a, y = (result Φ φ g i run x a (c.state i) c.shared.2).1 ∧
      c' = stepped c i run x (result Φ φ g i run x a (c.state i) c.shared.2) := by
  obtain ⟨h₁, h₂, a, -, st, z, hz, rfl⟩ := h
  have := (fixed_step g c.log.Corrupt i run x a (c.state i) c.shared) ▸ hz
  simp only [PMF.support_pure, Set.mem_singleton_iff] at this
  cases this
  exact ⟨h₁, h₂, a, rfl, rfl⟩
theorem blind_flush : Blind (S := scheme Φ φ) .flush := fun _ _ _ => rfl
theorem even : Impartial (scheme Φ φ) := fun _ _ _ x _ => by cases x <;> rfl
theorem clean_iff (w : Log (scheme Φ φ)) (c : Fin N) : w.Clean c ↔ ¬ w.Corrupt c := by simp [Log.Clean, Log.Party]
theorem party_iff (w : Log (scheme Φ φ)) (c : Fin N) (P : Fin N → Prop) : w.Party c P ↔ P c := by simp [Log.Party]

/-! ## Algebra -/
theorem valueAt_smul (T : ℕ) (a : ℕ → F) (x : F) (b : G) : valueAt T a x • b = valueAt T (fun k => a k • b) x := by
  simp only [valueAt, Finset.sum_smul, smul_eq_mul, mul_smul]
theorem valueAt_sum {V : Type} [AddCommMonoid V] [Module F V] (T : ℕ) (D : Finset (Fin N)) (C : Fin N → ℕ → V) (x : F) :
    valueAt T (∑ d ∈ D, C d) x = ∑ d ∈ D, valueAt T (C d) x := by
  simp only [valueAt, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_comm
/-- Interpolation at 0 over at least `T` points gives the first coefficient. -/
theorem interpolates {T : ℕ} (hT : 0 < T) {P : Finset (Fin N)} (hP : T ≤ #P) (C : ℕ → G) :
    ∑ j ∈ P, Φ.weight P j • valueAt T C (Φ.point j) = C 0 := by
  have pow : ∀ k < T, ∑ j ∈ P, Φ.weight P j * Φ.point j ^ k = 0 ^ k := fun k hk => by
    have := Lagrange.eq_interpolate (s := P) (v := Φ.point) (f := Polynomial.X ^ k) Φ.point.injective.injOn
      (by rw [Polynomial.degree_X_pow]; exact_mod_cast hk.trans_le hP)
    have := congrArg (Polynomial.eval 0) this
    simp only [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C] at this
    rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _
  simp only [valueAt, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [sum_congr rfl fun k hk => by rw [pow k (mem_range.1 hk)], sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp [hT])]
  simp
end Common.Threshold.Rounds.Keys
