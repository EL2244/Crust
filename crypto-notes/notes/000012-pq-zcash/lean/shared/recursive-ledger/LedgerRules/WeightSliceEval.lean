import LedgerRules.WeightTerms
/-! The test of a slice in a form that takes fewer steps to evaluate. -/
namespace CompiledCircuits.WeightIdentity.SliceEval
open TowerProofs LedgerRules.ChainCircuits.ChildWeights
section
variable {α : Type} (A : Alg α) (Up : ℕ → ℕ → α)
noncomputable def hvP : ℕ → ℕ → α := nvK 228 (fun h z => if h = 0 ∨ 352 < h then A.zero else Up (240 + (h - 1) / 2) (z + 32 * ((h - 1) % 2))) fun a b r z => A.add (a ((z + r) % 32)) (b ((z + r) % 32))
/-- Alg.SP with Up as a parameter -/
noncomputable def SP : α := A.add (A.sm 16 (fun l => A.mul (A.atm 11 l 1) (A.sm 25 fun j => A.sm 64 fun z => A.mul (A.mul (A.mul (A.atm 0 14 (j % 5 + 1)) (A.atm 8 (j / 5) 1)) (A.mul (A.atm 9 (z % 8) 1) (A.atm 10 (z / 8) 1)))
    (@KeccakPerm.linB _ ⟨A.add⟩ (fun j z => (if j < 21 then inSrc l j else none).elim A.zero (Up · z)) j z))))
  (A.add (A.sm 128 fun q => A.mul (A.Eqq q) (A.add (A.add (A.add (A.add (A.t3P 0 2 q) (A.mul (A.atm 0 3 1) (A.t3P 1 2 q))) (A.mul (A.atm 0 4 1) (A.t3P 2 2 q))) (A.mul (A.atm 0 2 1) (A.svP 0 (pk8 0 q 0)))) (A.mul (A.atm 0 2 2) (A.t3P 0 1 q))))
  (A.sm 128 fun p => A.mul (A.Eqq (128 + p)) (A.sm 64 fun z => let y := @br _ ⟨A.add⟩ ⟨A.zero⟩ (hvP A Up) Up p z; A.mul (A.Ez z) (A.add (A.add y.2.2 (A.mul (A.atm 0 2 1) y.1)) (A.mul (A.atm 0 2 2) y.2.1)))))
theorem SP_eq : A.SP = SP A A.Up := rfl
end
noncomputable def mul (a b : B) : B := List.rec [] (fun x _ r => Prod.rec (fun p v => List.rec r (fun y _ s => Prod.rec (fun q w => Bool.rec ((Nat.mul p q, Nat.land v w) :: s) s (Nat.beq (Nat.land v w) 0)) y) b) x) a
noncomputable def alg (keep : ℕ → ℕ → Bool) : Alg B := ⟨ad, mul, [], [(1, full)], cat, atmB keep⟩
theorem cond_eq {α} (c : Bool) (a b : α) : cond c a b = Bool.rec b a c := by cases c <;> rfl
theorem alg_eq : AB = alg := by unfold AB mu; simp only [cond_eq]; rfl
/-- the mask of e1 (7 + j) b, where c = b % 2 -/
def half (j c : ℕ) : ℕ := Bool.rec (bms.getD j 0) (Nat.xor full (bms.getD j 0)) (Nat.beq c 0)
/-- Up is a single term -/
def up (w z : ℕ) : B := [(Nat.mul (pr (Nat.add 32 (Nat.mod z 8))) (Nat.mul (pr (Nat.add 64 (Nat.mod (Nat.div z 8) 4))) (Nat.mul (pr (Nat.add 96 (Nat.mod (Nat.div w 4) 4))) (pr (Nat.add 384 (Nat.div w 16))))),
  Nat.land (half 4 (Nat.mod (Nat.div z 32) 2)) (Nat.land (half 5 (Nat.mod w 2)) (half 6 (Nat.mod (Nat.div w 2) 2))))]
theorem up_eq (t u) : (alg (keepT t u)).Up = up := funext₂ fun w z => by
  have e : ∀ j < 7, ∀ b, (alg (keepT t u)).e1 (7 + j) b = [(1, half j (b % 2))] := fun j l b => by
    rw [Alg.e1]; obtain h | h := Nat.mod_two_eq_zero_or_one b <;> rw [h] <;> interval_cases j <;> rfl
  rw [Alg.Up, e 4 (by decide), e 5 (by decide), e 6 (by decide)]
  show _ = [(_, Nat.land (half 4 (z / 32 % 2)) (Nat.land (half 5 (w % 2)) (half 6 (w / 2 % 2))))]
  obtain a | a := Nat.mod_two_eq_zero_or_one (z / 32) <;> obtain b | b := Nat.mod_two_eq_zero_or_one w <;> obtain c | c := Nat.mod_two_eq_zero_or_one (w / 2) <;> rw [a, b, c] <;>
    exact congrArg (fun n => [(n, _)]) (by simp only [Nat.mul_eq, Nat.pow_eq, pow_one, one_mul]; rfl)
/-- mrg on x :: t and y :: u, with the monomials p of x and q of y at hand -/
noncomputable def go (f : ℕ) : ℕ × ℕ → ℕ → B → ℕ × ℕ → ℕ → B → B := Nat.rec (fun x _ t y _ u => x :: app t (y :: u)) (fun _ m x p t y q u =>
  Bool.rec (Bool.rec (y :: List.rec (x :: t) (fun z r _ => m x p t z z.1 r) u) (x :: List.rec (y :: u) (fun z r _ => m z z.1 r y q u) t) (Nat.ble p q))
    (Bool.rec (List.rec ((p, Nat.xor x.2 y.2) :: t) (fun z r _ => m (p, Nat.xor x.2 y.2) p t z z.1 r) u) (List.rec u (fun z r _ => List.rec t (fun z' r' _ => m z z.1 r z' z'.1 r') u) t) (Nat.beq x.2 y.2)) (Nat.beq p q)) f
noncomputable def merge (f : ℕ) (a b : B) : B := List.rec b (fun x t _ => List.rec a (fun y u _ => go f x x.1 t y y.1 u) b) a
theorem merge_eq : ∀ f a b, mrg f a b = merge f a b
  | 0, [], _ => rfl
  | 0, x :: t, [] => congrArg (x :: ·) (by induction t with | nil => rfl | cons y t ih => exact congrArg (y :: ·) ih)
  | 0, _ :: _, _ :: _ | _ + 1, [], _ | _ + 1, _ :: _, [] => rfl
  | f + 1, x :: t, y :: u => by
    show cond _ (cond _ (mrg f _ _) (mrg f _ _)) (cond _ (_ :: mrg f _ _) (_ :: mrg f _ _)) = _
    simp only [merge_eq f, cond_eq]; rfl
noncomputable def pass (l : List B) : List B := (List.rec (motive := fun _ => Option B → List B) (fun o => o.toList) (fun a _ r o => Option.rec (r (some a)) (fun b => merge 1000000 b a :: r none) o) l) none
noncomputable def zero (l : B) : Bool := (Nat.rec (motive := fun _ => List B) (l.map fun x => [x]) (fun _ r => pass r) 20).all List.isEmpty
theorem zero_eq : zeroB = zero := by
  have : WeightIdentity.pass = pass := by unfold WeightIdentity.pass pass; rw [show mrg 1000000 = merge 1000000 from funext₂ (merge_eq _)]
  unfold zeroB zero; rw [this]
noncomputable def test (t u : ℕ) : Bool := let A := alg (keepT t u); zero (A.add (A.OP (srtK cmpL) A.look S0) (SP A up))
theorem slice {t u} (h : test t u = true) : Slice t u := by rwa [Slice, zero_eq, alg_eq, Alg.G, SP_eq, up_eq]
end CompiledCircuits.WeightIdentity.SliceEval
