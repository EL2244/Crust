import Common.Hops.ExpandA
/-! # A game of the shape `Slots`, which is won on streams

The adversary must return the matrix of the seed 0. It wins the game on streams by 30 calls of SHAKE128. As a control, a
layer that hands out fresh streams in place of `fill` fails the claim `Lifts`. -/
noncomputable section
namespace Common.ExpandA.Witness
open Classical Function Hop
/-- The game forwards calls for matrices, and compares the adversary's output with the matrix of the seed 0. -/
def guess : Game Unit (fun _ : Rho => Mat) Mat :=
  .on (V := fun _ : Rho => Mat) (fun _ => unif Mat) (pure ((), ())) (fun rho s => .ask rho fun A => .ret (A, s))
    fun a _ => .ask 0 fun A => .ret (decide (a = A))
/-- The adversary has no call but SHAKE128. -/
abbrev shut : Rho → Prop := fun _ => False
theorem slots : Slots guess (fun _ => true) shut (expandA shake) id (fun _ A => A) (fun rho => .ask (.inl rho) .ret) 1 := by
  refine ⟨fun _ => inferInstanceAs (Countable Mat), ⟨()⟩, fun _ => (bind_pure _).symm, fun β p => ?_, fun _ _ => ⟨id, rfl, fun _ => rfl⟩,
    fun _ _ h => h.elim, trivial, fun _ _ h => (h rfl).elim, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact tables.1 _ _ β (fun _ : Rho => Mat) (Apart fun _ : Rho => Mat) (fun _ => unif Mat) _ Sum.inl (fun _ => id) p
    Sum.inl_injective fun _ => PMF.map_id _
theorem first_won : guess.chance (fun _ => call 0) = 1 := by
  refine (chance_on ..).trans ?_
  show (lazy (V := fun _ : Rho => Mat) _ (.ask 0 fun A => .ask 0 fun A' => .ret (decide (A = A'))) _ true).toReal = 1
  rw [lazy_ask_none _ rfl]
  refine (congrArg (fun μ : PMF Bool => (μ true).toReal)
    ((congrArg (PMF.bind _) (funext fun A => ?_)).trans (PMF.bind_const _ (PMF.pure true)))).trans (by simp)
  rw [lazy_ask_some (v := A) _ (by simp), decide_eq_true rfl]; rfl
/-- The game on streams, which meets the premise `Slots` by `slots`, is won with a probability above zero. -/
theorem won : ∃ A, (∀ i, Law.Calls (Ask.isOra fun _ => true) (A i) 30) ∧ Sends (Ask.isOra fun _ => true) A 0 ∧
    0 < (widen guess shut (expandA shake)).chance A := by
  refine ⟨fun _ => Prog.via (fun rho => expandA (fun p => .ask (.x p) .ret) rho) (call 0), fun _ => ?_, fun _ => ?_,
    carries _ _ _ _ _ _ _ _ _ _ _ _ slots _ (fun c => .inr ⟨c, rfl⟩) (fun rho back _ _ h => ?_) _ (first_won ▸ one_pos)⟩
  · rw [Common.via_call]
    exact calls_each (n := 5) fun _ => calls_each (n := 1) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
  · rw [Common.via_call]
    exact calls_each (n := 0) fun _ => calls_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · obtain rfl : back = id := funext h
    exact (id_map _).symm

/-- The adversary that computes the matrix of the seed 0. -/
def reader (_ : Unit) : Prog (Ask shut) (Ask.Reply fun _ : Rho => Mat) Mat := expandA (fun p => .ask (.x p) .ret) 0
/-- The layer `narrow` without `fill`: its streams have no tie to the matrices below. -/
def careless : Layer Unit (Ask.Reply (fun _ : Rho => Mat) (ok := shut)) Mat Unit (fun _ : Rho => Mat) Mat :=
  { narrow Unit (fun _ : Rho => Mat) Mat shut id (fun _ A => A) with
    host := fun | .x p, s => .ask (.inr p) fun u => .ret (u.1, s) | .send _ h, _ => h.elim }
theorem serve_expand {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {s : σ}
    {rd : Spot → Prog Q R Stream} {rd' : Spot → Prog Z V Stream} (e : ∀ p, (rd p).serve h s = (·, s) <$> rd' p) (rho : Rho) :
    (expandA rd rho).serve h s = (·, s) <$> expandA rd' rho :=
  Swap.serve_each fun _ => Swap.serve_each fun _ => by rw [serve_map, e, Functor.map_map, Functor.map_map]
theorem noDraw_expand : NoDraw (expandA (shake (V := fun _ : Rho => Mat)) 0) :=
  noDraw_each fun _ => noDraw_each fun _ => noDraw_map _ (noDraw_call _)
theorem calls_expand : Law.Calls Sum.isRight (expandA (fun p => .ask (.inl p) fun u => .ret u.1) 0 :
    Prog (Spot ⊕ Rho) (Two (fun _ => Full) fun _ => Mat) Mat) 0 :=
  calls_each (n := 0) fun _ => calls_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem wide_eq (E : Rho → Prog (Spot ⊕ Rho) (With fun _ : Rho => Mat) Mat) (A : Prog (Ask shut) (Ask.Reply fun _ : Rho => Mat) Mat)
    (h : A.serve (fun x s => raise ((widen guess shut E).host x s)) () = (·, ()) <$> E 0) :
    (widen guess shut E).chance (fun _ => A) = (lazy (laws (fun _ => unif Stream) fun _ => unif Mat)
      (E 0 >>= fun a => E 0 >>= fun M => .ret (decide (a = M))) (fun _ => none) true).toReal := by
  let rest (r : Mat × Unit) := raise (lower (E 0 >>= fun M => .ret (decide (r.1 = M))))
  refine (chance_eq ..).trans (congrArg (fun x => (lazy _ x _ true).toReal)
    ((congrArg (· >>= rest) h).trans ((bind_map_left ..).trans ?_)))
  simp only [raise_lower]
theorem twice {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V Mat) (n : NoDraw p) :
    (lazy ν (p >>= fun a => p >>= fun M => .ret (decide (a = M))) (fun _ => none) true).toReal = 1 := by
  have := lazy_le ν (pure true) (p >>= fun a => p >>= fun M => .ret (decide (a = M))) (pure false) 1 0 fun g => by
    have e : NoDraw (p >>= fun a => p >>= fun M => .ret (decide (a = M))) := noDraw_bind n fun _ => noDraw_bind n fun _ => trivial
    rw [fixed_eval g e, fixed_pure, fixed_pure]; simp
  rw [le_antisymm (PMF.coe_le_one ..) (by simpa [lazy_pure] using this)]; rfl
theorem wide_one (E : Rho → Prog (Spot ⊕ Rho) (With fun _ : Rho => Mat) Mat) (A : Prog (Ask shut) (Ask.Reply fun _ : Rho => Mat) Mat)
    (h : A.serve (fun x s => raise ((widen guess shut E).host x s)) () = (·, ()) <$> E 0) (n : NoDraw (E 0)) :
    (widen guess shut E).chance (fun _ => A) = 1 :=
  have : ∀ z : Spot ⊕ Rho, Countable (With (fun _ : Rho => Mat) z) :=
    fun | .inl _ => inferInstanceAs (Countable Stream) | .inr _ => inferInstanceAs (Countable Mat)
  (wide_eq E A h).trans (twice _ _ n)
theorem reader_wins : (widen guess shut (expandA shake)).chance reader = 1 :=
  wide_one (expandA shake) (reader ())
    (serve_expand (R := Ask.Reply (ok := shut) fun _ : Rho => Mat) (rd := fun p => .ask (.x p) .ret) (rd' := shake) (fun _ => rfl) 0) noDraw_expand
theorem late {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Z ⊕ Rho) (Two V fun _ => Mat) Mat)
    (h : Law.Calls Sum.isRight p 0) (T : Tab (Two V fun _ => Mat)) (e : T (.inr 0) = none) :
    lazy (laws ν fun _ => unif Mat) (p >>= fun a => .ask (.inr 0) fun A => .ret (decide (a = A))) T true ≤ 2⁻¹ := by
  induction p generalizing T with
  | ret a =>
    show lazy _ (.ask (.inr 0) fun A => .ret (decide (a = A))) T true ≤ _
    rw [lazy_ask_none _ e]
    change ((unif Mat).map fun A => decide (a = A)) true ≤ _
    rw [PMF.map_apply, tsum_eq_single a fun b hb => by simp [hb.symm], if_pos (by simp), PMF.uniformOfFintype_apply]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast Fintype.one_lt_card)
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b hb => ih b (h b hb) T e).trans (avg_const ..).le)
  | ask z k ih =>
    obtain ⟨z, rfl⟩ : ∃ y, z = .inl y := by
      cases z with
      | inl y => exact ⟨y, rfl⟩
      | inr y => exact absurd h.1 (by simp)
    show lazy _ (.ask (.inl z) fun r => k r >>= _) T true ≤ _
    cases c : T (.inl z) with
    | some v => rw [lazy_ask_some _ c]; exact ih v (h.2 v) T e
    | none =>
      rw [lazy_ask_none _ c]
      exact (bind_true ..).trans_le ((avg_le_avg fun v _ => ih v (h.2 v) _ (by simpa using e)).trans (avg_const ..).le)
theorem careless_le (A : Prog (Ask shut) (Ask.Reply fun _ : Rho => Mat) Mat) (p : Prog (Spot ⊕ Rho) (Two (fun _ => Full) fun _ => Mat) Mat)
    (h : A.serve (Law.nest careless.host (under careless.V fun rho (s : Unit) =>
      (.ask rho fun A => .ret (A, s) : Prog Rho (fun _ => Mat) _))) ((), ()) = (·, ((), ())) <$> p)
    (n : Law.Calls Sum.isRight p 0) : guess.chance (careless.run fun _ => A) ≤ 1 / 2 := by
  rw [guess, comp_on, chance_on]
  refine le_trans (ENNReal.toReal_mono (by simp) (le_of_eq_of_le ?_
    (late (V := fun _ : Spot => Full) careless.ν p n (fun _ => none) rfl))) (by simp)
  let rest (r : Mat × Unit × Unit) : Prog (Spot ⊕ Rho) (Two (fun _ => Full) fun _ => Mat) Bool :=
    .ask (.inr 0) fun A => .ret (decide (r.1 = A))
  exact congrArg (fun x => lazy _ x _ true) ((congrArg (· >>= rest) h).trans (bind_map_left ..))
theorem careless_loses : guess.chance (careless.run reader) ≤ 1 / 2 := careless_le (reader ()) _
  (serve_expand (R := Ask.Reply (ok := shut) fun _ : Rho => Mat) (rd := fun p => .ask (.x p) .ret)
    (rd' := fun p => .ask (.inl p) fun u => .ret u.1) (fun _ => rfl) 0) calls_expand
/-- Control: with fresh streams in place of `fill`, the bound of `Lifts` fails. -/
theorem fillNeeded : ¬ (widen guess shut (expandA shake)).chance reader ≤
    plusShort (Gains.counted 30) (30 * (1 * (0 + 2))) (guess.chance (careless.run reader)) := by
  rw [reader_wins, price.1 _ _ _ (chance_nonneg ..), not_le]
  have p : (2 : ℝ) ^ 8 ≤ 2 ^ 1400 := pow_le_pow_right₀ one_le_two (by omega)
  generalize (2 : ℝ) ^ 1400 = y at p
  have : ((30 : ℕ) + (30 * (1 * (0 + 2)) : ℕ) : ℝ) / y < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; push_cast; linarith
  linarith [careless_loses]
end Common.ExpandA.Witness
