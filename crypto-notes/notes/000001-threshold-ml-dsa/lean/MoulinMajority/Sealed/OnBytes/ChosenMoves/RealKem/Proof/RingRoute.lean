import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingBase
/-! # The calls of the solver as cells of the wide table, and a count with a budget -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}

section
variable {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
theorem lazy_le_one (p : Prog Z V Bool) (T) : lazy ν p T true ≤ 1 := PMF.coe_le_one _ _
theorem counted_budget {o no : Q → Bool} {ε : ℝ≥0∞} {Rel : ℕ → σ → Tab V → τ → Tab V → Prop}
    (step : ∀ x n s T t T' (W : R x × σ → Prog Z V Bool) (W' : R x × τ → Prog Z V Bool) (d : ℝ≥0∞), ¬ no x → Rel (n + (o x).toNat) s T t T' →
      (∀ r s T t T', Rel n s T t T' → lazy ν (W (r, s)) T true ≤ lazy ν (W' (r, t)) T' true + d) →
      lazy ν (h x s >>= W) T true ≤ lazy ν (h' x t >>= W') T' true + (d + (o x).toNat * ε))
    {l : α → σ → Bool} {l' : α → τ → Bool} (last : ∀ n a s T t T', Rel n s T t T' → l a s = l' a t) (p : Prog Q R α) :
    ∀ (n : ℕ) s T t T', Law.Calls o p n → Law.Calls no p 0 → Rel n s T t T' →
    lazy ν (p.serve h s >>= fun r => pure (l r.1 r.2)) T true ≤ lazy ν (p.serve h' t >>= fun r => pure (l' r.1 r.2)) T' true + n * ε := by
  induction p with
  | ret a =>
    intro n s T t T' _ _ r
    exact le_add_right (le_of_eq (congrArg (fun b => (PMF.pure b : PMF Bool) true) (last n a s T t T' r)))
  | draw q k ih =>
    intro n s T t T' c c' r
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b hb => ih b n s T t T' (c b hb) (c' b hb) r
  | ask x k ih =>
    intro n s T t T' c c' r
    have e : (n : ℝ≥0∞) * ε = (n - (o x).toNat : ℕ) * ε + (o x).toNat * ε := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel c.1]
    have nb : ¬ no x := fun u => by have := c'.1; rw [u] at this; exact absurd this (by decide)
    refine (congrArg (fun u => lazy ν u T true) (Law.bind_assoc (h x s) _ _)).trans_le (le_trans ?_
      (add_le_add (congrArg (fun u => lazy ν u T' true) (Law.bind_assoc (h' x t) _ _)).ge e.ge))
    exact step x _ s T t T' _ _ _ nb (by rwa [Nat.sub_add_cancel c.1]) fun y s T t T' r => ih y _ s T t T' (c.2 y) (by simpa using c'.2 y) r
/-- Both hosts run one program on points where the tables agree. -/
theorem same_step {γ : Type} {P : Z → Prop} {I : Tab V → Tab V → Prop} (agree : ∀ T T' z, P z → I T T' → T z = T' z)
    (keep : ∀ T T' z v, P z → I T T' → I (put T z v) (put T' z v)) {q : Prog Z V γ} (a : Only P q) {s : σ} {t : τ}
    {W : γ × σ → Prog Z V Bool} {W' : γ × τ → Prog Z V Bool} {d} (u : ∀ r T T', I T T' → lazy ν (W (r, s)) T true ≤ lazy ν (W' (r, t)) T' true + d)
    {T T'} (i : I T T') : lazy ν (((·, s) <$> q) >>= W) T true ≤ lazy ν (((·, t) <$> q) >>= W') T' true + (d + (0 : ℕ) * 0) := by
  rw [bind_map_left, bind_map_left, mul_zero, add_zero]
  exact Halves.both_two agree keep a u T T' i
end

variable (cut : Bool) (sec : Party G → Ct → Short)
/-- With cut, a call under the secret of its ciphertext lies in the cell of the half. -/
def place : RingAt G → WideAt G
  | .inl (.inl (.inl (.inl z))) => .inl (.inr z)
  | .inl (.inl (.inl (.inr x))) => .inl (.inl (.inl (.base x)))
  | .inl (.inl (.inr (.half k a b h))) => if cut ∧ b ∉ G.corrupt ∧ k = sec b (h.from a b) then .inl (.inl (.inr (.half a b h))) else .inl (.inl (.inr (.base (.half k a b h))))
  | .inl (.inl (.inr x)) => .inl (.inl (.inr (.base x)))
  | .inl (.inr (.nonce i u)) => .inl (.inl (.inl (.nonce i u)))
  | .inl (.inr (.seeds i u th)) => .inl (.inl (.inl (.seeds i u th)))
  | .inl (.inr (.key h p)) => .inr (.key h p)
  | .inr e => e.elim
def unplace : WideAt G → Option (RingAt G)
  | .inl (.inr z) => some (.inl (.inl (.inl (.inl z))))
  | .inl (.inl (.inl (.base x))) => some (.inl (.inl (.inl (.inr x))))
  | .inl (.inl (.inr (.half a b h))) => some (.inl (.inl (.inr (.half (sec b (h.from a b)) a b h))))
  | .inl (.inl (.inr (.base x))) => some (.inl (.inl (.inr x)))
  | .inl (.inl (.inl (.nonce i u))) => some (.inl (.inr (.nonce i u)))
  | .inl (.inl (.inl (.seeds i u th))) => some (.inl (.inr (.seeds i u th)))
  | .inr (.key h p) => some (.inl (.inr (.key h p)))
  | _ => none
theorem place_injective : Injective (place cut sec) := by
  have this (z : RingAt G) : unplace sec (place cut sec z) = some z := by
    rcases z with (((z | x) | x) | x) | e
    · rfl
    · rfl
    · cases x with
      | half k a b h => rw [place]; split_ifs with c; exacts [by rw [c.2.2]; rfl, rfl]
      | _ => rfl
    · cases x <;> rfl
    · exact e.elim
  exact fun a b e => Option.some.inj ((this a).symm.trans ((congrArg _ e).trans (this b)))
theorem place_ans (z : RingAt G) : Wide G (place cut sec z) = RingAns G z := by
  rcases z with (((z | x) | x) | x) | e
  · rfl
  · rfl
  · cases x with
    | half k a b h => rw [place]; split_ifs <;> rfl
    | _ => rfl
  · cases x <;> rfl
  · exact e.elim
def route'' (z : RingAt G) : Wides G (RingAns G z) := cast (place_ans cut sec z) <$> call (place cut sec z)
theorem route_half (k a b h) : route'' cut sec (.inl (.inl (.inr (.half k a b h)))) =
    if cut ∧ b ∉ G.corrupt ∧ k = sec b (h.from a b) then atExtra (.half a b h) else atExtra (.base (.half k a b h)) := by
  have (w w' : WideAt G) (e : w = w') (p : Wide G w = Dig) (p' : Wide G w' = Dig) : (cast p <$> call w : Wides G Dig) = cast p' <$> call w' := by subst e; rfl
  split_ifs with c
  · exact this _ (.inl (.inl (.inr (.half a b h)))) (if_pos c) _ rfl
  · exact this _ (.inl (.inl (.inr (.base (.half k a b h))))) (if_neg c) _ rfl
theorem lazy_route [Data] (p : Rings G Bool) : lazy (wideLaw G) (p.via (route'' cut sec)) (fun _ => none) = lazy (ringLaw G) p fun _ => none := by
  refine tools.tables.1 _ _ _ _ _ (ringLaw G) (wideLaw G) (place cut sec) (fun z => cast (place_ans cut sec z)) p (place_injective cut sec) fun z => ?_
  have {A B : Type} (e : A = B) (p : PMF A) (q : PMF B) (u : HEq p q) : p.map (cast e) = q := by subst e; cases u; exact PMF.map_id _
  refine this _ _ _ ?_
  rcases z with (((z | x) | x) | x) | e
  · rfl
  · rfl
  · cases x with
    | half k a b h =>
      rw [place]
      by_cases c : cut = true ∧ b ∉ G.corrupt ∧ k = sec b (h.from a b)
      · rw [if_pos c]; rfl
      · rw [if_neg c]; rfl
    | _ => rfl
  · cases x <;> rfl
  · exact e.elim
variable {K : MoulinMajority.Kem} {a b : Party G → Dig}
/-- The seeds are a and b, and each challenge has the key that decapsulation gives. -/
structure True' (K : MoulinMajority.Kem) (a b : Party G → Dig) (s : Ringed G) : Prop where
  (seed : s.1.seed = b) (ring : s.2.1 = a) (good : ∀ e ∈ s.2.2, e.2.2 = List.ofFn (K.dec (K.gen (a e.1)).2 e.2.1))
theorem True'.secret {s : Ringed G} (h : True' K a b s) (j c) : secretAt K s j c = decaps K (mixed a b j) c := by
  unfold secretAt mixed; split_ifs
  · rw [h.seed]
  · rw [h.ring]
    cases e : s.2.2.find? (fun y => decide (y.1 = j ∧ y.2.1 = List.ofFn c)) with
    | none => exact getD_ofFn _
    | some y =>
      have u := List.find?_some e
      simp only [decide_eq_true_eq] at u
      rw [Option.map_some, Option.getD_some, h.good y (List.mem_of_find?_eq_some e), u.1, u.2]; exact getD_ofFn _
theorem True'.add {s : Ringed G} (h : True' K a b s) (x c) {l} (u : ∀ e ∈ l, e.2.2 = List.ofFn (K.dec (K.gen (a e.1)).2 e.2.1)) : True' K a b (s.sent x c l) :=
  ⟨h.seed, h.ring, fun e m => (List.mem_append.1 m).elim (h.good e) (u e)⟩
theorem good_of (z : Sized K) {d : Dig} {y : Short} (n : ¬ Fails K d y) :
    List.ofFn (K.enc (K.gen d).1 y).2 = List.ofFn (K.dec (K.gen d).2 (K.enc (K.gen d).1 y).1) := by
  rw [Fails, not_not, decaps, z.ofFn] at n; exact congrArg _ n.symm
theorem lookup_sent (s : Ringed G) (x c l y) : (s.sent x c l).1.sent.lookup y = if y = x then some c else s.1.sent.lookup y := by
  show List.lookup y ((x, c) :: s.1.sent) = _
  rw [List.lookup_cons]; split_ifs with e
  · rw [e, beq_self_eq_true]
  · rw [beq_false_of_ne e]
/-- A draw in which the left side may win outright where the coins fail. -/
theorem avg_fail {d : Dig} {F F' : Short → ℝ≥0∞} {e f : ℝ≥0∞} (one : ∀ y, F y ≤ 1) (h : ∀ y, ¬ Fails K d y → F y ≤ F' y + e) (hf : failAt K d ≤ f) :
    avg (unif Short) F ≤ avg (unif Short) F' + (e + (1 : ℕ) * f) := by
  rw [Nat.cast_one, one_mul, ← add_assoc, ← avg_plus]
  refine le_trans ?_ (add_le_add le_rfl hf)
  rw [failAt, ← avg_sum]
  refine avg_le_avg fun y _ => ?_
  by_cases c : Fails K d y
  · rw [decide_eq_true c]; exact (one y).trans le_add_self
  · exact le_add_right (h y c)
theorem real_le {p q : ℝ≥0∞} {m : ℕ} (z : Sized K) (hq : q ≤ 1) (h : p ≤ q + m * avg (unif (Party G → Dig)) (fails K)) : p.toReal ≤ q.toReal + m * G.n * K.fail := by
  have f : 0 ≤ K.fail := ENNReal.toReal_nonneg
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq), mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← avg_fails z]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
