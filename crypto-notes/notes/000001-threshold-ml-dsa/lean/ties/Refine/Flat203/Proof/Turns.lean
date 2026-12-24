import Refine.Flat.Proof.Steps
/-! # Calls that return a result with the reader, and loops whose turns are steps -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result ControlFlow Rust

variable {α α' ε τ σ A B β S : Type} {Rep Rep' : τ → σ → Prop → Prop} {m : Prop} {a : Soft σ A} {k : A → Soft σ B} {s : σ}
  {res' : β → core.result.Result α' ε} {rd' : β → τ} {R' : β → α' → B → Prop} {R : α → A → Prop}

theorem Agrees.read {x : Result (core.result.Result α ε × τ)} {K : core.result.Result α ε × τ → Result β}
    (hx : x ⦃ r tr' => Agrees Rep m R r tr' (a s) ⦄)
    (hok : ∀ v tr' y s' m', R v y → Rep tr' s' m' → K (.Ok v, tr') ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄)
    (herr : ∀ e tr', K (.Err e, tr') ⦃ o' => ∃ e', res' o' = .Err e' ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ := by
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ => R) (WP.spec_mono hx fun ⟨_, _⟩ h => h) ?_ ?_
  · rintro ⟨r, t⟩ v y s' m' rfl h1 h2; exact hok v t y s' m' h1 h2
  · rintro ⟨r, t⟩ e rfl; exact herr e t
theorem Returns.draw {x : Result (α × τ)} {K : α × τ → Result β} (hx : x ⦃ v tr' => Returns Rep m R v tr' (a s) ⦄)
    (hok : ∀ v tr' y s' m', R v y → Rep tr' s' m' → K (v, tr') ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ := by
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (WP.spec_mono hx fun ⟨_, _⟩ h => h) ?_
  rintro ⟨v, t⟩ y s' m' h1 h2; exact hok v t y s' m' h1 h2

theorem Agrees.paired {x : Result (core.result.Result α ε × τ)} {o : Option (A × σ × Prop)}
    (h : x ⦃ z => Agrees Rep m R z.1 z.2 o ⦄) : x ⦃ r tr' => Agrees Rep m R r tr' o ⦄ := WP.spec_mono h fun ⟨_, _⟩ h => h

/-- The end of a turn as a result: the next state, or the refusal that ends the loop. -/
def turn (res' : β → core.result.Result α' ε) (st : S) : ControlFlow (Span × S) β → core.result.Result S ε
  | .cont x => .Ok x.2
  | .done o => match res' o with | .Ok _ => .Ok st | .Err e => .Err e
@[inherit_doc turn]
def turnRd (rd : S → τ) (st : S) : ControlFlow (Span × S) β → τ
  | .cont x => rd x.2
  | .done _ => rd st

/-- A loop on lo..n whose turn i agrees with the step prog i. run i is what is left before turn i. -/
theorem agreed_loop (body : Span × S → Result (ControlFlow (Span × S) β)) (lo n : Usize) (hn : lo.val ≤ n.val) (rd : S → τ)
    (prog : ℕ → A → Soft σ A) (run : ℕ → A → Soft σ B) (Q : ℕ → S → A → Prop) (Rp : ℕ → τ → σ → Prop → Prop)
    (hrun : ∀ i, lo.val ≤ i → i < n.val → ∀ y, run i y = prog i y >>= run (i + 1))
    (hs : ∀ (i : Usize) it it' st y s m, lo.val ≤ i.val → i.val < n.val → nextOf it = ok (some i, it') → Q i.val st y →
      Rp i.val (rd st) s m → body (it, st) ⦃ r => Agrees (Rp (i.val + 1)) m (fun x y' => r = cont (it', x) ∧ Q (i.val + 1) x y')
        (turn res' st r) (turnRd rd st r) (prog i.val y s) ⦄)
    (hd : ∀ it it' st y s m, nextOf it = ok (none, it') → Q n.val st y → Rp n.val (rd st) s m →
      body (it, st) ⦃ r => ∃ o, r = done o ∧ Agrees Rep' m (R' o) (res' o) (rd' o) (run n.val y s) ⦄)
    {st : S} {y : A} (h0 : Q lo.val st y) (h1 : Rp lo.val (rd st) s m) :
    loop body (⟨lo, n⟩, st) ⦃ o => Agrees Rep' m (R' o) (res' o) (rd' o) (run lo.val y s) ⦄ := by
  refine span_loop stepsSize body (fun i st' => ∃ y' s' m', Q i st' y' ∧ Rp i (rd st') s' m' ∧ ∀ o,
    Agrees Rep' m' (R' o) (res' o) (rd' o) (run i y' s') → Agrees Rep' m (R' o) (res' o) (rd' o) (run lo.val y s)) _ _ _ _
    ⟨y, s, m, h0, h1, fun _ => id⟩ ?_ ?_
  · rintro i it it' st' hl hi e ⟨y', s', m', q, p, h2⟩
    refine WP.spec_mono (hs i it it' st' y' s' m' hl hi e q p) fun r h => ?_
    cases r with
    | cont x =>
      obtain ⟨y'', s'', m'', e1, ⟨e2, q'⟩, p'⟩ := Agrees.ok.1 h
      exact .inl ⟨x.2, e2, y'', s'', _, q', p', fun o h => h2 o (by rw [hrun _ hl hi]; exact Agrees.after e1 h)⟩
    | done o =>
      cases e2 : res' o with
      | Ok v =>
        simp only [turn, e2] at h
        obtain ⟨_, _, _, -, ⟨e3, -⟩, -⟩ := Agrees.ok.1 h
        cases e3
      | Err err =>
        simp only [turn, e2] at h
        exact .inr ⟨o, rfl, h2 o (by rw [hrun _ hl hi, e2]; exact Agrees.err.2 (Soft.bind_none (Agrees.err.1 h) _))⟩
  · rintro it it' st' e ⟨y', s', m', q, p, h2⟩
    rw [max_eq_right hn] at q p h2
    refine WP.spec_mono (hd it it' st' y' s' m' e q p) ?_
    rintro r ⟨o, rfl, h⟩
    exact ⟨o, rfl, h2 o h⟩

/-- What is left of many a n once the first i values are there. -/
def manyFrom [Zero A] (a : Soft σ A) : ℕ → ℕ → (ℕ → A) → Soft σ (ℕ → A)
  | _, 0, p => pure p
  | i, d + 1, p => a >>= fun x => manyFrom a (i + 1) d (Function.update p i x)
theorem manyFrom_succ [Zero A] (a : Soft σ A) : ∀ d i p, manyFrom a i (d + 1) p =
    manyFrom a i d p >>= fun q => a >>= fun x => pure (Function.update q (i + d) x)
  | 0, i, p => by simp [manyFrom]
  | d + 1, i, p => by
    rw [manyFrom]
    conv => rhs; rw [manyFrom, bind_assoc]
    refine congrArg _ (funext fun x => ?_)
    rw [manyFrom_succ a d, show i + 1 + d = i + (d + 1) by omega]
theorem many_eq [Zero A] (a : Soft σ A) : ∀ n, many a n = manyFrom a 0 n 0
  | 0 => rfl
  | n + 1 => by rw [manyFrom_succ, ← many_eq a n, Nat.zero_add]; rfl
theorem manyFrom_step [Zero A] (a : Soft σ A) {i n : ℕ} (h : i < n) (p) : manyFrom a i (n - i) p =
    (a >>= fun x => pure (Function.update p i x)) >>= manyFrom a (i + 1) (n - (i + 1)) := by
  rw [show n - i = n - (i + 1) + 1 by omega, manyFrom, bind_assoc]
  simp only [pure_bind]

end Refine.Flat
