import Common.Hops.Proof.LawVal
import Common.Tools.Prog
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Guess
open Classical Function Common
open scoped ENNReal
variable {I Q α β Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem avg_plus (p : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun a => F a + c) = avg p F + c := by
  unfold avg; simp only [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem lazy_then (p : Prog Z V α) (W : α → Prog Z V Bool) (T : Tab V) :
    lazy ν (p >>= W) T true = avg (lazyT ν p T) fun r => lazy ν (W r.1) r.2 true := by rw [lazy_bind, bind_true]
theorem lazy_drawn (p : PMF β) (k : β → Prog Z V Bool) (T : Tab V) :
    lazy ν (.draw p k) T true = avg p fun b => lazy ν (k b) T true := bind_true _ _
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem fill_true (p : Prog Z V Bool) {T : Tab V} {z : Z} (h : T z = none) :
    avg (ν z) (fun v => lazy ν p (put T z v) true) = lazy ν p T true := by rw [← fill p h, bind_true]; rfl
theorem lazy_new {z : Z} (k : V z → Prog Z V Bool) {T : Tab V} (h : T z = none) :
    lazy ν (.ask z k) T true = avg (ν z) fun v => lazy ν (k v) (put T z v) true := by rw [lazy_ask_none k h, bind_true]; rfl
theorem avg_sum (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem then_assoc {γ : Type} (p : Prog Z V α) (f : α → Prog Z V β) (g : β → Prog Z V γ) :
    p >>= f >>= g = p >>= fun a => f a >>= g := Law.bind_assoc ..
variable {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {o : Q → Bool} {ε : ℝ≥0∞}
def Priced (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (h' : (x : Q) → τ → Prog Z' V' (R x × τ)) (Rel : σ → Tab V → τ → Tab V' → Prop) (o : Q → Bool) (ε : ℝ≥0∞) : Prop :=
  ∀ x s T t T' (W : R x × σ → Prog Z V Bool) (W' : R x × τ → Prog Z' V' Bool) (d : ℝ≥0∞), Rel s T t T' →
    (∀ r s T t T', Rel s T t T' → lazy ν (W (r, s)) T true ≤ lazy ν' (W' (r, t)) T' true + d) →
    lazy ν (h x s >>= W) T true ≤ lazy ν' (h' x t >>= W') T' true + (d + (o x).toNat * ε)
theorem counted {Rel : σ → Tab V → τ → Tab V' → Prop} (step : Priced ν ν' h h' Rel o ε) {l : α → σ → Bool} {l' : α → τ → Bool}
    (last : ∀ a s T t T', Rel s T t T' → l a s = l' a t) (p : Prog Q R α) : ∀ (n : ℕ) s T t T', Law.Calls o p n → Rel s T t T' →
    lazy ν (p.serve h s >>= fun r => pure (l r.1 r.2)) T true ≤ lazy ν' (p.serve h' t >>= fun r => pure (l' r.1 r.2)) T' true + n * ε := by
  induction p with
  | ret a =>
    intro n s T t T' _ r
    exact le_add_right (le_of_eq (congrArg (fun b => (PMF.pure b : PMF Bool) true) (last a s T t T' r)))
  | draw q k ih =>
    intro n s T t T' c r
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b hb => ih b n s T t T' (c b hb) r
  | ask x k ih =>
    intro n s T t T' c r
    have e : (n : ℝ≥0∞) * ε = (n - (o x).toNat : ℕ) * ε + (o x).toNat * ε := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel c.1]
    refine (congrArg (fun u => lazy ν u T true) (Law.bind_assoc (h x s) _ _)).trans_le (le_trans ?_
      (add_le_add (congrArg (fun u => lazy ν' u T' true) (Law.bind_assoc (h' x t) _ _)).ge e.ge))
    exact step x s T t T' _ _ _ r fun y s T t T' r => ih y _ s T t T' (c.2 y) r
theorem counted_chance {Rel : σ → Tab V → τ → Tab V' → Prop} {ε : ℝ} (e0 : 0 ≤ ε) (step : Priced ν ν' h h' Rel o (.ofReal ε))
    {l : α → σ → Bool} {l' : α → τ → Bool} (last : ∀ a s T t T', Rel s T t T' → l a s = l' a t) (q : PMF β) (i : β → I) (f : β → σ)
    (f' : β → τ) (first : ∀ b, Rel (f b) (fun _ => none) (f' b) fun _ => none) (A : I → Prog Q R α) (n : ℕ) (c : ∀ i, Law.Calls o (A i) n) :
    (Game.on ν (.draw q fun b => .ret (i b, f b)) h fun a s => pure (l a s)).chance A ≤
      (Game.on ν' (.draw q fun b => .ret (i b, f' b)) h' fun a s => pure (l' a s)).chance A + n * ε := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (lazy_drawn q _ _).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ _).ge le_rfl))
  rw [← avg_plus]; exact avg_le_avg fun b _ => counted step last (A (i b)) n _ _ _ _ (c _) (first b)

def Only (P : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask z k => P z ∧ ∀ v, Only P (k v)
variable {P : Z → Prop}
theorem Only.bind {p : Prog Z V α} {f : α → Prog Z V β} (a : Only P p) (b : ∀ x, Only P (f x)) : Only P (p >>= f) := by
  show Only P (p.bind f)
  induction p with
  | ret x => exact b x
  | draw q k ih => exact fun y => ih y (a y)
  | ask z k ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem Only.map {p : Prog Z V α} (f : α → β) (a : Only P p) : Only P (f <$> p) := a.bind fun _ => trivial
theorem Only.each {n : ℕ} {f : Fin n → Prog Z V α} (a : ∀ i, Only P (f i)) : Only P (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => trivial
theorem Only.via {P' : Z' → Prop} {p : Prog Z V α} {r : (z : Z) → Prog Z' V' (V z)} (a : Only P p) (b : ∀ z, P z → Only P' (r z)) :
    Only P' (p.via r) := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact fun y => ih y (a y)
  | ask z k ih => exact Only.bind (p := r z) (b z a.1) fun v => ih v (a.2 v)
theorem Only.table {p : Prog Z V α} (a : Only P p) {T : Tab V} : ∀ r ∈ (lazyT ν p T).support, ∀ z, r.2 z ≠ none → T z ≠ none ∨ P z := by
  induction p generalizing T with
  | ret x => intro r m z u; rw [lazyT_ret, PMF.mem_support_pure_iff] at m; subst m; exact .inl u
  | draw q k ih =>
    intro r m; rw [lazyT_draw, PMF.mem_support_bind_iff] at m
    obtain ⟨b, -, m⟩ := m; exact ih b (a b) r m
  | ask z k ih =>
    intro r m y u
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at m; exact ih v (a.2 v) r m y u
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at m
      obtain ⟨v, -, m⟩ := m
      refine (ih v (a.2 v) r m y u).elim (fun w => ?_) .inr
      by_cases c : y = z
      · exact .inr (c ▸ a.1)
      · rw [update_of_ne c] at w; exact .inl w
end MoulinMajority.Linking.Guess
