import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesEcho
import MoulinMajority.Proof.LinkNameBase
/-! # Two programs on drawn tables, compared step by step under an order on their chances -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Linking.Name (rest)
open scoped ENNReal
variable {Q Z Z' Y α β γ σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {U : Y → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {o : ℝ≥0∞ → ℝ≥0∞ → Prop} {Φ : Tab V → Tab V' → Prop} {T : Tab V} {T' : Tab V'}

/-- The relation passes to means. -/
def Mean (o : ℝ≥0∞ → ℝ≥0∞ → Prop) : Prop :=
  ∀ (β : Type) (q : PMF β) (F F' : β → ℝ≥0∞), (∀ b ∈ q.support, o (F b) (F' b)) → o (avg q F) (avg q F')
theorem mean_le (d : ℝ≥0∞) : Mean fun x y => x ≤ y + d := fun _ q _ F' h => (avg_le_avg h).trans_eq (avg_plus q F' d)
theorem mean_ge : Mean fun x y => y ≤ x := fun _ _ _ _ h => avg_le_avg h
theorem Mean.left (m : Mean o) (q : PMF β) {F : β → ℝ≥0∞} {y} (h : ∀ b, o (F b) y) : o (avg q F) y := by
  have := m _ q F (fun _ => y) fun b _ => h b; rwa [avg_const] at this
theorem Mean.right (m : Mean o) (q : PMF β) {F : β → ℝ≥0∞} {x} (h : ∀ b, o x (F b)) : o x (avg q F) := by
  have := m _ q (fun _ => x) F fun b _ => h b; rwa [avg_const] at this
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases u : p
  exacts [by rw [ind_pos u, ind_pos (h u)], (ind_neg u).trans_le zero_le]
/-- Bad draws are paid for by their mass. -/
theorem avg_bad (q : PMF β) {F F' : β → ℝ≥0∞} (bad : β → Prop) {d e : ℝ≥0∞} (one : ∀ y, F y ≤ 1) (h : ∀ y, ¬ bad y → F y ≤ F' y + d)
    (mass : avg q (fun y => ind (bad y)) ≤ e) : avg q F ≤ avg q F' + d + e := by
  refine le_trans (avg_le_avg fun y _ => ?_) ((avg_sum q (fun y => F' y + d) _).trans_le (add_le_add (avg_plus ..).le mass))
  by_cases b : bad y
  · rw [ind_pos b]; exact (one y).trans le_add_self
  · rw [ind_neg b, add_zero]; exact h y b
theorem avg_mem (q : PMF β) (f : α → β → Prop) {e : ℝ≥0∞} (l : List α) (h : ∀ a ∈ l, avg q (fun y => ind (f a y)) ≤ e) :
    avg q (fun y => ind (∃ a ∈ l, f a y)) ≤ l.length * e := by
  induction l with
  | nil => simp [avg, ind]
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_succ, add_one_mul]
    refine le_trans (avg_le_avg fun y _ => ?_) ((avg_sum q _ _).trans_le (add_le_add (ih fun b m => h b (.tail _ m)) (h a (.head _))))
    by_cases u : f a y
    · rw [ind_pos u, ind_pos ⟨a, .head _, u⟩]; exact le_add_self
    · rw [ind_neg u, add_zero]; exact ind_mono (by simp [u])
set_option exponentiation.threshold 600 in
theorem dig_one (k : Dig) : avg (unif Dig) (fun y => ind (y = k)) = .ofReal (1 / 2 ^ 512) := by
  simp only [avg, unif, PMF.uniformOfFintype_apply, ind, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single k fun b u => if_neg u, if_pos rfl]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
  norm_num
set_option exponentiation.threshold 600 in
theorem dig_mem (l : List Dig) : avg (unif Dig) (fun y => ind (y ∈ l)) ≤ l.length * .ofReal (1 / 2 ^ 512) :=
  (avg_le_avg fun y _ => ind_mono fun m => ⟨y, m, rfl⟩).trans (avg_mem _ (fun a y => y = a) l fun a _ => (dig_one a).le)
/-- A call on each side, of two cells that hold the same. -/
theorem ask_two (m : Mean o) {z : Z} {z' : Z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : (T z).map c = T' z')
    {k : V z → Prog Z V Bool} {k' : V' z' → Prog Z' V' Bool} (old : ∀ v, T z = some v → o (lazy ν (k v) T true) (lazy ν' (k' (c v)) T' true))
    (new : T z = none → ∀ v, o (lazy ν (k v) (put T z v) true) (lazy ν' (k' (c v)) (put T' z' (c v)) true)) :
    o (lazy ν (.ask z k) T true) (lazy ν' (.ask z' k') T' true) := by
  rcases u : T z with _ | v <;> rw [u] at same
  · rw [lazy_new k u, lazy_new k' same.symm, ← law, avg_map]; exact m _ _ _ _ fun v _ => new u v
  · rw [lazy_ask_some k u, lazy_ask_some k' same.symm]; exact old v u
variable (ν ν' o Φ) in
/-- From tables in Φ the two programs give one answer and tables in Φ. -/
def Tie (p : Prog Z V α) (p' : Prog Z' V' α) : Prop := ∀ (K : α → Prog Z V Bool) (K' : α → Prog Z' V' Bool),
  (∀ a T T', Φ T T' → o (lazy ν (K a) T true) (lazy ν' (K' a) T' true)) → ∀ T T', Φ T T' → o (lazy ν (p >>= K) T true) (lazy ν' (p' >>= K') T' true)
theorem Tie.pure (a : α) : Tie ν ν' o Φ (pure a) (pure a) := fun _ _ h => h a
theorem Tie.bind {p : Prog Z V α} {p' : Prog Z' V' α} {f : α → Prog Z V β} {f' : α → Prog Z' V' β} (h : Tie ν ν' o Φ p p')
    (h' : ∀ a, Tie ν ν' o Φ (f a) (f' a)) : Tie ν ν' o Φ (p >>= f) (p' >>= f') := fun K K' u T T' w => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h _ _ (fun a => h' a K K' u) T T' w
theorem Tie.map {p : Prog Z V α} {p' : Prog Z' V' α} (f : α → β) (h : Tie ν ν' o Φ p p') : Tie ν ν' o Φ (f <$> p) (f <$> p') := h.bind fun _ => .pure _
theorem Tie.ask (m : Mean o) {z : Z} {z' : Z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : ∀ T T', Φ T T' → (T z).map c = T' z')
    (keep : ∀ T T' v, Φ T T' → T z = none → Φ (put T z v) (put T' z' (c v))) {f : V z → α} {f' : V' z' → α} (e : ∀ v, f' (c v) = f v) :
    Tie ν ν' o Φ (.ask z fun v => .ret (f v)) (.ask z' fun v => .ret (f' v)) := fun K K' u T T' w =>
  ask_two m c law (same T T' w) (k := fun v => K (f v)) (k' := fun v => K' (f' v)) (fun v _ => by rw [e]; exact u _ T T' w)
    fun n v => by rw [e]; exact u _ _ _ (keep T T' v w n)
/-- A cell whose value is known. -/
theorem Tie.left {z : Z} {k : V z → Prog Z V α} {p' : Prog Z' V' α} (h : ∀ T T', Φ T T' → ∃ v, T z = some v ∧ ∀ K K',
    (∀ a T T', Φ T T' → o (lazy ν (K a) T true) (lazy ν' (K' a) T' true)) → o (lazy ν (k v >>= K) T true) (lazy ν' (p' >>= K') T' true)) :
    Tie ν ν' o Φ (.ask z k) p' := fun K K' u T T' w => by
  obtain ⟨v, e, h⟩ := h T T' w
  exact (congrArg (· true) (lazy_ask_some (fun v => k v >>= K) e)).symm ▸ h K K' u
/-- One program under two routes for its calls. -/
theorem tie_via (m : Mean o) {P : Y → Prop} {L : α → Prop} {r : (y : Y) → Prog Z V (U y)} {r' : (y : Y) → Prog Z' V' (U y)}
    (h : ∀ y, P y → Tie ν ν' o Φ (r y) (r' y)) {p : Prog Y U α} (only : Only P p) (ends : Leaves L p) {K : α → Prog Z V Bool} {K' : α → Prog Z' V' Bool}
    (u : ∀ a T T', L a → Φ T T' → o (lazy ν (K a) T true) (lazy ν' (K' a) T' true)) :
    ∀ T T', Φ T T' → o (lazy ν (p.via r >>= K) T true) (lazy ν' (p.via r' >>= K') T' true) := by
  induction p with
  | ret a => exact fun T T' => u a T T' ends
  | draw q k ih =>
    intro T T' w
    exact (lazy_drawn q _ T).symm ▸ (lazy_drawn q _ T').symm ▸ m _ q _ _ fun b _ => ih b (only b) (ends b) T T' w
  | ask y k ih =>
    intro T T' w
    show o (lazy ν ((r y >>= _) >>= K) T true) (lazy ν' ((r' y >>= _) >>= K') T' true)
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    exact h y only.1 _ _ (fun a => ih a (only.2 a) (ends a)) T T' w
theorem lost_zero {L : α → Prop} {p : Prog Z V α} (ends : Leaves L p) {K : α → Prog Z V Bool} (u : ∀ a T, L a → lazy ν (K a) T true = 0) (T) :
    lazy ν (p >>= K) T true = 0 := by
  rw [lazy_then]
  exact le_antisymm ((avg_le_avg fun r m => (u r.1 r.2 (leaves_of_path ends r m)).le).trans (avg_const ..).le) zero_le
theorem leaves_via {L : α → Prop} {p : Prog Y U α} (ends : Leaves L p) (r : (y : Y) → Prog Z V (U y)) : Leaves L (p.via r) := by
  induction p with
  | ret a => exact ends
  | draw q k ih => exact fun b => ih b (ends b)
  | ask y k ih => exact leaves_bind (p := r y) (leaves_true _) fun a _ => ih a (ends a)
theorem serve_via {Q' : Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {r : (y : Y) → Prog Q R (U y)} {r' : (y : Y) → Prog Q' R' (U y)} {s : σ}
    (h : ∀ y, (r y).serve H s = (·, s) <$> r' y) (p : Prog Y U α) : (p.via r).serve H s = (·, s) <$> p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih =>
    show Prog.serve H (r y >>= _) s = _ <$> (r' y >>= _)
    rw [MoulinMajority.Sessions.serve_bind', h, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
/-- Two hosts around a caller that keeps the rules ok, which read a record c of its calls so far. Both lose from states in Lost and Lost'. -/
theorem along {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l : α → σ → Bool} {l' : α → τ → Bool}
    {Good : Prog Q R α → γ → Prop} {ok : γ → Q → Prop} {next : γ → (x : Q) → R x → γ}
    (draw : ∀ (β : Type) (q : PMF β) k c, Good (.draw q k) c → ∀ b ∈ q.support, Good (k b) c)
    (ask : ∀ x k c, Good (.ask x k) c → ok c x ∧ ∀ r, Good (k r) (next c x r))
    (o : γ → ℝ≥0∞ → ℝ≥0∞ → Prop) (m : ∀ c, Mean (o c)) (Rel : γ → σ → Tab V → τ → Tab V' → Prop) (Lost : σ → Prop) (Lost' : τ → Prop)
    (lost : ∀ x s, Lost s → Leaves (fun r => Lost r.2) (h x s)) (lose : ∀ a s, Lost s → l a s = false)
    (lost' : ∀ x t, Lost' t → Leaves (fun r => Lost' r.2) (h' x t)) (lose' : ∀ a t, Lost' t → l' a t = false)
    (last : ∀ c a s T t T', Rel c s T t T' → o c (indB (l a s)) (indB (l' a t)))
    (step : ∀ c x s T t T' (K : R x × σ → Prog Z V Bool) (K' : R x × τ → Prog Z' V' Bool), ok c x → Rel c s T t T' →
      (∀ r s T t T', Rel (next c x r) s T t T' → o (next c x r) (lazy ν (K (r, s)) T true) (lazy ν' (K' (r, t)) T' true)) →
      (∀ r s T, Lost s → lazy ν (K (r, s)) T true = 0) → (∀ r t T', Lost' t → lazy ν' (K' (r, t)) T' true = 0) →
      o c (lazy ν (h x s >>= K) T true) (lazy ν' (h' x t >>= K') T' true)) (p : Prog Q R α) :
    ∀ c s T t T', Good p c → Rel c s T t T' → o c (rest ν h l p s T) (rest ν' h' l' p t T') := by
  induction p with
  | ret a => intro c s T t T' _ r; rw [Linking.Name.rest_ret, Linking.Name.rest_ret]; exact last c a s T t T' r
  | draw q k ih =>
    intro c s T t T' g r; rw [Linking.Name.rest_draw, Linking.Name.rest_draw]
    exact m c _ q _ _ fun b u => ih b c s T t T' (draw _ q k c g b u) r
  | ask x k ih =>
    intro c s T t T' g r
    obtain ⟨a, b⟩ := ask x k c g
    show o c (lazy ν ((h x s >>= _) >>= _) T true) (lazy ν' ((h' x t >>= _) >>= _) T' true)
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    exact step c x s T t T' _ _ a r (fun y s T t T' u => ih y _ s T t T' (b y) u)
      (fun y s T u => Linking.Name.rest_sure h l Lost false lost lose (k y) s T u) fun y t T' u => Linking.Name.rest_sure h' l' Lost' false lost' lose' (k y) t T' u
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
