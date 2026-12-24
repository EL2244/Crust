import Graupel.Proof.Delivery.TiePlan
import Graupel.Proof.Top.OutBase
open Common Common.Hop Common.Hop.Moment
/-! # Graupel: the coins of the random functions, drawn before the run

The random functions are read at finitely many points for coins, so all coins may be drawn at the start. A comparison of
two runs then reduces to fixed answers at all other points. -/
noncomputable section
namespace Graupel.Luck.Quiet
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_ask_some lazy_ask_none)
open Graupel.Proof.Text (lazy_of_fixed fixed_sample)
open Common.Hop.Moment (fill_all unif_redraw upd_ne upd_self)
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

/-! ## Programs that call some points alone -/
/-- Every call of the program is at a point that meets K. -/
def Only (K : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only K (k b)
  | .ask z k => K z ∧ ∀ v, Only K (k v)
variable {K : Z → Prop}
theorem Only.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Only K p) (hf : ∀ a, Only K (f a)) : Only K (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem only_call {z : Z} (h : K z) : Only K (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem Only.map {p : Prog Z V α} {f : α → β} (hp : Only K p) : Only K (f <$> p) := hp.bind fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, Only K (f i)) : Only K (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_via {Z' : Type} {V' : Z' → Type} {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, Only K (r z)) (p : Prog Z' V' α) :
    Only K (p.via r) := by
  induction p with
  | ret a => exact trivial
  | draw q k ih => exact ih
  | ask z k ih => exact (hr z).bind ih
theorem Only.fixed {p : Prog Z V α} (hp : Only K p) {g g' : (z : Z) → V z} (h : ∀ z, K z → g z = g' z) :
    _root_.Common.fixed g p = _root_.Common.fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (hp b))
  | ask z k ih => exact (ih _ (hp.2 _)).trans (congrArg (fun v => _root_.Common.fixed g' (k v)) (h z hp.1))
theorem fixed_via {Z' : Type} {V' : Z' → Type} {g : (z : Z') → V' z} {g' : (z : Z) → V z} {r : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z, fixed g (r z) = .pure (g' z)) (p : Prog Z V α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
/-- A comparison with a factor at each fixed table holds for tables that are drawn as they are read. -/
theorem lazy_of_fixed_mul [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} {c : ℝ≥0∞} (hc : c ≤ 1)
    (h : ∀ g, c * fixed g p true ≤ fixed g p' true) : c * lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  let coin : PMF Bool := PMF.ofFintype (fun b => if b then c else 1 - c) (by simp [add_tsub_cancel_of_le hc])
  have e (f : Bool → PMF Bool) (no : f false true = 0) : coin.bind f true = c * f true true := by
    rw [PMF.bind_apply, tsum_bool, no]; simp [coin]
  have := lazy_of_fixed ν (p := .draw coin fun b => if b then p else pure false) (p' := p') fun g =>
    (e (fun b => fixed g (if b then p else pure false)) (PMF.pure_apply_of_ne _ _ (by simp))).trans_le (h g)
  exact (e (fun b => lazy ν (if b then p else pure false) fun _ => none) (PMF.pure_apply_of_ne _ _ (by simp))).symm.trans_le this

/-! ## The table of coins -/
instance : Fintype Use := ⟨{.coinOpener, .wideNoise, .narrowNoise, .wOpener, .valueNoise, .unlock, .lockNoise, .responseNoise},
  fun u => by cases u <;> simp⟩
instance (u : Use) : Fintype u.Coins := by cases u <;> infer_instance
instance (u : Use) : Nonempty u.Coins := by cases u <;> infer_instance
instance : ∀ c : Calls, Countable c.Ans := by rintro (_ | _) <;> infer_instance
/-- A use, a pair of parties that names the key, and the rest of the input. -/
abbrev Spot := Use × (Party × Party) × Party × Seed × Digest × Attempt × Digest
abbrev Coins := (f : Spot) → f.1.Coins
def spot (c : Party × Party) (k : Party) (σ : Seed) (u : Use) (x : Context) : Spot := (u, c, k, σ, x.view, x.attempt, x.ciphertexts)
def point (f : Spot) : Calls := .inl (f.2.1, .coins f.2.2.1 f.2.2.2.1 f.1 ⟨f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2⟩)
/-- The answers g, with the coins of G. -/
def coined (G : Coins) (g : (c : Calls) → c.Ans) : (c : Calls) → c.Ans
  | .inl (c, .coins k σ u x) => G (spot c k σ u x)
  | .inl (c, .pad i j m x) => g (.inl (c, .pad i j m x))
  | .inl (c, .gate i j v k) => g (.inl (c, .gate i j v k))
  | .inr z => g (.inr z)
def pin (G : Coins) : (c : Calls) → Prog Calls Calls.Ans c.Ans
  | .inl (c, .coins k σ u x) => pure (G (spot c k σ u x))
  | .inl (c, .pad i j m x) => call (R := Calls.Ans) (Sum.inl (c, PrfInput.pad i j m x))
  | .inl (c, .gate i j v k) => call (R := Calls.Ans) (Sum.inl (c, PrfInput.gate i j v k))
  | .inr z => call (R := Calls.Ans) (Sum.inr z)
def merged (G : Coins) (T : Tab Calls.Ans) : Tab Calls.Ans
  | .inl (c, .coins k σ u x) => some (G (spot c k σ u x))
  | .inl (c, .pad i j m x) => T (.inl (c, .pad i j m x))
  | .inl (c, .gate i j v k) => T (.inl (c, .gate i j v k))
  | .inr z => T (.inr z)
theorem merged_congr {G : Coins} {T T' : Tab Calls.Ans} {y : Calls} : T y = T' y → merged G T y = merged G T' y := by
  rcases y with ⟨c, _ | _ | _⟩ | y
  exacts [id, id, fun _ => rfl, id]
theorem lazy_merged (G : Coins) (p : Prog Calls Calls.Ans α) (T : Tab Calls.Ans) :
    lazy Tie.laws p (merged G T) = lazy Tie.laws (p.via (pin G)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    have other (same : ∀ T, merged G T z = T z) (hp : pin G z = call z) :
        lazy Tie.laws (.ask z k) (merged G T) = lazy Tie.laws ((Prog.ask z k).via (pin G)) T := by
      show _ = lazy Tie.laws (pin G z >>= fun v => (k v).via (pin G)) T
      rw [hp]
      show _ = lazy Tie.laws (.ask z fun v => (k v).via (pin G)) T
      cases h : T z with
      | some v => rw [lazy_ask_some _ ((same T).trans h), lazy_ask_some _ h, ih]
      | none =>
        rw [lazy_ask_none _ ((same T).trans h), lazy_ask_none _ h]
        refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun y => ?_)) (ih v _))
        by_cases e : y = z
        · subst e; rw [Moment.upd_self, same, Moment.upd_self]
        · rw [Moment.upd_ne e]
          exact merged_congr (Moment.upd_ne e).symm
    rcases z with ⟨c, _ | _ | ⟨j, σ, u, x⟩⟩ | z
    · exact other (fun _ => rfl) rfl
    · exact other (fun _ => rfl) rfl
    · exact (lazy_ask_some k (T := merged G T) rfl).trans (ih _ T)
    · exact other (fun _ => rfl) rfl
theorem lazy_coins (p : Prog Calls Calls.Ans α) : lazy Tie.laws p (fun _ => none) =
    lazy Tie.laws (.draw (unif Coins) fun G => p.via (pin G)) fun _ => none := by
  refine (@fill_all Calls Spot α Calls.Ans Tie.laws point (fun _ => none) _ (inferInstanceAs (Fintype Coins))
    (inferInstanceAs (Nonempty Coins)) (fun f => inferInstanceAs (Fintype f.1.Coins)) (fun f => inferInstanceAs (Nonempty f.1.Coins))
    ?_ ?_ (fun _ => rfl) (fun G => merged G fun _ => none) (fun _ _ => rfl) ?_ p).symm.trans
    (congrArg _ (funext fun G => lazy_merged G p _))
  · rintro ⟨u, c, k, σ, v, a, h⟩ ⟨u', c', k', σ', v', a', h'⟩ e
    simp only [point, Sum.inl.injEq, Prod.mk.injEq, PrfInput.coins.injEq, Context.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  · rintro ⟨u, c, k, σ, v, a, h⟩
    cases u <;> rfl
  · rintro G (⟨c, _ | _ | ⟨j, σ, u, x⟩⟩ | z) no
    exacts [rfl, rfl, (no (spot c j σ u x) rfl).elim, rfl]
theorem fixed_pin (G : Coins) (g : (c : Calls) → c.Ans) (p : Prog Calls Calls.Ans α) :
    fixed g (p.via (pin G)) = fixed (coined G g) p :=
  fixed_via (by rintro (⟨c, _ | _ | _⟩ | z) <;> rfl) p
theorem eager {p p' : Prog Calls Calls.Ans Bool} {c : ℝ≥0∞} (hc : c ≤ 1)
    (h : ∀ g, c * avg (unif Coins) (fun G => fixed (coined G g) p true) ≤ avg (unif Coins) fun G => fixed (coined G g) p' true) :
    c * lazy Tie.laws p (fun _ => none) true ≤ lazy Tie.laws p' (fun _ => none) true := by
  rw [lazy_coins p, lazy_coins p']
  refine lazy_of_fixed_mul _ hc fun g => ?_
  have e (p : Prog Calls Calls.Ans Bool) : fixed g (.draw (unif Coins) fun G => p.via (pin G)) true =
      avg (unif Coins) fun G => fixed (coined G g) p true := by
    simp only [← fixed_pin]; exact bind_true ..
  rw [e, e]; exact h g

/-! ## Parts of the table -/
/-- The coins of G' for the uses that meet P, and those of G for the others. -/
def mix (P : Use → Prop) (G G' : Coins) : Coins := fun f => if P f.1 then G' f else G f
theorem avg_mixed (P : Use → Prop) (φ : Coins → ℝ≥0∞) :
    avg (unif Coins) φ = avg (unif Coins) fun G => avg (unif Coins) fun G' => φ (mix P G G') := by
  let e := Involutive.toPerm (fun x : Coins × Coins => (mix P x.1 x.2, mix P x.2 x.1)) fun x => by
    ext f <;> simp only [mix] <;> split_ifs <;> rfl
  let c : ℝ≥0∞ := (Fintype.card Coins : ℝ≥0∞)⁻¹
  have pair (ψ : Coins × Coins → ℝ≥0∞) :
      avg (unif Coins) (fun a => avg (unif Coins) fun b => ψ (a, b)) = ∑' x, c * (c * ψ x) := by
    simp only [avg, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left, c]
  refine Eq.symm ((pair fun x => φ (e x).1).trans ((e.tsum_eq fun x => c * (c * φ x.1)).trans ((pair fun x => φ x.1).symm.trans ?_)))
  simp only [avg_const]
/-- The coins of one use at different points are independent and uniform. -/
theorem avg_prod (u : Use) (x : Party → (Party × Party) × Party × Seed × Digest × Attempt × Digest) (hx : Injective x)
    (S : Finset Party) (φ : Party → u.Coins → ℝ≥0∞) :
    avg (unif Coins) (fun G => ∏ j ∈ S, φ j (G (u, x j))) = ∏ j ∈ S, avg (unif u.Coins) (φ j) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, avg_const]
  | insert i S hi ih =>
    have redraw (ψ : Coins → ℝ≥0∞) : avg (unif Coins) ψ =
        avg (unif Coins) fun G => avg (unif u.Coins) fun v => ψ (update G (u, x i) v) := by
      have := congrArg (avg · ψ) (unif_redraw (U := fun f : Spot => f.1.Coins) (u, x i) PMF.pure)
      simp only [Hyb.avg_bind', avg_pure] at this
      convert this.symm
    rw [redraw, Finset.prod_insert hi, ← ih, mul_comm]
    simp only [Finset.prod_insert hi, update_self]
    have off (G : Coins) (v : u.Coins) : ∏ j ∈ S, φ j (update G (u, x i) v (u, x j)) = ∏ j ∈ S, φ j (G (u, x j)) :=
      Finset.prod_congr rfl fun j hj => by
        have ne : ((u, x j) : Spot) ≠ (u, x i) := fun e => hi (by rw [← hx (Prod.mk.inj e).2]; exact hj)
        rw [update_of_ne ne]
    simp only [off, avg, ← mul_assoc, ENNReal.tsum_mul_right]
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun G => by ring
end Graupel.Luck.Quiet
