import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.On
/-! # Coins that are drawn at the start or at their use -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Late
open Classical Common Common.Hop Function Shared.Games Moulin.Proof
open Common.Hop.Key (avg_bind' avg_comm avg_mono avg_redraw)
open MoulinHelped.Adaptive.OnBytes.Linking (RingFair Rg.fair Rg.got Rg.sized)
open scoped ENNReal
variable {G : Setup} {E C α σ τ : Type}

/-- The known coins, and z elsewhere. -/
def mix (known : E → Option C) (z : E → C) : E → C := fun e => (known e).getD (z e)
theorem mix_none (z : E → C) : mix (fun _ => none) z = z := rfl
theorem mix_known {known : E → Option C} {e : E} {m : C} (h : known e = some m) (z : E → C) : mix known z e = m := by simp [mix, h]
theorem mix_update {known : E → Option C} {e : E} (h : known e = none) (m : C) (z : E → C) :
    mix known (update z e m) = mix (update known e (some m)) z := by
  funext x; by_cases c : x = e
  · subst c; simp [mix, h]
  · simp [mix, c]
/-- A coin that is not known yet may be drawn now. -/
theorem avg_mix [Fintype E] [Fintype C] [Nonempty C] {known : E → Option C} {e : E} (h : known e = none) (F : (E → C) → ℝ≥0∞) :
    avg (unif (E → C)) (fun z => F (mix known z)) =
      avg (unif C) fun m => avg (unif (E → C)) fun z => F (mix (update known e (some m)) z) := by
  rw [avg_redraw e]; simp only [mix_update h]
/-- One value of a uniform function may be drawn again, under any instances. -/
theorem redraw [Finite E] [i : DecidableEq E] [j : Fintype (E → C)] [Fintype C] [Nonempty C] (e : E) (F : (E → C) → ℝ≥0∞) :
    avg (unif (E → C)) F = avg (unif C) fun m => avg (unif (E → C)) fun z => F (update z e m) := by
  have := Fintype.ofFinite E
  convert avg_redraw e F
/-- A uniform pair is two independent draws. -/
theorem avg_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [i : Fintype (A × B)] (F : A × B → ℝ≥0∞) :
    avg (unif (A × B)) F = avg (unif A) fun a => avg (unif B) fun b => F (a, b) := by
  obtain rfl : i = instFintypeProd A B := Subsingleton.elim ..
  unfold avg
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  dsimp only
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]

variable {h : (x : RingCall G) → σ → PMF (x.Reply × σ)} {h' : (x : RingCall G) → τ → PMF (x.Reply × τ)} {fin : α → σ → ℝ≥0∞}
  {fin' : α → τ → ℝ≥0∞} (Rel : List (Bytes × ℕ) → σ → PMF τ → Prop)
/-- For a fair caller, a state on the left stands for a mixture of states on the right. -/
theorem fair_le (last : ∀ a l s μ, Rel l s μ → fin a s ≤ avg μ (fin' a))
    (step : ∀ x l s μ (F : x.Reply × σ → ℝ≥0∞) F', Rel l s μ → Rg.fair l x →
      (∀ r s' μ', Rg.sized x r → Rel (Rg.got l x r) s' μ' → F (r, s') ≤ avg μ' fun t => F' (r, t)) →
      avg (h x s) F ≤ avg μ fun t => avg (h' x t) F') (p : Prog (RingCall G) RingCall.Reply α) :
    ∀ l s μ, RingFair l p → Rel l s μ → val h fin p s ≤ avg μ (val h' fin' p) := by
  induction p with
  | ret a => intro l s μ _ e; simp only [val_ret, funext (val_ret h' fin' a)]; exact last a l s μ e
  | draw q k ih =>
    intro l s μ f e; rw [val_draw, funext (val_draw h' fin' q k), avg_comm]; exact avg_le_avg fun b m => ih b l s μ (f b m) e
  | ask x k ih =>
    intro l s μ f e; rw [val_ask, funext (val_ask h' fin' x k)]
    exact step x l s μ _ _ e f.1 fun r s' μ' z e' => ih r _ s' μ' (f.2 r z) e'
/-- The same in the other direction. -/
theorem fair_ge (last : ∀ a l s μ, Rel l s μ → avg μ (fin' a) ≤ fin a s)
    (step : ∀ x l s μ (F : x.Reply × σ → ℝ≥0∞) F', Rel l s μ → Rg.fair l x →
      (∀ r s' μ', Rg.sized x r → Rel (Rg.got l x r) s' μ' → (avg μ' fun t => F' (r, t)) ≤ F (r, s')) →
      (avg μ fun t => avg (h' x t) F') ≤ avg (h x s) F) (p : Prog (RingCall G) RingCall.Reply α) :
    ∀ l s μ, RingFair l p → Rel l s μ → avg μ (val h' fin' p) ≤ val h fin p s := by
  induction p with
  | ret a => intro l s μ _ e; simp only [val_ret, funext (val_ret h' fin' a)]; exact last a l s μ e
  | draw q k ih =>
    intro l s μ f e; rw [val_draw, funext (val_draw h' fin' q k), avg_comm]; exact avg_le_avg fun b m => ih b l s μ (f b m) e
  | ask x k ih =>
    intro l s μ f e; rw [val_ask, funext (val_ask h' fin' x k)]
    exact step x l s μ _ _ e f.1 fun r s' μ' z e' => ih r _ s' μ' (f.2 r z) e'

/-- The next place is not in use, if each place in use has a number below the count of its pair. -/
def Counted {k : Kit G} (b : Book k) : Prop := ∀ e ∈ b.made, e.2.val < b.made.countP (·.1.1 = e.1.1)
theorem Counted.next {k : Kit G} {b : Book k} (c : Counted b) {g h : Party G} {e : Spot k} (n : b.next g h = some e) :
    e.1.1 = (g, h) ∧ e ∉ b.made ∧ Counted { b with made := b.made ++ [e] } := by
  unfold Book.next at n; dsimp only at n
  split_ifs at n with u
  obtain rfl := Option.some.inj n
  refine ⟨rfl, fun m => lt_irrefl _ (c _ m), fun x m => ?_⟩
  simp only [List.countP_append, List.mem_append, List.mem_singleton] at m ⊢
  rcases m with m | rfl
  · exact (c x m).trans_le (Nat.le_add_right ..)
  · simp
end MoulinHelped.Adaptive.OnBytes.Superposed.Late
