import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pair
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {σ β γ X : Type} {V : X → Type} (H : Bytes → Out)

theorem mean_lazily [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : (x : X) → Option (V x))
    (g : V x × ((x : X) → Option (V x)) → ℝ≥0∞) : mean (distM H (lazily x F)) g =
      (F x).elim (mean (Common.unif (V x)) fun v => g (v, update F x (some v))) fun v => g (v, F) := by
  unfold lazily
  cases F x with
  | none => rw [lawM_map, lawM_unif, mean_map]; rfl
  | some v => exact mean_pure _ _
section
variable (h : (x : X) → σ → M (V x × σ))
def worth (q : Over V β) (s : σ) (g : β → ℝ≥0∞) : ℝ≥0∞ := mean (distM H (q.under Coin.call h s)) g
theorem worth_ret (b : β) (s : σ) (g : β → ℝ≥0∞) : worth H h (.ret b) s g = g b := mean_pure _ _
theorem worth_coin (n : ℕ) (k : Fin (n + 1) → Over V β) (s : σ) (g : β → ℝ≥0∞) :
    worth H h (.coin n k) s g = mean (Common.unif _) fun i => worth H h (k i) s g := mean_bind _ _ _
theorem worth_base (a : Ask) (k : a.Reply → Over V β) (s : σ) (g : β → ℝ≥0∞) :
    worth H h (.ask (.base a) k) s g = mean (distM H (Coin.call a)) fun r => worth H h (k r) s g := by
  unfold worth Over.under
  rw [serve_ask, _root_.map_bind, bind_map_left, lawM_bind, mean_bind]
theorem worth_ora (x : X) (k : V x → Over V β) (s : σ) (g : β → ℝ≥0∞) :
    worth H h (.ask (.ora x) k) s g = mean (distM H (h x s)) fun r => worth H h (k r.1) r.2 g := by
  unfold worth Over.under
  rw [serve_ask, _root_.map_bind, lawM_bind, mean_bind]
end
theorem worth_asked (h : (y : Ora N T) → σ → M (y.Reply × σ)) (q : Asking N T β) (k : β → Over (Ora.Reply (N := N) (T := T)) γ)
    (s : σ) (g : γ → ℝ≥0∞) :
    worth H h (asked q >>= k) s g = mean (distM H (q.serve h s)) fun r => worth H h (k r.1) r.2 g := by
  induction q generalizing s with
  | ret b => exact (mean_pure (b, s) fun r : β × σ => worth H h (k r.1) r.2 g).symm
  | coin n q ih =>
    refine (worth_coin H h n (fun i => asked (q i) >>= k) s g).trans ?_
    rw [serve_coin]
    exact (mean_congr _ fun i _ => ih i s).trans (mean_bind _ _ _).symm
  | ask y q ih =>
    refine (worth_ora H h y (fun r => asked (q r) >>= k) s g).trans ?_
    rw [serve_ask, lawM_bind, mean_bind]
    exact mean_congr _ fun r _ => ih r.1 r.2

variable (K : Kem) (f : Prf G T) (sk : Host N → Bytes) (tab : Slot N → Bytes)
def rest (level : ℕ) (v : Vault N T) (p : Over (Svc.Reply (N := N) (T := T)) Bool) : Over (Ora.Reply (N := N) (T := T)) Bool := do
  let (b, v) ← p.serve (fun | .base a, v => (·, v) <$> Coin.call (With.base a) | .ora y, v => asked (vault f level tab y v)) v
  pure (b || v.lost)
def wins (h : (y : Ora N T) → σ → M (y.Reply × σ)) (level : ℕ) (p : Over (Svc.Reply (N := N) (T := T)) Bool) (v : Vault N T)
    (s : σ) : ℝ≥0∞ := worth H h (rest f tab level v p) s fun b => if b then 1 else 0
section
variable (h : (y : Ora N T) → σ → M (y.Reply × σ)) (level : ℕ) (v : Vault N T) (s : σ)
theorem wins_ret (b : Bool) : wins H f tab h level (.ret b) v s = if b || v.lost then 1 else 0 := worth_ret ..
theorem wins_coin (n : ℕ) (k : Fin (n + 1) → Over (Svc.Reply (N := N) (T := T)) Bool) :
    wins H f tab h level (.coin n k) v s = mean (Common.unif _) fun i => wins H f tab h level (k i) v s := worth_coin ..
theorem wins_base (a : Ask) (k : a.Reply → Over (Svc.Reply (N := N) (T := T)) Bool) :
    wins H f tab h level (.ask (.base a) k) v s = mean (distM H (Coin.call a)) fun r => wins H f tab h level (k r) v s :=
  worth_base H h a (fun r => rest f tab level v (k r)) s _
theorem wins_ora (y : Svc N T) (k : y.Reply → Over (Svc.Reply (N := N) (T := T)) Bool) :
    wins H f tab h level (.ask (.ora y) k) v s =
      mean (distM H ((vault f level tab y v).serve h s)) fun r => wins H f tab h level (k r.1.1) r.1.2 r.2 := by
  refine Eq.trans ?_ (worth_asked H h (vault f level tab y v) (fun r => rest f tab level r.2 (k r.1)) s _)
  unfold wins rest
  rw [serve_ask, LawfulMonad.bind_assoc]
theorem wins_le : ∀ p, wins H f tab h level p v s ≤ 1 := fun _ => mean_le_one _ fun b => by split <;> simp
end

def drawing : (y : Ora N T) → Table N T × (Known G T → Option Block) → M (y.Reply × Table N T × (Known G T → Option Block))
  | .named n x, F => (fun r => (f r.1 x, F.1, r.2)) <$> lazily (V := fun _ => Block) n F.2
  | y, F => (fun r => (r.1, r.2, F.2)) <$> random K sk y F.1
theorem mean_drawing_named (n : Known G T) (x : Input G T) (F : Table N T) (κ : Known G T → Option Block) (g) :
    mean (distM H (drawing K f sk (.named n x) (F, κ))) g =
      (κ n).elim (mean (Common.unif Block) fun u => g (f u x, F, update κ n (some u))) fun u => g (f u x, F, κ) := by
  unfold drawing; rw [lawM_map, mean_map, mean_lazily]
theorem touch (q : Over (Ora.Reply (N := N) (T := T)) β) (g : β → ℝ≥0∞) (n : Known G T) (F : Table N T)
    (κ : Known G T → Option Block) (hn : κ n = none) : worth H (drawing K f sk) q (F, κ) g =
      mean (Common.unif Block) fun u => worth H (drawing K f sk) q (F, update κ n (some u)) g := by
  induction q generalizing F κ with
  | ret b => simp only [worth_ret, mean_const]
  | coin m k ih => simp only [worth_coin]; rw [mean_comm]; exact mean_congr _ fun i _ => ih i F κ hn
  | ask y k ih =>
    have other (y : Ora N T) (k : y.Reply → Over (Ora.Reply (N := N) (T := T)) β)
        (ih : ∀ r F κ, κ n = none → worth H (drawing K f sk) (k r) (F, κ) g =
          mean (Common.unif Block) fun u => worth H (drawing K f sk) (k r) (F, update κ n (some u)) g)
        (e : ∀ κ, drawing K f sk y (F, κ) = (fun r => (r.1, r.2, κ)) <$> random K sk y F) :
        worth H (drawing K f sk) (.ask (.ora y) k) (F, κ) g =
          mean (Common.unif Block) fun u => worth H (drawing K f sk) (.ask (.ora y) k) (F, update κ n (some u)) g := by
      simp only [worth_ora, e, lawM_map, mean_map]
      rw [mean_comm]; exact mean_congr _ fun r _ => ih _ _ κ hn
    rcases y with a | (⟨a, c⟩ | ⟨s, x⟩ | ⟨n', x⟩)
    · simp only [worth_base]; rw [mean_comm]; exact mean_congr _ fun r _ => ih r F κ hn
    · exact other (.dec a c) k ih fun _ => rfl
    · exact other (.table s x) k ih fun _ => rfl
    · have step (κ) := (worth_ora H (drawing K f sk) (.named n' x) k (F, κ) g).trans (mean_drawing_named H K f sk n' x F κ _)
      simp only [step]
      by_cases e : n' = n
      · subst e; simp only [hn, update_self, Option.elim]
      · simp only [update_of_ne e]
        cases hκ : κ n' with
        | some u => exact ih _ F κ hn
        | none =>
          simp only [Option.elim]
          rw [mean_comm]
          refine mean_congr _ fun u _ => (ih _ F _ (by rw [update_of_ne (Ne.symm e), hn])).trans ?_
          simp only [update_comm e]
theorem wins_touch (p : Over (Svc.Reply (N := N) (T := T)) Bool) (v : Vault N T) (n : Known G T) (F : Table N T)
    (κ : Known G T → Option Block) (hn : κ n = none) : wins H f tab (drawing K f sk) 2 p v (F, κ) =
      mean (Common.unif Block) fun u => wins H f tab (drawing K f sk) 2 p v (F, update κ n (some u)) :=
  touch H K f sk _ _ n F κ hn
end MoulinUnaided.Whole.Pairwise.OnHosts.Pair
