import Common.OracleGames.Proof.Chains
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Proof.RelayComp
import Common.Prog
import Common.Oracle
/-! # The rules pass through a relay, and they are monotone -/
noncomputable section
namespace Common
open Classical
variable {Q Q' X α : Type} {R : Q → Type} {R' : Q' → Type} {Y : X → Type} {o : Q → Bool} {o' : Q' → Bool}
  {k k' k₀ n n' n₀ m m' M M' : ℕ} {ε ε' x x' e e' : ℝ}

section Pass
variable (W₀ : Relay R R') (pos : 0 < k)
include pos
theorem Reprogram.Resists.pass {p : Prog Q R Bool} (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (h : Reprogram.Resists o p (k₀ * k) (n + k * n₀) m ε e) : Reprogram.Resists o' (W₀.run p) k n m ε e := fun X S Y _ _ W f => by
  rw [← run_comp]; exact h X S Y _ (fits_comp W W₀ pos f₀ f)
theorem SmallRange.Resists.pass {p : Prog Q R Bool} (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (h : SmallRange.Resists o p (k₀ * k) (n + k * n₀) M x e) : SmallRange.Resists o' (W₀.run p) k n M x e :=
  fun X P Y Z _ _ _ _ s W l f => by rw [← run_comp]; exact h X P Y Z s _ l (fits_comp W W₀ pos f₀ f)
theorem Hide.ResistsBy.pass {p : Prog Q R α} (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (h : Hide.ResistsBy o p (k₀ * k) (n + k * n₀) ε x e) : Hide.ResistsBy o' (W₀.run p) k n ε x e :=
  fun Q'' X R'' Y W f => by rw [← run_comp]; exact h Q'' X R'' Y _ (fits_comp W W₀ pos f₀ f)
theorem Search.Resists.pass {p : Prog Q R α} (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (h : Search.Resists o p (k₀ * k) (n + k * n₀) ε e) : Search.Resists o' (W₀.run p) k n ε e :=
  fun W X Z Y V Γ ε' H ok mean f => by
    simp only [← run_comp]; exact h W X Z Y V Γ ε' (fun w => W₀.comp (H w)) ok mean fun w => fits_comp _ W₀ pos f₀ (f w)
theorem Collide.Resists.pass {p : Prog Q R α} (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (h : Collide.Resists o p (k₀ * k) (n + k * n₀) ε e) : Collide.Resists o' (W₀.run p) k n ε e :=
  fun W X T Y ω μ g H spread f => by
    simp only [← run_comp]; exact h W X T Y ω μ g (fun w => W₀.comp (H w)) spread fun w => fits_comp _ W₀ pos f₀ (f w)
end Pass

theorem Near.mono {a b : ℝ} (h : Near a b x e) (lx : x ≤ x') (le : e ≤ e') : Near a b x' e' :=
  chains.2.2.1 a b b x x' e e' (by linarith) lx h
theorem Hide.Resists.mono {D : Hide.Player R Y α} (h : Hide.Resists D ε x e) (l : ε' ≤ ε) (lx : x ≤ x') (le : e ≤ e') :
    Hide.Resists D ε' x' e' := fun Z V C out ok hid => (h Z V C out ok fun P => (hid P).trans l).mono lx le
theorem Hide.ResistsBy.mono {p : Prog Q R α} (h : Hide.ResistsBy o p k n ε x e) (lk : k' ≤ k) (ln : n' ≤ n) (l : ε' ≤ ε)
    (lx : x ≤ x') (le : e ≤ e') : Hide.ResistsBy o p k' n' ε' x' e' :=
  fun Q'' X R'' Y W f => (h Q'' X R'' Y W (f.mono lk ln)).mono l lx le
theorem Reprogram.Resists.mono {p : Prog Q R Bool} (h : Reprogram.Resists o p k n m ε e) (lk : k' ≤ k) (ln : n' ≤ n) (lm : m' ≤ m)
    (l : ε' ≤ ε) (le : e ≤ e') : Reprogram.Resists o p k' n' m' ε' e' := fun X S Y _ _ W f sets mass =>
  (h X S Y W (f.mono lk ln) (Law.calls_mono sets lm) (mass.trans (ENNReal.ofReal_le_ofReal l))).trans le
theorem Search.Resists.mono {p : Prog Q R α} (h : Search.Resists o p k n ε e) (lk : k' ≤ k) (ln : n' ≤ n) (l : ε' ≤ ε)
    (le : e ≤ e') : Search.Resists o p k' n' ε' e' := fun W X Z Y V Γ δ H ok mean f =>
  (h W X Z Y V Γ δ H ok (mean.trans (ENNReal.ofReal_le_ofReal l)) fun w => (f w).mono lk ln).trans
    (ENNReal.ofReal_le_ofReal le)
theorem Collide.Resists.mono {p : Prog Q R α} (h : Collide.Resists o p k n ε e) (lk : k' ≤ k) (ln : n' ≤ n) (l : ε' ≤ ε)
    (le : e ≤ e') : Collide.Resists o p k' n' ε' e' := fun W X T Y ω μ g H spread f =>
  (h W X T Y ω μ g H (fun w a b c d => (spread w a b c d).trans (ENNReal.ofReal_le_ofReal l))
    fun w => (f w).mono lk ln).trans le
theorem SmallRange.Resists.mono {p : Prog Q R Bool} (h : SmallRange.Resists o p k n M x e) (lk : k' ≤ k) (ln : n' ≤ n)
    (l : M ≤ M') (lx : x ≤ x') (le : e ≤ e') : SmallRange.Resists o p k' n' M' x' e' := fun X P Y Z _ _ _ _ s W lM f =>
  (h X P Y Z s W (l.trans lM) (f.mono lk ln)).imp (·.mono lx le) (·.mono lx le)
end Common
