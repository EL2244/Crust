import Common.OracleGames.Proof.Chains
import Quantum.Proof.SearchFix
import Quantum.Proof.BaseLaw
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Search from Hide, for a tree that plays the game -/
noncomputable section
namespace Quantum.Hiding
open Classical Function Common
open scoped ENNReal
namespace Seek
variable {X Z Q α β : Type} {Y : X → Type} {V : Z → Type} {R : Q → Type}

theorem calls_zero_sub {c c' : Q → Bool} (hc : ∀ x, c x = false → c' x = false) {p : Prog Q R α} (h : Law.Calls c p 0) :
    Law.Calls c' p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have hx : c x = false := by have := h.1; cases e : c x <;> simp_all
    refine ⟨by simp [hc x hx], fun r => ?_⟩
    have := h.2 r
    rw [Nat.zero_sub] at this ⊢
    exact ih r this
theorem calls_zero_plain {c o : Q → Bool} (hc : ∀ x, o x → c x = false) {p : Prog Q R α} {j : ℕ} (h : Law.Plain o p j) :
    Law.Calls c p 0 := by
  induction p generalizing j with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact ⟨by simp [hc x h.1], fun r => by rw [Nat.zero_sub]; exact ih r (h.2.2 r)⟩
theorem bind_true_zero {p : PMF β} {f : β → PMF Bool} (h : ∀ b ∈ p.support, f b true = 0) : p.bind f true = 0 := by
  rw [PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun b => ?_
  by_cases hb : b ∈ p.support
  · rw [h b hb, mul_zero]
  · rw [(PMF.apply_eq_zero_iff _ _).2 hb, zero_mul]
variable (μ : (x : X) → PMF (Y x)) (g : (z : Z) → V z) (A : (x : X) → Set (Y x))
/-- A player with no look does not win. -/
theorem no_look {p : Prog (Search.Call Z X) (Search.Call.Reply V Y) α} (h : Law.Calls (· matches .look _) p 0) (T : Tab Y) :
    lazy μ ((resolve g (p.serve Search.answer [])).bind fun r => .ret (test A r.2)) T true = 0 := by
  induction p generalizing T with
  | ret a => exact (show (PMF.pure false) true = 0 by simp)
  | draw q k ih => exact bind_true_zero fun b hb => ih b (h b hb) T
  | ask c k ih =>
    rcases c with z | x | x
    · exact ih (g z) (h.2 _) T
    · change lazy μ (.ask x fun y => (resolve g ((k y).serve Search.answer [])).bind fun r => .ret (test A r.2)) T true = 0
      cases e : T x with
      | some y => rw [lazy_ask_some _ e]; exact ih y (h.2 y) T
      | none => rw [lazy_ask_none _ e]; exact bind_true_zero fun y _ => ih y (h.2 y) _
    · exact absurd h.1 (by simp)
theorem pointwise_hH : Law.Pointwise (fun c : Search.Call Z X => !c matches .look _) (· matches .ask _) 1 (hH (Y := Y) g) := by
  intro c l hc
  rcases c with z | x | x
  · exact ⟨.ret (g z), trivial, rfl⟩
  · exact ⟨call (R := Hide.Call.Reply NoMsg Y) (.ask x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact absurd hc (by simp)
/-- The game at g, read as the test of the list of looks of the player of Hide. -/
theorem game_eq (p : Prog (Search.Call Z X) (Search.Call.Reply V Y) α) :
    ((resolve g (p.serve Search.answer [])).bind fun r => .ret (test A r.2)) =
      test A <$> (Prod.fst <$> ((p.serve (hH g) []).bind fun r => .ret r.2).serve pointH ()) := by
  rw [resolve_serve, Law.map_bind, Law.serve_bind, Law.map_eq, Law.map_bind, Law.bind_assoc]
  rfl
end Seek
open Seek

theorem gameSearch_of (sm : SideMean) (ln : LinearNear) (gh : GameHide) : GameSearch := by
  intro X Z Y V Γ ε S t ψ J q d N h0 hψ ok ht
  unfold Search.chance
  refine resolve_le sm _ _ _ fun g => ?_
  choose A _ hs hA using fun x => resolve_others (Y := Y) g (ok () x).1 (ok () x).2
  have e : ∀ c : ℝ≥0∞, lazy Γ.μ ((resolve g ((t.shadow ψ).serve Search.answer [])).bind fun r => .ret (test A r.2))
      (fun _ => none) true ≤ c → (Γ.ω.bind fun w => lazy Γ.μ (resolve g (((t.shadow ψ).serve Search.answer []).bind fun r =>
        r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others (Y := Y) (Γ.rare w y.1))) fun _ => none) true ≤ c := by
    intro c hc
    simp only [resolve_bind, resolve_test g (Γ.rare ()) A hA, PMF.bind_const]
    exact hc
  refine e _ ?_
  by_cases h1 : ε < 1
  · have h : ∀ x, share Γ.μ A x < 1 := fun x => (hs x).trans_lt (ENNReal.ofReal_lt_one.2 h1)
    have al := shadow_serve (fun _ l => .ret l) ht (fun f hf => stays_plain (pointwise_hH g) hf) ψ []
    have lin := gh Empty X (Looks X Y) NoMsg Y S (treeAt g t) ψ id J q d N ε hψ
      (by convert caps_treeAt g [] ht using 1 <;> first | rfl | (funext c; cases c <;> rfl)) (Cell X) (Val A)
      (host Γ.μ A h) (fun l _ => .ret (test A l)) (host_ok _ _ _) (fun _ _ => rfl) (host_hidden _ _ _ ε h0 hs) true
    rw [treeAt, ← Hide.Alike.chance_eq _ al, ← Hide.Alike.chance_eq _ al, Bool.not_true, chance_false_eq, chance_true_eq,
      ← game_eq] at lin
    have near := chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg (ln _ _ _ _ (by positivity) (by positivity) lin)
    have four : √(4 * ((J : ℝ) * d * q * ε)) = 2 * √(J * d * q * ε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [zero_add, four] at near
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal near)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [no_look Γ.μ g A (calls_shadow_skel ht (fun f hf => calls_zero_plain (fun c hc => by cases c <;> simp_all) hf)
        (calls_zero_sub (fun c hc => by cases c <;> simp_all) ht.skel) ψ)]
      exact zero_le
    · refine (PMF.coe_le_one _ _).trans (ENNReal.one_le_ofReal.2 ?_)
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have a : 1 ≤ √(N * ε) := Real.one_le_sqrt.2 (by nlinarith [not_lt.1 h1])
      nlinarith [Real.sqrt_nonneg ((J : ℝ) * d * q * ε)]
end Quantum.Hiding
