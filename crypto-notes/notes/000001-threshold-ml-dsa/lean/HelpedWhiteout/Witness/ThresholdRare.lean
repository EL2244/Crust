import HelpedWhiteout.Witness.ThresholdClaims
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.Shares
import Common.Tools.Law
import Common.Tools.Norm
/-! # On uniform shares the forger stops, so the reductions solve nothing -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {Q Q' I I' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {ε : ℝ≥0∞} {P : α → Prop}

/-! ## Events that are rare under every host -/
def Seldom (ε : ℝ≥0∞) (P : α → Prop) (p : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), mean (lawWith h p s) (fun r => ind (P r.1)) ≤ ε
namespace Seldom
theorem right (p : Prog Q R β) {f : β → Prog Q R α} (h : ∀ b, Seldom ε P (f b)) : Seldom ε P (p >>= f) := fun σ k s => by
  rw [mean_lawWith_seq]; exact mean_le _ fun r _ => h _ σ k _
theorem left {B : β → Prop} {p : Prog Q R β} {f : β → Prog Q R α} (h : Seldom ε B p) (h' : ∀ b, ¬ B b → Seldom 0 P (f b)) :
    Seldom ε P (p >>= f) := fun σ k s => by
  rw [mean_lawWith_seq]
  refine le_trans (mean_mono _ fun r _ => ?_) (h σ k s)
  by_cases c : B r.1
  · rw [ind_pos c]; exact mean_ind_le_one ..
  · exact (h' _ c σ k _).trans zero_le
theorem ret {a : α} (h : ¬ P a) : Seldom ε P (pure a : Prog Q R α) := fun σ k s => by
  rw [mean_lawWith_pure, ind_neg h]; exact zero_le
theorem never (p : Prog Q R α) (h : ∀ a, ¬ P a) : Seldom ε P p := bind_pure p ▸ right p fun a => ret (h a)
theorem map {f : β → α} {p : Prog Q R β} (h : Seldom ε (fun b => P (f b)) p) : Seldom ε P (f <$> p) := fun σ k s => by
  rw [mean_lawWith_map]; exact h σ k s
theorem serve {p : Prog Q R α} (h : Seldom ε P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Seldom ε (fun r => P r.1) (p.serve k s) := fun τ g t => by rw [mean_lawWith_serve]; exact h _ _ _
theorem via {p : Prog Q R α} (h : Seldom ε P p) (k : (x : Q) → Prog Q' R' (R x)) : Seldom ε P (p.via k) := fun τ g t => by
  rw [lawWith_via]; exact h _ _ _
theorem draw {l : PMF α} (h : mean l (fun a => ind (P a)) ≤ ε) : Seldom ε P (sample l : Prog Q R α) := fun σ k s => by
  rw [mean_lawWith_sample]; exact h
theorem run (L : Layer I R α I' R' α') {A : I → Prog Q R α} {i : I'} {B : I → Prop} {P' : α' → Prop}
    (first : Seldom ε (fun y => B y.1) (L.first i)) (mid : ∀ j, ¬ B j → Seldom 0 P (A j))
    (last : ∀ a s, ¬ P a → Seldom 0 P' (L.last a s)) : Seldom ε P' (L.run A i) :=
  map (serve (P := P') (left first fun y c => left (serve (mid _ c) _ _) fun r c => last r.1 r.2 c) _ _)
theorem pr {e : ℝ} (h0 : 0 ≤ e) {p : Prog Q R Prop} (h : Seldom (.ofReal e) id p) (E : Env Q R) : E.Pr p ≤ e :=
  E.pr_le_ofReal h0 (by rw [E.law_true]; exact mean_le _ fun s _ => h _ _ s)
end Seldom

/-! ## Uniform shares rebuild a uniform vector -/
variable {G : Setting}
theorem lagrange_ne (hN : G.N < G.p) (S : Finset (Party G)) (i : Party G) : lagrange S i ≠ 0 :=
  prod_ne_zero_iff.2 fun j m => div_ne_zero (node_ne_zero hN j) (sub_ne_zero.2 ((node_injective hN).ne (ne_of_mem_erase m)))
theorem mean_rebuilt (hN : G.N < G.p) (hC : G.C.Nonempty) (g : Share G → ℝ≥0∞) :
    mean (unif (Party G → Share G)) (fun v => g (∑ j ∈ G.C, lagrange G.C j • v j)) = mean (unif _) g := by
  obtain ⟨i, hi⟩ := hC
  have shift (u : Share G) : mean (unif (Party G → Share G)) (fun v => g (∑ j ∈ G.C, lagrange G.C j • v j)) =
      mean (unif (Party G → Share G)) fun v => g (∑ j ∈ G.C, lagrange G.C j • v j + u) := by
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single i ((lagrange G.C i)⁻¹ • u)))]
    refine congrArg _ (funext fun v => congrArg g ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply, smul_add, sum_add_distrib]
    rw [sum_eq_single_of_mem i hi (f := fun j => lagrange G.C j • (Pi.single i _ : Party G → Share G) j) fun j _ n => by
      rw [Pi.single_eq_of_ne n, smul_zero], Pi.single_eq_same, smul_inv_smul₀ (lagrange_ne hN _ _)]
  refine (mean_const (unif (Share G)) _).symm.trans ((mean_congr _ fun u _ => shift u).trans ?_)
  rw [mean_comm]
  exact (mean_congr _ fun v _ => mean_unif_equiv (Equiv.addLeft _) g).trans (mean_const _ _)
theorem rebuilt_cut (v : Party G → Share G) : rebuilt v = rebuilt fun j => if j ∈ G.C then v j else 0 :=
  funext fun k => congrArg (fun u : Share G => (u k).valMinAbs) (sum_congr rfl fun j m => by simp only [if_pos m])
theorem box_rare {p n b : ℕ} [NeZero p] (hp : 2 * (2 * b + 1) ≤ p) (hn : 256 ≤ n) :
    mean (unif (Fin n → ZMod p)) (fun u => ind (size (fun k => (u k).valMinAbs) ≤ b)) ≤ .ofReal (1 / 2 ^ 256) := by
  refine (mean_unif_set {u : Fin n → ZMod p | size (fun k => (u k).valMinAbs) ≤ b} ((2 * b + 1) ^ n) ?_).trans ?_
  · refine (Set.encard_le_encard_of_injOn (f := fun u k => (u k).valMinAbs) (t := Fintype.piFinset fun _ : Fin n => Icc (-b : ℤ) b)
      (fun u h => ?_) fun u _ v _ e => funext fun k => ZMod.injective_valMinAbs (congrFun e k)).trans_eq ?_
    · exact mem_coe.2 (Fintype.mem_piFinset.2 fun k => mem_Icc.2 (abs_le.1 (size_le_iff_abs.1 h k)))
    · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset_const, Int.card_Icc]
      congr 2; omega
  · have : (2 * b + 1) ^ n * 2 ^ 256 ≤ p ^ n := by
      refine le_trans ?_ (Nat.pow_le_pow_left hp n)
      rw [mul_pow, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hn)
    rw [Fintype.card_pi_const, ZMod.card, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_div, mul_comm _⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
    exact_mod_cast this

/-! ## Through the reductions -/
theorem front_quiet (i : Sessions.Given G) (h : ¬ size (rebuilt i.share) ≤ 858) : Seldom 0 (·.n ≠ 0) (front (forger G) i) := by
  refine .run _ (B := fun j => size (rebuilt j.share) ≤ 858) (P := (·.n ≠ 0)) (.map (.never _ fun _ => ?_)) (fun j c => ?_) fun a _ c => ?_
  · exact h
  · rw [desk_run]
    refine .right _ fun o => .left (.serve (P := (·.n ≠ 0)) ?_ _ _) fun r c => .ret (a := r.1) c
    rw [forger, if_neg c]
    exact .ret fun n => n rfl
  · exact .ret (a := a) c
variable (hN : G.N < G.p) (hC : G.C.Nonempty) (hp : 2 * (2 * 858 + 1) ≤ G.p)
include hN hC hp
theorem player_rare {E : (f : Output 1) → Prop → (Fin f.n → Read) → Sessions.Kept G → α} (h : ∀ f ok x K, f.n = 0 → ¬ P (E f ok x K)) (A t) :
    Seldom (.ofReal (1 / 2 ^ 256)) P (Nonces.deferred G.row (Sessions.player E (front (forger G))) A t) := by
  have first : Seldom (.ofReal (1 / 2 ^ 256)) (fun y => size (rebuilt y.1.share) ≤ 858) ((Sessions.simulator E).first (A, t)) := by
    refine .right _ fun _ => .left (.draw (P := fun v => size (rebuilt v) ≤ 858) ?_) fun v c => .ret ?_
    · exact (mean_rebuilt hN hC fun u => ind (size (fun k => (u k).valMinAbs) ≤ 858)).trans_le (box_rare hp (by norm_num))
    · exact rebuilt_cut v ▸ c
  exact .map (.serve (P := P) (.run (Sessions.simulator E) (B := fun j => size (rebuilt j.share) ≤ 858) first front_quiet
    fun f s c => .map (.never _ fun r => h _ _ _ _ (not_not.1 c))) _ _)
theorem mlwe_small (a1 a2 : ℝ) : |World.rom.mlwe65 (Sessions.toKey a1 a2 (front (forger G)))| ≤ 1 / 2 ^ 256 := by
  have one (a t) : Seldom (.ofReal (1 / 2 ^ 256)) id (Sessions.toKey a1 a2 (front (forger G)) a t) :=
    .right _ fun _ => .map (.serve (player_rare hN hC hp (fun f _ _ _ e ⟨_, _, i, _⟩ => absurd i.2 (by omega)) _ _) _ _)
  have real := (Seldom.right World.rom.matrix fun a => .right (sample Stock.key) fun s => one a (image a.2 s)).pr (by positivity) World.rom.env
  have ideal := (Seldom.right World.rom.matrix fun a => .right (sample (unif _)) (one a)).pr (by positivity) World.rom.env
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (real.trans (le_add_of_nonneg_right (Env.pr_nonneg ..))),
    sub_le_iff_le_add.2 (ideal.trans (le_add_of_nonneg_right (Env.pr_nonneg ..)))⟩
theorem stmsis_small : World.rom.stmsis65 (Sessions.toSis (front (forger G))) ≤ 1 / 2 ^ 256 := by
  refine Seldom.pr (by positivity) (.right _ fun a => .right _ fun t => .left (B := fun y => y.1.length = 64)
    (.right _ fun _ => .via (player_rare hN hC hp ?_ _ _) _) fun y c => .right _ fun _ => .ret fun h => c h.1) _
  rintro ⟨msg, n, few, sig⟩ ok x K rfl
  simp [Sessions.solution]
end HelpedWhiteout.Wit
