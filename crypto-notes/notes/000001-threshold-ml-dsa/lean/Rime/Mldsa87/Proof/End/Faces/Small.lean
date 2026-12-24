import Rime.Mldsa87.Masked.Proof.Bound.Join
import Rime.Mldsa87.Masked.Proof.Bound.SmallIdle
import Rime.Mldsa87.Masked.Proof.NumTop
import Rime.Mldsa87.Masked.Proof.Stock
import Rime.Mldsa87.Proof.End.Faces.SmallSpec
import Rime.Mldsa87.Proof.ForgeHop
open Rime.Mldsa87.End Rime.Mldsa87.MaskedForm.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Bound
section
open Real Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core
variable {v : Gains} {B : ℕ}
theorem Route.le (e : Route) (D : KeyOnly) : forge (fun _ => unif _) D ≤ e.gain D := by
  cases e
  exacts [le_rfl, End.keys stockKey D, hides stockKey D]
theorem many_end {e : Route} (pl : Num.Plain) (L : Low v B) (hB : 2 ^ 90 ≤ B) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n}
    (hq : W.qS ≤ 2 ^ 64) (hC : W.C.card < ρ.t) (hP : 1 / 2 ≤ passRate (Masked.setting ρ W)) {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (H : EndBox e (Many.frame ρ W 480) weak ((Many.toIdeal C').run D) (1 / 2 ^ 75)) :
    let y := Many.bound C' (figMasked ρ (chosen ρ).a) (ec - 1) (fR (ofRow ρ) (chosen ρ).a (ofRow ρ).bmax) 480 v D weak
    0 ≤ y ∧ y ≤ 1547 / 10 / 2 ^ 76 := by
  have hB' : 2 ^ 85 ≤ B := by omega
  obtain ⟨k, -, -, t⟩ := sizesMasked ρ hl
  obtain ⟨x, hx⟩ := Num.entry_of ρ hl
  obtain ⟨l, o, f⟩ := entriesMasked _ hx
  have n := (Nat.mul_le_mul hq k).trans (show 2 ^ 64 * 240 ≤ 2 ^ 72 by norm_num)
  obtain ⟨u0, u1⟩ := Stock.unset_le (F := Many.frame _ W 480) (φ := figMasked _ (Num.order _ false)) L hB' n rfl rfl rfl
    (Stock.end_le L hB n rfl (.inr ((e.le _).trans H.2)))
  obtain ⟨e0, e1⟩ := ending_le f (abs_nonneg _) H.1 u0 u1 weak
  obtain ⟨len, pl⟩ := pl.2 _ hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L hB' (n.trans (by norm_num))).1
  have most := Nat.mul_le_mul ((min_le_left _ _).trans t : Many.most _ W ≤ 8) k
  refine ⟨mul_nonneg (by positivity) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))), ?_⟩
  rw [chosen_order]
  exact this.trans (plain_le L hB' hP (Nat.succ_le_succ most) o (l _ (List.getElem_mem c)) n (mul_nonneg (by norm_num) e0)
    ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by norm_num)))
end
section
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable {v : Gains}
theorem masked_end {e : Route} (pl : Num.Plain) (L : Low v (2 ^ 141)) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) (hP : 1 / 2 ≤ Core.passRate (Masked.setting ρ W)) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : EndBox e (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) (1 / 2 ^ 75)) :
    masked C' (chosen ρ) weak B v N ≤ 156 / 2 ^ 76 := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n8, -⟩ := sizesMasked ρ hl
  have n : Share.mine ρ N ≤ 2 ^ 109 := (Nat.mul_le_mul (workMasked hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := many_end (B := 2 ^ 140) pl
    (L.under (c := (max · 2)) (n₀ := Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega)) (by norm_num) hl hq few hP box
  have o : 1 ≤ 16 := by norm_num
  have b : Share.mine ρ N ≤ 2 ^ 141 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Share.drawn ρ W : ℝ) ≤ 1920 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul ht k) n8).trans (by norm_num)
  have e : exp (1792 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 33 / 10000) :=
    exp_le ((show _ ≤ 1792 * (1920 * 2 ^ 68) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_by (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) 69 y₀ y (by norm_num) (by norm_num) (by norm_num)
    (exp_le (y := 2 / 10000) (by norm_num) (by norm_num) (by norm_num))
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_le (A := 1247 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by norm_num)) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by norm_num)
theorem sizedEnd_of (Q : Quantum) (pl : Num.Plain) : SizedEnd := by
  intro _ ρ hl W C' ld A q d h N f cap ⟨w, a, s⟩ hP c H
  obtain ⟨k, n8, t1, -⟩ := sizesMasked ρ hl
  have hN := w.2.2.2.2
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; change #C'.1 < ρ.t; omega)
  have u := Q ρ hl W C' ld (chosen ρ) f chosen_ok A q d h N a s
  have b : termsMasked solvers C' (chosen ρ) c ld A.shadow (looks q d h) N ≤ 203 / 2 ^ 76 :=
    whole_small (low_looks w) n8 cap (workMasked hl) hN H.1 fun r hr v' L => masked_end pl L hl cap few hP (by omega) (H.2 r hr)
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by norm_num)), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by norm_num))⟩
theorem sizedEnd : SizedEnd := sizedEnd_of claims.2.2.1 Num.claims.2
end
namespace Idle
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
theorem take_ne (o : Out) : [] ≠ take 64 o := fun e => by
  have := congrArg List.length e
  simp only [take, List.length_take, List.length_ofFn, List.length_nil] at this; omega
theorem refused (i) {r : Bytes × Sig} (e : r.2.ct = []) : Only Any (¬ ·) (acceptedMsg i r) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun o u => take_ne o (e.symm.trans u.1.2)⟩⟩⟩⟩
theorem forge_zero {key} {D : KeyOnly} (h : ∀ i, Only Any (·.2.ct = []) (D i)) : forge key D = 0 :=
  pr_zero ((only_sample _).bind fun a _ => (only_sample _).bind fun t _ => (h _).bind fun _ e => refused (a, t) e)
theorem judge_zero {χ f} {D : KeyOnly} (h : ∀ i, Only Any (·.2.ct = []) (D i)) : mlweAt χ (judge f D) = 0 :=
  mlwe_zero fun _ => Only.aside _ (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ =>
    ((h _).bind fun _ e => refused _ e).map fun _ u => decide_eq_false u))
theorem gain_zero (e : Route) {D : KeyOnly} (h : ∀ i, Only Any (·.2.ct = []) (D i)) : e.gain D = 0 := by
  have l i : Only Any (·.2.ct = []) (fillLow D i) := fun _ => h _
  cases e
  · exact forge_zero (key := fun _ => unif _) h
  · exact (congrArg₂ (· + ·) (forge_zero h) (judge_zero h)).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (forge_zero l) (judge_zero l)).trans (add_zero _)
theorem endBox (e : Route) (F : Core.Frame) (weak : Bool) {E : Core.Caller F.t} (h : ∀ i, Only None Any (E i)) : EndBox e F weak E 0 := by
  have m x : Only Any (·.2.ct = []) ((Core.toMu F).run E x) :=
    run_quiet (Core.toMu F) (fun s : Core.State => s.dealt = none) x rfl h fun a s _ k => by simp only [Core.toMu, k]; exact rfl
  have r i : Only Any (·.2.ct = []) (rename ((Core.toMu F).run E) i) := by
    unfold rename
    exact (only_all _).bind fun _ _ => ((m i).via fun _ _ => only_all _).bind fun _ u => u
  exact ⟨(hardBox F weak h).1, (gain_zero e r).le⟩
theorem endMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f e c) : EndMasked e C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => endBox _ _ _ fun i => run_quiet (P := Any) (Core.Many.toIdeal C') Any i
    ((only_sample _).bind fun _ _ => trivial) (fun j => run_quiet (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial)
      (dealt_only (T := Masked.signer ρ W) C' ld r f) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial⟩
end Idle
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Bound.Idle in
theorem idleEnd : IdleEnd := by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  refine ⟨rows[1], List.getElem_mem _, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (.inl (by decide)),
      endMasked _ _ _⟩
end Rime.Mldsa87.MaskedForm.Bound
