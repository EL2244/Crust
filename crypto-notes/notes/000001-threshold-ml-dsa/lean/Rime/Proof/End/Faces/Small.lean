import Rime.Proof.Bound.Base
import Rime.Proof.End.Faces.SmallSpec
import Rime.Proof.End.Hop
open Rime.Constants Rime.Core Rime.End Rime.Num
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Bound
section
open Real Shared.Games Shared.GamesRime Common Rime.Core
variable {v : Gains} {B : ℕ} {κ : ℝ}
theorem Route.le (e : Route) (D : KeyOnly) : forge (fun _ => unif _) D ≤ e.gain D := by
  cases e
  exacts [le_rfl, End.keys stockKey D, hides stockKey D]
theorem end_le (L : Low v B) (hB : 2 ^ 89 ≤ B) {F : Core.Frame} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480) {E} {e : Route} {δ : ℝ}
    (st : e.gain (rename ((toMu F).run E)) ≤ δ) : endAdv F v E ≤ δ + 1 / 2 ^ 86 := by
  have f := (L.under (c := id) (n₀ := 16 * ((F.tries + 1) * F.na) + 16) (B' := 2) (fun _ h => h) (by rw [ht]; omega)).factor 2
    (by norm_num) 2 le_rfl (2 ^ 512)
  exact (min_le_right _ _).trans (add_le_add ((e.le _).trans st) (f.trans (by norm_num)))
theorem unset_end (hκ : 1 ≤ κ) (L : Low v B) (hB : 2 ^ 89 ≤ B) {F : Core.Frame} {φ : Figures} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480)
    (he : φ.e = ec) (hc : φ.cell = cell) {E} {e : Route} (st : e.gain (rename ((toMu F).run E)) ≤ κ * (1 / 2 ^ 73)) :
    0 ≤ unsetBound F φ v E ∧ unsetBound F φ v E ≤ κ * (801 / 100 / 2 ^ 76) := by
  refine ⟨by unfold unsetBound; exact add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sqrt_nonneg _))) (sq_nonneg _)), ?_⟩
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 81 := by rw [ht]; omega
  obtain ⟨a, b, c⟩ := fresh_le L (by omega) hm
  replace st := end_le L hB hn ht st
  simp only [unsetBound, he, hc]
  generalize F.na * (F.tries + 1) = m at *
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have μ0 : 0 ≤ 2 * (m : ℝ) * ec * cell := by rw [mul_assoc]; exact mul_nonneg (by positivity) tiny.1
  have μ : 2 * (m : ℝ) * ec * cell ≤ 1 / 2 ^ 418 := by
    rw [mul_assoc]; exact (mul_le_mul (mul_le_mul_of_nonneg_left m' zero_le_two) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  obtain ⟨x0, x1⟩ := L.hideX 1 (by norm_num) 8 _ μ0
  obtain ⟨e0, e1⟩ := L.hideE 1 (by norm_num) 8 (by omega) _ μ0
  have x2 := x1.trans (mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 209) (by norm_num) (μ.trans (by norm_num))) (by norm_num))
  have e2 := e1.trans (mul_le_mul_of_nonneg_left μ (by norm_num))
  rw [abs_of_nonneg x0, abs_of_nonneg e0]
  generalize v.hideX 1 8 _ = x at *
  generalize v.hideE 1 8 _ = y at *
  have r := root_at hκ (A := 283 / 100 / 2 ^ 38) (by norm_num) ((add_le_add st c).trans (by linarith only [hκ])) a b
  have s : √(1 + y) ≤ 2 := sqrt_le zero_le_two (by linarith [show (2 : ℝ) ^ 141 * (1 / 2 ^ 418) ≤ 1 by norm_num])
  have t : x * √(1 + y) ≤ 2 ^ 78 * (1 / 2 ^ 209) * 2 := mul_le_mul x2 s (sqrt_nonneg _) (by norm_num)
  have u : x ^ 2 ≤ (2 ^ 78 * (1 / 2 ^ 209)) ^ 2 := pow_le_pow_left₀ x0 x2 2
  refine (add_le_add r (add_le_add (add_le_add e2 (show 2 * x * √(1 + y) ≤ 2 * (2 ^ 78 * (1 / 2 ^ 209) * 2) by linarith)) u)).trans ?_
  linarith only [hκ]
theorem single_end (hκ : 1 ≤ κ) {e : Route} (L : Low v B) (hB : 2 ^ 89 ≤ B) {ℓ : Line} (hl : ℓ ∈ lines) {W : World ℓ.n} (hq : W.qS ≤ 2 ^ 64)
    (hP : 1 / 2 ≤ passRate (Open.setting ℓ W)) {D weak}
    (H : EndBox e (Single.frame ℓ W (leastM ℓ) 480) weak ((Single.toIdeal ℓ W mark).run D) (κ * (1 / 2 ^ 73))) :
    Single.bound ℓ W mark (figOpen ℓ 1024) vector (leastM ℓ) 480 v D weak ≤ κ * (1303 / 10 / 2 ^ 76) := by
  obtain ⟨k, -, x, hx, l, f⟩ := entryOpen ℓ hl
  have n : W.qS * ℓ.K ≤ 2 ^ 72 := (Nat.mul_le_mul hq k).trans (by norm_num)
  obtain ⟨u0, u1⟩ := unset_end (F := Single.frame ℓ W (leastM ℓ) 480) (φ := figOpen ℓ (Num.order false)) hκ L hB n rfl rfl rfl H.2
  obtain ⟨e0, e1⟩ := ending_le hκ f (abs_nonneg _) H.1 u0 u1 weak
  have := plainOpen.2 (ℓ, x) hx W false hq v D weak (fresh_le L (by omega) (n.trans (by norm_num))).1
  rw [show (1024 : ℝ) = (Num.order false : ℕ) by norm_num [Num.order]]
  exact this.trans (plain_le hκ L (by omega) hP (show ℓ.K + 2 ≤ 1251 by omega) l n e0 (e1.trans (by linarith only [hκ])))
theorem many_end (hκ : 1 ≤ κ) {e : Route} (L : Low v B) (hB : 2 ^ 89 ≤ B) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64) (hC : W.C.card < ρ.t)
    (hP : 1 / 2 ≤ passRate (Masked.setting ρ W)) {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (H : EndBox e (Many.frame ρ W 480) weak ((Many.toIdeal C').run D) (κ * (1 / 2 ^ 73))) :
    let y := Many.bound C' (figMasked ρ 1024) (ec - 1) (fR (ofRow ρ) 1024 (ofRow ρ).bmax) 480 v D weak
    0 ≤ y ∧ y ≤ κ * (1303 / 10 / 2 ^ 76) := by
  obtain ⟨k, -, t, x, hx, l, f⟩ := entryMasked ρ hl
  have n : W.qS * ρ.K ≤ 2 ^ 72 := (Nat.mul_le_mul hq k).trans (by norm_num)
  obtain ⟨u0, u1⟩ := unset_end (F := Many.frame ρ W 480) (φ := figMasked ρ (Num.order false)) hκ L hB n rfl rfl rfl H.2
  obtain ⟨e0, e1⟩ := ending_le hκ f (abs_nonneg _) H.1 u0 u1 weak
  obtain ⟨len, pl⟩ := plainMasked.2 (ρ, x) hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L (by omega) (n.trans (by norm_num))).1
  have most : Many.most ρ W * ρ.K ≤ 5 * 250 := Nat.mul_le_mul ((min_le_left _ _).trans t) k
  refine ⟨mul_nonneg (by positivity) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))), ?_⟩
  rw [show (1024 : ℝ) = (Num.order false : ℕ) by norm_num [Num.order]]
  exact this.trans (plain_le hκ L (by omega) hP (show Many.most ρ W * ρ.K + 1 ≤ 1251 by omega) (l _ (List.getElem_mem c)) n (mul_nonneg (by norm_num) e0)
    ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by linarith only [hκ])))
end
section
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Keygen
variable {v : Gains} {κ : ℝ}
theorem opened_end (hκ : 1 ≤ κ) {u : Route} (L : Low v (2 ^ 139)) {ℓ : Line} (hl : ℓ ∈ lines) {W : World ℓ.n} (cap : Capped W) {C' : PieceSet (Open.setting ℓ W)}
    (hP : 1 / 2 ≤ Core.passRate (Open.setting ℓ W)) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : EndBox u (Core.Single.frame ℓ W (leastM ℓ) 480) weak ((Core.Single.toIdeal ℓ W mark).run ((Sess.toTries C').run B)) (κ * (1 / 2 ^ 73)))
    (st : streams W.prf ((Sess.toStreams ℓ W weak).run ((Sess.toTries C').run B) ()) ≤ κ * (1 / 2 ^ 102))
    (sig : ∀ j, euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B)) ≤ κ * (1 / 2 ^ 102)) : opened C' chosen weak B v N ≤ κ * (1307 / 10 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n5, -⟩ := entryOpen ℓ hl
  have n : Sess.work ℓ * (N + 2) ≤ 2 ^ 107 :=
    (Nat.mul_le_mul (show Sess.work ℓ ≤ 2 ^ 12 by unfold Sess.work; omega) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  have y := single_end hκ (B := 2 ^ 138) (L.under (c := (max · 2)) (n₀ := Sess.work ℓ * (N + 2)) (fun _ h => max_le h (by norm_num)) (by omega))
    (by norm_num) hl hq hP box
  have s : Sess.seedCount W ≤ 2 ^ 101 := by
    have := Nat.mul_le_mul (show 2 * (ℓ.K + 4) ≤ 258 by omega) ho; unfold Sess.seedCount; omega
  have o : 1 ≤ 8 := by norm_num
  have b : Sess.work ℓ * (N + 2) ≤ 2 ^ 139 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le s (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 384) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le s (s := 2 ^ 385) (c := 1 / 2 ^ 183) (by norm_num) (by norm_num)
  have a₃ : (if weak then 0 else ∑ j : Sess.Signers W, euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B))) ≤ (5 : ℕ) * (κ * (1 / 2 ^ 102)) := by
    split_ifs
    exacts [mul_nonneg (Nat.cast_nonneg _) (by linarith only [hκ]), sum_le univ sig (by linarith only [hκ]) (good_le (G := Open.setting ℓ W) n5)]
  have a₄ : W.qS * ℓ.K * void ^ 2 ≤ 2 ^ 64 * 125 * (1 / 2 ^ 120) ^ 2 := by
    have q : (W.qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
    have k' : (ℓ.K : ℝ) ≤ 125 := by exact_mod_cast k
    rw [show void = 1 / 2 ^ 120 by unfold void; norm_num]; gcongr
  have t := root_at hκ (A := 1143 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add (add_le_add y st) a₄)
    (L.factor 1 o _ b (2 ^ 512))) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add (add_le_add (L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)) a₁) a₂) a₃) t).trans
    (by push_cast; linarith only [hκ])
theorem masked_end (hκ : 1 ≤ κ) {u : Route} (L : Low v (2 ^ 139)) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (cap : Capped W) {C' : PieceSet (Masked.setting ρ W)}
    (few : #W.C < ρ.t) (hP : 1 / 2 ≤ Core.passRate (Masked.setting ρ W)) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : EndBox u (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) (κ * (1 / 2 ^ 73))) :
    masked C' chosen weak B v N ≤ κ * (1307 / 10 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n5, -⟩ := entryMasked ρ hl
  have w : Share.work ρ ≤ 2 ^ 14 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by omega) (show ρ.K + 1 ≤ 251 by omega)).trans (by norm_num)
  have n : Share.mine ρ N ≤ 2 ^ 109 := (Nat.mul_le_mul w (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := many_end hκ (B := 2 ^ 138) (L.under (c := (max · 2)) (n₀ := Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega))
    (by norm_num) hl hq few hP box
  have o : 1 ≤ 8 := by norm_num
  have b : Share.mine ρ N ≤ 2 ^ 139 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Share.drawn ρ W : ℝ) ≤ 1250 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul ht k) n5).trans (by norm_num)
  have e : exp (1280 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 3 / 2000) :=
    exp_le ((show _ ≤ 1280 * (1250 * 2 ^ 68) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) y₀ y (by linarith only [hκ]) (by norm_num) (by norm_num)
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_at hκ (A := 1143 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by linarith only [hκ])
theorem sizedEnd_of (Q : Quantum) : SizedEnd := fun _ _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  refine ⟨fun ℓ hl W C' ld A q d h N f cap ⟨w, a, s⟩ hP c H => ?_, fun ρ hl W C' ld A q d h N f cap ⟨w, a, s⟩ hP c H => ?_⟩
  · obtain ⟨k, n5, -⟩ := entryOpen ℓ hl
    have hN := w.2.2.2.2
    have u := Q.1 ℓ hl W C' ld chosen f chosen_ok A q d h N a s
    have b : termsOpen solvers C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (172 / 2 ^ 76) :=
      whole_small hκ (low_quantum w) n5 cap (by unfold Sess.work; omega) hN H.1 fun r hr v' L =>
        opened_end hκ L hl cap hP (by omega) (H.2 r hr).1 (H.2 r hr).2.1 (H.2 r hr).2.2
    exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by subst e; exact u.2.trans (b.trans (by linarith only [hκ]))⟩
  · obtain ⟨k, n5, -⟩ := entryMasked ρ hl
    have hN := w.2.2.2.2
    have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
      have e : #C'.1 = ρ.t - 1 := C'.2; have := (row_sizes ρ hl).1; change #C'.1 < ρ.t; omega)
    have u := Q.2 ρ hl W C' ld chosen f chosen_ok A q d h N a s
    have b : termsMasked solvers C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (172 / 2 ^ 76) := whole_small hκ (low_quantum w) n5 cap
      ((Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by omega) (show ρ.K + 1 ≤ 251 by omega)).trans (by norm_num)) hN H.1 fun r hr v' L =>
      masked_end hκ L hl cap few hP (by omega) (H.2 r hr)
    have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
      ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
    exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by
      subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))⟩
theorem sizedEnd : SizedEnd := sizedEnd_of claims.2.2.1
end
namespace Idle
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
theorem take_ne (o : Out) : [] ≠ take 48 o := fun e => by
  have := congrArg List.length e
  simp only [take, List.length_take, List.length_ofFn, List.length_nil] at this; omega
theorem refused (i) {r : Bytes × Sig} (e : r.2.ct = []) : Only Any (¬ ·) (accepted i r) :=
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
theorem endOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld f e c) : EndOpen e C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => have b := dealt_only (T := Open.signer ℓ W) C' ld r f
    ⟨endBox _ _ _ (ideal_only (tries_only C' b)), (stream_zero _ (tries_only C' b)).le, fun j => (session_zero C' b j).le⟩⟩
theorem endMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f e c) : EndMasked e C' ld c (fun _ => .ret f) 0 0 :=
  ⟨hardKey C' ld f c, fun r _ => endBox _ _ _ fun i => run_quiet (P := Any) (Core.Many.toIdeal C') Any i
    ((only_sample _).bind fun _ _ => trivial) (fun j => run_quiet (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial)
      (dealt_only (T := Masked.signer ρ W) C' ld r f) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial⟩
end Idle
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound.Idle in
theorem idleEnd : IdleEnd := by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  refine ⟨⟨lines[1], by simp, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, Bound.Idle.sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (by decide), endOpen _ _ _⟩,
    rows[1], by simp, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
      ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, Bound.Idle.sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, if_pos (by decide), endMasked _ _ _⟩
end Rime.Bound
