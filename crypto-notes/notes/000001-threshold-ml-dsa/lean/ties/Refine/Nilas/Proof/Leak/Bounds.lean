import Refine.Nilas.Proof.Leak.Top
import Refine.Nilas.Proof.Leak.Coins
import Refine.Nilas.Proof.Game.Rows
import Refine.Nilas.Proof.Seeded.Rows
/-! # The bounds on the code with leaks -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Refine.Nilas.Leaky
open Common ShortLived Finset Real
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few fewQ forger mainTerms
  Carried Secure SecureU SecureStock classical_le quantum_le sum_row secure_of secureStock_of secureU_of root_le
variable {Y : Setting}

theorem secure_of (hc : Carried) (hb : Nilas.Leak.Bound) (hv : Nilas.Leak.BoundRules) (hr : ShortLived.RowsFit) : Secure :=
  fun Y C n qS U w qI A ok hI hA =>
    have ⟨c, _, m, k, b⟩ := hc Y C n A ok
    have fit := (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1
    ⟨fun q hq => c.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hb Y.P Y.I _ _ _ n q qS U w qI _ fit hI (m _ _ _ hA) (k q hq))) _),
      fun v h => c.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hv Y.P Y.I _ _ _ n qS U w qI _ v fit hI (m _ _ _ hA) (b v h))) _)⟩

section Rows
open ShortLived.Rows Nilas.Rows
variable (ok : Y.Ok) (n U : ℕ) (B : Nilas.Leak.Adversary Y.P Y.I)
def lattices : ℝ := ∑ u ∈ range U, (max 0 (World.rom.mlwe65 (toKey Y.row.widths (Nilas.Leak.toCore Y.P Y.I n U u B))) +
  World.rom.stmsis65 (toSis Y.row.widths (Nilas.Leak.toCore Y.P Y.I n U u B)))
include ok
theorem sum_row {x e : ℝ} (h : x ≤ e) : ∑ u ∈ range U, (x + Nilas.Leak.latticeAt Y.P Y.I Y.row.widths (1 / 2 ^ 77) n U u B) ≤
    1.004 * lattices n U B + U * e :=
  sum_le _ _ _ fun _ => (add_le_add h (lattice_row (List.mem_of_find?_eq_some ok) Y.T _ (stmsis_nonneg _))).trans_eq (add_comm ..)
theorem classical_le {q₀ qS₀ m qI : ℕ} (hN : Nilas.calls Y.P n (q₀ + Nilas.Leak.extra Y.P qS₀ qI) (2 * qS₀ + n) m qI ≤ 2 ^ 128)
    (hU : U ≤ 2 ^ 40) : Nilas.Leak.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n q₀ qS₀ U m qI B ≤
      Nilas.Leak.outside Y.P Y.I n m B + 1.004 * lattices n U B + 1 / 2 ^ 203 := by
  simp only [Nilas.Leak.classicalSide]
  generalize q₀ + Nilas.Leak.extra Y.P qS₀ qI = q at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ Nilas.calls Y.P n q qS m qI := by unfold Nilas.calls; nlinarith [Nat.zero_le (Y.P.T * qI), Nat.zero_le (m * qI)]
  set N := Nilas.calls Y.P n q qS m qI
  obtain ⟨h0, h1⟩ := handles_le ok U
  have c1 := Code.cap_le ok
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : Nilas.handles Y.P U ≤ 2 ^ 40 * 4641 := by linarith
  have e1 : (N * (2 * N + Nilas.handles Y.P U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 512 := by gcongr
  have e2 : (Nilas.handles Y.P U * (N + Nilas.handles Y.P U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 4641 * (2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 384 := by gcongr
  have e3 : (Y.P.cap * (N + 4 * Y.P.cap + 8 * m + 4) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 128 + 4 * 4640 + 8 * 2 ^ 128 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := sum_row ok n U B e3
  linarith
theorem quantum_le {q d h qS₀ m qI N : ℕ}
    (hN : q + h + (Nilas.own Y.P n (2 * qS₀ + n) m qI + Nilas.Leak.extra Y.P qS₀ qI) ≤ N) (hd : d ≤ q) (hU : U ≤ N) (hN' : N ≤ 2 ^ 256) :
    Nilas.Leak.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS₀ U m qI B (Rules.quantum q d h) ≤
      Nilas.Leak.outside Y.P Y.I n m B + 1.006 * lattices n U B + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 := by
  simp only [Nilas.Leak.rulesSide]
  generalize Nilas.Leak.extra Y.P qS₀ qI = e at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ Nilas.own Y.P n qS m qI ∧ 40 ≤ Nilas.own Y.P n qS m qI := by
    unfold Nilas.own; constructor <;> nlinarith [Nat.zero_le (Y.P.T * qI), Nat.zero_le (m * qI)]
  set o := Nilas.own Y.P n qS m qI
  obtain ⟨h0, h1⟩ := handles_le ok U
  set H := Nilas.handles Y.P U
  have c1 := Code.cap_le ok
  have c0 : (0 : ℝ) ≤ Y.P.cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + e) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN₁ : q + h + (o + 1 * e) ≤ N := by omega
  have g1 := factor_le (d := d) hN₁
  have g2 := collide_le hN₁ hd
  have g3 : (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN₁ (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 (o + 1 * e) (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le hN₁ (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under id e).under (fun k => max k 2) o).set 1 (4 * Y.P.cap + 8 * m + 4) Y.P.cap
      (Y.P.cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      push_cast
      rw [show max (1 : ℝ) 2 = 2 from max_eq_right one_le_two]
      linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := sum_row ok n U B g6
  have p : 0 ≤ lattices n U B := sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
  refine (add_le_add le_rfl (root_le (y := 1.004 * lattices n U B + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512) (add_le_add (add_le_add (add_le_add s g4) g1) g5) (by positivity) g3')).trans ?_
  have k : ((Rules.quantum q d h).under id e).collide 1 o (1 / 2 ^ 512) = (Rules.quantum q d h).collide 1 (o + 1 * e) (1 / 2 ^ 512) := rfl
  linarith
end Rows
theorem secureStock_of (h : Secure) : SecureStock := by
  intro Y G Λ S n qS U w qI ok hK hI mat e
  have out (A : Adversary Y) (f) : Nilas.Leak.outside Y.P Y.I n w (toLeak mat A) + f * lattices n U (toLeak mat A) ≤
      mainTerms Λ G n U w f (toLeak mat A) :=
    add_le_add_left (add_le_add_left (sum_le_sum fun p _ => (unseen_leak p n mat A _).trans_le (euf_le hK _)) _) _
  exact ⟨fun A q hA hq hN hU => ((h Y (S.calls hK) n qS U w qI A ok hI hA).1 q hq).trans (add_le_add_left
      (ENNReal.ofReal_le_ofReal ((classical_le ok n U _ hN hU).trans (add_le_add_left (out A _) _))) _),
    fun A q d hh N caps hA hN hd hU hN' => ((h Y (S.calls hK) n qS U w qI A.shadow ok hI hA).2 _
      ((Hop.rulesMeet _ _ _ _ _).2 A q d hh caps)).trans (add_le_add_left (ENNReal.ofReal_le_ofReal
        ((quantum_le ok n U _ hN hd hU hN').trans (add_le_add_left (add_le_add_left (out _ _) _) _))) _)⟩

/-! ## Theorem B of proofs/nilas.md -/
theorem chance_few (C : Outside Y) (n : ℕ) (A : Adversary Y) : chance true C n (few A) = chance true C n A := by
  have e (g) : game true C g n (few A) = game true C g n A := by
    unfold game
    congr 1; funext a; congr 1; funext coins
    generalize (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) = e
    rcases e with _ | ps
    · rfl
    show Prog.bind (Prog.serve _ (Prog.bind _ fun o => .ret (Output.drop 1 o)) _) _ = Prog.bind _ _
    rw [Nilas.U.Dropped.serve_map, Nilas.U.Dropped.assoc]
    congr 1; funext r
    refine congrArg Prog.ret (propext ((wins_drop (C.runs g a).1 1 r.1 (touched r.2)).trans ⟨fun h => h.elim .inl (·.2), fun w => ?_⟩))
    by_cases c : r.1.Few 1
    · exact .inr ⟨c, w⟩
    · exact .inl ((wins_refused (C.runs g a).1 (fun d => c fun _ k => List.nodup_iff_count_le_one.1 d.2 k) _).1 w)
  simp only [chance, e]
def fewLayer : Layer (Input Y) (Reply (Y := Y)) Output (Input Y) (Reply (Y := Y)) Output :=
  ⟨Unit, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ()), fun x s => up ((·, s) <$> call x), fun o _ => pure (o.drop 1)⟩
theorem bounds_few (A : Adversary Y) (v : Rules) (h : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle (few A) := by
  have run : fewLayer.run A = few A := by
    funext i
    have s (p : Prog (Move Y) Reply Output) : (p.serve (fun x (s : Unit) => up ((·, s) <$> call x)) ()).bind
        (fun r => pure (r.1.drop 1)) = up (Output.drop 1 <$> p) := by
      induction p with
      | ret a => rfl
      | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
      | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
    have e : fewLayer.run A i = aside (fun _ => .pure ()) (up (Output.drop 1 <$> A i)) := by rw [← s]; rfl
    rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
  rw [← run]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ fewLayer Move.isOracle Move.isOracle id (fun x s hx => ?_) ⟨()⟩ A v 0 (fun i => ?_) h
  · rcases x with x | _ <;> [cases x; skip] <;> cases hx
    next z => exact ⟨.ask (.inl (.inl (.point z))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show fewLayer.Mine _ _ (A i) () 0
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r
      · rw [Bool.not_eq_true] at hx
        refine ⟨?_, fun r => Hop.Pass.mine_mono (ih r) (Nat.zero_le _)⟩
        show (Move.isOracle x).toNat ≤ 0
        rw [hx]; rfl
open Nilas.U.Dropped in
theorem secureU_of (hc : Carried) (hb : Nilas.Leak.BoundU) (hv : Nilas.Leak.BoundRulesU) (hr : ShortLived.RowsFit)
    (hs : Many.RowsSplit) : SecureU := by
  refine (and_iff_left_of_imp fun one => ?_).2 fun Y C n qS U w qI A ok hI hA => ?_
  swap
  · exact
    have row := List.mem_of_find?_eq_some ok
    have ⟨_, c, m, k, b⟩ := hc Y C n (few A) ok
    have hA' : Moves (few A) qS U w := fun i => ⟨calls_map _ _ _ _ (hA i).1, calls_map _ _ _ _ (hA i).2.1,
      leaves_map' _ _ _ (fun o e => by unfold Output.drop; split_ifs <;> exact e) _ (hA i).2.2⟩
    have rank : Nilas.Leak.Ranked 1 (toLeak C.mat (few A)) := fun i l => leaves_serve (P := Output.Few 1) _ _
      (fun r l ok k => by convert l ok k; rfl) _ (leaves_map' (fun _ => True) _ _ (fun o _ => few_drop 1 o) _ (leaves_all _)) _
    ⟨fun q hq => (chance_few C.toOutside n A ▸ c).trans (add_le_add_left
        (ENNReal.ofReal_le_ofReal (hb Y.P Y.I _ _ _ _ n 1 q qS U w qI _ (hr Y.row row Y.row.cap).1 (hs Y.row row _ le_rfl).1 hI
          (m _ _ _ hA') (k q fun i => calls_map _ _ _ _ (hq i)) rank)) _),
      fun v h => (chance_few C.toOutside n A ▸ c).trans (add_le_add_left (ENNReal.ofReal_le_ofReal
        (hv Y.P Y.I _ _ _ _ n 1 qS U w qI _ v (hr Y.row row Y.row.cap).1 (hs Y.row row _ le_rfl).1 hI (m _ _ _ hA') rank
          (b v (bounds_few A v h)))) _)⟩
  refine ⟨fun Y G Λ S n q qS U w qI A ok hK hI hA hq hN hU => ((one Y (S.calls hK) n qS U w qI A ok hI hA).1 q hq).trans
    (add_le_add_left (ENNReal.ofReal_le_ofReal ((AnyKeys.classical_le (List.mem_of_find?_eq_some ok) Y.T Y.I n 1 U _ hN hU).trans ?_)) _),
    fun Y G Λ S n qS U w qI q d h C N A ok hK hI caps hA hC hN hd hU hN' => ((one Y (S.calls hK) n qS U w qI A.shadow ok hI hA).2 _
      ((Hop.rulesMeet _ _ _ _ _).2 A q d h caps)).trans (add_le_add_left (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq rfl)
        ((AnyKeys.quantum_under (List.mem_of_find?_eq_some ok) Y.T Y.I n 1 U _ hC hN hd hU hN').trans ?_))) _)⟩
  · rw [Nat.cast_one, one_mul]
    exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
      (sum_le_sum fun p _ => (unseen_gather p n _ _ _).trans_le (euf_le hK _)) _) _) _) _) _
  · rw [Nat.cast_one, one_mul, fewQ_shadow]
    exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
      (sum_le_sum fun p _ => (unseen_gather p n _ _ _).trans_le (euf_le hK _)) _) _) _) _) _) _
end Refine.Nilas.Leaky
