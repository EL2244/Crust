import Rime.Mldsa87.Witness.Game.Stock
import Rime.Mldsa87.Witness.GameControls.LiveSpec
import Rime.Mldsa87.Witness.GameControls.SeizeAll
import Rime.Mldsa87.Witness.GameControls.Unit
open Common Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime
open Rime.Mldsa87.Live (toyWorld rec0 scaled_zero)
open Rime.Mldsa87.MaskedForm.Live (rowToy logMgf_zero)
theorem sizes : ∀ ρ ∈ liveRows, ρ.n ≤ 5 ∧ 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n := by decide +kernel
theorem works {ρ : Row} (few : ρ.n ≤ 5) (C h F) : Works (ρ := ρ) (toyWorld ρ.n C h F) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl, spare_toy few⟩
attribute [local irreducible] keyCheck gaussianSample in
theorem premised : Premised := by
  intro ρ m C
  obtain ⟨few, t, le⟩ := sizes ρ m
  let h : Fin ρ.n := ⟨ρ.n - 1, by omega⟩
  have fit := (rowed ρ m).fit C h
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ {h}) (n := ρ.t - 1) (by rw [card_singleton]; omega)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨toyWorld _ C h (Fw ρ), rfl, works few C h _, ⟨fun _ _ => 0, fit.piece, fun E i S _ z => ?_⟩,
    fun j => Nat.le_sub_one_of_lt j.2, ⟨⟨D, d⟩, s (mem_singleton_self _)⟩, ⟨⟨rec0 (rowToy ρ C h (Fw ρ)), [], [], []⟩⟩⟩
  have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
    by_cases m : i ∈ D.1
    · simp [m]
    · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
  rw [this]; exact fit.check i S.1
theorem won : Won := by
  intro ρ m n
  obtain ⟨few, t, le⟩ := sizes ρ m
  let h : Fin ρ.n := ⟨ρ.n - 1, by omega⟩
  obtain ⟨W, c, w, p, top, ⟨D, hD⟩, ⟨d⟩⟩ := premised ρ m (univ.erase h)
  have e : h = W.h := le_antisymm (top h) (Nat.le_sub_one_of_lt W.h.2)
  rw [e] at c
  have s := seized_holds ρ (rowed ρ m).listed n W w top D hD d
  exact ⟨.inr n, W, c, ((s ⟨2 ^ 12, 1, 1, 0, 0, 0⟩ True true).2.1 c le_rfl le_rfl le_rfl).1, w, p, top, D, d, hD,
    (s ⟨0, 0, 0, 0, 0, 0⟩ True true).1,
    fun k a b q x least weak => (((s k least weak).2.1 c a b q).2 x).2 p⟩

theorem bounded_of {X : Strings} {b : ℕ → ℕ → ℕ} (h : ∀ m < 15, (Strings.kept X m).take 256 = (List.range 256).map (b m))
    {y : Pair} (e₁ : ∀ k, 2 - ((b (k.val / 256) (k.val % 256) % 5 : ℕ) : ℤ) = y.1 k)
    (e₂ : ∀ k, 2 - ((b (7 + k.val / 256) (k.val % 256) % 5 : ℕ) : ℤ) = y.2 k) : stockPiece X = some y := by
  have get (m) (hm : m < 15) (j) (hj : j < 256) : (Strings.kept X m).getD j 0 = b m j := by
    have := congrArg (·[j]?) (h m hm)
    simp only [List.getElem?_take, if_pos hj, List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]
  rw [stockPiece, if_pos fun m hm => ?_]
  · refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
    · rw [← e₁, ← get _ (by omega) _ (by omega)]
    · rw [← e₂, ← get _ (by omega) _ (by omega)]
  · have := congrArg List.length (h m hm)
    rw [List.length_take, List.length_map, List.length_range] at this
    omega
def stockUnit : Strings := fun j y => if j.val = 0 ∧ y.val = 0 then 33 else 34
set_option maxRecDepth 100000 in
theorem bounded_unit : stockPiece stockUnit = some unit :=
  bounded_of (b := fun m j => if m = 0 ∧ j = 0 then 1 else 2) (by decide +kernel)
    (fun k => by show _ = if k.val = 0 then (1 : ℤ) else 0; split_ifs <;> omega) fun k => by rw [if_neg (by omega)]; rfl
theorem smul_unit (a : ℕ) : a • unit = spike a := by
  refine Prod.ext (funext fun i => ?_) (smul_zero (A := Vec 8 ℤ) a)
  show a • (if i.val = 0 then (1 : ℤ) else 0) = if i.val = 0 then (a : ℤ) else 0
  split <;> simp
theorem gram_spike (a : ℤ) (m : Fin 256) : gram (spike a) m = if m.val = 0 then a ^ 2 else 0 := by
  have p (l : Fin 7) : part (spike a).1 l = if l = 0 then Pi.single 0 a else 0 := by
    funext k
    show (if k.val + 256 * l.val = 0 then a else 0) = _
    by_cases e : l = 0
    · rw [if_pos e, e, Pi.single_apply]; exact if_congr (by rw [Fin.ext_iff]; simp) rfl rfl
    · rw [if_neg e, if_neg (by have : l.val ≠ 0 := fun q => e (Fin.ext q); omega)]; rfl
  have q (l : Fin 8) : part (spike a).2 l = 0 := rfl
  have c : conj (Pi.single 0 a) = Pi.single 0 a := by
    funext k; by_cases e : k = 0
    · rw [e]; exact if_pos rfl
    · rw [conj, if_neg e, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (neg_ne_zero.2 e), neg_zero]
  simp only [gram, p, q, Rime.Live.times_zero, Pi.zero_apply, sum_const_zero, mul_zero, add_zero]
  rw [sum_eq_single 0 (fun l _ e => by rw [if_neg e, Rime.Live.times_zero]; rfl) (fun n => (n (mem_univ _)).elim), if_pos rfl, c, times,
    sum_eq_single 0 (fun l _ e => by rw [Pi.single_eq_of_ne e, mul_zero]) (fun n => (n (mem_univ _)).elim), if_pos (Fin.zero_le _), sub_zero,
    Pi.single_eq_same, Pi.single_apply, ite_mul, zero_mul, sq]
  exact if_congr Fin.ext_iff rfl rfl
def lone (u : ℤ) : Vector ℤ 128 := .ofFn fun m => if m.val = 0 then u else 0
theorem lone_get (u : ℤ) (m : Fin 128) : (lone u)[m] = if m.val = 0 then u else 0 := by simp [lone]
theorem step_first (u b : ℤ) (c k) : mgfStep (lone u, b, c) k = mgfStep (.replicate 128 0, b, c) k := by
  have e (m : Fin 128) (n : m ≠ 0) : (lone u)[m] = (Vector.replicate 128 (0 : ℤ))[m] := by
    rw [lone_get, if_neg (show ¬ m.val = 0 from fun q => n (Fin.ext q))]; simp
  have v : (fun m : Fin 128 => if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min (lone u)[m] (2 ^ 27))) = fun m : Fin 128 =>
      if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min (Vector.replicate 128 (0 : ℤ))[m] (2 ^ 27)) := by
    funext m; split
    · rfl
    · next n => rw [e m n]
  have w : (fun m : Fin 128 => decide (m = 0 ∨ |(lone u)[m]| ≤ 2 ^ 27)) = fun m : Fin 128 =>
      decide (m = 0 ∨ |(Vector.replicate 128 (0 : ℤ))[m]| ≤ 2 ^ 27) := by
    funext m; by_cases n : m = 0
    · simp only [n, true_or]
    · rw [e m n]
  simp only [mgfStep, v, w]
attribute [local irreducible] mgfStep in
theorem mgf_lone (u : ℤ) : logMgf (lone u) = (1770, true) := by
  rw [← logMgf_zero, logMgf, logMgf, List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.foldl_cons, step_first]
attribute [local irreducible] logMgf gram in
theorem check_spike (nb nom lam : ℕ) (off : ℤ) (a : ℕ) (h₁ : a < 2 ^ nb)
    (h₂ : off + lam * (60 * ((a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1770 ≤ 0)
    (h₃ : 5 * 2 ^ 30 - (60 * ((a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) : keyCheck nb nom lam off (spike a) = true := by
  have g : (Vector.ofFn fun m : Fin 128 => gram (spike a) (m.castLE (by decide : 128 ≤ 256)) * (2 ^ 88 / nom) / 2 ^ 48) =
      lone ((a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) := congrArg _ (funext fun m => by
    rw [gram_spike, Fin.val_castLE]; split
    · rfl
    · rw [zero_mul, Int.zero_ediv])
  have b (u : ℤ) : (Vector.ofFn fun m : Fin 128 => (lam : ℤ) * (lone u)[m] / 2 ^ 10) = lone ((lam : ℤ) * u / 2 ^ 10) :=
    congrArg _ (funext fun m => by
      rw [lone_get]; split
      · rfl
      · rw [mul_zero, Int.zero_ediv])
  have r (u : ℤ) : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, (lone u)[m] ^ 2 = 0 :=
    sum_eq_zero fun m q => by rw [lone_get, if_neg (show ¬ m.val = 0 from fun e => (mem_erase.1 q).1 (Fin.ext e))]; rfl
  have z (u : ℤ) : (lone u)[0] = u := by simp [lone]
  have p : (a : ℤ) < 2 ^ nb := by exact_mod_cast h₁
  have p' : (0 : ℤ) < 2 ^ nb := by positivity
  simp only [keyCheck, g, spread, b, r, z, mgf_lone, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun i => ?_, fun i => by show _ ≤ (0 : ℤ) ∧ (0 : ℤ) < _; omega⟩, ⟨trivial, h₂⟩, ?_⟩
  · show _ ≤ (if i.val = 0 then (a : ℤ) else 0) ∧ (if i.val = 0 then (a : ℤ) else 0) < _; split <;> omega
  · rw [mul_zero, Int.zero_ediv]; exact mul_self_pos.2 h₃
set_option maxRecDepth 100000 in
theorem spikes : ∀ ρ ∈ rows[1] :: stockAll, ∀ a ≤ ρ.n.choose (ρ.t - 1) * ρ.L, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (spike a) = true := fun ρ m a ha =>
  have := (by decide +kernel : ∀ ρ ∈ rows[1] :: stockAll, ∀ a ≤ ρ.n.choose (ρ.t - 1) * ρ.L, a < 2 ^ ρ.nb ∧
    ρ.off + ρ.tilt * (60 * ((a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1770 ≤ 0 ∧
    5 * 2 ^ 30 - (60 * ((a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) ρ m a ha
  check_spike _ _ _ _ a this.1 this.2.1 this.2.2
attribute [local irreducible] gaussianSample stockPiece in
theorem two_strings {ρ : Row} (m : ρ ∈ rows[1] :: stockAll) : ∃ X Y, ρ.dist.draw X = some 0 ∧ ρ.dist.draw Y = some unit := by
  rcases List.mem_cons.1 m with rfl | s
  · obtain ⟨X, e⟩ := Live.zero₁
    exact ⟨X, _, e, samp_unit⟩
  · rw [of_decide_eq_true (List.mem_filter.1 s).2]; exact ⟨_, _, bounded_zero, bounded_unit⟩
theorem wide_live {ρ : Row} (m : ρ ∈ rows[1] :: stockAll) : ρ ∈ liveRows := by
  rcases List.mem_cons.1 m with rfl | s
  · exact live_of_listed (List.mem_append_left _ (by simp [rows]))
  · exact live_of_listed (List.mem_append_right _ s)
attribute [local irreducible] keyCheck PieceDist.draw in
theorem varied : Varied := by
  intro ρ m C
  obtain ⟨few, t, le⟩ := sizes ρ (wide_live m)
  obtain ⟨X, Y, hX, hY⟩ := two_strings m
  let F : Prf := fun K _ c _ => (if K 0 = 0 then X else Y) (Fin.ofNat _ c)
  let h : Fin ρ.n := ⟨ρ.n - 1, by omega⟩
  have s (key lab) : ρ.dist.draw (F.use key (.piece lab)) = some (if key 0 = 0 then 0 else unit) := by
    have : F.use key (.piece lab) = if key 0 = 0 then X else Y := by funext i; simp [Prf.use, F]
    rw [this]; split
    exacts [hX, hY]
  refine ⟨toyWorld _ C h F, rfl, works few C h F, ⟨fun key _ => if key 0 = 0 then 0 else unit, s, fun E i S _ z => ?_⟩,
    fun j => Nat.le_sub_one_of_lt j.2, 0, 1, fun lab lab' e => ?_⟩
  · have (D : PieceSet (setting ρ (toyWorld _ C h F))) : ∃ b ≤ ρ.L, (setting ρ (toyWorld _ C h F)).weight i S.1 D.1 • scaled (E D) = b • unit := by
      by_cases q : i ∈ D.1
      · exact ⟨0, by omega, by simp [q]⟩
      · obtain ⟨key, _, e⟩ := z D q
        have w : (setting ρ (toyWorld _ C h F)).weight i S.1 D.1 ≤ ρ.L := (if_pos q).trans_le (Nat.div_le_self _ _)
        by_cases k : key 0 = 0
        · exact ⟨0, by omega, by rw [e.trans (if_pos k), scaled_zero, smul_zero, zero_smul]⟩
        · exact ⟨_, w, by rw [e.trans (if_neg k)]; exact congrArg _ (Prod.ext rfl (funext fun _ => mul_zero _))⟩
    choose b le e using this
    have c : Fintype.card (PieceSet (setting ρ (toyWorld _ C h F))) = ρ.n.choose (ρ.t - 1) := by
      show Fintype.card {D : Finset (Fin ρ.n) // #D = ρ.t - 1} = _; simp
    rw [shareOf, sum_congr rfl fun D _ => e D, ← sum_smul, smul_unit]
    exact spikes ρ m _ ((sum_le_card_nsmul _ _ ρ.L fun D _ => le D).trans (by rw [card_univ, c]; rfl))
  · have := (s 0 lab).symm.trans (e.trans (s 1 lab'))
    rw [if_pos (by rfl), if_neg (by decide)] at this
    exact zero_ne_one (congrFun (congrArg Prod.fst (Option.some.inj this)) 0)
theorem at_rows : Rowed := ⟨premised, varied, won⟩
end Rime.Mldsa87.MaskedForm.Witness.Controls
