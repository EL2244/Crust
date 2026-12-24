import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Controls.SeizeAll
import Rime.Witness.Gaussian.Unit
import Rime.Witness.Live.SignBase
import Rime.Witness.Stock.Spec
noncomputable section
namespace Rime.Witness.Stock
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Live Rime.Model Rime.Witness.Controls
theorem sizes : ∀ ρ ∈ liveRows, ρ.n ≤ 5 ∧ 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n := by decide +kernel
theorem works {ρ : Row} (few : ρ.n ≤ 5) (C h F) : Works (ρ := ρ) (toyWorld ρ.n C h F) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl, spare_toy few⟩
attribute [local irreducible] keyCheck gaussianSample in
theorem premised : Premised := by
  intro ρ m C
  obtain ⟨few, t, le⟩ := sizes ρ m
  let F := toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => dvWidth) fun _ => 0
  let h : Fin ρ.n := ⟨ρ.n - 1, by omega⟩
  have fit := rowToy_live ρ m C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ {h}) (n := ρ.t - 1) (by rw [card_singleton]; omega)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨toyWorld _ C h F, rfl, works few C h F, ⟨fun _ _ => 0, fit.piece, fun E i S _ z => ?_⟩, fun j => Nat.le_sub_one_of_lt j.2,
    ⟨⟨D, d⟩, s (mem_singleton_self _)⟩, ⟨⟨rec0 (rowToy ρ C h F), [], [], []⟩⟩⟩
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
  have s := seized_holds ρ (live_listed m) n W w top D hD d
  exact ⟨.inr n, W, c, ((s ⟨2 ^ 12, 1, 1, 0, 0, 0⟩ True true).2.1 c le_rfl le_rfl le_rfl).1, w, p, top, D, d, hD,
    (s ⟨0, 0, 0, 0, 0, 0⟩ True true).1,
    fun k a b q x least weak => (((s k least weak).2.1 c a b q).2 x).2 p⟩

def stockUnit : Strings := fun j y => if j.val = 0 ∧ y.val = 0 then 67 else 68
set_option maxRecDepth 100000 in
theorem bounded_unit : stockPiece stockUnit = some unit :=
  bounded_of (b := fun m j => if m = 0 ∧ j = 0 then 3 else 4) (by decide +kernel)
    (fun k => by show _ = if k.val = 0 then (1 : ℤ) else 0; split_ifs <;> omega) fun k => by rw [if_neg (by omega)]; rfl
attribute [local irreducible] logMgf gram in
theorem check_spike (nb nom lam : ℕ) (off : ℤ) (a : ℕ) (h₁ : a < 2 ^ nb)
    (h₂ : off + lam * (49 * ((a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1176 ≤ 0)
    (h₃ : 4 * 2 ^ 30 - (49 * ((a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) : keyCheck nb nom lam off (spike a) = true := by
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
theorem spikes : ∀ ρ ∈ liveRows, ∀ a ≤ ρ.n.choose (ρ.t - 1) * ρ.L, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (spike a) = true := fun ρ m a ha =>
  have := (anyK (by decide +kernel) fun _ _ h => h : ∀ ρ ∈ liveRows, ∀ a ≤ ρ.n.choose (ρ.t - 1) * ρ.L, a < 2 ^ ρ.nb ∧
    ρ.off + ρ.tilt * (49 * ((a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1176 ≤ 0 ∧
    4 * 2 ^ 30 - (49 * ((a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) ρ m a ha
  check_spike _ _ _ _ a this.1 this.2.1 this.2.2
attribute [local irreducible] gaussianSample stockPiece in
theorem two_strings {ρ : Row} (m : ρ ∈ liveRows) : ∃ X Y, ρ.dist.draw X = some 0 ∧ ρ.dist.draw Y = some unit := by
  have w := (by decide +kernel : ∀ ρ ∈ liveRows, ρ.dist = .uniform ∨ ((ρ.vp1, 256), ρ.vp2, 256) ∈ widths) ρ m
  have u := anyK unit_rows (fun _ _ h => h) ρ m
  rcases ρ with ⟨t, n, d, K, V, hidden, L, nom, lam, off, nb⟩
  cases d with
  | uniform => exact ⟨_, _, bounded_zero, bounded_unit⟩
  | gauss a b => exact ⟨_, _, samp_zeroStr ((a, 256), b, 256) (w.resolve_left nofun), samp_unit_at a b (wide_all (a, b) (u.resolve_left nofun))⟩
attribute [local irreducible] keyCheck PieceDist.draw in
theorem varied : Varied := by
  intro ρ m C
  obtain ⟨few, t, le⟩ := sizes ρ m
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
end Rime.Witness.Stock
