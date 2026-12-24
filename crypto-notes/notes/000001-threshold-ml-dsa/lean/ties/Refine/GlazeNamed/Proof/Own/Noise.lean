import Refine.GlazeNamed.Statement.Installed
import Refine.GlazeNamed.Proof.Game.Twist
import Refine.GlazeNamed.Proof.Game.Fair
/-! # The noises of a trial, read from its stream -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {α : Type}

theorem firstKept_congr {w : ℕ} {k k' : Bytes → Option α} {f : Flow} (h : ∀ j, k (read f j w) = k' (read f j w)) (i : ℕ) :
    firstKept w k f i = firstKept w k' f i := by
  unfold firstKept
  simp only [h]
theorem pair_words (f : Flow) (i : ℕ) : Rotation.pair f i = (words f i).map fun y => (Spec.pair y.1, y.2) := by
  rw [words, Tb.firstKept_map (g := Spec.pair) (fun _ => rfl), Rotation.pair]
  refine firstKept_congr (fun j => ?_) i
  have s (b : Bytes) (h : b.length = 8) : number b % 2 ^ 64 = number b := Nat.mod_eq_of_lt (by have := number_lt b; rw [h] at this; omega)
  split
  · rw [Option.map_some, pair_eq, Fin.val_ofNat, Fin.val_ofNat, s _ (by simp [Mldsa.read]), s _ (by simp [Mldsa.read])]
  · rfl
theorem words_big {f i y} (h : words f i = some y) : 2 ^ 28 ≤ y.1.1.val := by
  obtain ⟨y, j⟩ := y
  obtain ⟨u, e, -⟩ := firstKept_mem h
  split at e
  · rename_i c
    have := number_lt ((read f u 16).take 8)
    rw [← Option.some.inj e, Fin.val_ofNat, Nat.mod_eq_of_lt (by rw [show ((read f u 16).take 8).length = 8 by simp [Mldsa.read]] at this; omega)]
    exact c
  · cases e
/-- Draws in a row split at each place. -/
theorem draws_split {d : ℕ → Option (α × ℕ)} {a i : ℕ} : ∀ {b x j}, draws d (a + b) i = some (x, j) →
    ∃ m, draws d a i = some (x.take a, m) ∧ draws d b m = some (x.drop a, j)
  | 0, x, j, h => have l : x.length ≤ a := (draws_length h).le
    ⟨j, by rw [List.take_of_length_le l]; exact h, by rw [List.drop_of_length_le l]; rfl⟩
  | b + 1, x, j, h => by
    obtain ⟨⟨y, k⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (draws d (a + b) i).bind _ = _ from h)
    obtain ⟨⟨z, l⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    cases h4
    obtain ⟨m, e1, e2⟩ := draws_split h1
    have len : a ≤ y.length := by have := draws_length h1; simp at this; omega
    refine ⟨m, by rw [List.take_append_of_le_length len]; exact e1, ?_⟩
    show (draws d b m).bind _ = _
    rw [e2, Option.bind_some, List.drop_append_of_le_length len]
    show (d k).bind _ = _
    rw [h3]; rfl
theorem flat_pairs (ps : List (ℤ × ℤ)) (n : ℕ) (h : n / 2 < ps.length) :
    (ps.flatMap fun g => [g.1, g.2])[n]? = some (if n % 2 = 0 then ps[n / 2].1 else ps[n / 2].2) := by
  induction ps generalizing n with
  | nil => simp at h
  | cons p ps ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have e : (n + 2) / 2 = n / 2 + 1 := by omega
      have := ih n (by rw [e] at h; simpa using h)
      simp only [e, List.getElem_cons_succ, Nat.add_mod_right, ← this]
      simp
/-- One noise, from 128 pairs of words. -/
theorem noise_words {f i W j} (h : draws (words f) 128 i = some (W, j)) (dev : ℕ) :
    ∃ y, Centred.noise dev f i = some (y, j) ∧ ∀ p : Fin 256, y[p.val]! = Named.noise dev (fun t => W.getD t 0) p := by
  have l : W.length = 128 := draws_length h
  refine ⟨_, by rw [Centred.noise, funext (pair_words f), draws_map, h]; rfl, fun p => ?_⟩
  have := p.isLt
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, flat_pairs _ _ (by rw [List.length_map]; dsimp only; omega), Named.noise, List.getElem_map,
    List.getD_eq_getElem _ _ (by dsimp only; omega)]
  rfl
/-- The noises of the k rows. -/
theorem noises_words {f} (dev : ℕ → ℕ) : ∀ k {i W j}, draws (words f) (k * 128) i = some (W, j) →
    ∃ es, (List.range k).foldlM (fun (es, i) a => (Centred.noise (dev a) f i).map fun (e, i) => (es ++ [e], i)) ([], i) = some (es, j) ∧
      es.length = k ∧ ∀ a < k, ∀ p : Fin 256, (es[a]!)[p.val]! = Named.noise (dev a) (fun t => W.getD (128 * a + t) 0) p
  | 0, i, W, j, h => by rw [Nat.zero_mul] at h; cases h; exact ⟨[], rfl, rfl, nofun⟩
  | k + 1, i, W, j, h => by
    rw [Nat.succ_mul] at h
    obtain ⟨m, h1, h2⟩ := draws_split h
    obtain ⟨es, e1, len, e2⟩ := noises_words dev k h1
    obtain ⟨y, e3, e4⟩ := noise_words h2 (dev k)
    refine ⟨es ++ [y], by rw [List.range_succ, List.foldlM_append, e1]; simp [e3], by simp [len], fun a ha p => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | rfl
    · rw [List.getElem!_eq_getElem?_getD (l := es ++ [y]), List.getElem?_append_left (len ▸ c), ← List.getElem!_eq_getElem?_getD, e2 a c]
      refine congrArg (Named.noise _ · p) (funext fun t => ?_)
      have := t.isLt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem!_eq_getElem?_getD (l := es ++ [y]), List.getElem?_append_right len.le, len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, e4]
      refine congrArg (Named.noise _ · p) (funext fun t => ?_)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_comm]

end Refine.Glaze.Play
