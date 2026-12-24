import Refine.GlazeNamed.Proof.Game.Links
/-! # Lemmas for Pool1: lists, roots and requests -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem mapM_each {α : Type} [Inhabited α] {f : ℕ → Run α} : ∀ {n} {y : List α}, ((List.range n).mapM f).Gives y →
    y.length = n ∧ ∀ k < n, (f k).Gives y[k]!
  | 0, y, h => by rw [List.range_zero, List.mapM_nil, run_pure] at h; simp [← h]
  | n + 1, y, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [run_bind, run_pure, List.mapM_cons, List.mapM_nil] at h
    obtain ⟨a, ha, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨l, e⟩ := mapM_each ha
    refine ⟨by simp [l], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [show (a ++ [b])[k]! = a[k]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l ▸ c)]]; exact e k c
    · rw [show (a ++ [b])[k]! = b by simp [← l]]; exact hb

theorem root_length (H : Hash) (l : List Bytes) (h : 2 ≤ l.length) : (root (levels H l)).length = 64 := by
  obtain ⟨d, hd⟩ : ∃ d, depth l.length = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by omega) h)).symm⟩
  have le : l.length ≤ 2 ^ (d + 1) := hd ▸ Nat.le_pow_clog (by omega) _
  have two := iterate_up_length H d (d + 1) (l ++ .replicate (2 ^ (d + 1) - l.length) (.replicate 64 0)) (by simp; omega) (by omega)
  simp only [root, levels, hd, List.length_map, List.length_range, Nat.add_sub_cancel]
  rw [getElem!_pos _ (d + 1) (by simp), List.getElem_map, List.getElem_range, Function.iterate_succ_apply', up, two]
  simp [node, Mldsa.read]

theorem admit_request {σ : Signer} {m id set blocks coins} (h : admit O Γ κ σ m = .ok (id, set, blocks, coins)) :
    id.length = 32 ∧ m = id ++ two set.length ++ (set.map two).flatten ++ two blocks := by
  unfold admit at h
  obtain ⟨⟨id', set', blocks'⟩, hp, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, ex_pure, exists_const, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, -, held, -, -, -, rfl, rfl, rfl, -⟩ := h
  rw [Parse.all_ok] at hp
  simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq] at hp
  obtain ⟨_, _, h0, t, _, ht, _, _, ⟨rfl, rfl⟩, x, _, hx, n, _, hn, ⟨rfl, rfl, rfl⟩, rfl⟩ := hp
  have l := Parse.many_shape hx
  refine ⟨(Parse.take_le h0).1, ?_⟩
  have e : (x.map Rust.number).map two = x := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id x]
    exact List.map_congr_left fun b hb => by have := le_number b; rwa [l.2.1 b hb] at this
  rw [Parse.take_eq h0, Parse.num_eq ht, Parse.many_eq hx, Parse.num_eq hn, e, List.length_map, l.1]
  simp [two]

theorem ofFn_take (x : List ℤ) (n : ℕ) (h : n ≤ x.length) : List.ofFn (fun j : Fin n => x[j.val]!) = x.take n :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    have : i < x.length := by simp at h1; omega
    simp [this]
end Refine.Glaze.Play
