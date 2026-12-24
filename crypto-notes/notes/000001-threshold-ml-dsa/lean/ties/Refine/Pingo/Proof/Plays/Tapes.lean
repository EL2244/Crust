import Refine.Pingo.Statement.Apart
import Refine.Pingo.Proof.Plays.Check
import Refine.Pingo.Proof.OneToOne
/-! # Cells and the bits that they read -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

theorem read_same {f f' : Flow} {a n : ℕ} (h : ∀ i < n, f (a + i) = f' (a + i)) (p m : ℕ) (h1 : a ≤ p) (h2 : p + m ≤ a + n) : read f p m = read f' p m :=
  congrArg ofFn (funext fun j => by have := h (p + j - a) (by omega); rwa [show a + (p + j - a) = p + j by omega] at this)
theorem byte_same {f f' : Flow} {a n : ℕ} (h : ∀ i < 8 * n, bitsOf f (8 * a + i) = bitsOf f' (8 * a + i)) (i : ℕ) (hi : i < n) : f (a + i) = f' (a + i) :=
  Fin.ext (Nat.eq_of_testBit_eq fun t => by
    by_cases c : t < 8
    · have := h (8 * i + t) (by omega)
      simp only [bitsOf, show (8 * a + (8 * i + t)) / 8 = a + i by omega, show (8 * a + (8 * i + t)) % 8 = t by omega] at this
      exact this
    · have big (x : Fin 256) : x.val < 2 ^ t := x.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow (big _), Nat.testBit_lt_two_pow (big _)])
theorem draw_same {f f' : Flow} {a : ℕ} (h : ∀ i < 256, bitsOf f (8 * a + i) = bitsOf f' (8 * a + i)) : drawF f a = drawF f' a := by
  rw [drawF, drawF, read_same (byte_same (n := 32) h) a 32 le_rfl le_rfl]
theorem from_same {f f' : Flow} {m e k} (hk : m[e]! = k) (h : ∀ i < Masks.width (k + 43), bitsOf f (place m e + i) = bitsOf f' (place m e + i)) :
    World.from256 f m e = World.from256 f' m e := funext fun i => by
  simp only [World.from256, hk]
  by_cases c : i.val < Masks.width (k + 43)
  · rw [h _ c]
  · simp [c]
theorem kappa_size (t : Fin 128) : (List.replicate 128 Relation.kappaSize)[t.val]! = 14 := by
  rw [getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl
theorem late_length : (sizes.drop 258).length = 53 := by rw [List.length_drop, sizes_length]

theorem readsTape : ReadsTape := fun _ W b c s t s' t' => by
  rcases c with ⟨pid, n, k, p, l⟩ | (⟨pid, n, i, e⟩ | ⟨pid, n, i, e⟩ | ⟨ct, k, i, e⟩) | (⟨ct, k, i, m⟩ | lst | ⟨vw, i⟩ | ⟨vw, i⟩ | ⟨vw, i⟩) | ⟨ct, p, i⟩ | vw <;>
    simp only [World.spot, World.cell] <;> intro h
  · exact (h 0 Nat.one_pos).1
  · exact from_same (kappa_size e) fun i hi => (h i hi).1
  · exact from_same (leaf_size e).1 fun i hi => (h i hi).1
  · exact from_same (later_size e).1 fun i hi => (h i hi).1
  · rw [element, element, late_length]
    exact draw_same fun i hi => by have := (h i hi).1; rwa [show ∀ a b : ℕ, 64 * a + 256 * b = 8 * (8 * a + 32 * b) from fun _ _ => by ring] at this
  · exact draw_same (a := 0) fun i hi => (h i hi).1
  · exact draw_same fun j hj => by have := (h j hj).1; rwa [show ∀ b : ℕ, 256 * b = 8 * (32 * b) from fun _ => by ring] at this
  · exact draw_same fun j hj => by have := (h j hj).1; rwa [show ∀ b : ℕ, 256 * b = 8 * (32 * b) from fun _ => by ring] at this
  · exact draw_same fun j hj => by have := (h j hj).2; rwa [show ∀ b : ℕ, 256 * b = 8 * (32 * b) from fun _ => by ring] at this
  · rw [read_same (byte_same (a := 0) (n := 32) fun j hj => (h j hj).2) 0 32 le_rfl le_rfl]
  · refine congrArg Seeds.vector (funext fun x => ?_)
    rw [read_same (byte_same (a := 0) (n := 12800) fun j hj => (h j hj).2) _ 10 (by omega) (by have := x.2; omega)]

theorem input_inj {d d' : Dig} {n n' : List ℕ} (h : input (ofFn d) n = input (ofFn d') n') (h1 : ∀ k ∈ n, k < 2 ^ 16) (h2 : ∀ k ∈ n', k < 2 ^ 16) :
    d = d' ∧ n = n' := by
  have := @oneToOne.2.1 (ofFn d, n) ⟨List.length_ofFn, h1⟩ (ofFn d', n') ⟨List.length_ofFn, h2⟩ h
  exact ⟨List.ofFn_injective (congrArg Prod.fst this), congrArg Prod.snd this⟩
theorem pair_small {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) : ∀ k ∈ [a, b], k < 2 ^ 16 := by simp only [List.forall_mem_cons]; exact ⟨ha, hb, nofun⟩
theorem place_apart (m : List ℕ) {i j : ℕ} (h : i < j) (hi : i < m.length) : place m i + Masks.width (m[i]! + 43) ≤ place m j := by
  have e : place m (i + 1) = place m i + Masks.width (m[i]! + 43) := by
    rw [place, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, getElem!_pos m i hi]; simp [place]
  rw [← e]
  exact List.Sublist.sum_le_sum ((List.take_sublist_take_left h).map _) fun _ _ => Nat.zero_le _
theorem pieces_clear (m : List ℕ) {i j k l : ℕ} (hi : i < m.length) (hj : j < m.length) (hk : m[i]! = k) (hl : m[j]! = l) :
    i = j ∨ Clear (place m i, Masks.width (k + 43)) (place m j, Masks.width (l + 43)) := by
  rcases Nat.lt_trichotomy i j with c | c | c
  exacts [.inr (.inl (hk ▸ place_apart m c hi)), .inl c, .inr (.inr (hl ▸ place_apart m c hj))]
theorem later_at (e : Later) : 258 ≤ e.index ∧ e.index < 311 := ⟨(by decide +kernel : ∀ e : Later, 258 ≤ e.index) e, index_lt (.inr e)⟩
variable (A : W.Agree)
include A
theorem party_small (i : Party Γ) : i.val < 2 ^ 16 :=
  i.2.trans_le ((by decide : ∀ r ∈ Coin.rows.take 10, r.N ≤ 2 ^ 16) _ A.row)
theorem named_inj {d d' : Dig} {b b' : Serial} {i i' : Party Γ} (h : World.named d b i = World.named d' b' i') : d = d' ∧ b = b' ∧ i = i' := by
  obtain ⟨e1, e2⟩ := input_inj h (pair_small b.2 (party_small A i)) (pair_small b'.2 (party_small A i'))
  simp only [List.cons.injEq, and_true, Fin.val_inj] at e2
  exact ⟨e1, e2⟩
theorem slots_clear {b : ℕ} {i i' : Party Γ} (h : ∃ a, W.L.S (Γ.seat W.K.j b a) = i) (h' : ∃ a, W.L.S (Γ.seat W.K.j b a) = i') :
    i = i' ∨ Clear (256 * W.slotOf b i, 256) (256 * W.slotOf b i', 256) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨a', rfl⟩ := h'
  rw [slotOf_seat A, slotOf_seat A]
  by_cases e : a = a'
  · exact .inl (by rw [e])
  · have : a.val ≠ a'.val := fun q => e (Fin.ext q)
    exact .inr (by simp only [Clear]; omega)
omit A

theorem cellsApart : CellsApart := fun Γ W b c c' A hc hc' h => by
  have fold (e : Later) (n : ℕ) : place (sizes.drop 258) (e.index - 258) + Masks.width (e.size + 43) ≤
      64 * ((place (sizes.drop 258) 53 + 63) / 64) + 256 * n := by
    have := later_at e
    have := place_apart (sizes.drop 258) (i := e.index - 258) (j := 53) (by omega) (by rw [late_length]; omega)
    rw [(later_size e).1] at this
    omega
  rcases c with ⟨pid, n, k, p, l⟩ | (⟨pid, n, i, e⟩ | ⟨pid, n, i, e⟩ | ⟨ct, k, i, e⟩) | (⟨ct, k, i, m⟩ | lst | ⟨vw, i⟩ | ⟨vw, i⟩ | ⟨vw, i⟩) | ⟨ct, p, i⟩ | vw <;>
  rcases c' with ⟨pid', n', k', p', l'⟩ | (⟨pid', n', i', e'⟩ | ⟨pid', n', i', e'⟩ | ⟨ct', k', i', e'⟩) |
    (⟨ct', k', i', m'⟩ | lst' | ⟨vw', i'⟩ | ⟨vw', i'⟩ | ⟨vw', i'⟩) | ⟨ct', p', i'⟩ | vw' <;>
    simp only [World.spot, Prod.mk.injEq, String.reduceEq, false_and, true_and, List.ofFn_injective.eq_iff] at h ⊢
  · obtain ⟨rfl, e2⟩ := input_inj h (by simp) (by simp)
    obtain rfl : n = n' := Fin.ext (List.cons.inj e2).1
    obtain ⟨a, ha⟩ := hc
    obtain ⟨a', ha'⟩ := hc'
    obtain rfl : Γ.seat W.K.j n a = p := ha
    obtain rfl : Γ.seat W.K.j n a' = p' := ha'
    rw [slotOf_seat A, slotOf_seat A]
    by_cases q : k.val * Γ.row.active + a.val = k'.val * Γ.row.active + a'.val ∧ l = l'
    · have pos : 0 < Γ.row.active := a.pos
      have e1 := congrArg (· / Γ.row.active) q.1
      have e3 := congrArg (· % Γ.row.active) q.1
      simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at e3
      have : k.val = k'.val := Nat.eq_of_mul_eq_mul_right pos (by omega)
      exact .inl (by rw [Fin.ext this, Fin.ext e3, q.2])
    · have := l.2; have := l'.2
      have : ¬ (k.val * Γ.row.active + a.val = k'.val * Γ.row.active + a'.val ∧ l.val = l'.val) := fun x => q ⟨x.1, Fin.ext x.2⟩
      exact .inr (by simp only [Clear]; omega)
  · have := facts A
    obtain ⟨rfl, e2⟩ := input_inj h (pair_small (by have := n.2; omega) (party_small A i)) (pair_small (by have := n'.2; omega) (party_small A i'))
    simp only [List.cons.injEq, and_true, Fin.val_inj] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact (pieces_clear _ (by simp) (by simp) (kappa_size e) (kappa_size e')).imp (fun q => by rw [Fin.ext q]) id
  · obtain ⟨rfl, rfl, rfl⟩ := named_inj A h
    have lt (e : Leaf) : e.index < (sizes.take 258).length := by
      rw [List.length_take, sizes_length]; rcases e with t | _ <;> simp [Leaf.index]; omega
    exact (pieces_clear _ (lt e) (lt e') (leaf_size e).1 (leaf_size e').1).imp
      (fun q => by rw [Sum.inl.inj (index_inj (a₁ := .inl e) (a₂ := .inl e') q)]) id
  · obtain ⟨rfl, rfl, rfl⟩ := named_inj A h
    have := later_at e; have := later_at e'
    exact (pieces_clear _ (by rw [late_length]; omega) (by rw [late_length]; omega) (later_size e).1 (later_size e').1).imp
      (fun q => by rw [Sum.inr.inj (index_inj (a₁ := .inr e) (a₂ := .inr e') (show e.index = e'.index by omega))]) id
  · have := fold e (at19 m'); exact .inr (by simp only [Clear, at19] at this ⊢; omega)
  · have := fold e' (at19 m); exact .inr (by simp only [Clear, at19] at this ⊢; omega)
  · obtain ⟨rfl, rfl, rfl⟩ := named_inj A h
    by_cases q : at19 m = at19 m'
    · exact .inl (by rw [(by decide : Function.Injective at19) q])
    · exact .inr (by simp only [Clear, at19] at q ⊢; omega)
  · exact .inl (by rw [h])
  · exact (slots_clear A hc hc').imp (fun q => by rw [h, q]) id
  · exact (slots_clear A hc hc').imp (fun q => by rw [h, q]) id
  · exact (slots_clear A hc hc').imp (fun q => by rw [h, q]) id
  · obtain ⟨rfl, e2⟩ := input_inj h (pair_small (party_small A p) (party_small A i)) (pair_small (party_small A p') (party_small A i'))
    simp only [List.cons.injEq, and_true, Fin.val_inj] at e2
    exact .inl (by rw [e2.1, e2.2])
  · exact .inl (by rw [h])
end Pl

end Refine.Pingo
