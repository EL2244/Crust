import Refine.OgiveGame.Proof.Words
/-! # Claim -/
noncomputable section
namespace Refine.Ogive.Play.Scores
open Classical Finset Function Common
open Common.Hop
open Rust (le)
open _root_.Ogive (Hash Word Counts below)
open _root_.Ogive.Three (staged pieces)
variable {Y : Three.Setup} {α β : Type} (g : Y.Tables)

theorem ev_own [Zero α] (p : Fin 3) (x : Fin 3 → Ogive.Three.Code Y.Γ α) (e : Fin 3) :
    eval g (Ogive.Three.own p x) e = if e = p + 1 then 0 else eval g (x e) := by
  simp only [Ogive.Three.own, eval_each]; split <;> rfl
theorem ev_staged [Zero α] (l : List β) (x : Fin 64 → β → Ogive.Three.Code Y.Γ α) (k : Fin 64) :
    eval g (staged l x) k = if h : k.val < l.length then eval g (x k l[k.val]) else 0 := by
  simp only [staged, eval_each]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl
theorem ev_pieces (pid) (P : Ogive.Three.Pool Y.Γ) (st : Ogive.Three.Stage Y.Γ) (k : Fin 64) (hk : k.val < st.places.length)
    (u) (hu : u ≠ P.p + 1) : eval g (pieces pid P st) u k = eval g (Ogive.Three.piece pid P.S P.more.named (st.kit + k) u) := by
  rw [pieces, ev_own, if_neg hu, ev_staged, dif_pos hk]
theorem ne_one (p : Fin 3) : p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by revert p; decide
theorem kit_bit (pid S x p n) (v : Y.Γ.ρ.Circle) :
    ((Three.kit g pid S x p n).bits.1.testBit v.val ↔ eval g (Ogive.Three.piece pid S x n p) v = 1) ∧
    ((Three.kit g pid S x p n).bits.2.testBit v.val ↔ eval g (Ogive.Three.piece pid S x n (p + 2)) v = 1) := by
  have l : v.val < Y.ρ.G := val_lt v
  simp only [Three.kit, wordOf_bit, l, decide_true, Bool.true_and, decide_eq_true_iff, ZMod.natCast_val, ZMod.cast_id', id, and_self]

/-- The stage of the text under that of the model. -/
structure StageIs (pid : Hash) (P : Held Y) (x : Stage) (e : Hash) (st : Ogive.Three.Stage Y.Γ) : Prop where
  d : x.d = bits e
  len : st.places.length ≤ 64 ∧ x.places.length = st.places.length
  kits : x.kits = upTo st.places.length fun k => Three.kit g pid P.S P.more.named P.p (st.kit + k)
  o : x.o = first st.places.length fun k => ((st.o P.p k).val, (st.o (P.p + 2) k).val)
  zero : ∀ e, st.o e = below st.places.length (st.o e)
variable {g} {φ : Fns} {n : ℕ} {pid : Hash} {P : Held Y} {x : Stage} {e : Hash} {st : Ogive.Three.Stage Y.Γ}
/-- Claim passes on the told values alone. -/
theorem claim_told {ρ p b c m y} (hs : x.places.length ≤ 64) (h : x.claim φ ρ p b c m = .ok y) (hρ : ρ = Y.ρ) :
    ∃ told : Counts Y.Γ, told = below x.places.length told ∧ b = toldBytes x.places.length told := by
  subst hρ
  simp only [Stage.claim, Single.bind_ok, Single.need_ok] at h
  obtain ⟨-, h, -⟩ := h
  exact told_of hs h
/-- On told values both texts give one digest. -/
theorem claim_same (hφ : Reads φ n g) (h : StageIs g pid P x e st) (told : Counts Y.Γ) (ht : told = below st.places.length told)
    (claimed : Word) {m : ℕ} (hm : m ≤ st.places.length) : ∃ e', eval g (Ogive.Three.claim pid P e st told claimed m).run = some e' ∧
      x.claim φ Y.ρ P.p (toldBytes st.places.length told) (wordNat claimed) m = .ok { x with d := bits e' } := by
  obtain ⟨hs, hl⟩ := h.len
  set s := st.places.length with es
  set O := update st.o (P.p + 1) told with eO
  set b := eval g (pieces pid P st) with eb
  set pc : Fin 3 → Word := fun u => below m fun k => b u k (∑ u, O u k + Y.Γ.ρ.lo) with epc
  refine ⟨g (.inr (.inl (.claim e O m claimed (update pc (P.p + 1) (pc P.p + pc (P.p + 2) + claimed))))), ?_, ?_⟩
  · simp only [Ogive.Three.claim, eval_optionBind, ev_test, ev_up, ev_H, ← es, if_pos ht, Option.bind_some]
    rfl
  have zero (u) : O u = below s (O u) := by
    by_cases q : u = P.p + 1
    · subst q; rw [eO, update_self]; exact ht
    · rw [eO, update_of_ne q]; exact h.zero u
  have G := hφ.1 (.claim e O m claimed (update pc (P.p + 1) (pc P.p + pc (P.p + 2) + claimed))) (by omega) s hs zero
  simp only [Stage.claim, hl, need_pos (told_holds hs told), h.d]
  refine congrArg (fun z => Except.ok { x with d := z }) (Eq.trans ?_ G)
  set o : ℕ → ℕ → ℕ := fun u k => if u = P.p then (x.o[k]!).1 else if u = (P.p + 2) % 3 then (x.o[k]!).2 else
    field (toldBytes s told) (Y.ρ.bits * k) Y.ρ.bits with eo
  have val (u : Fin 3) (k : Fin 64) (hk : k.val < s) : o u k = (O u k).val := by
    have three (p u : Fin 3) : (u.val = p.val ↔ u = p) ∧ (u.val = (p.val + 2) % 3 ↔ u = p + 2) ∧ (u = p ∨ u = p + 2 ∨ u = p + 1) ∧ p + 2 ≠ p ∧
      p + 1 ≠ p ∧ p + 1 ≠ p + 2 := by revert p u; decide
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := three P.p u
    simp only [eo, a1, a2, h.o, ← es, first_get _ _ hk, eO]
    rcases a3 with rfl | rfl | rfl
    · rw [if_pos rfl, update_of_ne a5.symm]
    · rw [if_neg a4, if_pos rfl, update_of_ne a6.symm]
    · rw [if_neg a5, if_neg a6, update_self, told_field hs _ _ hk]
  have sum (k : Fin 64) (hk : k.val < s) : (o 0 k + o 1 k + o 2 k + Y.ρ.lo) % Y.ρ.G = (∑ u, O u k + Y.Γ.ρ.lo).val := by
    rw [show o 0 k = _ from val 0 k hk, show o 1 k = _ from val 1 k hk, show o 2 k = _ from val 2 k hk, Fin.sum_univ_three]
    exact val_four ..
  have bit (k : Fin 64) (hk : k.val < s) (u) (hu : u ≠ P.p + 1) (v) : b u k v = eval g (Ogive.Three.piece pid P.S P.more.named (st.kit + k) u) v := by
    rw [eb, ev_pieces g pid P st k hk u hu]
  have led : wordOf m (fun k => (x.kits[k]!).bits.1.testBit ((o 0 k + o 1 k + o 2 k + Y.ρ.lo) % Y.ρ.G)) = wordNat (pc P.p) :=
    (word_below (by omega) _ _ fun k hk => by
      rw [h.kits, ← es, upTo_get _ (by omega), sum k (by omega), (kit_bit ..).1, bit k (by omega) _ (ne_one _).1]).symm
  have held : wordOf m (fun k => (x.kits[k]!).bits.2.testBit ((o 0 k + o 1 k + o 2 k + Y.ρ.lo) % Y.ρ.G)) = wordNat (pc (P.p + 2)) :=
    (word_below (by omega) _ _ fun k hk => by
      rw [h.kits, ← es, upTo_get _ (by omega), sum k (by omega), (kit_bit ..).2, bit k (by omega) _ (ne_one _).2]).symm
  have os (u : Fin 3) : (List.range s).flatMap (fun k => le 1 (o u k)) = (first s (O u)).flatMap (le 1 ·.val) := by
    rw [← List.flatMap_map ZMod.val (le 1), show (first s (O u)).map ZMod.val = first s fun k => (O u k).val by simp [first, List.map_take, Function.comp_def],
      first_upTo hs _ (o u) fun k hk => (val u k hk).symm, upTo, List.flatMap_map]
  have pcs (u : Fin 3) : (if u.val = P.p then wordNat (pc P.p) else if u.val = (P.p + 2) % 3 then wordNat (pc (P.p + 2)) else
      wordNat (pc P.p) ^^^ wordNat (pc (P.p + 2)) ^^^ wordNat claimed) = wordNat (update pc (P.p + 1) (pc P.p + pc (P.p + 2) + claimed) u) := by
    rw [← word_add, ← word_add]
    generalize pc P.p + pc (P.p + 2) + claimed = z
    generalize (P.p : Fin 3) = p
    fin_cases p <;> fin_cases u <;> rfl
  dsimp only
  rw [← os 0, ← os 1, ← os 2, ← pcs 0, ← pcs 1, ← pcs 2, ← led, ← held]
  rfl
end Refine.Ogive.Play.Scores
