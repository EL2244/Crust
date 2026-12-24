import Refine.OgiveGame.Proof.Claim
import Refine.Ogive.Proof.Agrees.Opens
import Ogive.Proof.Shared.Eval
/-! # The reply to Score -/
noncomputable section
namespace Refine.Ogive.Play.Scores
open Classical Finset Function Common
open Common.Hop
open Rust (le number)
open _root_.Ogive (Hash Word Counts Masks below stream eval_stream)
open _root_.Ogive.Three (pieces veils clip veiled cancel)
variable {Y : Three.Setup}

theorem bitOf_word (w : Word) (e : Fin 64) : bitOf e (wordNat w) = w e := by
  rw [bitOf, word_bit, at', dif_pos e.2]
  rcases two_cases (w e) with h | h <;> simp [h]
theorem eq_word {n : ℕ} {w : Word} (hi : ∀ e, 64 ≤ e → n.testBit e = false) (h : ∀ e : Fin 64, bitOf e n = w e) : n = wordNat w :=
  Nat.eq_of_testBit_eq fun e => by
    rw [word_bit, at']
    split
    · rename_i l
      rw [← h ⟨e, l⟩, bitOf]
      cases n.testBit e <;> simp
    · exact hi e (by omega)
theorem word_high (w : Word) {e : ℕ} (h : 64 ≤ e) : (wordNat w).testBit e = false := by rw [word_bit, at', dif_neg (by omega)]
theorem word_smul (b : ZMod 2) (w : Word) (c : Bool) (h : c ↔ b = 1) : (if c then wordNat w else 0) = wordNat (b • w) := by
  rcases two_cases b with rfl | rfl
  · rw [if_neg (by simpa using h), zero_smul, word_zero]
  · rw [if_pos (h.2 rfl), one_smul]
theorem clip_bits (s : ℕ) (k : Fin 64) (w : Word) : lowBits (s - k) (wordNat (clip s k w) >>> k.val) = lowBits (s - k) (wordNat w >>> k.val) := by
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  simp only [Nat.testBit_shiftRight, word_bit, at']
  split
  · rw [clip, if_pos ⟨by simp [Fin.le_def], by simp; omega⟩]
  · rfl
variable {φ : Fns} {G : Link} {d : Bytes} {x : Masks Y.Γ}
theorem hidden_word (u : Fin 3) (k : Fin 64) (h : G.word φ "hide" d k = wordNat (x.1 k)) : hidden φ G d u k = wordNat (veiled u x k) := by
  have u0 : u.val = 0 ↔ u = 0 := by revert u; decide
  refine eq_word (fun e he => ?_) fun e => ?_
  · simp only [hidden, Nat.testBit_or, above_bit, h, word_high _ he, Bool.and_false, Bool.false_or]
    split
    · exact Nat.testBit_two_pow_of_ne (by omega)
    · exact Nat.zero_testBit _
  rcases lt_trichotomy k e with l | rfl | l
  · have : (if u.val = 0 then 2 ^ k.val else 0).testBit e = false := by
      split
      · exact Nat.testBit_two_pow_of_ne (by omega)
      · exact Nat.zero_testBit _
    rw [veiled, if_pos l, ← bitOf_word (x.1 k), ← h]
    simp only [bitOf, hidden, Nat.testBit_or, above_bit, this]
    simp [show k.val + 1 ≤ e.val by omega]
  · rw [hidden_at, veiled, if_neg (lt_irrefl _)]; simp [u0]
  · have : (if u.val = 0 then 2 ^ k.val else 0).testBit e = false := by
      split
      · exact Nat.testBit_two_pow_of_ne (by omega)
      · exact Nat.zero_testBit _
    rw [veiled, if_neg l.not_gt, if_neg fun c => l.ne c.1]
    simp only [bitOf, hidden, Nat.testBit_or, above_bit, this]
    simp [show ¬ k.val + 1 ≤ e.val by omega]
theorem cancel_word (k : Fin 64) (h : ∀ k : Fin 64, G.word φ "cancel" d k = wordNat (x.2.1 k)) : cancelling φ G d k = wordNat (cancel x k) := by
  have off (e : ℕ) (ne : k.val ≠ e) : (cancelling φ G d k).testBit e = (above k (G.word φ "cancel" d k)).testBit e := by
    simp only [cancelling, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_of_ne ne, Bool.and_false, Bool.or_false]
  refine eq_word (fun e he => by rw [off e (by omega), above_bit, h, word_high _ he, Bool.and_false]) fun e => ?_
  rcases lt_trichotomy k e with l | rfl | l
  · rw [bitOf, off e (by omega), ← bitOf, bitOf_above, if_pos (show k.val < e.val from l), h, bitOf_word, cancel, if_pos l]
  · have := bitOf_fold k ((List.range k).map fun j => above j (G.word φ "cancel" d j)) 0
    rw [List.foldl_map, bitOf_zero, zero_add, List.map_map, sum_map_range] at this
    have top : bitOf k (cancelling φ G d k) = ∑ j ∈ range k, bitOf k (above j (G.word φ "cancel" d j)) := by
      rw [← show _ = ∑ j ∈ range k, bitOf k (above j (G.word φ "cancel" d j)) from this]
      simp only [bitOf, cancelling, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, above_bit]
      simp
    rw [top, cancel, if_neg (lt_irrefl _), if_pos rfl]
    refine (sum_bij (fun (j : Fin 64) _ => j.val) (fun j hj => mem_range.2 (mem_filter.1 hj).2) (fun _ _ _ _ e => Fin.ext e)
      (fun j hj => ⟨⟨j, (mem_range.1 hj).trans k.2⟩, mem_filter.2 ⟨mem_univ _, mem_range.1 hj⟩, rfl⟩) fun j hj => ?_).symm
    rw [bitOf_above, if_pos (show j.val < k.val from (mem_filter.1 hj).2), h, bitOf_word]
  · rw [bitOf, off e (by omega), ← bitOf, bitOf_above, if_neg (by omega), cancel, if_neg l.not_gt, if_neg l.ne]
theorem flat_first {α β : Type} {s : ℕ} (hs : s ≤ 64) (v : Fin 64 → α) (F : α → List β) (H : ℕ → List β)
    (h : ∀ k : Fin 64, k.val < s → H k = F (v k)) : (List.range s).flatMap H = (first s v).flatMap F := by
  rw [List.flatMap_def, List.flatMap_def, show (first s v).map F = first s fun k => F (v k) by simp [first, List.map_take, Function.comp_def],
    first_upTo hs _ H fun k hk => (h k hk).symm, upTo]

/-- The four streams of a stage. -/
def Words (φ : Fns) (G : Link) (d : Bytes) (v : Masks Y.Γ) : Prop := ∀ k : Fin 64,
  G.word φ "hide" d k = wordNat (v.1 k) ∧ G.word φ "cancel" d k = wordNat (v.2.1 k) ∧
  (∀ x, G.word φ "zero" d ((Y.ρ.G + 1) * k + x.elim Y.ρ.G ZMod.val) = wordNat (v.2.2.1 k x)) ∧
  ∀ x, G.word φ "row" d (Y.ρ.G * k + x.val) = wordNat (v.2.2.2 k x)
theorem tables_core {a : Pool} {l : Listing} {kit s : ℕ} {p : Fin 3} {o : Fin 3 → Counts Y.Γ} {b : Fin 3 → Fin 64 → Y.Γ.ρ.Circle → ZMod 2}
    {x : Fin 3 → Masks Y.Γ} {G₀ G₁ : Link} {u₀ u₁ : Counts Y.Γ} (hs : s ≤ 64) (hl : l.stage.places.length = s) (links : a.links = [G₀, G₁])
    (hp : a.p = p) (w₀ : Words φ G₀ l.stage.d (x p)) (w₁ : Words φ G₁ l.stage.d (x (p + 2)))
    (ho : l.stage.o = first s fun k => ((o p k).val, (o (p + 2) k).val))
    (hb : ∀ k : Fin 64, k.val < s → ∀ v, ((l.stage.kits[k.val]!).bits.1.testBit v.val ↔ b p k v = 1) ∧
      ((l.stage.kits[k.val]!).bits.2.testBit v.val ↔ b (p + 2) k v = 1))
    (veil : ∀ k : Fin 64, k.val < s →
      number (G₀.H φ "veil" [l.opened, le 2 l.stage.places[k.val]!, le 2 (kit + k)] 1) % Y.ρ.G = (u₀ k).val ∧
      number (G₁.H φ "veil" [l.opened, le 2 l.stage.places[k.val]!, le 2 (kit + k)] 1) % Y.ρ.G = (u₁ k).val) :
    tables φ Y.ρ a l kit = Three.scoreBytes s (o p + u₀, u₁, Ogive.Three.tables s p o b x) := by
  simp only [tables, Three.scoreBytes, hl, links, List.getElem!_cons_zero, List.getElem!_cons_succ, hp]
  refine congrArg bitString (congrArg₂ _ (congrArg₂ _ (flat_first hs _ _ _ fun k hk => ?_) (flat_first hs _ _ _ fun k hk => ?_))
    (flat_first hs _ _ _ fun k hk => ?_))
  · rw [(veil k hk).1, ho, first_get _ _ hk, Pi.add_apply, ZMod.val_add]; rfl
  · rw [(veil k hk).2]
  obtain ⟨a1, -, a3, a4⟩ := w₀ k
  obtain ⟨b1, -, b3, b4⟩ := w₁ k
  have c0 : G₀.word φ "zero" l.stage.d ((Y.ρ.G + 1) * k + Y.ρ.G) = _ := a3 none
  have c1 : G₁.word φ "zero" l.stage.d ((Y.ρ.G + 1) * k + Y.ρ.G) = _ := b3 none
  have d0 (v : Y.Γ.ρ.Circle) : G₀.word φ "zero" l.stage.d ((Y.ρ.G + 1) * k + v.val) = _ := a3 (some v)
  have d1 (v : Y.Γ.ρ.Circle) : G₁.word φ "zero" l.stage.d ((Y.ρ.G + 1) * k + v.val) = _ := b3 (some v)
  simp only [id, Ogive.Three.tables, below, if_pos hk, List.flatMap_append, List.flatMap_singleton, clip_bits,
    ho, first_get _ _ hk, upTo, List.flatMap_map]
  refine congrArg₂ _ (List.flatMap_congr fun y hy => ?_) ?_
  · have hy : y < 2 ^ Y.ρ.bits := List.mem_range.1 hy
    have v := val_four (o p k) (o (p + 2) k) (y : Y.Γ.ρ.Circle)
    have r := a4 y
    rw [val_cast hy] at v r
    have two : (p.val + 2) % 3 = (p + 2 : Fin 3).val := rfl
    rw [v, r, two, hidden_word _ k a1, hidden_word _ k b1, cancel_word k fun j => (w₀ j).2.1, d0, d1, ← word_add, word_smul _ _ _ (hb k hk _).1, word_smul _ _ _ (hb k hk _).2]
    simp only [word_add]
  · rw [b4, c0, c1]
    simp only [word_add]

variable {g : Y.Tables} {n : ℕ} {pid e d₂ : Hash} {P : Ogive.Three.Pool Y.Γ} {st : Ogive.Three.Stage Y.Γ} {a : Pool}
  {l : Listing}
/-- The link of the group u in a pool. -/
abbrev linkOf (g : Y.Tables) (pid : Hash) (S : Ogive.Three.Seats Y.Γ) (u : Fin 3) : Link :=
  link (g (.inr (.inr (.pool (S.group u) pid)))) pid (S.group u)
theorem tables_same (hφ : Reads φ n g) (h : StageIs g pid P l.stage e st) (links : a.links = [linkOf g pid P.S P.p, linkOf g pid P.S (P.p + 2)])
    (hp : a.p = P.p) (ho : l.opened = bits d₂) (places : l.stage.places = st.places.map (·.1)) (small : ∀ y ∈ st.places, y.1 < 2 ^ 16)
    (kit : st.kit ≤ 4096) : tables φ Y.ρ a l st.kit = Three.scoreBytes st.places.length
      (st.o P.p + eval g (veils pid P d₂ st.places st.kit P.p), eval g (veils pid P d₂ st.places st.kit (P.p + 2)),
        Ogive.Three.tables st.places.length P.p st.o (eval g (pieces pid P st))
          (eval g (Ogive.Three.own P.p fun u => stream pid P.S u (.stage e)))) := by
  obtain ⟨hs, hl⟩ := h.len
  obtain ⟨n1, n2⟩ := ne_one P.p
  have veil (u : Fin 3) (k : Fin 64) (hk : k.val < st.places.length) :
      number ((linkOf g pid P.S u).H φ "veil" [l.opened, le 2 l.stage.places[k.val]!, le 2 (st.kit + k)] 1) % Y.ρ.G =
        (eval g (veils pid P d₂ st.places st.kit u) k).val := by
    rw [veils, ev_staged, dif_pos hk, eval_stream, ho, places, getElem!_pos _ _ (by simpa), List.getElem_map]
    exact hφ.1 (.stream _ pid _ (.veil d₂ _ _)) (small _ (List.getElem_mem _)) (by omega)
  have words (u : Fin 3) (hu : u ≠ P.p + 1) :
      Words φ (linkOf g pid P.S u) l.stage.d (eval g (Ogive.Three.own P.p fun u => stream pid P.S u (.stage e)) u) := by
    rw [ev_own, if_neg hu, eval_stream, h.d]
    exact hφ.1 (.stream _ pid _ (.stage e))
  refine tables_core hs hl links hp (words _ n1) (words _ n2) h.o (fun k hk v => ?_) fun k hk => ⟨veil _ k hk, veil _ k hk⟩
  rw [h.kits, upTo_get _ hk, ev_pieces g pid P st k hk _ n1, ev_pieces g pid P st k hk _ n2]
  exact kit_bit ..
end Refine.Ogive.Play.Scores
