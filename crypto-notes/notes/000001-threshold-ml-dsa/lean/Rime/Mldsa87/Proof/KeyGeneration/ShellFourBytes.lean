import Rime.Mldsa87.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.Functions
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Mldsa87.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
theorem zip_twice {f : α → α → α} (h : ∀ a b, f (f a b) b = a) : ∀ (x y : List α), x.length ≤ y.length →
    List.zipWith f (List.zipWith f x y) y = x
  | [], _, _ => by simp
  | _ :: _, [], l => by simp at l
  | a :: x, b :: y, l => by simp [h, zip_twice h x y (by simpa using l)]
theorem xor_twice (x y : Bytes) (l : x.length ≤ y.length) : xorBytes (xorBytes x y) y = x :=
  zip_twice (fun a b => Fin.ext (by
    have h := Nat.xor_lt_two_pow (n := 8) a.2 b.2
    simp only [Fin.ofNat, Nat.mod_eq_of_lt h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt a.2])) x y l
theorem hide_twice (x : List Key) (pad : Fin G.width → Key) (l : x.length ≤ G.width) : hide (hide x pad) pad = x :=
  zip_twice (fun a b => xor_xor a b) x _ (by simpa using l)
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [flat, List.flatMap_cons, List.length_append] at *; rw [ih]; simp [B.bytes]; omega
theorem flat_get (l : List Key) (k : ℕ) (h : k < l.length) (i : Fin 32) : (flat l).getD (32 * k + i) 0 = l[k] i := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have e : flat (a :: l) = List.ofFn a ++ flat l := rfl
    rw [e, List.getD_eq_getElem?_getD]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]; simp
    | succ k =>
      rw [List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD, List.length_ofFn,
        show 32 * (k + 1) + i - 32 = 32 * k + i by omega, ih k (by simpa using h)]; rfl
theorem keys_flat (l : List Key) : keys (flat l) = l := by
  refine List.ext_getElem (by simp [keys, flat_length]) fun k h h' => ?_
  simp only [keys, List.getElem_map, List.getElem_range]; exact funext (flat_get l k h')
theorem mapM_at [BEq α] [LawfulBEq α] {f : α → Option β} : ∀ {l : List α} {v : List β}, l.mapM f = some v →
    v.length = l.length ∧ ∀ x ∈ l, ∃ y, f x = some y ∧ v[l.idxOf x]? = some y
  | [], v, h => by cases h; simp
  | a :: l, v, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', e', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨by simp [(mapM_at e').1], fun x hx => ?_⟩
    by_cases k : a = x
    · exact ⟨y, k ▸ e, by simp [k]⟩
    · obtain ⟨z, h1, h2⟩ := (mapM_at e').2 x (by simpa [Ne.symm k] using hx)
      exact ⟨z, h1, by simpa [List.idxOf_cons_ne _ k] using h2⟩
theorem map_at [BEq α] [LawfulBEq α] (f : α → β) {l : List α} {x : α} (h : x ∈ l) : (l.map f)[l.idxOf x]? = some (f x) := by
  rw [List.getElem?_map, List.getElem?_idxOf h]; rfl
theorem others_length (i : Party G) : (others i).length = G.n - 1 := by
  rw [others, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq]; rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
structure Loads (o : (z : Ora T) → z.Ans) (P : Public G) (i : Party G) (x : List Key) (h : Held G) : Prop where
  seat : h.i = i
  root : (h.rootKey, h.ks) = o (.h (.rootKey (x.getD 0 0)))
  pair : ∀ j, h.pairKeys j = if G.pairs ∧ j ≠ i then x.getD (1 + (others i).idxOf j) 0 else 0
  piece : ∀ C ∈ held i, ∃ r, Hop.eval o (piece (T := T) (x.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0) P.sid C).run = some (r, h.E C)
  off : ∀ C ∉ held i, h.E C = 0
  image : ∀ C ∈ held i, image (o (.a P.rho)) (h.E C) = P.img C
  check : ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf h.E i S)
theorem loads {o : (z : Ora T) → z.Ans} {P i x h} (e : Hop.eval o (load (T := T) P i x).run = some h) : Loads o P i x h := by
  simp only [load, eval_optionBind, eval_H, eval_expand, Option.bind_some, eval_keyId, eval_test, bind_test, eval_ite, eval_optionPure,
    eval_optionMapM] at e
  have key {f : PieceSet G → Option (Fin 64 × Pair)} {c d : List (Fin 64 × Pair) → Prop} {_ : ∀ a, Decidable (c a)} {_ : ∀ a, Decidable (d a)}
      {k : List (Fin 64 × Pair) → Held G} (e : (((held i).mapM f).bind fun a => if c a then if d a then some (k a) else none else none) = some h) :
      ∃ a, (held i).mapM f = some a ∧ c a ∧ d a ∧ k a = h := by
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e; exact ⟨a, e1, ‹_›, ‹_›, Option.some.inj e⟩
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨a, e1, c, d, rfl⟩ : ∃ a, (held i).mapM _ = some a ∧ _ ∧ _ ∧ _ = h := by
    by_cases k : G.pairs = true
    · rw [if_pos k] at e; obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact key e
    · rw [if_neg k] at e; exact key e
  refine ⟨rfl, rfl, fun _ => rfl, fun C hC => ?_, fun C hC => ?_, c, d⟩
  · obtain ⟨y, h1, h2⟩ := (mapM_at e1).2 C hC
    exact ⟨y.1, by rw [h1]; simp only [h2]; rfl⟩
  · simp only [List.idxOf_eq_length hC, ← (mapM_at e1).1, List.getElem?_length]; rfl
end Rime.Mldsa87.Keygen.Shell.Four
