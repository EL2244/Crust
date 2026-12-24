import Faest.QProof.IcmBase
/-! Symmetries of the ideal cipher, and programming. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal
variable {κ n : Nat}

abbrev Triple (κ n : Nat) := BitVec κ × BitVec n × BitVec n

/-- Replace `E_k` by `(a b) ∘ E_k`. -/
def swapOut (E : Cipher κ n) (k : BitVec κ) (a b : BitVec n) : Cipher κ n where
  enc k' z := if k' = k then swap a b (E.enc k' z) else E.enc k' z
  dec k' y := E.dec k' (if k' = k then swap a b y else y)

/-- `E[k, xs → ys]`. -/
def program (E : Cipher κ n) (k : BitVec κ) (l : List (BitVec n × BitVec n)) : Cipher κ n :=
  l.foldl (fun E xy => swapOut E k (E.enc k xy.1) xy.2) E

/-- `E`, with the permutation of `E'` at key `k'` in the place of its own at `k`. -/
def setKey {κ' : Nat} (E : Cipher κ n) (k : BitVec κ) (E' : Cipher κ' n) (k' : BitVec κ') : Cipher κ n where
  enc j := if j = k then E'.enc k' else E.enc j
  dec j := if j = k then E'.dec k' else E.dec j

/-- Plaintext and ciphertext of a call. -/
def pt (E : Cipher κ n) (c : CipherQ κ n) : BitVec n := if c.fwd then c.blk else E.dec c.key c.blk
def ct (E : Cipher κ n) (c : CipherQ κ n) : BitVec n := if c.fwd then E.enc c.key c.blk else c.blk

/-- `N (N - 1) ⋯ (N - b + 1)`. -/
def ff (N : Rat) : Nat → Rat
  | 0 => 1
  | b + 1 => ff N b * (N - b)

theorem swap_swap (a b z : BitVec n) : swap a b (swap a b z) = z := by unfold swap; grind
theorem swap_eq_left {a b z : BitVec n} : swap a b z = a ↔ z = b := by unfold swap; grind
theorem swap_eq_right {a b z : BitVec n} : swap a b z = b ↔ z = a := by unfold swap; grind
theorem swap_other {a b z : BitVec n} (h : z ≠ a) (h' : z ≠ b) : swap a b z = z := by unfold swap; grind
theorem icm_mono {f g : Cipher κ n → Rat} (h : ∀ E, Valid E → f E ≤ g E) : icm f ≤ icm g := expect_mono_on all_valid h
theorem icm_congr {f g : Cipher κ n → Rat} (h : ∀ E, Valid E → f E = g E) : icm f = icm g := expect_congr_on all_valid h
theorem valid_ext {E E' : Cipher κ n} (h : Valid E) (h' : Valid E') (e : E.enc = E'.enc) : E = E' := by
  obtain ⟨e1, d1⟩ := E
  obtain ⟨e2, d2⟩ := E'
  dsimp only at e; subst e
  congr 1; funext k y
  have h1 := (h k y).2
  have h2 := (h' k (d1 k y)).1
  dsimp only at h1 h2
  rw [h1] at h2; exact h2.symm
theorem valid_swapIn {E : Cipher κ n} (h : Valid E) (T) : Valid (E.swapIn T) := fun k x => by
  simp only [Cipher.swapIn]; split <;> simp only [(h _ _).1, (h _ _).2, swap_swap, and_self]
theorem valid_swapOut {E : Cipher κ n} (h : Valid E) (k a b) : Valid (swapOut E k a b) := fun k x => by
  simp only [swapOut]; split <;> simp only [(h _ _).1, (h _ _).2, swap_swap, and_self]
theorem valid_program {E : Cipher κ n} (h : Valid E) (k l) : Valid (program E k l) := by
  induction l generalizing E with
  | nil => exact h
  | cons a l ih => exact ih (valid_swapOut h _ _ _)
theorem swapIn_swapIn (E : Cipher κ n) (T) : (E.swapIn T).swapIn T = E := by
  obtain ⟨e, d⟩ := E
  simp only [Cipher.swapIn]
  congr 1 <;> funext k z <;> split <;> simp only [swap_swap]
theorem swapIn_eq {E : Cipher κ n} (h : Valid E) (k x t) : E.swapIn (k, x, t) = swapOut E k (E.enc k x) (E.enc k t) := by
  refine valid_ext (valid_swapIn h _) (valid_swapOut h _ _ _) ?_
  funext j z
  simp only [Cipher.swapIn, swapOut]
  split
  · subst j
    have a : E.enc k z = E.enc k x ↔ z = x := ⟨h.inj, fun e => by rw [e]⟩
    have b : E.enc k z = E.enc k t ↔ z = t := ⟨h.inj, fun e => by rw [e]⟩
    unfold swap; simp only [a, b]; split
    · rfl
    · split <;> rfl
  · rfl

open Classical in
/-- The cipher with a given encryption. -/
noncomputable def close (e : BitVec κ → BitVec n → BitVec n) : Cipher κ n :=
  ⟨e, fun k y => if h : ∃ x, e k x = y then choose h else y⟩

theorem close_enc {E : Cipher κ n} (h : Valid E) : close E.enc = E := by
  obtain ⟨e, d⟩ := E
  unfold close; congr 1; funext k y
  have hx : ∃ x, e k x = y := ⟨d k y, (h k y).2⟩
  rw [dite_eq_left hx]
  exact h.inj (k := k) ((Classical.choose_spec hx).trans (h k y).2.symm)

theorem icm_swapOut (k : BitVec κ) (a b : BitVec n) (f : Cipher κ n → Rat) : icm (fun E => f (swapOut E k a b)) = icm f := by
  have := Sym.icm_relabel k (swap_swap a b) fun e => f (close e)
  rw [icm_congr (f := fun E => f (close E.enc)) (g := f) fun E hE => by rw [close_enc hE]] at this
  rw [← this]
  exact icm_congr fun E hE => by rw [← close_enc (valid_swapOut hE k a b)]; rfl

theorem lsum_pick {α : Type} [Enum α] (v : α) (g : α → Rat) : lsum Enum.elems (fun a => ind (v = a) * g a) = g v := by
  rw [lsum_congr (g := fun a => ind (a = v) * g v) fun a _ => by
    by_cases e : v = a
    · subst e; rfl
    · rw [ind_false e, ind_false (Ne.symm e), Rat.zero_mul, Rat.zero_mul],
    lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete v), Rat.one_mul]

theorem icm_lsum {α : Type} (l : List α) (f : Cipher κ n → α → Rat) :
    icm (fun E => lsum l (f E)) = lsum l fun a => icm fun E => f E a := expect_lsum ..

theorem icm_swapIn (T : Triple κ n) (f : Cipher κ n → Rat) : icm (fun E => f (E.swapIn T)) = icm f := by
  obtain ⟨k, x, t⟩ := T
  calc icm (fun E => f (E.swapIn (k, x, t)))
      = icm fun E => lsum Enum.elems fun ab : BitVec n × BitVec n =>
          ind ((E.enc k x, E.enc k t) = ab) * f (swapOut E k ab.1 ab.2) :=
        icm_congr fun E hE => by rw [lsum_pick, swapIn_eq hE]
    _ = lsum Enum.elems fun ab : BitVec n × BitVec n => icm fun E => ind ((E.enc k t, E.enc k x) = ab) * f E := by
        rw [icm_lsum]
        refine lsum_congr fun ab _ => ?_
        rw [← icm_swapOut k ab.1 ab.2 fun E => ind ((E.enc k t, E.enc k x) = ab) * f E]
        refine icm_congr fun E _ => ?_
        congr 1
        refine ind_congr ?_
        obtain ⟨a, b⟩ := ab
        simp only [swapOut, ite_true, Prod.mk.injEq, swap_eq_left, swap_eq_right]
        exact And.comm
    _ = icm f := by
        rw [← icm_lsum]
        exact icm_congr fun E _ => lsum_pick _ fun _ => f E

theorem vec_one {α : Type} (p : Prog Sig.empty α) (d : α) {k m : Nat} (hk : k < m) (g : α → Rat) :
    (vec p m).expect (fun T => g (T.getD k d)) = p.expect g := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [vec, expect_bind, expect, Sym.getD_push]
    by_cases hm : k = m
    · simp only [hm, ite_true, expect_const]
    · simp only [hm, ite_false, expect_const]; exact ih (by omega)

theorem vec_again {α : Type} (p : Prog Sig.empty α) (d : α) {k m : Nat} (hk : k < m) (G : (Nat → α) → Rat) :
    (vec p m).expect (fun T => p.expect fun a => G fun i => if i = k then a else T.getD i d) =
      (vec p m).expect fun T => G fun i => T.getD i d := by
  induction m generalizing G with
  | zero => omega
  | succ m ih =>
    simp only [vec, expect_bind, expect, Sym.getD_push]
    by_cases hm : k = m
    · subst hm
      congr 1; funext v
      rw [← expect_const p (p.expect fun a => G fun i => if i = k then a else v.getD i d)]
      congr 1; funext _; congr 1; funext a; congr 1; funext i
      split <;> rfl
    · rw [← ih (by omega) fun F => p.expect fun a => G fun i => if i = m then a else F i]
      congr 1; funext v
      rw [expect_comm]
      congr 1; funext a; congr 1; funext b; congr 1; funext i
      by_cases h1 : i = k <;> by_cases h2 : i = m <;> simp_all

theorem icm_setKey {κ'} (k : BitVec κ) (k' : BitVec κ') (f : Cipher κ n → Rat) :
    icm (fun E => icm fun E' : Cipher κ' n => f (setKey E k E' k')) = icm f := by
  have h := vec_again (shuffle (Sym.blocks n)) [] k.isLt fun T => f
    ⟨fun j x => (T j.toNat).getD x.toNat 0, fun j y => .ofNat n ((T j.toNat).idxOf y)⟩
  simp only [icm, idealCipher, expect_bind, expect]
  rw [← h]
  congr 1; funext T
  rw [← vec_one _ [] k'.isLt]
  congr 1; funext T'; congr 1
  have e (j : BitVec κ) : j.toNat = k.toNat ↔ j = k := BitVec.toNat_inj
  simp only [setKey, e]
  congr 1 <;> funext j <;> split <;> rfl

theorem program_snoc (E : Cipher κ n) (k l xy) :
    program E k (l ++ [xy]) = swapOut (program E k l) k ((program E k l).enc k xy.1) xy.2 := by
  simp only [program, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem icm_step (k : BitVec κ) {l : List (BitVec n × BitVec n)} {x y} (hx : x ∉ l.map (·.1)) (hy : y ∉ l.map (·.2))
    (hn : (l.map (·.2)).Nodup) (f : Cipher κ n → Rat) :
    icm (fun E => ind (∀ xy ∈ l, E.enc k xy.1 = xy.2) * f (swapOut E k (E.enc k x) y)) =
      (2 ^ n - l.length) * icm fun E => ind ((∀ xy ∈ l, E.enc k xy.1 = xy.2) ∧ E.enc k x = y) * f E := by
  have hl := length_le_card hn
  rw [List.length_map, card_bitVec] at hl
  have hc : (((unusedG n (l.map (·.2))).length : Nat) : Rat) = 2 ^ n - l.length := by
    have : (unusedG n (l.map (·.2))).length + l.length = 2 ^ n := by
      rw [length_unusedG hn, List.length_map]; omega
    have := congrArg (Nat.cast : Nat → Rat) this
    rw [Rat.natCast_add, Rat.natCast_pow] at this
    have e : ((2 : Nat) : Rat) = 2 := rfl
    rw [e] at this; grind
  rw [← hc, ← lsum_const]
  calc _ = icm fun E => lsum (unusedG n (l.map (·.2))) fun v =>
          ind ((∀ xy ∈ l, E.enc k xy.1 = xy.2) ∧ E.enc k x = v) * f (swapOut E k v y) := by
        refine icm_congr fun E hE => ?_
        by_cases ha : ∀ xy ∈ l, E.enc k xy.1 = xy.2
        · have hm : E.enc k x ∈ unusedG n (l.map (·.2)) := mem_unusedG.2 fun hm => by
            obtain ⟨xy, h1, h2⟩ := List.mem_map.1 hm
            exact hx (List.mem_map.2 ⟨xy, h1, hE.inj ((ha xy h1).trans h2)⟩)
          rw [lsum_congr (g := fun v => ind (v = E.enc k x) * f (swapOut E k (E.enc k x) y)) fun v _ => by
            by_cases e : v = E.enc k x
            · subst e; rw [ind_true ⟨ha, rfl⟩, ind_true rfl]
            · rw [ind_false e, ind_false fun h => e h.2.symm, Rat.zero_mul, Rat.zero_mul],
            lsum_mul_right, lsum_ind_eq_of_nodup (nodup_unusedG ..), ind_true hm, ind_true ha]
        · rw [ind_false ha, Rat.zero_mul, lsum_congr (g := fun _ => 0) fun v _ => by
            rw [ind_false fun h => ha h.1, Rat.zero_mul], lsum_zero]
    _ = _ := by
        rw [icm_lsum]
        refine lsum_congr fun v hv => ?_
        rw [← icm_swapOut k v y fun E => ind ((∀ xy ∈ l, E.enc k xy.1 = xy.2) ∧ E.enc k x = y) * f E]
        refine icm_congr fun E _ => ?_
        congr 1
        refine ind_congr ?_
        simp only [swapOut, ite_true, swap_eq_right]
        refine and_congr_left fun _ => forall_congr' fun xy => forall_congr' fun hxy => ?_
        have h1 : xy.2 ≠ v := fun e => mem_unusedG.1 hv (List.mem_map.2 ⟨xy, hxy, e⟩)
        have h2 : xy.2 ≠ y := fun e => hy (List.mem_map.2 ⟨xy, hxy, e⟩)
        unfold swap; grind

/-- Conditioning on values is programming them. -/
theorem icm_program (k : BitVec κ) {l : List (BitVec n × BitVec n)} (hx : (l.map (·.1)).Nodup) (hy : (l.map (·.2)).Nodup)
    (f : Cipher κ n → Rat) :
    icm (fun E => ind (∀ xy ∈ l, E.enc k xy.1 = xy.2) * f E) * ff (2 ^ n) l.length = icm fun E => f (program E k l) := by
  rw [← l.reverse_reverse] at hx hy ⊢
  generalize l.reverse = r at hx hy
  induction r generalizing f with
  | nil => simp [ff, program, ind_true]
  | cons a r ih =>
    rw [List.reverse_cons] at hx hy ⊢
    rw [List.map_append, List.nodup_append] at hx hy
    simp only [program_snoc]
    rw [← ih (fun E => f (swapOut E k (E.enc k a.1) a.2)) hx.1 hy.1,
      icm_step k (fun h => hx.2.2 _ h _ (by simp) rfl) (fun h => hy.2.2 _ h _ (by simp) rfl) hy.1,
      List.length_append, List.length_singleton, ff]
    have : ∀ E : Cipher κ n, (∀ xy ∈ r.reverse ++ [a], E.enc k xy.1 = xy.2) ↔
        (∀ xy ∈ r.reverse, E.enc k xy.1 = xy.2) ∧ E.enc k a.1 = a.2 := fun E => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
    simp only [this]; grind

theorem enc_pt {E : Cipher κ n} (h : Valid E) (c : CipherQ κ n) : E.enc c.key (pt E c) = ct E c := by
  unfold pt ct; split
  · rfl
  · exact (h _ _).2

theorem swapOut_answer {E : Cipher κ n} (h : Valid E) {k x y c} (e : c.key = k → pt E c ≠ x ∧ ct E c ≠ y) :
    (swapOut E k (E.enc k x) y).answer c = E.answer c := by
  by_cases hk : c.key = k
  · have h1 : ct E c ≠ E.enc k x := fun a => (e hk).1 (h.inj (k := k) (by rw [← a, ← hk, enc_pt h]))
    have h2 := swap_other h1 (e hk).2
    unfold ct at h2
    unfold Cipher.answer swapOut
    cases hf : c.fwd <;> simp only [hf, hk, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢ <;> rw [h2]
  · simp only [Cipher.answer, swapOut, hk, ite_false]

theorem pt_ct_of_answer {E E' : Cipher κ n} {c} (e : E'.answer c = E.answer c) : pt E' c = pt E c ∧ ct E' c = ct E c := by
  unfold Cipher.answer at e; unfold pt ct
  cases hf : c.fwd <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] at e ⊢ <;> simp only [e, and_self]

theorem program_answer {E : Cipher κ n} (h : Valid E) {k l c} (e : c.key = k → ∀ xy ∈ l, pt E c ≠ xy.1 ∧ ct E c ≠ xy.2) :
    (program E k l).answer c = E.answer c := by
  induction l generalizing E with
  | nil => rfl
  | cons a l ih =>
    have h1 := swapOut_answer h (c := c) fun hk => e hk a List.mem_cons_self
    have h2 := pt_ct_of_answer h1
    rw [← h1]
    exact ih (valid_swapOut h _ _ _) fun hk xy hxy => by rw [h2.1, h2.2]; exact e hk xy (List.mem_cons_of_mem _ hxy)

theorem program_other (E : Cipher κ n) {k j} (l) (e : j ≠ k) :
    (program E k l).enc j = E.enc j ∧ (program E k l).dec j = E.dec j := by
  induction l generalizing E with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    have := ih (swapOut E k (E.enc k a.1) a.2)
    simp only [swapOut, e, ite_false] at this
    exact this

end Faest.QI
