import Common.Hops.Statement.ExpandA
/-! # Writing values into a stream -/
namespace Common.ExpandA
open Finset
/-- Byte `e` of the number `v`, with the top bit of `b` kept in the last byte. -/
def put (v b e : ℕ) : ℕ := v / 256 ^ e % 256 + if e = 2 then 128 * (b / 128) else 0
theorem put_lt {v b e : ℕ} (hv : v < 2 ^ 23) (hb : b < 256) : put v b e < 256 := by
  unfold put
  split_ifs with h
  · subst h; omega
  · omega
theorem byte_lt (x : Stream) (j e) : byte x j e < 256 := (x _).isLt
theorem byte_fill (a : Poly) (u : Stream) (j : Fin 448) (e : Fin 3) : byte (fill a u) j e =
    if h : (taken u).idxOf j < 256 ∧ triple u j < q then put (a ⟨_, h.1⟩).val (byte u j e) e else byte u j e := by
  have key : ∀ (i : Fin 1344) (j' : Fin 448), j'.val = i.val / 3 → (fill a u i).val =
      if h : (taken u).idxOf j' < 256 ∧ triple u j' < q then put (a ⟨_, h.1⟩).val (u i).val (i.val % 3) else (u i).val := by
    intro i j' hj
    have lt : i.val / 3 < 448 := by have := i.isLt; clear hj; omega
    obtain rfl : j' = ⟨i / 3, lt⟩ := Fin.ext hj
    unfold fill
    dsimp only
    by_cases h : (taken u).idxOf ⟨i / 3, lt⟩ < 256 ∧ triple u ⟨i / 3, lt⟩ < q
    · have hv : (a ⟨_, h.1⟩).val < 2 ^ 23 := (ZMod.val_lt _).trans (by decide)
      rw [dif_pos h, dif_pos h]
      exact Nat.mod_eq_of_lt (put_lt (e := i.val % 3) hv (u i).isLt)
    · rw [dif_neg h, dif_neg h]
  have he := e.isLt
  have := key ⟨3 * j + e, by omega⟩ j (by dsimp only; omega)
  rw [show (3 * j.val + e.val) % 3 = e.val by omega] at this
  exact this
theorem triple_fill (a : Poly) (u : Stream) (j : Fin 448) : triple (fill a u) j =
    if h : (taken u).idxOf j < 256 ∧ triple u j < q then (a ⟨_, h.1⟩).val else triple u j := by
  conv_lhs => unfold triple
  simp only [byte_fill]
  split_ifs with h
  · have hv : (a ⟨_, h.1⟩).val < 2 ^ 23 := (ZMod.val_lt _).trans (by decide)
    have := byte_lt u j 2
    simp only [put, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    norm_num
    omega
  · rfl
theorem taken_fill (a : Poly) (u : Stream) : taken (fill a u) = taken u := by
  conv_lhs => unfold taken
  conv_rhs => unfold taken
  refine List.filter_congr fun j _ => ?_
  rw [triple_fill]
  split_ifs with h
  · rw [decide_eq_true (ZMod.val_lt _), decide_eq_true h.2]
  · rfl
theorem taken_nodup (x : Stream) : (taken x).Nodup := (List.nodup_finRange _).filter _
theorem mem_taken {x : Stream} {j} : j ∈ taken x ↔ triple x j < q := by simp [taken]
theorem rej_fill (a : Poly) (u : Full) : rej (fill a u.1) = a := by
  funext k
  have hk : k.val < (taken u.1).length := k.isLt.trans_le u.2
  have hi : (taken u.1).idxOf (taken u.1)[k.val] = k.val := (taken_nodup _).idxOf_getElem _ hk
  (rewrite [rej_fun]; beta_reduce)
  rw [taken_fill, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, triple_fill,
    dif_pos ⟨by rw [hi]; exact k.isLt, mem_taken.1 (List.getElem_mem hk)⟩, ZMod.natCast_zmod_val]
  exact congrArg a (Fin.ext hi)
theorem rej_at (u : Stream) (j : Fin 448) (h : (taken u).idxOf j < 256 ∧ triple u j < q) :
    (rej u ⟨_, h.1⟩).val = triple u j := by
  (rewrite [rej_fun]; beta_reduce)
  dsimp only
  rw [List.getElem?_idxOf (mem_taken.2 h.2), Option.map_some, Option.getD_some, ZMod.val_natCast, Nat.mod_eq_of_lt h.2]
theorem stream_ext {x y : Stream} (h : ∀ j e, byte x j e = byte y j e) : x = y := by
  funext i
  have := h ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩
  unfold byte at this
  have e : (⟨3 * (i.val / 3) + i.val % 3, by omega⟩ : Fin 1344) = i := Fin.ext (by dsimp only; omega)
  simp only [e] at this
  exact Fin.ext this
theorem fill_fill (a : Poly) (u : Stream) : fill (rej u) (fill a u) = u := by
  refine stream_ext fun j e => ?_
  rw [byte_fill]
  by_cases h : (taken u).idxOf j < 256 ∧ triple u j < q
  · have h' : (taken (fill a u)).idxOf j < 256 ∧ triple (fill a u) j < q :=
      ⟨by rw [taken_fill]; exact h.1, mem_taken.1 (by rw [taken_fill]; exact mem_taken.2 h.2)⟩
    have e1 : (rej u ⟨_, h'.1⟩).val = triple u j := by
      rw [← rej_at u j h]; exact congrArg (fun k => (rej u k).val) (Fin.ext (by simp only [taken_fill]))
    rw [dif_pos h', e1, byte_fill, dif_pos h]
    have hv : (a ⟨_, h.1⟩).val < 2 ^ 23 := (ZMod.val_lt _).trans (by decide)
    have b0 := byte_lt u j 0; have b1 := byte_lt u j 1; have b2 := byte_lt u j 2
    generalize (a ⟨_, h.1⟩).val = v at hv
    unfold triple put
    fin_cases e <;> simp <;> omega
  · have h' : ¬ ((taken (fill a u)).idxOf j < 256 ∧ triple (fill a u) j < q) := fun h' =>
      h ⟨by rw [← taken_fill a]; exact h'.1, mem_taken.1 (by rw [← taken_fill a]; exact mem_taken.2 h'.2)⟩
    rw [dif_neg h', byte_fill, dif_neg h]
theorem fills (a : Poly) (u : Full) : taken (fill a u.1) = taken u.1 ∧ rej (fill a u.1) = a ∧ fill (rej u.1) (fill a u.1) = u.1 :=
  ⟨taken_fill a u.1, rej_fill a u, fill_fill a u.1⟩
theorem controls : Needed := by
  have t : taken (fun _ => 255) = [] := by decide +kernel
  refine ⟨⟨fun _ => 255, by rw [t]; decide, (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _), fun h => ?_⟩,
    fun x y h => ?_⟩
  · have f : fill 1 (fun _ => 255) = fun _ => 255 := by
      funext i; simp only [fill]; split_ifs with c
      · exact absurd c.2 (by simp [triple, byte, q])
      all_goals first | rfl | exact absurd c.2 (by simp [triple, byte, q])
    have := congrFun h 0
    rw [f] at this; simp only [rej_form, t] at this
    exact absurd this (by decide +kernel)
  · have : triple x = triple y := funext fun j => by
      have a := h ⟨3 * j + (0 : Fin 3), by omega⟩; have b := h ⟨3 * j + (1 : Fin 3), by omega⟩; have c := h ⟨3 * j + (2 : Fin 3), by omega⟩
      rw [if_neg (by simp)] at a; rw [if_neg (by simp)] at b; rw [if_pos (by simp)] at c
      simp only [triple, byte, a, b, c]
    (rewrite [rej_fun]; beta_reduce; unfold taken); rw [this]
end Common.ExpandA
