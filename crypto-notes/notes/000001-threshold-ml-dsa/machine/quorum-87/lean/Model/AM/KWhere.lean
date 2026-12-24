import Model.AM.KDefs
import Model.PE.KeygenMain
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE

section
variable {F : Type} [Field F] {α β : Type}
def IsO (n : Nat) (w : A F) : Prop := ∃ z, w = add (var (.msk .O n)) (cst z)
def cntO (l : List MM.Pg.Sh) : Nat := after (fun _ => 0) l .O
theorem after_O (c : Cnt) (l : List MM.Pg.Sh) : after c l .O = c .O + cntO l := by simp [cntO, after]
theorem cntO_append (l m : List MM.Pg.Sh) : cntO (l ++ m) = cntO l + cntO m := by
  unfold cntO; rw [after_append, after_O]; rfl
theorem cntO_O (n m : Nat) : cntO (List.replicate n (some .O, m)) = n := by
  unfold cntO; rw [after_rep_some]; simp
theorem cntO_W (n m : Nat) : cntO (List.replicate n (some .W, m)) = 0 := by
  unfold cntO; rw [after_rep_some]; simp
theorem cntO_none (n m : Nat) : cntO (List.replicate n (none, m)) = 0 := by
  unfold cntO; rw [after_rep_none]
def Prem (sh : List MM.Pg.Sh) (n : Nat) (w : Nat → A F) : Prop :=
  ∀ j m, sh[j]? = some (some .O, m) → IsO (n + cntO (sh.take j)) (w j)
def OPos : MM.Pg.Circ F α → List (List MM.Pg.Sh) → Nat → (α → Prop) → Prop
  | .done a, _, _, Q => Q a
  | .round _ k, shs, n, Q => ∀ w, Prem (shs.headD []) n w → OPos (k w) shs.tail (n + cntO (shs.headD [])) Q
theorem OPos.run {P : MM.Pg.Circ F α} {shs : List (List MM.Pg.Sh)} {c : Cnt} {Q : α → Prop} (h : OPos P shs (c .O) Q)
    (zp : Nat → F) (t : Nat) (hs : (P.run zp t c).1.map (List.map Ent.sh) = shs) : Q (P.run zp t c).2 := by
  induction P generalizing t shs c with
  | done a => exact h
  | round reqs k ih =>
    simp only [MM.Pg.Circ.run, List.map_cons, sh_alloc] at hs ⊢
    subst hs
    refine ih _ (c := after c (reqs.map Req.sh)) ?_ _ rfl
    rw [after_O]
    exact h _ fun j m hj => ⟨_, by rw [← after_O]; exact wires_shape c reqs zp t hj⟩
def RO (b : Rnd F α) (sh : List MM.Pg.Sh) (n : Nat) (Q : α → Prop) : Prop := ∀ w, Prem sh n w → Q (b.k w)
theorem OPos.then {b : Rnd F β} {f : β → MM.Pg.Circ F α} {sh : List MM.Pg.Sh} {tl : List (List MM.Pg.Sh)} {n n' : Nat}
    {R : β → Prop} {Q : α → Prop} (e : n + cntO sh = n') (h : RO b sh n R)
    (h' : ∀ x, R x → OPos (f x) tl n' Q) : OPos (b.then f) (sh :: tl) n Q := fun w hw => e ▸ h' _ (h w hw)
theorem OPos.skip {b : Rnd F β} {f : β → MM.Pg.Circ F α} {sh : List MM.Pg.Sh} {tl : List (List MM.Pg.Sh)} {n : Nat}
    {Q : α → Prop} (e : cntO sh = 0) (h' : ∀ x, OPos (f x) tl n Q) : OPos (b.then f) (sh :: tl) n Q :=
  OPos.then (R := fun _ => True) (by rw [e]; rfl) (fun _ _ => trivial) fun x _ => h' x
theorem Prem.block {a m n : Nat} {rest : List MM.Pg.Sh} {w : Nat → A F} (h : Prem (List.replicate a (some .O, m) ++ rest) n w)
    (ps : Nat → List (A F × A F)) (l : Nat → A F) :
    (∀ i, i < a → IsO (n + i) ((forN a fun i => mul .O (ps i) (l i)).k w i)) ∧
      Prem rest (n + a) fun j => w ((forN a fun i => mul .O (ps i) (l i)).reqs.length + j) := by
  refine ⟨fun i hi => ?_, fun j m' hj => ?_⟩
  · rw [forN_k (m := 1) (fun _ => rfl) _ hi]
    have := h i m (by rw [get_rep, if_pos hi])
    rw [List.take_append_of_le_length (by simpa using Nat.le_of_lt hi), List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hi),
      cntO_O] at this
    show IsO _ (w (i * 1 + 0))
    rwa [Nat.mul_one, Nat.add_zero]
  · rw [len_forN (m := 1) fun _ => rfl, Nat.mul_one]
    have := h (a + j) m' (by rw [get_rep, if_neg (by omega), Nat.add_sub_cancel_left]; exact hj)
    rw [List.take_append, List.take_replicate, Nat.min_eq_right (Nat.le_add_right _ _), List.length_replicate,
      Nat.add_sub_cancel_left, cntO_append, cntO_O, ← Nat.add_assoc] at this
    exact this
theorem RO.imp {b : Rnd F α} {sh : List MM.Pg.Sh} {n : Nat} {Q Q' : α → Prop} (h : RO b sh n Q) (e : ∀ x, Q x → Q' x) :
    RO b sh n Q' := fun w hw => e _ (h w hw)
theorem ro_true (b : Rnd F α) (sh : List MM.Pg.Sh) (n : Nat) : RO b sh n fun _ => True := fun _ _ => trivial
theorem RO.cons {a m n : Nat} {rest : List MM.Pg.Sh} {b : Rnd F α} {Q : α → Prop} (ps : Nat → List (A F × A F)) (l : Nat → A F)
    (h : RO b rest (n + a) Q) : RO ((forN a fun i => mul .O (ps i) (l i)).both b) (List.replicate a (some .O, m) ++ rest) n
      fun x => (∀ i, i < a → IsO (n + i) (x.1 i)) ∧ Q x.2 := fun _ hw => ⟨(hw.block ps l).1, h _ (hw.block ps l).2⟩
end

attribute [local irreducible] forN forL MM.Pg.sum List.range List.replicate in
theorem keygen_masks {F : Type} [Field F] [DecidableEq F] (C : Consts F) (zp : Nat → F) :
    let o := (keygen C).out zp
    (∀ i, i < 3840 → IsO i (o.s i)) ∧ (∀ k, k < 325 → IsO (3840 + k) (o.γ k)) ∧ ∀ n, n < 2 → IsO (4165 + n) (o.bit n) := by
  refine OPos.run (c := cnt3 0 0 0) (shs := keygenShape) (Q := fun o : KeyOut F => (∀ i, i < 3840 → IsO i (o.s i)) ∧
    (∀ k, k < 325 → IsO (3840 + k) (o.γ k)) ∧ ∀ n, n < 2 → IsO (4165 + n) (o.bit n)) ?_ zp 0 ((good_keygen C).run zp 0).1
  have w1 : ∀ n, cntO (List.replicate n W1) = 0 := fun n => cntO_W n 1
  show OPos _ _ 0 _
  unfold keygen keygenShape
  refine OPos.skip (cntO_none _ _) fun sq => OPos.skip (by rw [cntO_append, w1, cntO_none]) fun r4 =>
    OPos.then (n' := 4165) (R := fun x : (Nat → A F) × (Nat → A F) × (Nat → A F) × (Nat → Sg F) => (∀ i, i < 3840 → IsO i (x.1 i)) ∧
      ∀ k, k < 325 → IsO (3840 + k) (x.2.1 k))
      (by rw [cntO_append, cntO_append, cntO_append, cntO_O, cntO_O, cntO_W, w1]) ?_ fun r5 q5 =>
    OPos.skip (by rw [cntO_append, cntO_append, w1, cntO_W, cntO_W]) fun r6 => OPos.skip (w1 _) fun s7 => OPos.skip (w1 _) fun s8 =>
    OPos.skip (w1 _) fun s9 => OPos.skip (cntO_none _ _) fun g => OPos.skip (cntO_none _ _) fun o => OPos.skip (w1 _) fun _ =>
    OPos.skip (w1 _) fun _ => OPos.skip (w1 _) fun _ => OPos.skip (w1 _) fun t15 =>
    OPos.then (R := fun x : Nat → A F => ∀ n, n < 2 → IsO (4165 + n) (x n)) rfl ?_ fun b qb => ⟨q5.1, q5.2, qb⟩
  · unfold kg5
    exact (RO.cons _ _ (RO.cons _ _ (ro_true _ _ _))).imp fun x q =>
      ⟨fun i hi => by have := q.1 i hi; rwa [Nat.zero_add] at this, fun i hi => by have := q.2.1 i hi; rwa [Nat.zero_add] at this⟩
  · intro w hw n hn
    have a := hw 0 74 (by rw [get_rep, if_pos (by omega)])
    have b := hw 1 72 (by rw [get_rep, if_neg (by omega), List.getElem?_replicate, if_pos (by omega)])
    rw [List.take_append_of_le_length (by simp), List.take_replicate, cntO_O] at a b
    by_cases e : n = 0
    · subst e; exact a
    · obtain rfl : n = 1 := by omega
      exact b

section
variable {F : Type} [Field F] {ω : F}
open LK.Dft
open Sig (sumTo sumTo_congr sumTo_add sumTo_sub sumTo_single sumTo_eq_zero pow_mul')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] MM.Pg.sum Sig.sumTo
/-- The value at slot k of the symmetric Laurent polynomial with the coefficients d 0, …, d 127. -/
def symV (ω : F) (d : Nat → F) (k : Nat) : F := sumTo 128 fun j => d j * (ω ^ (k * j) + if j = 0 then 0 else ω ^ (k * (648 - j)))
theorem pow_pair (h : Root ω) {a b c u v : Nat} (ea : a + c = 648 * u) (eb : b + c = 648 * v) : ω ^ a = ω ^ b := by
  have o : ∀ u, ω ^ (648 * u) = 1 := fun u => by rw [pow_mul', h.one, Semiring.one_pow]
  have x := (Semiring.pow_add ω a c).symm.trans (ea ▸ o u)
  have y := (Semiring.pow_add ω b c).symm.trans (eb ▸ o v)
  generalize ω ^ a = p at x; generalize ω ^ b = q at y; generalize ω ^ c = r at x y
  calc p = p * (q * r) := by rw [y, Semiring.mul_one]
    _ = q * (p * r) := by grind
    _ = q := by rw [x, Semiring.mul_one]
theorem symV_min (h : Root ω) (d : Nat → F) {k : Nat} (hk : k < 648) : symV ω d (min k (648 - k)) = symV ω d k := by
  rcases Nat.le_total k (648 - k) with c | c
  · rw [Nat.min_eq_left c]
  rw [Nat.min_eq_right c]
  refine sumTo_congr fun j hj => ?_
  have e1 : ∀ x, (648 - k) * x + k * x = 648 * x := fun x => by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : k * (648 - j) + k * j = 648 * k := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  split
  · rename_i z; subst z; simp only [Nat.mul_zero]
  · rw [pow_pair h (e1 j) e2, pow_pair h (e1 (648 - j)) ((Nat.add_comm _ _).trans e2)]; grind
theorem lr_pow (h : Root ω) (e m : Nat) : lr ω (fun k => ω ^ (k * e)) m = if (648 - m + e) % 648 = 0 then 1 else 0 := by
  unfold lr
  rw [sumTo_congr (g := fun k => ω ^ (k * (648 - m + e))) fun k _ => by rw [Nat.mul_add, Semiring.pow_add], h.orth]
  have i0 := Field.mul_inv_cancel h.n0
  split <;> grind
theorem lr_symV (h : Root ω) (d : Nat → F) {m : Nat} (hm : m < 520) : lr ω (symV ω d) m = if m < 128 then d m else 0 := by
  have a : ∀ j, j < 128 → lr ω (fun k => ω ^ (k * j) + if j = 0 then 0 else ω ^ (k * (648 - j))) m = if j = m then 1 else 0 := fun j hj => by
    have x := lr_pow h j m
    have y := lr_pow h (648 - j) m
    unfold lr at x y ⊢
    by_cases z : j = 0
    · simp only [z, if_true, Semiring.add_zero] at x ⊢
      rw [x]; split <;> split <;> first | rfl | omega
    · simp only [z, if_false, Semiring.left_distrib]
      rw [sumTo_add, Semiring.left_distrib, x, y, if_neg (show ¬ (648 - m + (648 - j)) % 648 = 0 by omega), Semiring.add_zero]
      split <;> split <;> first | rfl | omega
  unfold symV
  rw [lr_sum 128 d (fun j k => ω ^ (k * j) + if j = 0 then 0 else ω ^ (k * (648 - j))),
    sumTo_congr (g := fun j => d j * if j = m then 1 else 0) fun j hj => by rw [a j hj]]
  split
  · rw [sumTo_single 128 m _ ‹_› fun j _ ne => by rw [if_neg ne]; grind, if_pos rfl, Semiring.mul_one]
  · exact sumTo_eq_zero fun j hj => by rw [if_neg (by omega)]; grind
theorem gam_move [DecidableEq F] (C : Consts F) (hω : Root C.ω) (γ : Nat → A F) (s s0 : Pl → F) (d : Nat → F)
    (h : ∀ k, k < 325 → (γ k).eval s - (γ k).eval s0 = symV C.ω d k) {j : Nat} (hj : j < 128) :
    (gam C γ j).eval s - (gam C γ j).eval s0 = d j := by
  have l : ∀ m, LK.lauV C (fun k => (γ k).eval s) m - LK.lauV C (fun k => (γ k).eval s0) m = lr C.ω (symV C.ω d) m := fun m => by
    have z : ∀ a b c : F, a * b - a * c = a * (b - c) := fun _ _ _ => by grind
    unfold LK.lauV lr
    rw [z, ← sumTo_sub]
    exact congrArg _ (sumTo_congr fun k hk => by rw [z, h _ (by omega), symV_min hω d hk])
  have a := (l j).trans (lr_symV hω d (by omega))
  have b := (l (j + 392)).trans (lr_symV hω d (by omega))
  rw [if_pos hj] at a; rw [if_neg (by omega)] at b
  rw [LK.ev_gam (C := C) (s := s) (fun _ _ => rfl), LK.ev_gam (C := C) (s := s0) fun _ _ => rfl, LK.gamV, LK.gamV]
  grind
end
theorem rootOk_real : LK.Dft.Root (realC.ω : FP) := LK.root_om

end E2E.AD.MK
