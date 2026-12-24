import Refine.Frazil.Proof.Tables.Levers.Counter
/-! # The values of shared coins -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables (Value)
open frazil.tables.levers (Deeper)
open _root_.MoulinCores.Circuits (Bit bitAt)
variable {α C B S D : Type} {c : C}

section
variable {holds : C → B → Bit → Prop} {inv : C → Prop}
theorem Tr.also {x : StateT C Result α} {P Q : C → α → Prop} (h : Tr False holds inv x c P) (h' : Wt Any x c Q) :
    Tr False holds inv x c fun c' r => Q c' r ∧ P c' r :=
  fun i => ⟨False.elim, fun r e => let p := (h i).2 r e; ⟨p.1, p.2.1, (h'.out e).2, p.2.2⟩⟩
/-- A map over a list whose entries stand for values. -/
theorem Tr.mapM₂ {ι κ : Type} {tot : Prop} (f : ι → StateT C Result α) (R : C → ι → κ → Prop) (Q : C → α → κ → Prop)
    (up : ∀ c c' a v, Le holds c c' → R c a v → R c' a v) (up' : ∀ c c' a v, Le holds c c' → Q c a v → Q c' a v)
    (h : ∀ c i v, R c i v → Tr tot holds inv (f i) c fun c' a => Q c' a v) :
    ∀ (l : List ι) (vs : List κ) (c : C), List.Forall₂ (R c) l vs → Tr tot holds inv (l.mapM f) c fun c' r => List.Forall₂ (Q c') r vs
  | _, _, _, .nil => .ret .nil
  | i :: l, v :: vs, c, .cons p ps => by
    rw [List.mapM_cons]
    refine (h c i v p).bind fun c1 a u1 q => (Tr.mapM₂ f R Q up up' h l vs c1 (ps.imp fun _ _ => up _ _ _ _ u1)).bind fun c2 r u2 qs => ?_
    exact .ret (.cons (up' _ _ _ _ u2 q) qs)

variable [Inhabited B]
theorem bitForm_small (o : Ops (StateT C Result) B) (all zeros : List B) (f : ℕ → ℕ → Bool) :
    Wt Any (bitForm o all zeros f) c fun _ r => Small r all.length := by
  unfold bitForm
  rw [List.range_eq_range' (n := all.length)]
  exact (Tr.fold _ (fun k _ r => Small r k) _ 0 c _ Small.zero fun _ _ _ _ _ _ p => .map (Wt.any.mono fun _ _ _ _ => p.add _)).mono
    fun _ _ _ p => by rwa [zero_add] at p

theorem deep_tr {o : Ops (StateT C Result) B} (L : Law False holds inv o) {index fair j d} (table : List ℕ) (hw : j.length ≤ 7)
    (h0 : 0 < d.length) (ht : d.length ≤ 64) (hj : All holds c index j) (hd : All holds c fair d) :
    Tr False holds inv (rows o table index fair >>= fun r => r.mapM (settle o)) c fun c' r =>
      List.Forall₂ (VH holds c') r ((List.range (j.length + 1)).map (bitAt (atRow table j d))) := by
  have big : 2 ^ j.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hw
  refine Tr.bind (P := fun c' r => List.Forall₂ (fun t v => Small t 128 ∧ FH holds c' t v) r
    ((List.range (j.length + 1)).map (bitAt (atRow table j d)))) ?_ fun c1 r _ => Tr.mapM₂ _ (fun c' t v => Small t 128 ∧ FH holds c' t v) (VH holds)
      (fun _ _ _ _ u p => ⟨p.1, p.2.up u⟩) (fun _ _ _ _ u p => VH.up p u) (fun _ _ _ p => settle_tr L (p.1.mono (by norm_num)) p.2) _ _ _
  unfold rows
  refine (products_tr L hw hj).bind fun c1 all u1 p1 => (prefixes_tr L h0 (hd.up u1)).bind fun c2 z u2 p2 => ?_
  rw [hj.length_eq]
  refine (Tr.mapM _ (fun c' t i => Small t 128 ∧ FH holds c' t (bitAt (atRow table j d) i)) (fun _ _ _ _ u p => ⟨p.1, p.2.up u⟩) _ c2
    fun i _ c3 u3 => ?_).mono fun _ _ _ p => List.forall₂_map_right_iff.2 p
  rw [bitAt_eq]
  exact ((bitForm_tr L (fun g a => table[2 ^ j.length * g + a]!.testBit i) big (number_lt j) ht (first_le d) (p1.up (u2.trans u3))
    (p2.up u3)).also (bitForm_small o all z _)).mono fun _ _ _ p => ⟨p.1.mono (p1.1.trans_le big), p.2⟩

variable {o : Wide (StateT C Result) B S} (L : Law False holds inv o.toOps)
include L
theorem picked_tr {all pick β x n} (hn : n ≤ 128) (hx : x < n) (ha : Prods holds c all x n) (hp : All holds c pick β) (hl : β.length ≤ 1) :
    Tr False holds inv (picked o all pick) c fun c' r => VH holds c' r (bit (x = 0 ∧ β = [1])) := by
  unfold picked
  refine Tr.bind (P := fun c' t => Small t 1 ∧ FH holds c' t (bit (x = 0 ∧ β = [1]))) ?_
    fun _ _ _ p => settle_tr L (p.1.mono (by norm_num)) p.2
  rcases hp with _ | ⟨h, _ | _⟩
  · exact .ret ⟨Small.zero.mono (by omega), by simpa using FH.zero c⟩
  · rename_i y b
    rw [List.foldlM_cons]
    refine Tr.bind (.map ((function_tr L _ hn hx ha).mono fun c1 r u p => ?_)) fun _ _ _ p => .ret p
    refine ⟨Small.zero.add _, ?_⟩
    have := (FH.zero c1).add (a := .Bits y) (u _ _ h) p.1
    rwa [zero_add, decide_eq_true_eq, ← bit_one b, ← bit_and, bit_congr (q := x = 0 ∧ [b] = [1]) (by simp [and_comm])] at this
  · simp at hl

theorem ownBit_tr (T : Deeper) {w all zeros other x F} {β : Prop} [Decidable β] (i : ℕ) (hw : w ≤ 7) (hx : x < 2 ^ (w - 2)) (hF : F ≤ 17)
    (ha : Prods holds c all x (2 ^ (w - 2))) (hz : Zeros holds c zeros F 17) (ho : VH holds c other (bit (x = 0 ∧ β))) :
    Tr False holds inv (ownBit o T w all zeros other i) c fun c' r =>
      FH holds c' r (bitAt (if x = 0 ∧ β then (nats T.halves.val)[F]! else ownAt T w F x) i) := by
  unfold ownBit
  refine (bitForm_tr L (fun G j => (ownAt T w G j).testBit i) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show w - 2 ≤ 7 by omega)) hx
    (by omega) hF ha hz).bind fun c1 t u1 p1 => ?_
  refine .map ((total_tr L (v := ((List.range 17).filter fun G => gapAt T w i G != gapAt T w i (G + 1)).map fun G => bit (G < F)) ?_
    (All.map _ _ _ fun G hG => u1 _ _ (hz.2 G (List.mem_range.1 (List.mem_filter.1 hG).1)))).mono fun c2 r u2 q => ?_)
  · have := List.length_filter_le (fun G => gapAt T w i G != gapAt T w i (G + 1)) (List.range 17)
    simp only [List.length_map, List.length_range] at this ⊢; omega
  · have q1 := q.1
    rw [telescope (gapAt T w i), min_eq_right hF] at q1
    convert (p1.up u2).add (ho.up (u1.trans u2)) q1 using 1
    rw [bitAt_eq]
    split
    · rw [bit_pos ‹_ ∧ _›, one_mul, gapAt, Nat.testBit_xor, bit_xor, ‹x = 0 ∧ β›.1, ← add_assoc, twice, zero_add]
    · rw [bit_neg ‹¬ (_ ∧ _)›, zero_mul, add_zero]
end

/-- The own value with the coins before j. -/
theorem coin_step (δ : ℕ → Bool) (V : ℕ → Bit) (a : Bit) (l j : ℕ) : a + (if δ l ∧ before δ l < j then V (before δ l) else 0) + turn δ l j * V j =
    a + if δ l ∧ before δ l < j + 1 then V (before δ l) else 0 := by
  rw [add_assoc, turn, ← bit_and]
  by_cases h : δ l ∧ before δ l = j
  · rw [bit_pos h, if_neg (by omega), if_pos ⟨h.1, by omega⟩, h.2, zero_add, one_mul]
  · rw [bit_neg h, zero_mul, add_zero]
    congr 2
    exact propext (and_congr_right fun d => ⟨by omega, fun _ => by have := not_and.1 h d; omega⟩)

open Classical in
theorem shared_tr [Inhabited B] {all : C → D → Bit → Prop} {o : Wide (StateT C Result) B S} {H : ℕ → C → B → Bit → Prop}
    {Sh : ℕ → C → S → Bit → Prop} {g : ℕ} (W : Wired all o H Sh) (J : Joins all o g H) {T : Deeper} {w t : ℕ} (hT : FitDeeper T w t)
    {own coins : List B} (ho : own.length = w + 15 ∨ own.length = w + 16) (hc : coins.length = w + t - 18) (x coin : ℕ → List Bit)
    (hx : ∀ i < 64, All (H i) c own (x i)) (hy : ∀ j < 5, All (H j) c coins (coin j)) : Wt all (shared o g T w own coins) c fun c' r =>
      ∀ i < 64, List.Forall₂ (FH (H i) c') r ((List.range w).map (bitAt (inGroup T w x coin i))) := by
  obtain ⟨⟨w3, t18, -⟩, ⟨l1, l2, -, -, -, t64, -⟩, ⟨-, -, w7⟩, -⟩ := hT
  let V (j : ℕ) := atRow (nats T.deep.val) ((coin j).take (w - 1)) ((coin j).drop (w - 1))
  let δ (l : ℕ) : Bool := decide (Deep w (x l))
  let F (l : ℕ) := first (fairOf w (x l))
  let n (l : ℕ) := number ((x l).take (w - 2))
  have lx (l) (hl : l < 64) : ((x l).take (w - 2)).length = w - 2 ∧ (fairOf w (x l)).length = 17 ∧ ((x l).drop (w + 15)).length ≤ 1 := by
    have := (hx l hl).length_eq
    simp only [fairOf, List.length_take, List.length_drop]; omega
  have F17 (l) (hl : l < 64) : F l ≤ 17 := (lx l hl).2.1 ▸ first_le _
  have nl (l) (hl : l < 64) : n l < 2 ^ (w - 2) := (lx l hl).1 ▸ number_lt _
  unfold shared
  rw [← bind_assoc]
  refine (Wt.runs (H := H) (n := 5) (P := fun j c' r => List.Forall₂ (VH (H j) c') r ((List.range' 0 w).map (bitAt (V j)))) (by omega)
    fun j hj => ?_).bind fun c1 deep u1 p1 => ?_
  · have := (hy j hj).length_eq
    refine (deep_tr (W.law j c) _ (by simp; omega) (by simp; omega) (by simp; omega) (List.forall₂_take _ (hy j hj))
      (List.forall₂_drop _ (hy j hj))).mono fun _ _ _ p => ?_
    rwa [List.length_take, show min (w - 1) (coin j).length + 1 = w by omega, List.range_eq_range'] at p
  refine (Wt.runs (H := H) (n := 64) (P := fun l c' r => Prods (H l) c' r (n l) (2 ^ (w - 2))) (by omega) fun l hl => ?_).bind
    fun c2 ps u2 p2 => ?_
  · have := products_tr (W.law l c1) (by rw [(lx l hl).1]; omega) (List.forall₂_take (w - 2) ((hx l hl).up (W.up l u1)))
    rwa [(lx l hl).1] at this
  refine (Wt.runs (H := H) (n := 64) (P := fun l c' r => Zeros (H l) c' r (F l) 17) (by omega) fun l hl => ?_).bind fun c3 zs u3 p3 => ?_
  · have := prefixes_tr (W.law l c2) (d := fairOf w (x l)) (by rw [(lx l hl).2.1]; omega)
      (List.forall₂_take 17 (List.forall₂_drop (w - 2) ((hx l hl).up (W.up l (u1.trans u2)))))
    rwa [(lx l hl).2.1] at this
  refine (Wt.runs (H := H) (n := 64) (by omega) fun l hl => picked_tr (W.law l c3) (Nat.pow_le_pow_right (n := 2) (by norm_num)
    (show w - 2 ≤ 7 by omega)) (nl l hl) ((p2 l hl).up (W.up l u3)) (List.forall₂_drop (w + 15) ((hx l hl).up (W.up l (u1.trans (u2.trans u3)))))
    (lx l hl).2.2).bind fun c4 other u4 p4 => ?_
  refine (counter_tr W J δ fun l hl => ?_).bind fun c5 r u5 p5 => ?_
  · have := F17 l hl
    rw [bit_congr (q := 16 < F l) (decide_eq_true_iff.trans (by show F l = 17 ↔ _; omega))]
    exact W.up l u4 _ _ ((p3 l hl).2 16 (by omega))
  refine (Tr.mapM _ (fun c' y j => j < 5 → ∀ l < 64, H l c' y (turn δ l j)) (fun _ _ _ _ u p hj l hl => W.up l u _ _ (p hj l hl)) _ c5
    fun j hj c6 u6 => (takes_tr J δ (List.mem_range.1 hj) (W.up 0 u6 _ _ p5.1) (p5.2.up W δ u6)).mono fun _ _ _ p _ => p).bind
    fun c6 taken u6 p6 => ?_
  have tk (j) (hj : j < 5) : ∀ l < 64, H l c6 taken[j]! (turn δ l j) := by
    have e := p6.length_eq
    rw [getElem!_pos taken j (by simpa [e] using hj)]
    simpa [hj] using (List.forall₂_iff_get.1 p6).2 j (by simpa [e] using hj) (by simpa using hj)
  refine (Tr.mapM _ (fun c' r i => i < w → ∀ l < 64, FH (H l) c' r (bitAt (inGroup T w x coin l) i))
    (fun _ _ _ _ u p hi l hl => (p hi l hl).up (W.up l u)) _ c6 fun i hi c7 u7 => ?_).mono fun _ _ _ p l hl => ?_
  swap
  · rw [List.forall₂_map_right_iff]
    have e := p.length_eq
    exact List.forall₂_iff_get.2 ⟨e, fun i h1 h2 => (List.forall₂_iff_get.1 p).2 i h1 h2 (by simpa using h2) l hl⟩
  have u47 := u5.trans (u6.trans u7)
  refine (Wt.runs (H := H) (n := 64) (by omega) fun l hl => ownBit_tr (W.law l c7) T i w7 (nl l hl) (F17 l hl)
    ((p2 l hl).up (W.up l (u3.trans (u4.trans u47)))) ((p3 l hl).up (W.up l (u4.trans u47))) ((p4 l hl).up (W.up l u47))).bind
    fun c8 f u8 p8 => ?_
  rw [List.range_eq_range']
  refine (Tr.fold _ (fun j c' r => ∀ l < 64, FH (H l) c' r (bitAt (if n l = 0 ∧ (x l).drop (w + 15) = [1] then (nats T.halves.val)[F l]!
    else ownAt T w (F l) (n l)) i + if δ l ∧ before δ l < j then bitAt (V (before δ l)) i else 0)) 5 0 c8 _ (by simpa using p8)
    fun j c9 s _ hj u9 q => .map ?_).mono fun _ _ _ q _ l hl => ?_
  · have := getD_rel (p1 j (by omega)) (.Fixed false) (List.mem_range.1 hi)
    rw [zero_add] at this
    refine (lent_tr J (by omega) (this.up (W.up j (u2.trans (u3.trans (u4.trans (u47.trans (u8.trans u9)))))))).mono fun c10 y u10 p l hl => ?_
    rw [← coin_step δ fun j => bitAt (V j) i]
    exact ((q l hl).up (W.up l u10)).add (a := .Bits taken[j]!) (W.up l (u7.trans (u8.trans (u9.trans u10))) _ _ (tk j (by omega) l hl)) (p l hl)
  · convert q l hl using 1
    have z : bitAt 0 i = 0 := by simp [bitAt]
    show bitAt (if F l = 17 then if before δ l < 5 then V (before δ l) else 0 else _) i = _
    by_cases d : F l = 17
    · have e1 : (nats T.halves.val)[F l]! = 0 := getElem!_neg _ _ (by simp; omega)
      have e2 : ownAt T w (F l) (n l) = 0 := getElem!_neg _ _ (by simp [d]; omega)
      have e3 : δ l = true := decide_eq_true d
      rw [if_pos d, e1, e2, ite_self, z, zero_add, e3, apply_ite (bitAt · i), z]
      simp
    · have e3 : δ l = false := decide_eq_false d
      rw [if_neg d, e3, if_neg (c := false = true ∧ _) (by simp), add_zero]

end Refine.Frazil.Tables.Proof
