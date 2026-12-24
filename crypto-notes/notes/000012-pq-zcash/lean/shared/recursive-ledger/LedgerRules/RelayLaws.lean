import LedgerRules.Relay
/-! The policy's invariants. -/
namespace LedgerRules.Relay
variable {α σ : Type} {P : Par}
@[simp] theorem size_nil : size ([] : List (Item α)) = 0 := rfl
@[simp] theorem size_cons (x : Item α) (l) : size (x :: l) = x.u + size l := by simp [size]
@[simp] theorem size_app (a b : List (Item α)) : size (a ++ b) = size a + size b := by simp [size]
@[simp] theorem wt_nil : wt ([] : List (Item α)) = 0 := rfl
@[simp] theorem wt_cons (x : Item α) (l) : wt (x :: l) = x.w + wt l := by simp [wt]
@[simp] theorem tw_nil : tw ([] : List (Item α)) = 0 := rfl
@[simp] theorem tw_cons (x : Item α) (l) : tw (x :: l) = x.t + tw l := by simp [tw]
theorem size_wt {l : List (Item α)} (h : ∀ x ∈ l, x.u ≤ x.w) : size l ≤ wt l := by
  induction l with
  | nil => simp
  | cons x t ih => have := h x (by simp); have := ih fun y hy => h y (by simp [hy]); simp; omega
theorem size_split (q r : Item α → Bool) (e : ∀ x, r x = !q x) (l) : size l = size (l.filter q) + size (l.filter r) := by
  induction l with
  | nil => rfl
  | cons x t ih => cases h : q x <;> simp [List.filter, h, e x, ih] <;> omega
theorem fit_spec (l : List (Item α)) (r) : (fit r l).1 ++ (fit r l).2 = l ∧ size (fit r l).1 ≤ r ∧ ∀ y ∈ (fit r l).2.head?, r < size (fit r l).1 + y.u := by
  induction l generalizing r with
  | nil => simp [fit]
  | cons y t ih =>
    unfold fit; split
    · obtain ⟨a, b, c⟩ := ih (r - y.u); refine ⟨by simp [a], by simp; omega, fun z hz => ?_⟩
      have := c z hz; simp; omega
    · simp; omega
theorem clash_symm (x y : Item α) : clash x y = clash y x := by
  rw [Bool.eq_iff_iff]; simp only [clash, List.any_eq_true, List.contains_iff_mem]; exact ⟨fun ⟨k, a, b⟩ => ⟨k, b, a⟩, fun ⟨k, a, b⟩ => ⟨k, b, a⟩⟩
/-- units of class d or more -/
def hi (P : Par) (d : Nat) (l : List (Item α)) : Nat := size (l.filter (d ≤ ·.c P))
theorem hi_le (d) (l : List (Item α)) : hi P d l ≤ size l := by
  have := size_split (fun x : Item α => d ≤ x.c P) _ (fun _ => rfl) l; unfold hi; omega
theorem hi_app (d) (a b : List (Item α)) : hi P d (a ++ b) = hi P d a + hi P d b := by simp [hi]
theorem hi_zero {d} {l : List (Item α)} (h : ∀ x ∈ l, x.c P < d) : hi P d l = 0 := by
  unfold hi; rw [List.filter_eq_nil_iff.2 fun x hx => by have := h x hx; simp; omega]; rfl
theorem hi_all {d} {l : List (Item α)} (h : ∀ x ∈ l, d ≤ x.c P) : hi P d l = size l := by
  unfold hi; rw [List.filter_eq_self.2 fun x hx => by simpa using h x hx]
theorem hi_split (q r : Item α → Bool) (e : ∀ x, r x = !q x) (d l) : hi P d l = hi P d (l.filter q) + hi P d (l.filter r) := by
  unfold hi; rw [size_split q r e]; simp [List.filter_filter, Bool.and_comm]
structure Inv (P : Par) (p : Pool α) : Prop where
  cap : size p.l ≤ P.cap
  wf : ∀ x ∈ p.l, 1 ≤ x.u ∧ x.u ≤ P.U ∧ x.bytes ≤ P.β * x.u ∧ (P.m * x.w ≤ x.fee ∧ x.u ≤ x.w ∧ x.w ≤ P.W) ∧ 1 ≤ x.c P
  ord : p.l.Pairwise fun a b => b.c P ≤ a.c P
  dis : p.l.Pairwise fun a b => clash a b = false
  fl : 1 ≤ p.floor ∧ (1 < p.floor → (∀ x ∈ p.l, p.floor ≤ x.c P + 1) ∧ P.cap < size p.l + P.U)
theorem inv_empty : Inv P ({} : Pool α) := ⟨Nat.zero_le _, by simp, .nil, .nil, by simp⟩
theorem inv_tip {p : Pool α} (I : Inv P p) (ok) : Inv P (tip p ok) :=
  ⟨by have := size_split ok _ (fun _ => rfl) p.l; have := I.cap; simp only [tip]; omega, fun x h => I.wf x (List.mem_filter.1 h).1, I.ord.filter _, I.dis.filter _, by simp [tip]⟩
/-- what an admission is: x is the padded item; riv leave as rivals, e by eviction -/
structure Adm (P : Par) (p : Pool α) (x : Item α) (p' : Pool α) (out a k e : List (Item α)) : Prop where
  l : p'.l = a ++ x :: k
  eo : out = p.l.filter (clash x) ++ e
  ea : a = (p.l.filter (!clash x ·)).filter (x.c P ≤ ·.c P)
  b : k ++ e = (p.l.filter (!clash x ·)).filter (·.c P < x.c P)
  fl : p'.floor = max p.floor ((e.head?.map (·.c P + 1)).getD 0)
  wf : 1 ≤ x.u ∧ x.u ≤ P.U ∧ x.bytes ≤ P.β * x.u ∧ p.floor ≤ x.c P ∧ size (p.l.filter (clash x)) ≤ x.u
  fee : fees (p.l.filter (clash x)) + P.m * x.w + P.k ≤ x.fee
  w : x.w ≤ P.W ∧ ((∀ y ∈ p.l, y.u ≤ y.w) → x.u ≤ x.w)
  q : P.U < x.w → a.countP (P.U < ·.w) < 2
  cl : ∀ y ∈ p.l, clash x y → y.c P < x.c P
  room : size a + x.u + size k ≤ P.cap ∧ ∀ y ∈ e.head?, P.cap < size a + x.u + size k + y.u
theorem offer_def (h) (p : Pool α) (x0) : offer P h p x0 = let x := pad p x0; let riv := p.l.filter (clash x); let rest := p.l.filter (!clash x ·)
    let a := rest.filter (x.c P ≤ ·.c P); let b := rest.filter (·.c P < x.c P)
    if x0.u = 0 ∨ P.U < x0.u ∨ P.β * x0.u < x0.bytes ∨ x0.keys = [] ∨ x0.w < x0.u ∨ P.W < x0.w then .error .form
    else if x0.c P = 0 ∨ x0.fee < P.m * x0.w then .error .unpaid
    else if x.last < h + 3 then .error .lapsing
    else if P.U < x.u ∨ x.fee < fees riv + P.m * x.w + P.k ∨ riv.any (x.c P ≤ ·.c P) ∨ P.W < x.w then .error .rival
    else if x.c P < p.floor ∨ P.cap < size a + x.u ∨ P.blk * (x.last - h - 2) < size a + x.u ∨ P.U < x.w ∧ 2 ≤ a.countP (P.U < ·.w) then .error .full
    else let z := fit (P.cap - size a - x.u) b
      .ok (⟨a ++ x :: z.1, max p.floor ((z.2.head?.map (·.c P + 1)).getD 0)⟩, riv ++ z.2) := rfl
theorem offer_ok {h} {p : Pool α} {x0 p' out} (o : offer P h p x0 = .ok (p', out)) : ∃ a k e, Adm P p (pad p x0) p' out a k e := by
  rw [offer_def] at o; dsimp only at o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  rename_i h1 _ _ h4 h5
  simp only [not_or, Nat.not_lt] at h1 h4 h5
  injection o with o; injection o with o1 o2; subst o1 o2
  have u1 : x0.u ≤ (pad p x0).u := Nat.le_max_left _ _
  have u2 : size (p.l.filter (clash (pad p x0))) ≤ (pad p x0).u := Nat.le_max_right _ _
  obtain ⟨f1, f2, f3⟩ := fit_spec ((p.l.filter (!clash (pad p x0) ·)).filter (·.c P < (pad p x0).c P)) (P.cap - size ((p.l.filter (!clash (pad p x0) ·)).filter ((pad p x0).c P ≤ ·.c P)) - (pad p x0).u)
  refine ⟨_, _, _, rfl, rfl, rfl, f1, rfl, ⟨by omega, h4.1, Nat.le_trans h1.2.2.1 (Nat.mul_le_mul_left _ u1), h5.1, u2⟩, h4.2.1, ⟨h4.2.2.2, fun g => ?_⟩, fun g => by have := h5.2.2.2; omega, fun y hy c => ?_, by omega, fun y hy => by have := f3 y hy; omega⟩
  · have := size_wt (l := p.l.filter (clash x0)) fun y hy => g y (List.mem_filter.1 hy).1
    have := h1.2.2.2.2.1; simp only [pad]; omega
  have := h4.2.2.1; simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq] at this
  exact Nat.lt_of_not_le (this y (List.mem_filter.2 ⟨hy, c⟩))
section
variable {p p' : Pool α} {x : Item α} {out a k e : List (Item α)}
theorem Adm.ma (A : Adm P p x p' out a k e) : ∀ y ∈ a, y ∈ p.l ∧ clash x y = false ∧ x.c P ≤ y.c P := by
  intro y h; rw [A.ea] at h; simp at h; exact ⟨h.1, h.2.2, h.2.1⟩
theorem Adm.mb (A : Adm P p x p' out a k e) : ∀ y ∈ k ++ e, y ∈ p.l ∧ clash x y = false ∧ y.c P < x.c P := by
  intro y h; rw [A.b] at h; simp at h; exact ⟨h.1, h.2.2, h.2.1⟩
theorem Adm.parts (A : Adm P p x p' out a k e) (d) : hi P d p.l = hi P d (p.l.filter (clash x)) + hi P d a + hi P d k + hi P d e := by
  have s := hi_split (P := P) (fun y : Item α => x.c P ≤ y.c P) (·.c P < x.c P) (fun y => by by_cases h : x.c P ≤ y.c P <;> simp [h] <;> omega) d (p.l.filter (!clash x ·))
  rw [← A.ea, ← A.b, hi_app] at s; rw [hi_split (clash x) _ (fun _ => rfl) d p.l]; omega
theorem Adm.low (A : Adm P p x p' out a k e) (I : Inv P p) : (∀ y ∈ e, y.c P < p'.floor) ∧ p'.floor ≤ x.c P ∧ ∀ z ∈ k, ∀ y ∈ e, y.c P ≤ z.c P := by
  have o : (k ++ e).Pairwise fun a b => b.c P ≤ a.c P := A.b ▸ (I.ord.filter _).filter _
  rw [List.pairwise_append] at o; have f := A.fl; have w := A.wf.2.2.2.1
  cases e with
  | nil => simp at f; simp [f, w]
  | cons y t =>
    have := (A.mb y (by simp)).2.2; simp at f; refine ⟨fun z hz => ?_, by omega, o.2.2⟩
    rcases List.mem_cons.1 hz with rfl | hz; · omega
    have := (List.pairwise_cons.1 o.2.1).1 z hz; omega
theorem Adm.inv (A : Adm P p x p' out a k e) (I : Inv P p) : Inv P p' := by
  have mk := fun y (h : y ∈ k) => A.mb y (List.mem_append_left _ h)
  have L := A.low I; have w := A.wf; have f := A.fl; have r := A.room; have f0 := I.fl
  have sub : ∀ {R}, p.l.Pairwise R → a.Pairwise R ∧ k.Pairwise R := fun h =>
    ⟨A.ea ▸ (h.filter _).filter _, (List.pairwise_append.1 (show (k ++ e).Pairwise _ from A.b ▸ (h.filter _).filter _)).1⟩
  refine ⟨by rw [A.l]; simp; omega, fun y h => ?_, ?_, ?_, by omega, fun h => ⟨fun y hy => ?_, ?_⟩⟩
  · rw [A.l] at h; simp at h; rcases h with h | rfl | h
    · exact I.wf y (A.ma y h).1
    · have := A.fee; exact ⟨w.1, w.2.1, w.2.2.1, ⟨by omega, A.w.2 fun y hy => (I.wf y hy).2.2.2.1.2.1, A.w.1⟩, by omega⟩
    · exact I.wf y (mk y h).1
  · rw [A.l, List.pairwise_append, List.pairwise_cons]
    refine ⟨(sub I.ord).1, ⟨fun y h => Nat.le_of_lt (mk y h).2.2, (sub I.ord).2⟩, fun y hy z hz => ?_⟩
    have := (A.ma y hy).2.2; rcases List.mem_cons.1 hz with rfl | hz; · exact this
    have := (mk z hz).2.2; omega
  · rw [A.l, List.pairwise_append, List.pairwise_cons]
    refine ⟨(sub I.dis).1, ⟨fun y h => (mk y h).2.1, (sub I.dis).2⟩, fun y hy z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz; · rw [clash_symm]; exact (A.ma y hy).2.1
    have ne : y ≠ z := by rintro rfl; have := (A.ma y hy).2.2; have := (mk y hz).2.2; omega
    exact List.Pairwise.forall_of_forall_of_flip (R := fun a b => a ≠ b → clash a b = false) (fun _ _ h => absurd rfl h) (I.dis.imp fun {a b} h (_ : a ≠ b) => h)
      (I.dis.imp fun {a b} h (_ : b ≠ a) => (clash_symm b a).trans h) (A.ma y hy).1 (mk z hz).1 ne
  · rw [A.l] at hy; simp at hy; rcases hy with hy | rfl | hy
    · have := (A.ma y hy).2.2; omega
    · omega
    · have g : p.floor ≤ y.c P + 1 := by by_cases c : 1 < p.floor; exact (f0.2 c).1 y (mk y hy).1; omega
      cases e with
      | nil => simp at f; omega
      | cons z t => have := L.2.2 y hy z (by simp); simp at f; omega
  · rw [A.l]; simp
    cases e with
    | nil =>
      simp at f; have := (f0.2 (by omega)).2; have s := A.parts 0
      repeat rw [hi_all (fun _ _ => Nat.zero_le _)] at s
      simp at s; omega
    | cons z t => have := r.2 z (by simp); have := (I.wf z (A.mb z (by simp)).1).2.1; omega
theorem Adm.step (A : Adm P p x p' out a k e) (I : Inv P p) {d} (h : p'.floor ≤ d) : hi P d p.l + (if x.c P = d then x.u else 0) ≤ hi P d p'.l := by
  have s := A.parts d; have z : hi P d e = 0 := hi_zero fun y hy => by have := (A.low I).1 y hy; omega
  have t : hi P d p'.l = hi P d a + ((if d ≤ x.c P then x.u else 0) + hi P d k) := by
    rw [A.l, hi_app]; by_cases c : d ≤ x.c P <;> simp [hi, c]
  have := hi_le (P := P) d (p.l.filter (clash x)); have := A.wf.2.2.2.2
  by_cases c : x.c P ≤ d
  · have : hi P d (p.l.filter (clash x)) = 0 := hi_zero fun y hy => by have := List.mem_filter.1 hy; have := A.cl y this.1 this.2; omega
    split <;> split at t <;> omega
  · split <;> split at t <;> omega
end
theorem inv_offer {h} {p : Pool α} {x p' out} (I : Inv P p) (o : offer P h p x = .ok (p', out)) : Inv P p' := let ⟨_, _, _, A⟩ := offer_ok o; A.inv I
/-- at most two wide items a class -/
def Few (P : Par) (l : List (Item α)) : Prop := ∀ c, l.countP (fun y => P.U < y.w && y.c P == c) ≤ 2
theorem few_offer {h} {p : Pool α} {x p' out} (F : Few P p.l) (o : offer P h p x = .ok (p', out)) : Few P p'.l := by
  obtain ⟨a, k, e, A⟩ := offer_ok o; intro c; generalize pad p x = x at A
  have sa : a.Sublist p.l := A.ea ▸ List.filter_sublist.trans List.filter_sublist
  have sk : k.Sublist p.l := (List.sublist_append_left k e).trans (A.b ▸ List.filter_sublist.trans List.filter_sublist)
  have ha := Nat.le_trans sa.countP_le (F c); have hk := Nat.le_trans sk.countP_le (F c)
  have m : a.countP (fun y => P.U < y.w && y.c P == c) ≤ a.countP (P.U < ·.w) := List.countP_mono_left fun y _ g => by simp at g ⊢; exact g.1
  rw [A.l, List.countP_append, List.countP_cons]
  by_cases g : c < x.c P
  · rw [List.countP_eq_zero.2 fun y hy => by have := (A.ma y hy).2.2; simp; omega, ite_eq_right (by simp; omega)]; omega
  · rw [List.countP_eq_zero (l := k).2 fun y hy => by have := (A.mb y (List.mem_append_left _ hy)).2.2; simp; omega]
    split; · rename_i t; simp at t; have := A.q t.1; omega
    omega
theorem few_tip {p : Pool α} (F : Few P p.l) (ok) : Few P (tip p ok).l := fun c => Nat.le_trans List.filter_sublist.countP_le (F c)
/-- memory -/
theorem memory {p : Pool α} (I : Inv P p) : p.l.length ≤ P.cap ∧ (p.l.map (·.bytes)).sum ≤ P.β * P.cap := by
  have : ∀ l : List (Item α), (∀ x ∈ l, 1 ≤ x.u ∧ x.bytes ≤ P.β * x.u) → l.length ≤ size l ∧ (l.map (·.bytes)).sum ≤ P.β * size l := fun l h => by
    induction l with
    | nil => simp
    | cons x t ih => have := h x (by simp); have := ih fun y hy => h y (by simp [hy]); simp [Nat.mul_add]; omega
  have a := this p.l fun x h => ⟨(I.wf x h).1, (I.wf x h).2.2.1⟩
  exact ⟨Nat.le_trans a.1 I.cap, Nat.le_trans a.2 (Nat.mul_le_mul_left _ I.cap)⟩
/-- units admitted in class d from a stream of offers on one tip -/
def adm (P : Par) (h d : Nat) : Pool α → List (Item α) → Nat
  | _, [] => 0
  | p, x :: t => match offer P h p x with
    | .ok r => (if (pad p x).c P = d then (pad p x).u else 0) + adm P h d r.1 t | .error _ => adm P h d p t
/-- work: between two tips each class admits (checks, relays) no more than the room that it and the higher classes left -/
theorem work {h d} (xs : List (Item α)) {p} (I : Inv P p) : adm P h d p xs + hi P d p.l ≤ P.cap ∧ (d < p.floor → adm P h d p xs = 0) := by
  induction xs generalizing p with
  | nil => have := hi_le (P := P) d p.l; have := I.cap; simp [adm]; omega
  | cons x t ih =>
    unfold adm; split
    · rename_i r o; obtain ⟨a, k, e, A⟩ := offer_ok (p' := r.1) (out := r.2) o
      have j := ih (A.inv I); have := (A.low I).2.1; have := A.fl; have := hi_le (P := P) d p.l; have := I.cap
      by_cases c : r.1.floor ≤ d
      · have := A.step I c; omega
      · have := j.2 (by omega); rw [ite_eq_right (by omega)]; omega
    · exact ih I
/-- replacement pays: all the rivals' fees, its own conventional fee on their room, and a higher class -/
theorem paid {h} {p : Pool α} {x p' out} (o : offer P h p x = .ok (p', out)) : fees (p.l.filter (clash x)) + P.m * max x.w (wt (p.l.filter (clash x))) + P.k ≤ x.fee ∧
    ∀ y ∈ p.l, clash x y → y.c P < (pad p x).c P := let ⟨_, _, _, A⟩ := offer_ok o; ⟨A.fee, A.cl⟩
/-- a refusal for room shows a pool, or the blocks to its expiry, full of items of its class or above, or, for a wide item, two wide ones -/
theorem full {h} {p : Pool α} {x} (I : Inv P p) (o : offer P h p x = .error .full) :
    P.cap < hi P ((pad p x).c P) p.l + P.U ∨ P.blk * (x.last - h - 2) < hi P ((pad p x).c P) p.l + P.U ∨ (pad p x).c P = 0 ∨
    P.U < (pad p x).w ∧ 2 ≤ (p.l.filter ((pad p x).c P ≤ ·.c P)).countP (P.U < ·.w) := by
  rw [offer_def] at o; dsimp only at o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o
  · rename_i h4 h5; simp only [not_or, Nat.not_lt] at h4
    have s := hi_split (P := P) (clash (pad p x)) _ (fun _ => rfl) ((pad p x).c P) p.l
    have e : (pad p x).last = x.last := rfl
    rcases h5 with c | c | c | c
    · by_cases z : (pad p x).c P = 0; · simp [z]
      have f := I.fl.2 (by omega); rw [hi_all fun y hy => by have := f.1 y hy; omega]; exact .inl f.2
    · left; unfold hi at *; omega
    · right; left; rw [e] at c; unfold hi at *; omega
    · exact .inr (.inr (.inr ⟨c.1, Nat.le_trans c.2 (List.Sublist.countP_le (List.filter_sublist.filter _))⟩))
  · cases o
/-- a well-formed paid item with no rival is admitted as it is, or refused for room -/
theorem admitted {h} {p : Pool α} {x} (w : 1 ≤ x.u ∧ x.u ≤ P.U ∧ x.bytes ≤ P.β * x.u ∧ x.keys ≠ [] ∧ 1 ≤ x.c P ∧ P.m * x.w + P.k ≤ x.fee ∧ h + 3 ≤ x.last ∧ x.u ≤ x.w ∧ x.w ≤ P.W) (nr : ∀ y ∈ p.l, clash x y = false) :
    pad p x = x ∧ (offer P h p x = .error .full ∨ ∃ r, offer P h p x = .ok r ∧ x ∈ r.1.l) := by
  have n : p.l.filter (clash x) = [] := List.filter_eq_nil_iff.2 fun y hy => by simp [nr y hy]
  have e : pad p x = x := by simp [pad, n]
  refine ⟨e, ?_⟩; rw [offer_def]; dsimp only; rw [e, n]
  rw [ite_eq_right (by simp [w.2.2.2.1]; omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp [fees]; omega)]
  split; · exact .inl rfl
  exact .inr ⟨_, rfl, by simp⟩
/-- a pooled item stays, unless a rival paid for its place, or the pool is full of items of its class or above -/
theorem stays {h} {p : Pool α} {x p' out} (I : Inv P p) (o : offer P h p x = .ok (p', out)) {y} (hy : y ∈ p.l) :
    y ∈ p'.l ∨ clash x y ∨ P.cap < hi P (y.c P) p'.l + P.U := by
  obtain ⟨a, k, e, A⟩ := offer_ok o
  cases c : clash x y; rotate_left; · simp
  have c' : clash (pad p x) y = false := c
  by_cases g : (pad p x).c P ≤ y.c P
  · left; rw [A.l, A.ea]; simp [hy, c', g]
  have : y ∈ k ++ e := by rw [A.b]; simp [hy, c']; omega
  rcases List.mem_append.1 this with m | m
  · left; rw [A.l]; simp [m]
  · have := (A.low I).1 y m; have := (I.wf y hy).2.2.2.2; have f := (A.inv I).fl.2 (by omega)
    right; right; rw [hi_all fun z hz => by have := f.1 z hz; omega]; exact f.2
variable {step : σ → Item α → Option σ}
theorem tmpl_ok (l : List (Item α)) (r s) : tw (tmpl step r s l) ≤ r ∧ (tmpl step r s l).Sublist l ∧ ((tmpl step r s l).foldlM step s).isSome := by
  induction l generalizing r s with
  | nil => simp [tmpl]
  | cons x t ih =>
    unfold tmpl; split
    · rename_i s' h; split at h; rotate_left; · cases h
      have := ih (r - x.t) s'; exact ⟨by simp; omega, this.2.1.cons_cons _, by simpa [h] using this.2.2⟩
    · exact ⟨(ih r s).1, (ih r s).2.1.cons _, (ih r s).2.2⟩
theorem tmpl_app (a b : List (Item α)) (r s) : ∃ s', (tmpl step r s a).foldlM step s = some s' ∧ tmpl step r s (a ++ b) = tmpl step r s a ++ tmpl step (r - tw (tmpl step r s a)) s' b := by
  induction a generalizing r s with
  | nil => simp [tmpl]
  | cons x t ih =>
    simp only [List.cons_append, tmpl]; split
    · rename_i s' h; split at h; rotate_left; · cases h
      obtain ⟨z, e, f⟩ := ih (r - x.t) s'; exact ⟨z, by simpa [h] using e, by simp [f, Nat.sub_sub]⟩
    · exact ih r s
/-- a pooled item is in the template, unless that begins with older or better items of its class or above that fill the block or, by the native rules, bar it -/
theorem templated {p : Pool α} (I : Inv P p) {x} (hx : x ∈ p.l) (r s) : x ∈ tmpl step r s p.l ∨ ∃ t, t <+: tmpl step r s p.l ∧ (∀ y ∈ t, x.c P ≤ y.c P) ∧
    (r < tw t + x.t ∨ ∃ s', t.foldlM step s = some s' ∧ step s' x = none) := by
  obtain ⟨a, b, e⟩ := List.append_of_mem hx; have o := I.ord; rw [e] at o ⊢
  obtain ⟨s', f, g⟩ := tmpl_app (step := step) a (x :: b) r s; have k := tmpl_ok (step := step) a r s
  have cl : ∀ y ∈ tmpl step r s a, x.c P ≤ y.c P := fun y hy => (List.pairwise_append.1 o).2.2 y (k.2.1.subset hy) x (by simp)
  rw [g]; generalize tmpl step r s a = t at *; unfold tmpl; split
  · left; simp
  · rename_i h; refine .inr ⟨_, List.prefix_append _ _, cl, ?_⟩
    split at h; · exact .inr ⟨s', f, h⟩
    left; omega
theorem lead_eq {h} (l : List (Item α)) (n : h % 4 ≠ 0) : lead P h l = l := by simp [lead, n]
theorem best {β γ} (f : β → Nat) (g : γ → β) (q : β → Prop) (k : List γ) (b) (hb : q b) (hg : ∀ x ∈ k, q (g x)) : let z := k.foldl (fun b x => if f b < f (g x) then g x else b) b
    q z ∧ f b ≤ f z ∧ ∀ x ∈ k, f (g x) ≤ f z := by
  induction k generalizing b with
  | nil => simp [hb]
  | cons y t ih =>
    have := ih (if f b < f (g y) then g y else b) (by split; exact hg y (by simp); exact hb) fun x hx => hg x (by simp [hx])
    refine ⟨this.1, ?_, fun x hx => ?_⟩
    · exact Nat.le_trans (by split <;> omega) this.2.1
    · rcases List.mem_cons.1 hx with rfl | hx; rotate_left; · exact this.2.2 x hx
      exact Nat.le_trans (by split <;> omega) this.2.1
/-- at every fourth height the template pays at least the fee of any wide item, and no less than the plain one -/
theorem lead_wide {h} (l : List (Item α)) (z : h % 4 = 0) : lead P h l ⊆ l ∧ fees (plain P l) ≤ fees (plain P (lead P h l)) ∧ ∀ x ∈ l, P.U < x.t → x.t ≤ P.blk → x.fee ≤ fees (plain P (lead P h l)) := by
  have := best (fun b => fees (plain P b)) (fun x => x :: l.filter (·.keys.head? != x.keys.head?)) (· ⊆ l) (l.filter (P.U < ·.t)) l (List.Subset.refl _)
    fun x hx => List.cons_subset.2 ⟨(List.mem_filter.1 hx).1, List.filter_sublist.subset⟩
  simp only [lead, z, ite_true]; refine ⟨this.1, this.2.1, fun x hx a b => Nat.le_trans ?_ (this.2.2 x (List.mem_filter.2 ⟨hx, by simpa using a⟩))⟩
  simp [plain, tmpl, b, fees]
theorem shelf_le (s e : List (Item α)) : size (shelve P s e) ≤ 7 * P.blk := by
  have f := fun d => (fit_spec ((e ++ s).filter (·.c P == d)) P.blk).2.1
  have := f 1; have := f 2; have := f 3; have := f 4; have := f 5; have := f 6; have := f 7
  simp only [shelve, List.flatMap_cons, List.flatMap_nil, size_app, size_nil]; omega
theorem again_inv {h} (xs : List (Item α)) {z} (I : Inv P z.1) (F : Few P z.1.l) : Inv P (xs.foldl (again P h) z).1 ∧ Few P (xs.foldl (again P h) z).1.l := by
  induction xs generalizing z with
  | nil => exact ⟨I, F⟩
  | cons x t ih => apply ih <;> (unfold again; split; (first | exact inv_offer I ‹_› | exact few_offer F ‹_›); split <;> assumption)
/-- the offers at a tip lose nothing held but to a rival (then shelve cuts what was set aside) -/
theorem again_keeps {h} (xs : List (Item α)) {z y} (hy : y ∈ z.1.l ++ z.2) (n : ∀ x ∈ xs, clash x y = false) : y ∈ (xs.foldl (again P h) z).1.l ++ (xs.foldl (again P h) z).2 := by
  induction xs generalizing z with
  | nil => exact hy
  | cons x t ih =>
    refine ih ?_ fun w hw => n w (.tail _ hw)
    have c := n x (.head _); unfold again; split
    · rename_i r o; obtain ⟨a, k, e, A⟩ := offer_ok (p' := r.1) (out := r.2) o; have c' : clash (pad z.1 x) y = false := c
      rcases List.mem_append.1 hy with m | m; rotate_left; · simp [m, c]
      by_cases g : (pad z.1 x).c P ≤ y.c P; · simp [A.l, A.ea, m, c', g]
      have : y ∈ k ++ e := by rw [A.b]; simp [m, c']; omega
      rcases List.mem_append.1 this with q | q <;> simp [A.l, A.eo, q, c]
    · split <;> simp_all; rcases hy with m | m <;> simp [m]
/-- a live paid item with no rival enters or is set aside, unless the blocks to its expiry are full, or two wide items bar a third -/
theorem again_takes {h} {z : Pool α × List (Item α)} {x} (I : Inv P z.1) (w : 1 ≤ x.u ∧ x.u ≤ P.U ∧ x.bytes ≤ P.β * x.u ∧ x.keys ≠ [] ∧ 1 ≤ x.c P ∧ P.m * x.w + P.k ≤ x.fee ∧ h + 3 ≤ x.last ∧ x.u ≤ x.w ∧ x.w ≤ P.W)
    (nr : ∀ y ∈ z.1.l, clash x y = false) : x ∈ (again P h z x).1.l ++ (again P h z x).2 ∨ P.blk * (x.last - h - 2) < hi P (x.c P) z.1.l + P.U ∨ P.U < x.w ∧ 2 ≤ (z.1.l.filter (x.c P ≤ ·.c P)).countP (P.U < ·.w) := by
  obtain ⟨a, b | ⟨r, b, m⟩⟩ := admitted w nr <;> unfold again <;> rw [b] <;> dsimp only
  · have t := full I b; rw [a] at t; have := hi_le (P := P) (x.c P) z.1.l; split; · simp
    rename_i g; simp only [true_and] at g; omega
  · simp [m]
/-- an evicted item is kept for the next tip, unless a block's worth of its class stands before it on the shelf -/
theorem shelved {s e : List (Item α)} {y} (hy : y ∈ e ++ s) (c : 1 ≤ y.c P ∧ y.c P ≤ 7) (u : ∀ z ∈ e ++ s, z.u ≤ P.U) :
    y ∈ shelve P s e ∨ P.blk < size (fit P.blk ((e ++ s).filter (·.c P == y.c P))).1 + P.U := by
  obtain ⟨f, _, g⟩ := fit_spec ((e ++ s).filter (·.c P == y.c P)) P.blk
  have m : y ∈ (e ++ s).filter (·.c P == y.c P) := List.mem_filter.2 ⟨hy, by simp⟩
  rw [← f] at m; rcases List.mem_append.1 m with m | m
  · exact .inl (List.mem_flatMap.2 ⟨y.c P, by simp; omega, m⟩)
  · obtain ⟨z, t, q⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
    have := g z (by rw [q]; rfl); have k : z ∈ (e ++ s).filter (·.c P == y.c P) := by rw [← f, q]; simp
    have := u z (List.mem_filter.1 k).1; omega
theorem inv_age {p : Pool α} (I : Inv P p) (z : P.m = 0) (ok f) : Inv P (age p ok f) := by
  have J := inv_tip I ok
  refine ⟨by have := J.cap; simpa [age, tip, size, Function.comp_def] using this, fun x h => ?_, List.pairwise_map.2 (J.ord.imp fun _ => Nat.le_refl _), List.pairwise_map.2 J.dis, by simp [age]⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; have := J.wf y hy
  exact ⟨this.1, this.2.1, this.2.2.1, ⟨by simp [z], this.2.2.2.1.2⟩, Nat.le_refl _⟩
/-- no free copies: a stamp that meets a held one must score above it -/
theorem no_copy {h} {p : Pool α} {x p' out y} (o : offer top h p x = .ok (p', out)) (hy : y ∈ p.l) (c : clash x y) : y.fee < x.fee := by
  have := (paid o).1; obtain ⟨a, b, e⟩ := List.append_of_mem (List.mem_filter.2 ⟨hy, c⟩); rw [e] at this
  simp [fees, top] at this; omega
theorem bis_ok (ok : List α → Bool) (k a l) (ha : ok a) (hl : ok (a ++ l) = false) (n : l.length ≤ k) :
    let z := bis (m := Id) ok k a l; ok z.1 ∧ ∃ x, z.2 = some x ∧ ok (z.1 ++ [x]) = false ∧ z.1 ++ [x] <+: a ++ l := by
  induction k generalizing a l with
  | zero => cases l <;> simp_all
  | succ k ih =>
    match l with
    | [] => simp_all
    | [x] => exact ⟨ha, x, rfl, hl, List.prefix_refl _⟩
    | x :: y :: t =>
      simp only [bis, bind]; generalize e : x :: y :: t = l at *
      have : 2 ≤ l.length := by simp [← e]
      split
      · rename_i h; have := ih _ (l.drop (l.length / 2)) h (by simpa using hl) (by simp; omega); simpa using this
      · rename_i h; obtain ⟨p, z, q, r, s⟩ := ih a (l.take (l.length / 2)) ha (by simpa using h) (by simp; omega)
        exact ⟨p, z, q, r, s.trans ((List.prefix_append_right_inj _).2 (List.take_prefix _ _))⟩
/-- the block that is mined passes the node's own check; it is the whole template, or one piece is named that spoils a passing prefix -/
theorem tested_ok (ok : List α → Bool) (a l) (ha : ok a) : let z := tested (m := Id) ok a l
    ok z.1 ∧ (z = (a ++ l, none) ∨ ∃ x, z.2 = some x ∧ ok (z.1 ++ [x]) = false ∧ z.1 ++ [x] <+: a ++ l) := by
  simp only [tested, bind]; split
  · rename_i h; exact ⟨h, .inl rfl⟩
  · rename_i h; have := bis_ok ok _ a l ha (by simpa using h) (Nat.le_refl _); exact ⟨this.1, .inr this.2⟩
theorem sift_ok (ok : List α → Bool) (k w z) (h : ∀ x ∈ z.2, ok [x] = false) : ∀ x ∈ (sift (m := Id) ok k w z).2, ok [x] = false := by
  induction k generalizing w z with
  | zero => exact h
  | succ k ih =>
    match w with
    | [] => exact h
    | l :: r =>
      simp only [sift, bind]; split; · exact ih _ _ h
      split
      · rename_i g; exact ih _ _ fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; simpa using g; exact h y hy
      · exact ih _ _ h
/-- no cheap resource: r units hold at most r cells, r outputs, 3,800 r body and 3,900 r lane bytes -/
theorem units_fit (l : List (Nat × Nat × Nat × Nat)) : let r := (l.map fun x => units x.1 x.2.1 x.2.2.1 x.2.2.2).sum
    l.length ≤ r ∧ (l.map (·.1)).sum ≤ r ∧ (l.map (·.2.1)).sum ≤ 3800 * r ∧ (l.map (·.2.2.1)).sum ≤ 3900 * r ∧ (l.map (·.2.2.2)).sum ≤ r := by
  induction l with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at *; generalize (t.map fun x => units x.1 x.2.1 x.2.2.1 x.2.2.2).sum = r at *; unfold units up; omega
/-- class c or above pays the fee of class c; that fee has class c; a doubled fee is a lawful replacement -/
theorem cls_pays {m top f u c} (c1 : 1 ≤ c) (z : 0 < m * u) (h : c ≤ payCls m top f u) : feeAt m u c ≤ f ∧ c ≤ top := by
  unfold payCls at h; split at h; · omega
  have q : f / (m * u) ≠ 0 := Nat.ne_of_gt (Nat.div_pos (by omega) z)
  have := (Nat.le_log2 q).1 (show c - 1 ≤ _ by omega)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _), by omega⟩
theorem cls_feeAt {m top u c} (c1 : 1 ≤ c) (ct : c ≤ top) (z : 0 < m * u) : payCls m top (feeAt m u c) u = c ∧ feeAt m u c + m * u ≤ feeAt m u (c + 1) := by
  have : m * u ≤ m * u * 2 ^ (c - 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  unfold payCls feeAt; rw [ite_eq_right (by omega), Nat.mul_div_cancel_left _ z, Nat.log2_two_pow]
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ, ← Nat.mul_assoc] at *; omega
/-- the lane's weight rule (capB), with 64 KB for frame and coinbase; the body limit with 512 mints -/
theorem lane_fit {sec ev ms body} (a : sec ≤ 3900 * 500) (b : ev ≤ sec) (c : ms ≤ 512) (d : body ≤ 3800 * 500) :
    ev ≤ 2000000 ∧ (sec + 65536 - ev) / 64 + ev / 256 + 16 * ms ≤ 40000 ∧ body + 40000 ≤ 2 ^ 21 := by omega
/-- for payments: a payment at the fee of class c with no rival is pooled, or 1,936 units (or the blocks to its expiry, less 64) are pooled that each pay the fee of class c -/
theorem honest {m lf h c} {p : Pool α} {x} (I : Inv (pay m lf) p) (na : ∀ y ∈ x :: p.l, y.aged = false) (z : 0 < m) (c1 : 1 ≤ c) (c8 : c ≤ 8) (f : x.fee = feeAt m x.w c)
    (w : 1 ≤ x.w ∧ x.w ≤ 64 ∧ x.u = min x.w 64 ∧ x.bytes ≤ (lf + 7700) * x.u ∧ x.keys ≠ [] ∧ h + 3 ≤ x.last) (nr : ∀ y ∈ p.l, clash x y = false) :
    (∃ r, offer (pay m lf) h p x = .ok r ∧ x ∈ r.1.l) ∨ ∃ l, l.Sublist p.l ∧ (∀ y ∈ l, feeAt m y.w c ≤ y.fee) ∧ min 2000 (500 * (x.last - h - 2)) < wt l + 64 := by
  have cc : ∀ y ∈ x :: p.l, y.c (pay m lf) = payCls m 8 y.fee y.w := fun y hy => by simp [Item.c, na y hy, pay]
  have q := Nat.mul_pos z w.1; have e : x.c (pay m lf) = c := by rw [cc x (by simp), f]; exact (cls_feeAt c1 c8 q).1
  have g := (cls_pays (Nat.le_refl 1) q (show 1 ≤ payCls m 8 x.fee x.w by rw [← cc x (by simp)]; omega)).1
  obtain ⟨a, b | b⟩ := admitted (P := pay m lf) (h := h) ⟨by omega, by simp only [pay]; omega, w.2.2.2.1, w.2.2.2.2.1, by omega, by simpa [feeAt, pay] using g, w.2.2.2.2.2, by omega, by simp only [pay]; omega⟩ nr
  · have t := full I b; rw [a, e] at t
    have s := size_wt (l := p.l.filter (c ≤ ·.c (pay m lf))) fun y hy => (I.wf y (List.mem_filter.1 hy).1).2.2.2.1.2.1
    refine .inr ⟨p.l.filter (c ≤ ·.c (pay m lf)), List.filter_sublist, fun y hy => ?_, by simp only [hi, pay] at t s ⊢; omega⟩
    have := List.mem_filter.1 hy; have u := I.wf y this.1
    exact (cls_pays c1 (Nat.mul_pos z (by omega)) (cc y (by simp [this.1]) ▸ of_decide_eq_true this.2)).1
  · exact .inl b
#print axioms shelf_le
#print axioms again_keeps
#print axioms again_takes
#print axioms no_copy
#print axioms lead_wide
#print axioms honest
#print axioms work
#print axioms templated
#print axioms tested_ok
end LedgerRules.Relay
