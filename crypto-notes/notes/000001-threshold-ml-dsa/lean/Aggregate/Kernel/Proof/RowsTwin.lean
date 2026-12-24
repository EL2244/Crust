import Aggregate.Kernel.Proof.RowsFast

namespace Aggregate.Iop.Fidelity.Kernel

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c

private theorem lit_is {α : Type} (n : Nat) (k : Nat → α) : lit n k = k n := rfl

theorem ite_ble {α : Type} (a b : Nat) (x y : α) :
    @Bool.rec (fun _ => α) x y (Nat.ble a b) = cond (Nat.blt b a) x y := by
  by_cases h : a ≤ b
  · have : Nat.blt b a = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    rw [this, Nat.ble_eq_true_of_le h]; rfl
  · have h' : Nat.ble a b = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    have : Nat.blt b a = true := by rw [Nat.blt_eq]; omega
    rw [this, h']; rfl

theorem rec_cond {α : Type} (c : Bool) (x y : α) : @Bool.rec (fun _ => α) y x c = cond c x y := by
  cases c <;> rfl

theorem rec_zero {α : Type} (n : Nat) (x y : α) :
    @Nat.rec (fun _ => α) x (fun _ _ => y) n = cond (Nat.beq n 0) x y := by cases n <;> rfl

theorem getK_eq (t : NT) (i : Nat) : getK t i = t.get i := by
  induction t generalizing i with
  | l v => rfl
  | n a b ha hb => rw [NT.get, ← ha, ← hb, ← rec_zero]; rfl

theorem tabK_eq (t : NT) (i : Nat) : tabK t i = tabAt t i := by
  unfold tabAt; simp only [← getK_eq]; rfl

theorem segK_eq (t : NT) (x : Nat) (s : ST) : segK t x s = s.at t x := by
  induction s with
  | s a p d o b => unfold ST.at; simp only [← tabK_eq]; rfl
  | n p a b ha hb => rw [ST.at, ← ha, ← hb, ← ite_ble]; rfl

theorem narrowK_eq (lo hi : Nat) (s : ST) : narrowK lo hi s = s.narrow lo hi := by
  induction s with
  | s a p d o b => rfl
  | n p a b ha hb => rw [ST.narrow, ← ha, ← hb, ← rec_cond, ← rec_cond]; rfl

theorem nearK_eq (p : Plc) (h : Nat) : nearK p h = p.near h := narrowK_eq _ _ _

theorem atK_eq (p : Plc) (x : Nat) : atK p x = p.at x := by
  cases p; rw [Plc.at, lit_is, ← segK_eq, ← nearK_eq, ← rec_cond]; rfl

theorem decK_eq (rest : List Tm) (k n : Nat) : decK rest k n = decTerms rest k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => unfold decTerms; simp only [← ih]; rfl

theorem termsK_eq (n : Nat) (rest : List Tm) : termsK n rest = termsOf n rest := decK_eq _ _ _

theorem keepK_eq (lo hi : Nat) (l : List Tm) : keepK lo hi l = keep lo hi l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    cases t
    rw [keep, ← ih, Tm.meets, ← ite_ble]
    show @Bool.rec _ _ _ (Nat.ble hi _) = _
    cases Nat.ble hi _
    · exact rec_cond _ _ _
    · rfl

variable (D : Dat) (mul : Nat → Nat → Nat)

theorem candK_eq (d b : Nat) : candK D d b = cand D d b := by
  induction d generalizing b with
  | zero => rw [cand, ← termsK_eq]; rfl
  | succ d ih =>
    have e : candK D (d + 1) b = (fun z : List Tm × TT =>
        let k := keepK (Nat.shiftLeft b (Nat.sub (Nat.add D.deep 2) d))
          (Nat.shiftLeft (Nat.succ b) (Nat.sub (Nat.add D.deep 2) d)) z.1
        @TT.rec (fun _ => List Tm × TT) (k, .e) (fun w x y _ _ => (termsK w k, .n w x y))
          (@TT.rec (fun _ => TT) .e (fun _ x y _ _ =>
            @Nat.rec (fun _ => TT) x (fun _ _ => y) (Nat.land b 1)) z.2))
        (candK D d (Nat.shiftRight b 1)) := rfl
    rw [e, ih, cand]
    simp only [lit_is]
    generalize cand D d (Nat.shiftRight b 1) = z
    obtain ⟨l, t⟩ := z
    simp only [keepK_eq, termsK_eq]
    cases t with
    | e => rfl
    | n w x y =>
      simp only [TT.kid, rec_zero]
      generalize cond (Nat.beq (Nat.land b 1) 0) x y = u
      cases u <;> rfl

theorem valK_eq (i : Nat) : valK D i = valAt D i := by
  unfold valAt; simp only [← getK_eq]; rfl

theorem spreadK_eq (k n : Nat) : spreadK k n = spread k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => unfold spread; simp only [← ih]; rfl

theorem wideK_eq (tp : Nat) : wideK D tp = tplAt D tp := by
  unfold tplAt; simp only [← getK_eq, ← spreadK_eq]; rfl

theorem prodK_eq (k v : Nat) : prodK D mul k v = prodAt D mul k v := by
  unfold prodAt; simp only [← valK_eq, ← rec_zero]; rfl

theorem rowGoK_eq (c k n : Nat) : rowGoK D mul c k n = rowGo D mul c k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => unfold rowGo; simp only [← ih, ← prodK_eq]; rfl

theorem rowK_eq (id c : Nat) : rowK D mul id c = rowOf D mul id c := by
  unfold rowOf; simp only [← getK_eq, ← rowGoK_eq]; rfl

theorem hitK_eq (t : Tm) (i : Nat) (r : List Hit) : hitK D t.tpl t.c0 t.sc t.coef i r = hit D t i r := by
  unfold hit; simp only [← wideK_eq]; rfl

theorem hitAllK_eq (t : Tm) (r : List Hit) (n : Nat) : @Nat.rec (fun _ => List Hit) r
    (fun i r => hitK D t.tpl t.c0 t.sc t.coef i r) n = hitAll D t r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hitAll, ← ih, ← hitK_eq]

theorem hitsGoK_eq (R : Nat) (l : List Tm) : hitsGoK D R l = hitsGo D R l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold hitsGo
    simp only [lit_is, ← ih, ← hitAllK_eq, ← hitK_eq, ← ite_ble, ← rec_zero]
    simp only [← rec_cond]
    rfl

theorem hitsK_eq (R : Nat) : hitsK D R = hits D R := by
  unfold hits; simp only [← hitsGoK_eq, ← candK_eq]; rfl

theorem subGoK_eq (g : Nat) (l : List Hit) : subGoK g l = subGo g l := by
  induction l with
  | nil => rfl
  | cons h l ih => cases h; rw [subGo, lit_is, ← ih, ← rec_cond]; rfl

theorem partK_eq (R g : Nat) : partK D R g = hitsIn D R g := by
  rw [partK, hitsIn, hitsK_eq, subGoK_eq]

theorem unionK_eq (R g : Nat) : unionK D R g = unionAt D R g := by
  unfold unionK unionAt
  rw [partK_eq]
  induction hitsIn D R g with
  | nil => rfl
  | cons h l ih => rw [unionGo, ← ih]

theorem putK_eq (b x : Nat) (l : List (Nat × Nat)) : putK b x l = putB b x l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e; rw [putB, ← ih, ← rec_cond]; rfl

theorem zerosK_eq (l : List (Nat × Nat)) : zerosK l = zeros l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e; rw [zeros, ← ih, ← rec_cond]; rfl

theorem sweepK_eq (sh : Nat) (l : List Hit) (r : List (Nat × Nat)) :
    sweepK D mul sh l r = sweep D mul sh l r := by
  induction l generalizing r with
  | nil => exact zerosK_eq r
  | cons h l ih =>
    obtain ⟨m, k, c⟩ := h
    unfold sweep
    simp only [lit_is, ← ih, ← putK_eq, ← rowK_eq]
    show @Nat.rec _ _ _ (f16 m sh) = _
    cases f16 m sh <;> rfl

noncomputable def placeKG (A B v : Nat) (k : Nat → Nat → Bool) : Bool :=
  bool_as Bool case_on Nat.ble A v if_yes
    (bool_as Bool case_on Nat.ble B v if_yes place D v k if_no
      force_as Bool or_else false case_on Nat.shiftRight (Nat.sub v A) (nat_lit 6) giving fun u =>
      force_as Bool or_else false case_on unitK D u giving fun b => k b (Nat.mul (nat_lit 256) (Nat.land v (nat_lit 63)))) if_no
    force_as Bool or_else false case_on wireBK D v giving fun b => k b (wireSK D v)

theorem cond_again (p q x y z : Bool) :
    cond p (cond q x y) z = cond p (cond q (cond p (cond q x y) z) y) z := by cases p <;> cases q <;> rfl

theorem placeKG_eq (A B v : Nat) (k : Nat → Nat → Bool) : placeKG D A B v k =
    cond (Nat.ble A v) (cond (Nat.ble B v) (place D v k)
      (k (unitB D (Nat.shiftRight (Nat.sub v A) 6)) (Nat.mul 256 (Nat.land v 63))))
      (k (wireB D v) (wireS D v)) := by
  simp only [← rec_cond, unitB, wireB, wireS, wireAt, ← atK_eq]
  rfl

theorem placeK_placeKG :
    placeK D = placeKG D (nat_lit 1152921504606846976) (nat_lit 2305843009213693952) := by
  funext v k
  unfold placeK placeKG
  rfl

theorem lit_step {α : Type} (n : Nat) (k : Nat → α) : lit n k = k n := by cases n <;> rfl

theorem place_again (v : Nat) (k : Nat → Nat → Bool) : place D v k =
    cond (Nat.ble 1152921504606846976 v) (cond (Nat.ble 2305843009213693952 v) (place D v k)
      (k (unitB D (Nat.shiftRight (Nat.sub v 1152921504606846976) 6)) (Nat.mul 256 (Nat.land v 63))))
      (k (wireB D v) (wireS D v)) := by
  unfold place
  simp only [lit_step]
  exact cond_again _ _ _ _ _

theorem placeK_eq (v : Nat) (k : Nat → Nat → Bool) : placeK D v k = place D v k := by
  rw [placeK_placeKG, placeKG_eq]
  exact (place_again D v k).symm

theorem keysK_eq (k : List (Nat × Nat) → Bool) (l : Lc Q) (b x : Nat) (r : List (Nat × Nat)) :
    keysK D k l b x r = keys D k l b x r := by
  induction l generalizing b x r with
  | nil => rw [keys, ← putK_eq]; rfl
  | cons e l ih =>
    obtain ⟨v, c⟩ := e
    rw [keys, lit_is, ← placeK_eq]
    simp only [← ih, ← rec_cond, ← putK_eq]
    rfl

theorem opensK_eq (k : List (Nat × Nat) → Bool) (l : Lc Q) : opensK D k l = opens D k l := by
  cases l with
  | nil => rfl
  | cons e l =>
    obtain ⟨v, c⟩ := e
    rw [opens, lit_is, ← placeK_eq]
    simp only [← keysK_eq]
    rfl

theorem emptyK_eq (l : Lc Q) : emptyK l = l.isEmpty := by cases l <;> rfl

theorem fitsK_eq (R g sh : Nat) (l : Lc Q) : fitsK D mul R g sh l = rowFits D mul R g sh l := by
  have e : ∀ h, sweep D mul sh h = sweepK D mul sh h := fun h => funext fun r => (sweepK_eq D mul sh h r).symm
  rw [rowFits, e, ← opensK_eq, ← partK_eq, ← unionK_eq, ← emptyK_eq, ← rec_zero]
  rfl

theorem plainK_eq (n : Nat) (a b c : Lc Q) : plainK D mul n a b c = plainT D mul n a b c := by
  unfold plainT; simp only [lit_is, ← fitsK_eq, ← atK_eq, ← rec_cond]; rfl

theorem linK_eq (n : Nat) (a : Lc Q) : linK D mul n a = linT D mul n a := by
  unfold linT; simp only [lit_is, ← fitsK_eq, ← atK_eq]; rfl

theorem grpGoK_eq (R k r : Nat) (l : List (Lc Q × Lc Q)) (c : Lc Q) :
    grpGoK D mul R k r l c = grpGo D mul R k r l c := by
  induction k generalizing r l c with
  | zero => cases l <;> rfl
  | succ k ih =>
    unfold grpGo
    simp only [lit_is, ← fitsK_eq, ← ih, ← rec_cond]
    cases l <;> rfl

theorem grpK_eq (n : Nat) (ab : List (Lc Q × Lc Q)) (c : Lc Q) : grpK D mul n ab c = grpT D mul n ab c := by
  unfold grpT; simp only [lit_is, ← grpGoK_eq, ← atK_eq]; rfl

@[csimp] theorem chkK_eq : @Dat.chkK = @Dat.chk := by
  funext D mul
  unfold Dat.chkK Dat.chk
  congr 1
  · funext n a b c; exact plainK_eq D mul n a b c
  · funext n a c; exact grpK_eq D mul n a c
  · funext n a; exact linK_eq D mul n a

end Aggregate.Iop.Fidelity.Kernel
