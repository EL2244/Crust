import MoulinTables.Statement.Honest
import Common.Tools.Law
import Common.Tools.Prog

/-! # Scripts against the true vault, for controls

A script is a list of calls that may read the last coin and the last numbers that have shown. It runs beside the true preparers, or beside
preparers that forget the mark *masked*. -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
variable {p : Profile} {α β : Type}

/-- What a script keeps: the last coin, the last numbers, all numbers, and the replies to its asks. -/
structure Memory where (toss : Toss := 0) (last all : List Fp := []) (outs : List (Option (Vec 5 Fq)) := [])
def Memory.note (m : Memory) : (x : Call p) → x.Reply → Memory
  | .list .., some (some κ) => { m with toss := κ, last := [] }
  | .step .., some (some D) => { m with last := D, all := m.all ++ D }
  | .ask _, some z => { m with outs := m.outs ++ [z] }
  | _, _ => m
/-- The adversary that makes these calls in order. It reads no key and calls no hash. -/
def script : List (Memory → Call p) → Memory → Adversary p Memory
  | [], m => pure m
  | x :: l, m => ask (x m) >>= fun r => script l (m.note (x m) r)

/-- If `forget` holds, the mark *masked* falls back to *listed*. -/
def soft (forget : Bool) : Mark → Mark | .masked n => if forget then .listed n else .masked n | x => x
def soften (forget : Bool) (B : Book p) : Book p := { B with mark := fun j y => (B.mark j y).map (soft forget) }
/-- The code of the preparers, changed in this way after each call. -/
def changed (forget : Bool) (C' : Finset p.Party) (Q : ℕ) : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => (fun r => (r.1, soften forget r.2)) <$> Book.step ∅ C' Q x B
/-- The adversary with such preparers around it, and no corrupt party. -/
def aroundBy (forget : Bool) (C' : Finset p.Party) (Q : ℕ) (A : Adversary p α) : Code p (α × Book p) := A.serve (changed forget C' Q) {}
theorem soften_false (B : Book p) : soften false B = B := by
  have : soft false = id := funext fun x => by cases x <;> rfl
  simp [soften, this]
/-- Preparers that forget nothing are the true ones. -/
theorem aroundBy_false (C' : Finset p.Party) (Q : ℕ) (A : Adversary p α) : aroundBy false C' Q A = around ∅ C' Q A := by
  unfold aroundBy around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x => simp [changed, soften_false]

/-! ## Runs under a fixed hash -/
/-- The vault beside a fixed hash. -/
def beside (H : Bytes → Out) (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
variable (H : Bytes → Out) (key : Key)
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
/-- Each end of the code meets `P`. -/
def Ends (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∀ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- Some end of the code meets `P`. -/
def Reaches (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∃ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- The code gives `a` and leaves the vault. -/
def Gives (c : Code p α) (V : Vault p) (a : α) : Prop := lawWith (beside H key) c V = pure (a, V)
/-- The two vaults differ in the table of shifts alone. -/
def Same (V V' : Vault p) : Prop := V'.nonces = V.nonces ∧ V'.kits = V.kits ∧ V'.coins = V.coins

variable {H key} {P : β → Vault p → Prop} {V : Vault p}
theorem Same.refl (V : Vault p) : Same V V := ⟨rfl, rfl, rfl⟩
theorem Same.trans {V V' V'' : Vault p} (h : Same V V') (h' : Same V' V'') : Same V V'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Ends.reaches {c : Code p β} (h : Ends H key P c V) : Reaches H key P c V :=
  let ⟨r, hr⟩ := (lawWith (beside H key) c V).support_nonempty; ⟨r, hr, h r hr⟩
theorem Ends.mono {P' : β → Vault p → Prop} {c : Code p β} (h : Ends H key P c V) (i : ∀ a V', P a V' → P' a V') : Ends H key P' c V :=
  fun r hr => i _ _ (h r hr)
theorem ends_pure {a : β} (h : P a V) : Ends H key P (pure a) V := fun r hr => by rw [mem_lawWith_pure.1 hr]; exact h
theorem ends_bind {c : Code p α} {f : α → Code p β} (h : Ends H key (fun a V' => Ends H key P (f a) V') c V) : Ends H key P (c >>= f) V :=
  fun r hr => let ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr; h y hy r hr
theorem reaches_bind {c : Code p α} {f : α → Code p β} (h : Reaches H key (fun a V' => Reaches H key P (f a) V') c V) :
    Reaches H key P (c >>= f) V := let ⟨y, hy, r, hr, h⟩ := h; ⟨r, mem_lawWith_seq.2 ⟨y, hy, hr⟩, h⟩
theorem ends_map {c : Code p α} {f : α → β} (h : Ends H key (fun a V' => P (f a) V') c V) : Ends H key P (f <$> c) V :=
  fun r hr => by obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact h y hy
theorem reaches_map {c : Code p α} {f : α → β} (h : Reaches H key (fun a V' => P (f a) V') c V) : Reaches H key P (f <$> c) V :=
  let ⟨y, hy, h⟩ := h; ⟨(f y.1, y.2), mem_lawWith_map.2 ⟨y, hy, rfl⟩, h⟩
theorem law_vault (x : Ask p) (V : Vault p) : lawWith (beside H key) (vault x) V = Vault.answer key x V := lawWith_call ..
theorem Gives.ends {c : Code p β} {a : β} (h : Gives H key c V a) (hp : P a V) : Ends H key P c V := fun r hr => by
  rw [h] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
theorem Gives.bind {c : Code p α} {f : α → Code p β} {a b} (h : Gives H key c V a) (h' : Gives H key (f a) V b) : Gives H key (c >>= f) V b := by
  rw [Gives, lawWith_seq, h]; exact (PMF.pure_bind _ _).trans h'
theorem gives_pure (a : α) : Gives H key (pure a : Code p α) V a := rfl
theorem gives_hash (x : Bytes) : Gives H key (hash x) V (H x) := lawWith_call ..
theorem gives_digest (pk : PK) (m : Bytes) : Gives H key (digest hash pk m) V (take 64 (H (take 64 (H pk.encode) ++ m))) :=
  (gives_hash _).bind (Gives.bind (f := fun o => pure (take 64 o)) (gives_hash _) (gives_pure _))
theorem gives_challenge (mu : Bytes) (w : High) : Gives H key (challengeOf hash mu w) V
    (take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) :=
  (gives_hash _).bind (Gives.bind (f := fun o => pure (take 48 (H (mu ++ w1Encode w)), sampleInBall o)) (gives_hash _) (gives_pure _))
theorem gives_each {n : ℕ} {f : Fin n → Code p α} {a : Fin n → α} (h : ∀ i, Gives H key (f i) V (a i)) : Gives H key (each n f) V a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; exact gives_pure _
  | succ n ih =>
    rw [each_succ]
    exact (h 0).bind ((ih (a := fun i => a i.succ) fun i => h i.succ).bind 
      (by rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]; exact gives_pure _))

/-- Under `H` the message has the admitted challenge `c` at each value of `w₁`. -/
def Steady (H : Bytes → Out) (key : Key) (msg : Bytes) (c : Chal) : Prop := Admitted c ∧ ∀ w, sampleInBall (H (commitment H key.pub.pk msg w)) = c
theorem first_const {c : Chal} (hc : Admitted c) : firstAdmitted (fun _ => c) = some c := by
  rw [firstAdmitted, List.map_const', List.length_finRange, List.replicate_succ]
  exact List.find?_cons_of_pos (decide_eq_true hc)
attribute [local irreducible] firstAdmitted in
theorem ends_pick {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) (toss : Toss) {i : ℕ} (hi : i < l.positions.length) :
    Ends H key (fun a V' => a = some c ∧ Same V V') (pick key.pub l toss i) V := by
  simp only [pick, List.getElem?_eq_getElem hi]
  refine ends_bind fun r hr => ?_
  have same : Same V r.2 := by
    rw [law_vault] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, rfl, rfl⟩
  refine Gives.ends (a := some c) ?_ ⟨rfl, same⟩
  refine (gives_digest _ _).bind ?_
  rw [map_eq_pure_bind]
  refine (gives_each (a := fun _ => c) fun j => ?_).bind ?_
  · generalize p.candidate key.pub.1.2 l.positions[i].commit r.1 j = w
    rw [map_eq_pure_bind]
    refine (gives_challenge _ w).bind ?_
    have := hc.2 w
    rw [commitment] at this
    simp only [this]; exact gives_pure _
  · rw [first_const hc.1]; exact gives_pure _
theorem ends_picks {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) (toss : Toss) (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) :
    Ends H key (fun a V' => a = is.map (fun _ => some c) ∧ Same V V') (is.mapM (pick key.pub l toss)) V := by
  induction is generalizing V with
  | nil => exact ends_pure ⟨rfl, .refl _⟩
  | cons i is ih =>
    rw [List.mapM_cons]
    refine ends_bind ((ends_pick hc toss (hi i (by simp))).mono fun a V₁ ⟨e, s⟩ => ?_)
    refine ends_bind ((ih fun i h => hi i (by simp [h])).mono fun a V₂ ⟨e', s'⟩ => ?_)
    exact ends_pure ⟨by simp [e, e'], s.trans s'⟩
/-- The true number `D` of a position. -/
def number (key : Key) (V : Vault p) (c : Chal) (x : Position) : Fp := statistic key.2 (V.nonces x.attempt) c + (V.kits x.kit).mask
theorem gives_masks (xs : List (Position × Chal)) :
    Gives H key (xs.mapM fun x => (vault (.mask x.1.attempt x.1.kit x.2) : Code p Fp)) V (xs.map fun x => number key V x.2 x.1) := by
  induction xs with
  | nil => exact gives_pure _
  | cons x xs ih =>
    have e := List.mapM_cons (m := Code p) (β := Fp) (f := fun x : Position × Chal => vault (.mask x.1.attempt x.1.kit x.2)) (a := x) (l := xs)
    exact e ▸ Gives.bind (α := Fp) (law_vault (.mask x.1.attempt x.1.kit x.2) V) (ih.bind (gives_pure _))
/-- What a verdict on the true number shows. -/
def shown (key : Key) (V : Vault p) (c : Chal) (x : Position) : Option (Vec 5 Fq) :=
  if V.Passes key x c then some ((V.nonces x.attempt).mask + modq (scale c key.2.1)) else none
theorem Same.number {V V' : Vault p} (h : Same V V') (c x) : number key V' c x = number key V c x := by simp [Witness.number, h.1, h.2.1]
theorem Same.shown {V V' : Vault p} (h : Same V V') (c x) : shown key V' c x = shown key V c x := by
  have : V'.Passes key x c = V.Passes key x c := by simp only [Vault.Passes, h.1, h.2.1]
  rw [Witness.shown, Witness.shown, this, h.1]

end MoulinTables.Witness
