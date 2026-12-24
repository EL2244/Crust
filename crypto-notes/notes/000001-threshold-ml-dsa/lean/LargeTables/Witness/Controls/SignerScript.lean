import LargeTables.Statement.Honest
import MoulinTables.Witness.Small

/-! # Scripts against the true vault, for controls

A script is a list of calls that may read the last coin and the last numbers that have shown. It runs beside the true holders, or beside holders that free the
spent items of some kind again. -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position KeyTest Admitted firstAdmitted)
open MoulinTables.Witness (Steady first_const)
open MoulinCores (Chal commitment)
variable {p : Profile} {α β : Type}

/-- What a script keeps: the last coin, the last numbers, all numbers, and the replies to its asks. -/
structure Memory (p : Profile) where (toss : p.Toss := default) (last all : List Long := []) (outs : List (Option (Vec 5 Fq)) := [])
def Memory.note (m : Memory p) : (x : Call p) → x.Reply → Memory p
  | .list .., some (some κ) => { m with toss := κ, last := [] }
  | .number .., some (_, some D) => { m with last := D, all := m.all ++ D }
  | .ask _, some z => { m with outs := m.outs ++ [z] }
  | _, _ => m
/-- The adversary that makes these calls in order. It reads no key and calls no hash. -/
def script : List (Memory p → Call p) → Memory p → Adversary p (Memory p)
  | [], m => pure m
  | x :: l, m => ask (x m) >>= fun r => script l (m.note (x m) r)

/-- A spent item that meets T is free again. -/
def soft (T : Item → Prop) (y : Item) : Mark → Mark | .spent => if T y then .free else .spent | x => x
def soften (T : Item → Prop) (B : Book p) : Book p := { B with mark := fun j y => (B.mark j y).map (soft T y) }
/-- The code of the holders, changed in this way after each call. -/
def changed (T : Item → Prop) (Q : ℕ) : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => (fun r => (r.1, soften T r.2)) <$> Book.step ∅ Q x B
/-- The adversary with such holders around it, and no corrupt party. -/
def aroundBy (T : Item → Prop) (Q : ℕ) (A : Adversary p α) : Code p (α × Book p) := A.serve (changed T Q) {}
theorem soften_false (B : Book p) : soften (fun _ => False) B = B := by
  have : soft (fun _ => False) = fun _ => id := funext fun _ => funext fun x => by cases x <;> simp [soft]
  simp [soften, this]
/-- Holders that free nothing again are the true ones. -/
theorem aroundBy_false (Q : ℕ) (A : Adversary p α) : aroundBy (fun _ => False) Q A = around ∅ Q A := by
  unfold aroundBy around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x => simp [changed, soften_false]
theorem soft_soft (T y) (x : Mark) : soft T y (soft T y x) = soft T y x := by cases x <;> simp only [soft]; split <;> simp [soft, *]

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
/-- Each end of the code meets P. -/
def Ends (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∀ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- Some end of the code meets P. -/
def Reaches (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∃ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- The code gives a and leaves the vault. -/
def Gives (c : Code p α) (V : Vault p) (a : α) : Prop := lawWith (beside H key) c V = pure (a, V)
/-- The two vaults hold the same nonces, masks and kits. -/
def Alike (V V' : Vault p) : Prop := V'.nonces = V.nonces ∧ V'.masks = V.masks ∧ V'.kits = V.kits

variable {H key} {P : β → Vault p → Prop} {V : Vault p}
theorem Alike.refl (V : Vault p) : Alike V V := ⟨rfl, rfl, rfl⟩
theorem Alike.trans {V V' V'' : Vault p} (h : Alike V V') (h' : Alike V' V'') : Alike V V'' :=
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
attribute [local irreducible] firstAdmitted in
theorem ends_pick {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) (toss : p.Toss) {i : ℕ} (hi : i < l.positions.length) :
    Ends H key (fun a V' => a = some c ∧ Alike V V') (pick key.pub l toss i) V := by
  simp only [pick, List.getElem?_eq_getElem hi]
  refine ends_bind fun r hr => ?_
  have same : Alike V r.2 := by
    rw [law_vault] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, rfl, rfl⟩
  refine Gives.ends (a := some c) ?_ ⟨rfl, same⟩
  refine (gives_digest _ _).bind ?_
  rw [map_eq_pure_bind]
  refine (gives_each (a := fun _ => c) fun j => ?_).bind ?_
  · generalize p.base.candidate key.pub.1.2 l.positions[i].commit r.1 j = w
    rw [map_eq_pure_bind]
    refine (gives_challenge _ w).bind ?_
    have := hc.2 w
    rw [commitment] at this
    simp only [this]; exact gives_pure _
  · rw [first_const hc.1]; exact gives_pure _
/-- The true number D of a position. -/
def number (key : Key) (V : Vault p) (c : Chal) (a κ : Name) : Long := statistic key.2 (V.nonces a) c + (V.kits κ).mask
/-- What a verdict on the true number shows. -/
def shown (key : Key) (V : Vault p) (c : Chal) (a κ : Name) : Option (Vec 5 Fq) :=
  if (V.kits κ).Passes (index (number key V c a κ)) then some (V.masks a + modq (scale c key.2.1)) else none
theorem Alike.number {V V' : Vault p} (h : Alike V V') (c a κ) : number key V' c a κ = number key V c a κ := by simp [Controls.number, h.1, h.2.2]
theorem Alike.shown {V V' : Vault p} (h : Alike V V') (c a κ) : shown key V' c a κ = shown key V c a κ := by
  simp only [Controls.shown, h.number, h.2.1, h.2.2]

end LargeTables.Witness.Controls
