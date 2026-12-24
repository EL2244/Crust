import OutsideTables.Proof.Wire.Plan
import Common.LowBits.Proof.Prog

/-! # The messages of the real board under fixed cells -/
noncomputable section
namespace OutsideTables.Wire.Pads
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Common.LowBits (fixed_bind fixed_call fixed_pure fixed_map fixed_each fixed_sample)
open MoulinTables (Name)
variable {p : Profile} {R : Rings p} {α : Type}

theorem fixed_via {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {g : (x : Q) → A x} {g' : (x : Q') → A' x} {h : (x : Q) → Prog Q' A' (A x)}
    (e : ∀ x, fixed g' (h x) = .pure (g x)) (q : Prog Q A α) : fixed g' (q.via h) = fixed g q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (fixed_bind g' (h x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_ite {Q : Type} {A : Q → Type} (g : (x : Q) → A x) (c : Prop) [Decidable c] (q q' : Prog Q A α) :
    fixed g (if c then q else q') = if c then fixed g q else fixed g q' := apply_ite _ _ _ _
theorem each_pure' {n : ℕ} (v : Fin n → α) : each n (fun i => PMF.pure (v i)) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show (PMF.pure (v 0)).bind (fun a => (each n fun i => PMF.pure (v i.succ)).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → α)) = _
    rw [PMF.pure_bind, ih, PMF.pure_bind]; exact congrArg _ (Fin.cons_self_tail v)
theorem pure_eq' (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem ite_pure (c : Prop) [Decidable c] (a b : α) : (if c then PMF.pure a else PMF.pure b) = PMF.pure (if c then a else b) := (apply_ite _ _ _ _).symm

variable (R) in
abbrev Fix := (c : Cell R) → c.Val R
variable (R) in
abbrev Tables := (z : Table R) → z.Val
def tabOf (g : Fix R) : Tables R
  | .oracle z => g (.inr (.oracle z)) | .mac b a j s => g (.inr (.mac b a j s))
  | .rows z => g (.inl (.inr (.rows z))) | .parts n => g (.inl (.inr (.parts n))) | .seeds n => g (.inl (.inr (.seeds n)))
  | .makers n => g (.inl (.inr (.makers n))) | .pads l => g (.inl (.inr (.pads l))) | .locks => g (.inl (.inr .locks))
  | .guards n => g (.inl (.inr (.guards n)))
def onTables (τ : Tables R) : (x : Empty ⊕ Table R) → Two (fun _ => Unit) Table.Val x | .inl e => e.elim | .inr z => τ z
theorem fixed_lift (g : Fix R) (c : With R Empty (fun _ => Unit) α) : fixed g (lift c) = fixed (onTables (tabOf g)) c :=
  fixed_via (by rintro (e | z); exacts [e.elim, by cases z <;> rfl]) c
theorem fixed_look (τ : Tables R) (z : Table R) : @fixed _ (no_index z.Val) _ (onTables τ) (look z) = .pure (τ z) := rfl
theorem fixed_tab (g : Fix R) (z : Table R) : @fixed _ (no_index z.Val) _ g (tab z) = .pure (g (.inl (.inr z))) := rfl
theorem fixed_mine (g : Fix R) (z : Own R) : @fixed _ (no_index z.Val) _ g (mine z : Work R z.Val) = .pure (g (.inr z)) := rfl
theorem fixed_read' (g : Fix R) (M : Notes R) (z : Oracle R) :
    @fixed _ (no_index z.Val) _ g (M.read z : Work R z.Val) = .pure ((M.set z).getD (g (.inr (.oracle z)))) := by
  unfold Notes.read; cases M.set z <;> rfl

variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (τ : Tables R)
/-- The term of a signer. -/
def termAt (j : p.Holder) (l : Label R) : l.Msg :=
  term (fun k => (k.grid R).weigh (R.senders (homes (R := R) l.listing.signers l.position k.group) k) C
      ((τ (.rows (homes (R := R) l.listing.signers l.position k.group)) : Streams R) k · j))
    (honest C (.attempt l.position.attempt) (τ (.parts l.position.attempt) · j)) (honest C (.coin l.listing.coin) (τ (.seeds l.listing.coin) · j)) l
theorem fixed_send (j : p.Holder) (l : Label R) : fixed (onTables τ) (send C Cs j l) =
    .pure (termAt C τ j l + ∑ i ∈ (l.listing.signers \ Cs).erase j, signed j i (τ (.pads l) s(j, i))) := by
  simp only [send, fixed_bind, fixed_each, fixed_look, each_pure', PMF.pure_bind, fixed_pure]; rfl
section Helper
variable (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper)
/-- All of `gift` but the term `d_a`, which is `d`. -/
def giftAt (S : Finset p.Holder) (n : Name) (y : Pair) (d : Vec 6 Fq) : Gift R × (Bool → Word) :=
  let u := if a ∈ p.wide n then modq y.1 + ∑ l ∈ (p.wide n \ C).erase a, signed a l ((τ (.makers n) s(a, l)).1) else 0
  let rows := m.rows 0 (.attempt n) a (S \ Cs) (τ (.rows (.attempt n)))
  if ∃ t, p.keeper (.attempt n) t = a then
    let t : Parts R := ∑ j ∈ S \ Cs, τ (.parts n) a j; let κ := t.2.2 + ν.token n a
    ((rows, d, u - t.1 - τ (.oracle (.cover n a κ.1 (κ.2 true))), (τ (.oracle (.wrap n a κ.1)) : Wrap R) - t.2.1),
      fun b => if b then τ (.oracle (.show n a true (κ.2 true))) else τ (.oracle (.show n a false (κ.2 false))))
  else ((rows, d, u, 0), 0)
theorem signed_fst {H A B : Type} [LinearOrder H] [AddCommGroup A] [AddCommGroup B] (j i : H) (x : A × B) : (signed j i x).1 = signed j i x.1 := by
  unfold signed; split_ifs <;> rfl
theorem signed_snd {H A B : Type} [LinearOrder H] [AddCommGroup A] [AddCommGroup B] (j i : H) (x : A × B) : (signed j i x).2 = signed j i x.2 := by
  unfold signed; split_ifs <;> rfl
/-- The term `d_a`. -/
def termD (n : Name) (y : Pair) : Vec 6 Fq :=
  if a ∈ p.narrow n then image M y + ∑ l ∈ (p.narrow n \ C).erase a, signed a l ((τ (.makers n) s(a, l)).2) else 0
theorem fixed_gift (S : Finset p.Holder) (n : Name) (y : Pair) :
    fixed (onTables τ) (gift C Cs m ν M a S n y) = .pure (giftAt C Cs τ m ν a S n y (termD C τ M a n y)) := by
  simp only [gift, giftAt, termD, fixed_bind, fixed_look, PMF.pure_bind, fixed_ite, fixed_pure, ite_pure, Prod.fst_sum, Prod.snd_sum, signed_fst, signed_snd]
theorem giftAt_set (S : Finset p.Holder) (n : Name) (y : Pair) (d d' : Vec 6 Fq) :
    (let r := giftAt C Cs τ m ν a S n y d; ((r.1.1, d', r.1.2.2), r.2)) = giftAt C Cs τ m ν a S n y d' := by
  unfold giftAt; dsimp only; split_ifs <;> rfl
theorem giftAt_d (S : Finset p.Holder) (n : Name) (y : Pair) (d : Vec 6 Fq) : (giftAt C Cs τ m ν a S n y d).1.2.1 = d := by
  unfold giftAt; dsimp only; split_ifs <;> rfl
def sealAt (S : Finset p.Holder) (n : Name) : Long :=
  if ∃ t, p.keeper (.coin n) t = a then τ (.oracle (.commit n a (∑ j ∈ S \ Cs, τ (.seeds n) a j + ν.seed n a))) else 0
theorem fixed_sealing (S : Finset p.Holder) (n : Name) : fixed (onTables τ) (sealing Cs ν a S n) = .pure (sealAt Cs τ ν a S n) := by
  simp only [sealing, sealAt, fixed_bind, fixed_look, PMF.pure_bind, fixed_ite, fixed_pure, ite_pure]
/-- The hand-off from the values `g` for the attempts. -/
def handFrom (b : Name) (x : Order p) (g : Fin p.most → Gift R × (Bool → Word)) : Handed R :=
  let s := own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond (fun i : Fin p.most => if i < x.coins then sealAt Cs τ ν a x.signers (nameOf b i) else 0) i) b x a
  ⟨(g · |>.1), fun t => if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (x.signers \ Cs) (τ (.rows (.kits b t))) else 0, s,
    fun j => if j ∈ x.signers \ Cs then τ (.mac b a j s) else 0⟩
/-- The values for the attempts, with the terms `d`. -/
def gifts (noise : Name → Pair) (b : Name) (x : Order p) (d : Fin p.most → Vec 6 Fq) (i : Fin p.most) : Gift R × (Bool → Word) :=
  if i < x.attempts then giftAt C Cs τ m ν a x.signers (nameOf b i) (noise (nameOf b i)) (d i) else 0
theorem fixed_hand (noise : Name → Pair) (b : Name) (x : Order p) : fixed (onTables τ) (hand C Cs m ν M a (fun n => pure (noise n)) b x) =
    .pure (handFrom Cs τ m ν a b x (gifts C Cs τ m ν a noise b x fun i => termD C τ M a (nameOf b i) (noise (nameOf b i)))) := by
  simp only [hand, fixed_bind, fixed_each, fixed_ite, fixed_sample, fixed_gift, fixed_sealing, fixed_map, fixed_look, fixed_pure, PMF.pure_map,
    pure_eq', PMF.pure_bind, ite_pure, each_pure']
  rfl
end Helper
/-- The points of a helper. -/
def pointsAt (B : Board R) (b : Name) (a : p.Helper) : Mine R :=
  (B.values b (τ .locks) fun n => beyond (fun i : Fin p.most => τ (.guards (nameOf b i))) n.unpair.2).fill C' (B.desk.naming b).slot (B.desk.naming b).points a
theorem fixed_points (g : Fix R) (B : Board R) (b : Name) (a : p.Helper) : fixed g (B.points C' b a) = .pure (pointsAt C' (tabOf g) B b a) := by
  simp only [Board.points, fixed_bind, fixed_each, fixed_tab, fixed_pure, PMF.pure_bind, each_pure']; rfl

end OutsideTables.Wire.Pads
