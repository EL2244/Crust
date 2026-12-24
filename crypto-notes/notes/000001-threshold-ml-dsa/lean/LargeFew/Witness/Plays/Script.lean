import LargeFew.Statement.Claims
import MoulinTables.Witness.Small
import MoulinTables.Proof.Honest.Point

/-! # Scripts beside the true vault and a fixed hash -/
noncomputable section
namespace LargeFew.Plays
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open MoulinTables (Name Item Position Plus KeyTest firstRank)
open MoulinTables.Witness (Steady)
variable {p : Profile} {α β : Type}

/-- Calls that may read the book. -/
abbrev Steps (p : Profile) := List (Book p → Call p)
/-- The adversary that makes these calls in order. It calls no hash. -/
def script : Steps p → Book p → Adversary p Unit
  | [], _ => pure ()
  | x :: l, B => call (R := Two (fun _ => Out) fun x : Call p => x.Reply × Book p) (.inr (x B)) >>= fun r => script l r.2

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
/-- Some end of the code meets P. -/
def Reaches (P : α → Vault p → Prop) (c : Code p α) (V : Vault p) : Prop := ∃ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- The code gives a and leaves the vault. -/
def Gives (c : Code p α) (V : Vault p) (a : α) : Prop := lawWith (beside H key) c V = pure (a, V)

variable {H key} {P : β → Vault p → Prop} {V : Vault p}
theorem Reaches.mono {P' : β → Vault p → Prop} {c : Code p β} (h : Reaches H key P c V) (i : ∀ a V', P a V' → P' a V') : Reaches H key P' c V :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem reaches_pure {a : β} (h : P a V) : Reaches H key P (pure a) V := ⟨(a, V), mem_lawWith_pure.2 rfl, h⟩
theorem reaches_bind {c : Code p α} {f : α → Code p β} (h : Reaches H key (fun a V' => Reaches H key P (f a) V') c V) :
    Reaches H key P (c >>= f) V := let ⟨y, hy, r, hr, h⟩ := h; ⟨r, mem_lawWith_seq.2 ⟨y, hy, hr⟩, h⟩
theorem reaches_vault {x : Ask p} {f : x.Reply → β} {r} (hr : r ∈ (Vault.answer key x V).support) (h : P (f r.1) r.2) : Reaches H key P (f <$> vault x) V :=
  ⟨(f r.1, r.2), mem_lawWith_map.2 ⟨r, by rwa [vault, lawWith_call], rfl⟩, h⟩
theorem Gives.reaches {c : Code p β} {a : β} (h : Gives H key c V a) (hp : P a V) : Reaches H key P c V :=
  ⟨(a, V), by rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl, hp⟩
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
attribute [local irreducible] firstRank in
/-- Under a steady hash and a shift that was drawn, Pick gives one value. -/
theorem gives_pick {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) {e : Seeds p} {i : ℕ} {y : Plus} (hy : V.shifts (e, l, i) = some y) :
    ∃ π, Gives H key (pick key.pub l e i) V (some π) := by
  have g : Gives H key (vault (.plus e l i)) V y := by
    rw [Gives, vault, lawWith_call]; simp only [beside, Vault.answer, MoulinTables.lookUp, hy, Option.elim_some, map_pure]
  have e (w : High) : sampleInBall (H (take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) ++ w1Encode w)))) = c := hc.2 w
  have := g.bind (f := fun y => do
    let mu ← digest hash key.pub.pk l.msg
    let c ← each 16 fun t => challengeOf hash mu (p.makers.base.candidate key.pub.1.2 (l.at i).commit y t)
    pure ((firstRank fun t => (c t).2).map fun t => (⟨(c t).1, p.makers.base.chosen key.pub.1.2 (l.at i).commit y t, (c t).2⟩ : Pick)))
    ((gives_digest _ _).bind ((gives_each fun j => gives_challenge _ _).bind (gives_pure _)))
  simp only [e] at this
  rw [MoulinTables.Honest.firstRank_zero (c := fun _ => c) hc.1] at this
  exact ⟨_, this⟩

/-! ## Runs of scripts -/
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)
/-- One call with its gate. -/
def one (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := Book.step C Cs Q (B.Lets C x) x B
/-- The book after a script, from the book B on. -/
def after : Steps p → Book p → Code p (Book p)
  | [], B => pure B
  | x :: l, B => one C Cs Q (x B) B >>= fun r => after l r.2
theorem after_eq (l : Steps p) : after C Cs Q l {} = Prod.snd <$> around C Cs Q (script l {}) := by
  unfold around
  generalize ({} : Book p) = B
  induction l generalizing B with
  | nil => rfl
  | cons x l ih => simp only [after, script, serve_seq, serve_call, ih, one, map_bind, bind_map_left]
variable (H key) in
/-- Some run of the script leads from the book B and the vault V to a pair that meets P. -/
def Leads (l : Steps p) (B : Book p) (V : Vault p) (P : Book p → Vault p → Prop) : Prop := Reaches H key P (after C Cs Q l B) V
variable {C Cs Q} {P P' : Book p → Vault p → Prop} {B : Book p}
theorem Leads.nil (h : P B V) : Leads H key C Cs Q [] B V P := reaches_pure h
theorem Leads.cons {x l} (h : Reaches H key (fun r V' => Leads H key C Cs Q l r.2 V' P) (one C Cs Q (x B) B) V) : Leads H key C Cs Q (x :: l) B V P :=
  reaches_bind h
theorem Leads.mono {l} (h : Leads H key C Cs Q l B V P) (i : ∀ B V, P B V → P' B V) : Leads H key C Cs Q l B V P' := Reaches.mono h i
theorem Leads.append {l l'} (h : Leads H key C Cs Q l B V fun B' V' => Leads H key C Cs Q l' B' V' P) : Leads H key C Cs Q (l ++ l') B V P := by
  have e (B : Book p) : after C Cs Q (l ++ l') B = after C Cs Q l B >>= after C Cs Q l' := by
    clear h
    induction l generalizing B with
    | nil => rfl
    | cons x l ih => simp only [List.cons_append, after, bind_assoc, ih]
  rw [Leads, e]; exact reaches_bind h
/-- A loop, with a claim on what is left to do. -/
theorem Leads.loop {ι : Type} (f : ι → Book p → Call p) (Inv : List ι → Book p → Vault p → Prop)
    (step : ∀ i rest B V, Inv (i :: rest) B V → Reaches H key (fun r V' => Inv rest r.2 V') (one C Cs Q (f i B) B) V) {l : List ι} (h : Inv l B V) :
    Leads H key C Cs Q (l.map f) B V (Inv []) := by
  induction l generalizing B V with
  | nil => exact .nil h
  | cons i l ih => exact .cons ((step i l B V h).mono fun r V' a => ih a)
theorem one_act {k} (h : B.key = some k) (x : Call p) : one C Cs Q x B = B.act C Cs Q (B.Lets C x) k x := by simp only [one, Book.step, h]

/-! ## What belongs to one signer -/
/-- The memory of a signer. -/
structure Own (p : Profile) where
  (salts : ℕ) (newest : Option (ℕ × ℕ)) (mark : Item → Mark p) (coins : Set (Coin p)) (took : Name → Moulin.Digits) (lists : Coin p → Option (View p))
  (called : Set (View p))
def own (B : Book p) (j : p.Signer) : Own p := ⟨B.salts j, B.newest j, B.mark j, B.coins j, B.took j, B.lists j, B.called j⟩
/-- The parts that such a step reads beside the memory of its signer. -/
def shared (B : Book p) := (B.key, B.handed, B.committed, B.shown, B.barred, B.records, B.signed)
/-- A loop over signers, where each step changes the memory of its signer only. -/
theorem Leads.signers (f : p.Signer → Book p → Call p) (new : p.Signer → Own p) (S : Finset p.Signer)
    (step : ∀ j ∈ S, ∀ B', shared B' = shared B → own B' j = own B j → (∀ i ∉ S, own B' i = own B i) → (∀ i ∈ S, own B' i = own B i ∨ own B' i = new i) →
      Reaches H key (fun r V' => V' = V ∧ shared r.2 = shared B' ∧ own r.2 j = new j ∧ ∀ i ≠ j, own r.2 i = own B' i) (one C Cs Q (f j B') B') V) :
    Leads H key C Cs Q (S.toList.map f) B V fun B' V' => V' = V ∧ shared B' = shared B ∧ ∀ j, own B' j = if j ∈ S then new j else own B j := by
  refine (Leads.loop f (fun rest B' V' => rest.Nodup ∧ (∀ j ∈ rest, j ∈ S) ∧ V' = V ∧ shared B' = shared B ∧
    ∀ j, own B' j = if j ∈ S ∧ j ∉ rest then new j else own B j) ?_ ⟨S.nodup_toList, by simp, rfl, rfl, by simp⟩).mono fun B' V' h => by simpa using h
  rintro j rest B' V' ⟨nd, sub, rfl, a, b⟩
  obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
  obtain ⟨hj, sub⟩ := List.forall_mem_cons.1 sub
  refine (step j hj B' a (by simp [b]) (fun i hi => by simp [b, hi]) fun i _ => by rw [b]; split_ifs <;> simp).mono fun r V' ⟨c, d, e, g⟩ =>
    ⟨nd, sub, c, d.trans a, fun i => ?_⟩
  by_cases ne : i = j
  · subst ne; rw [e, if_pos ⟨hj, new'⟩]
  · rw [g i ne, b]; simp [ne]

end LargeFew.Plays
