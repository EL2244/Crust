import LargeRobust.Witness.Switch
import MoulinTables.Witness.Script

/-! # Scripts beside the true vault and a fixed hash -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open MoulinTables (Name Item Plus firstAdmitted)
open MoulinTables.Witness (Steady)
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} {α β : Type}

/-- Calls that may read the book. -/
abbrev Steps (W : Wires p) := List (Book W → Call W)
/-- The adversary that makes these calls in order. It calls no hash. -/
def script : Steps W → Book W → Adversary W Unit
  | [], _ => pure ()
  | x :: l, B => call (R := Two (fun _ => Out) fun x : Call W => x.Reply × Book W) (.inr (x B)) >>= fun r => script l r.2
def beside (H : Bytes → Out) (key : Key) : (x : Bytes ⊕ Ask W) → Vault W → PMF (Two (fun _ => Out) Ask.Reply x × Vault W)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
variable (H : Bytes → Out) (key : Key)
theorem fixed_serve (c : Code W α) (V : Vault W) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
/-- Some end of the code meets P. -/
def Reaches (P : α → Vault W → Prop) (c : Code W α) (V : Vault W) : Prop := ∃ r ∈ (lawWith (beside H key) c V).support, P r.1 r.2
/-- The code gives a and leaves the vault. -/
def Gives (c : Code W α) (V : Vault W) (a : α) : Prop := lawWith (beside H key) c V = pure (a, V)

variable {H key} {P : β → Vault W → Prop} {V : Vault W}
theorem Reaches.mono {P' : β → Vault W → Prop} {c : Code W β} (h : Reaches H key P c V) (i : ∀ a V', P a V' → P' a V') : Reaches H key P' c V :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem reaches_pure {a : β} (h : P a V) : Reaches H key P (pure a) V := ⟨(a, V), mem_lawWith_pure.2 rfl, h⟩
theorem reaches_bind {c : Code W α} {f : α → Code W β} (h : Reaches H key (fun a V' => Reaches H key P (f a) V') c V) :
    Reaches H key P (c >>= f) V := let ⟨y, hy, r, hr, h⟩ := h; ⟨r, mem_lawWith_seq.2 ⟨y, hy, hr⟩, h⟩
theorem reaches_vault {x : Ask W} {f : x.Reply → β} {r} (hr : r ∈ (Vault.answer key x V).support) (h : P (f r.1) r.2) : Reaches H key P (f <$> vault x) V :=
  ⟨(f r.1, r.2), mem_lawWith_map.2 ⟨r, by rwa [vault, lawWith_call], rfl⟩, h⟩
theorem Gives.reaches {c : Code W β} {a : β} (h : Gives H key c V a) (hp : P a V) : Reaches H key P c V :=
  ⟨(a, V), by rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl, hp⟩
theorem Gives.bind {c : Code W α} {f : α → Code W β} {a b} (h : Gives H key c V a) (h' : Gives H key (f a) V b) : Gives H key (c >>= f) V b := by
  rw [Gives, lawWith_seq, h]; exact (PMF.pure_bind _ _).trans h'
theorem gives_pure (a : α) : Gives H key (pure a : Code W α) V a := rfl
theorem Gives.map {c : Code W α} {a} (h : Gives H key c V a) (f : α → β) : Gives H key (f <$> c) V (f a) := by
  rw [← bind_pure_comp]; exact h.bind (gives_pure _)
theorem Gives.map' {c : Code W α} {a b} (h : Gives H key c V a) {f : α → β} (e : f a = b) : Gives H key (f <$> c) V b := e ▸ h.map f
theorem gives_vault {x : Ask W} {a} (h : Vault.answer key x V = pure (a, V)) : Gives H key (vault x) V a := (lawWith_call ..).trans h
theorem gives_hash (x : Bytes) : Gives H key (hash x) V (H x) := lawWith_call ..
theorem gives_each {n : ℕ} {f : Fin n → Code W α} {a : Fin n → α} (h : ∀ i, Gives H key (f i) V (a i)) : Gives H key (each n f) V a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; exact gives_pure _
  | succ n ih =>
    rw [each_succ]
    exact (h 0).bind ((ih (a := fun i => a i.succ) fun i => h i.succ).bind
      (by rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]; exact gives_pure _))
attribute [local irreducible] firstAdmitted in
/-- Under a steady hash and a shift that was drawn, Pick gives c. -/
theorem gives_pick {l : Listing p} {c : Chal} (hc : Steady H key l.msg c) {t : p.Toss} {y : Plus} (hy : V.base.shifts (t, l, 0) = some y) :
    Gives H key (pick key.pub l t) V (some c) := by
  have g : Gives H key (vault (.plus t l 0)) V y := gives_vault (by
    simp only [Vault.answer, Vault.below, LargeTables.Vault.answer, MoulinTables.lookUp, hy, Option.elim_some, map_pure])
  have d (pk : PK) (m : Bytes) : Gives H key (digest hash pk m) V (take 64 (H (take 64 (H pk.encode) ++ m))) :=
    (gives_hash _).bind (Gives.bind (f := fun o => pure (take 64 o)) (gives_hash _) (gives_pure _))
  have ch₀ (mu : Bytes) (w : High) : Gives H key (challengeOf hash mu w) V (take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) :=
    (gives_hash _).bind (Gives.bind (f := fun o => pure (take 48 (H (mu ++ w1Encode w)), sampleInBall o)) (gives_hash _) (gives_pure _))
  have ch (mu : Bytes) (w : High) : Gives H key (Prod.snd <$> challengeOf hash mu w) V (sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) :=
    by have := ch₀ mu w; generalize sampleInBall (H (take 48 (H (mu ++ w1Encode w)))) = y at this ⊢; exact this.map Prod.snd
  have e (w : High) : sampleInBall (H (take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) ++ w1Encode w)))) = c := hc.2 w
  refine g.bind ((d _ _).bind ?_)
  rw [← MoulinTables.Witness.first_const hc.1]
  exact (gives_each fun j => e _ ▸ ch _ _).map _

/-! ## Runs of scripts -/
variable (r : Option Rule) (C C' : Finset p.Party) (Q : ℕ)
def after : Steps W → Book W → Code W (Book W)
  | [], B => pure B
  | x :: l, B => stepBy r C C' Q (x B) B >>= fun o => after l o.2
theorem after_eq (l : Steps W) : after r C C' Q l {} = Prod.snd <$> aroundBy r C C' Q (script l {}) := by
  unfold aroundBy
  generalize ({} : Book W) = B
  induction l generalizing B with
  | nil => rfl
  | cons x l ih => simp only [after, script, serve_seq, serve_call, ih, map_bind, bind_map_left]
variable (H key) in
/-- Some run of the script leads from the book B and the vault V to a pair that meets P. -/
def Leads (l : Steps W) (B : Book W) (V : Vault W) (P : Book W → Vault W → Prop) : Prop := Reaches H key P (after r C C' Q l B) V
variable (H key) in
/-- Some end of the script, from the start and beside the true vault, meets P. -/
def Ends (l : Steps W) (P : Book W → Vault W → Prop) : Prop :=
  ∃ e ∈ (fixed H ((aroundBy r C C' Q (script l {})).serve (keeper key) {})).support, P e.1.2 e.2
variable {r C C' Q} {P P' : Book W → Vault W → Prop} {B : Book W}
theorem Leads.ends {l} (h : Leads H key r C C' Q l {} {} P) : Ends H key r C C' Q l P := by
  obtain ⟨e, he, h⟩ := h
  rw [after_eq] at he
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 he
  exact ⟨y, fixed_serve H key _ _ ▸ hy, h⟩
theorem Leads.nil (h : P B V) : Leads H key r C C' Q [] B V P := reaches_pure h
theorem Leads.cons {x l} (h : Reaches H key (fun o V' => Leads H key r C C' Q l o.2 V' P) (stepBy r C C' Q (x B) B) V) : Leads H key r C C' Q (x :: l) B V P :=
  reaches_bind h
theorem Leads.mono {l} (h : Leads H key r C C' Q l B V P) (i : ∀ B V, P B V → P' B V) : Leads H key r C C' Q l B V P' := Reaches.mono h i
theorem Leads.append {l l'} (h : Leads H key r C C' Q l B V fun B' V' => Leads H key r C C' Q l' B' V' P) : Leads H key r C C' Q (l ++ l') B V P := by
  have e (B : Book W) : after r C C' Q (l ++ l') B = after r C C' Q l B >>= after r C C' Q l' := by
    clear h
    induction l generalizing B with
    | nil => rfl
    | cons x l ih => simp only [List.cons_append, after, bind_assoc, ih]
  rw [Leads, e]; exact reaches_bind h
theorem step_act {k} (h : B.key = some k) (x : Call W) : stepBy r C C' Q x B = actBy r C C' Q B k x := by simp only [stepBy, h]
/-- One call that gives the book B' and leaves the vault. -/
theorem Leads.gives {x l a B'} (hk : B.key = some key.pub) (g : Gives H key (actBy r C C' Q B key.pub (x B)) V (a, B')) (h : Leads H key r C C' Q l B' V P) :
    Leads H key r C C' Q (x :: l) B V P := .cons (step_act (r := r) hk _ ▸ g.reaches h)

/-! ## What belongs to one holder -/
structure Own (W : Wires p) where
  (mark : Item → Option (Mark W)) (took : Name → Moulin.Digits) (lists : Name → Option (View W)) (told called : Set (View W)) (votes : Set (Vote W))
def own (B : Book W) (j : p.Party) : Own W := ⟨B.mark j, B.took j, B.lists j, B.told j, B.called j, B.votes j⟩
def shared (B : Book W) := (B.key, B.made, B.committed, B.tries, B.records, B.opened, B.released, B.signed)
/-- A loop over holders, where each step changes the memory of its holder only. -/
theorem Leads.holders (hk : B.key = some key.pub) (f : p.Party → Book W → Call W) (new : p.Party → Own W) (S : Finset p.Party)
    (step : ∀ j ∈ S, ∀ B', shared B' = shared B → own B' j = own B j → (∀ i ∉ S, own B' i = own B i) → (∀ i, own B' i = own B i ∨ own B' i = new i) →
      ∃ a B'', Gives H key (actBy r C C' Q B' key.pub (f j B')) V (a, B'') ∧ shared B'' = shared B' ∧ own B'' j = new j ∧ ∀ i ≠ j, own B'' i = own B' i)
    {l} (next : ∀ B', shared B' = shared B → (∀ j, own B' j = if j ∈ S then new j else own B j) → Leads H key r C C' Q l B' V P) :
    Leads H key r C C' Q (S.toList.map f ++ l) B V P := by
  suffices ∀ rest : List p.Party, rest.Nodup → (∀ j ∈ rest, j ∈ S) → ∀ B', shared B' = shared B →
      (∀ j, own B' j = if j ∈ S ∧ j ∉ rest then new j else own B j) → Leads H key r C C' Q (rest.map f ++ l) B' V P from
    this _ S.nodup_toList (by simp) B rfl (by simp)
  intro rest nd sub
  induction rest with
  | nil => exact fun B' a b => next B' a (by simpa using b)
  | cons j rest ih =>
    intro B' a b
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hj, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨y, B'', g, d, e, o⟩ := step j hj B' a (by simp [b]) (fun i hi => by simp [b, hi]) fun i => by rw [b]; split_ifs <;> simp
    refine .gives ((congrArg (·.1) a).trans hk) g (ih nd sub B'' (d.trans a) fun i => ?_)
    by_cases ne : i = j
    · subst ne; rw [e, if_pos ⟨hj, new'⟩]
    · rw [o i ne, b]; simp [ne]

end LargeRobust.Witness
