import Refine.Nilas.Proof.Leak.Steps
import Refine.Nilas.Proof.Game.Coins
import Nilas.Proof.Strings
/-! # Two facts on the model's host: a key comes only at Finish, and the lasting secrets in the keys change nothing -/
noncomputable section
namespace Refine.Nilas.Leaky
open Common Rust nilas Classical Function Nilas.FitsProof
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms
variable {Y : Setting}

/-! ## Keys of runs -/
section Key
variable {IK : Type} (P : Nilas.Params) (a : Rho × Mat) (r : Nilas.Run IK P.b)
theorem key_open (S ds salt sum τ) : Leaves (·.2.key = r.key) (Nilas.open P S ds salt sum τ r) := by
  unfold Nilas.open; split_ifs <;> first | exact fun _ _ => rfl | exact rfl
theorem key_finish (ops) : Leaves (fun u => u.1.isOk ∨ u.2.key = r.key) (Nilas.finish P a ops r) := by
  unfold Nilas.finish; split
  · split_ifs
    · exact .inr rfl
    · refine leaves_any _ _ fun _ => ?_; split_ifs; exacts [.inr rfl, .inl rfl]
  · exact .inr rfl
theorem key_commit (y op) : Leaves (·.2.key = r.key) (Nilas.commit P a y op r) := by
  unfold Nilas.commit; split
  · split_ifs <;> first | exact fun _ => rfl | exact rfl
  · exact rfl
theorem key_reveal (n salt ds sum ctx M) : Leaves (·.2.key = r.key) (Nilas.reveal P a n salt ds sum ctx M r) := by
  unfold Nilas.reveal; split
  · split_ifs <;> first | exact rfl | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => rfl
  · exact rfl
theorem key_answer (n ops) : Leaves (·.2.key = r.key) (Nilas.answer P a n ops r) := by
  have ite {α : Type} {E : α → Prop} {c : Prop} [Decidable c] {u v : Nilas.Code IK P.b α} (h : Leaves E u) (h' : Leaves E v) :
      Leaves E (if c then u else v) := by split <;> assumption
  unfold Nilas.answer; split
  · exact ite rfl (ite rfl (leaves_any _ _ fun _ => ite rfl (leaves_any _ _ fun _ => ite rfl rfl)))
  · exact rfl
end Key
theorem leaves_then {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (h : Leaves P p) (k : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun b => ih b (h b)
theorem leaves_through {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (v : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via v) := by
  induction p with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact leaves_bind _ _ fun r => ih r (h r)
/-- Run `ℓ` has a key. -/
def Keyed (m : Nilas.State Y.P Y.I) (ℓ : ℕ) : Prop := ∃ z, m.runs ℓ = some z ∧ z.key ≠ none
theorem leaves_weak {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (k : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun b => ih b (h b)
theorem keyed_onRun {α : Type} (ℓ) (m : Nilas.State Y.P Y.I) {f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b
    (Nilas.Result Bytes Y.P.b α)} {E : Except Nilas.Abort α → Prop} (l : ∀ r, Leaves (fun u => E u.1 ∨ u.2.key = r.key) (f r)) :
    Leaves (fun u => ∀ j, Keyed u.2 j → Keyed m j ∨ j = ℓ ∧ E u.1) (Nilas.onRun Y.P Y.I ℓ m f) := by
  unfold Nilas.onRun
  split
  · next r e =>
    split_ifs
    · exact fun _ => .inl
    · refine leaves_then (leaves_through (l r) _) fun u h j ⟨z, e1, e2⟩ => ?_
      by_cases c : j = ℓ
      · subst c
        cases (update_self ..).symm.trans e1
        exact h.elim (fun k => .inr ⟨rfl, k⟩) fun k => .inl ⟨r, e, k ▸ e2⟩
      · exact .inl ⟨z, (update_of_ne c ..).symm.trans e1, e2⟩
  · exact fun _ => .inl
def isFinish : Nilas.Move Y.P Y.I → Bool | .finish .. => true | _ => false
theorem keyed_host (a) {x : Nilas.Move Y.P Y.I} (hx : isFinish x = false) (m) :
    Leaves (fun u => ∀ j, Keyed u.2 j → Keyed m j) (Nilas.host Y.P Y.I a x m) := by
  have run {α : Type} (ℓ) {f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)}
      (l : ∀ r, Leaves (·.2.key = r.key) (f r)) : Leaves (fun u => ∀ j, Keyed u.2 j → Keyed m j) (Nilas.onRun Y.P Y.I ℓ m f) :=
    leaves_weak (keyed_onRun (E := fun _ => False) ℓ m fun r => leaves_weak (l r) fun _ h => .inr h)
      fun _ h j k => (h j k).elim id fun c => c.2.elim
  cases x with
  | point x => exact fun _ _ => id
  | offer p L i =>
    simp only [Nilas.host]; split
    swap; · exact fun _ => id
    split_ifs
    swap; · exact fun _ => id
    refine fun s op _ _ j ⟨z, e1, e2⟩ => ?_
    by_cases c : j = m.next
    · subst c; cases (update_self ..).symm.trans e1; exact absurd rfl e2
    · exact ⟨z, (update_of_ne c ..).symm.trans e1, e2⟩
  | «open» ℓ => exact run ℓ fun r => key_open _ r ..
  | commit ℓ => exact fun _ _ => run ℓ fun r => key_commit _ a r ..
  | finish => cases hx
  | reveal ℓ n salt ds sum ctx M =>
    refine leaves_then (run ℓ fun r => key_reveal _ a r ..) fun u h => ?_
    show ∀ j, Keyed (Prod.snd _) j → _
    dsimp only; split <;> exact h
  | answer ℓ => exact run ℓ fun r => key_answer _ a r ..
  | other p c M =>
    simp only [Nilas.host]; split
    swap; · exact fun _ => id
    split_ifs
    exacts [fun _ _ => id, fun _ => id]
  | corrupt p => simp only [Nilas.host]; split <;> exact fun _ => id
theorem keyed_finish (a ℓ ops) (m : Nilas.State Y.P Y.I) : Leaves (fun u => ∀ j, Keyed u.2 j → Keyed m j ∨ j = ℓ ∧
    ∀ e, u.1 = .error e → e = .identity) (Nilas.host Y.P Y.I a (.finish ℓ ops) m) := by
  refine leaves_then (keyed_onRun (E := fun v => v.isOk) ℓ m fun r => key_finish _ a r ops) fun ⟨v, m'⟩ h => ?_
  cases v with
  | error k => exact fun j c => (h j c).imp_right fun d => nomatch d.2
  | ok v => exact fun σ j c => (h j c).imp_right fun d => ⟨d.1, fun e k => by cases σ <;> cases k; rfl⟩

/-! ## Terms of opened runs -/
section Terms
variable {IK : Type} (P : Nilas.Params) (a : Rho × Mat) (r : Nilas.Run IK P.b)
/-- The terms of the run fit their bytes. -/
def Fits (r : Nilas.Run IK P.b) : Prop := ∀ o, r.opened = some o → o.terms.Short
variable (h : Fits P r)
include h
theorem fits_open (S ds salt sum) {τ} (k : τ.Short) : Leaves (Fits P ·.2) (Nilas.open P S ds salt sum τ r) := by
  unfold Nilas.open; split_ifs <;> first | exact h | exact fun _ _ o e => by cases e; exact k
theorem fits_finish (ops) : Leaves (Fits P ·.2) (Nilas.finish P a ops r) := by
  unfold Nilas.finish; split
  · split_ifs
    · exact h
    · refine leaves_any _ _ fun _ => ?_; split_ifs <;> exact h
  · exact h
theorem fits_commit (y op) : Leaves (Fits P ·.2) (Nilas.commit P a y op r) := by
  unfold Nilas.commit; split
  · split_ifs <;> first | exact fun _ => h | exact h
  · exact h
theorem fits_reveal (n salt ds sum ctx M) : Leaves (Fits P ·.2) (Nilas.reveal P a n salt ds sum ctx M r) := by
  unfold Nilas.reveal; split
  · split_ifs <;> first | exact h | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => h
  · exact h
theorem fits_answer (n ops) : Leaves (Fits P ·.2) (Nilas.answer P a n ops r) := by
  have ite {α : Type} {E : α → Prop} {c : Prop} [Decidable c] {u v : Nilas.Code IK P.b α} (h : Leaves E u) (h' : Leaves E v) :
      Leaves E (if c then u else v) := by split <;> assumption
  unfold Nilas.answer; split
  · exact ite h (ite h (leaves_any _ _ fun _ => ite h (leaves_any _ _ fun _ => ite h h)))
  · exact h
end Terms
def AllFit (m : Nilas.State Y.P Y.I) : Prop := ∀ ℓ z, m.runs ℓ = some z → Fits Y.P z
def isLong : Nilas.Move Y.P Y.I → Bool | .open _ _ _ _ _ τ => decide (¬ τ.Short) | _ => false
theorem fit_host (a) {x : Nilas.Move Y.P Y.I} (hx : isLong x = false) {m} (h : AllFit m) :
    Leaves (AllFit ·.2) (Nilas.host Y.P Y.I a x m) := by
  have run {α : Type} (ℓ) {f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)}
      (l : ∀ r, Fits Y.P r → Leaves (Fits Y.P ·.2) (f r)) : Leaves (AllFit ·.2) (Nilas.onRun Y.P Y.I ℓ m f) := by
    unfold Nilas.onRun
    split
    swap; · exact h
    next r e =>
    split_ifs
    · exact h
    refine leaves_then (leaves_through (l r (h _ _ e)) _) fun u k j z e1 => ?_
    by_cases c : j = ℓ
    · subst c; cases (update_self ..).symm.trans e1; exact k
    · exact h j z ((update_of_ne c ..).symm.trans e1)
  cases x with
  | point x => exact fun _ => h
  | offer p L i =>
    simp only [Nilas.host]; split
    swap; · exact h
    split_ifs
    swap; · exact h
    refine fun s op _ _ j z e1 => ?_
    by_cases c : j = m.next
    · subst c; cases (update_self ..).symm.trans e1; nofun
    · exact h j z ((update_of_ne c ..).symm.trans e1)
  | «open» ℓ => exact run ℓ fun r k => fits_open _ r k _ _ _ _ (by simpa [isLong] using hx)
  | commit ℓ => exact fun _ _ => run ℓ fun r k => fits_commit _ a r k ..
  | finish ℓ =>
    refine leaves_then (run ℓ fun r k => fits_finish _ a r k _) fun ⟨v, _⟩ k => ?_
    cases v; exacts [k, fun _ => k]
  | reveal ℓ n salt ds sum ctx M =>
    refine leaves_then (run ℓ fun r k => fits_reveal _ a r k ..) fun u k => ?_
    show AllFit (Prod.snd _)
    dsimp only; split <;> exact k
  | answer ℓ => exact run ℓ fun r k => fits_answer _ a r k ..
  | other p c M =>
    simp only [Nilas.host]; split
    swap; · exact h
    split_ifs
    exacts [fun _ => h, h]
  | corrupt p => simp only [Nilas.host]; split <;> exact h

/-! ## The lasting secrets in the keys -/
/-- Two lists of keys that differ at most in the lasting secrets. -/
def Alike' (κ κ' : List (Bytes × Kept)) : Prop :=
  κ.map (fun k => (k.1, k.2.seed, k.2.secret)) = κ'.map fun k => (k.1, k.2.seed, k.2.secret)
theorem Alike'.get {κ κ'} (h : Alike' κ κ') (p : ℕ) : (κ[p]? = none ∧ κ'[p]? = none) ∨
    ∃ k k', κ[p]? = some k ∧ κ'[p]? = some k' ∧ k'.1 = k.1 ∧ k'.2.seed = k.2.seed ∧ k'.2.secret = k.2.secret := by
  have := congrArg (·[p]?) h
  simp only [List.getElem?_map] at this
  rcases e : κ[p]? with _ | k <;> rcases e' : κ'[p]? with _ | k' <;> rw [e, e'] at this <;> try cases this
  · exact .inl ⟨rfl, rfl⟩
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact .inr ⟨k, k', rfl, rfl, this.1.symm, this.2.1.symm, this.2.2.symm⟩
theorem Alike'.firsts {κ κ'} (h : Alike' κ κ') : κ.map (·.1) = κ'.map (·.1) := by
  simpa [List.map_map, comp_def] using congrArg (List.map Prod.fst) h
theorem Alike'.signing {κ κ'} (h : Alike' κ κ') : Nilas.signing Y.P Y.I κ' = Nilas.signing Y.P Y.I κ := by
  funext x
  rcases x with x | ⟨p, m⟩
  · rfl
  · rcases h.get p with ⟨e, e'⟩ | ⟨k, k', e, e', -, -, c⟩
    · simp only [Nilas.signing, e, e']
    · simp only [Nilas.signing, e, e', Keys.signer, c]
theorem twin_coupled {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) {E : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β}
    (h : Twin (fun _ => Eq) E p p') : Coupled E 1 0 (Common.fixed g p) (Common.fixed g p') := by
  induction h with
  | ret e => exact Coupled.pure e
  | draw l _ ih => exact coupled_each l ih
  | ask x _ ih => exact ih _ _ rfl
def isCorrupt : Nilas.Move Y.P Y.I → Bool | .corrupt _ => true | _ => false
theorem twin_keys (a) {x : Nilas.Move Y.P Y.I} (hx : isCorrupt x = false) (m : Nilas.State Y.P Y.I) {κ'} (h : Alike' m.keys κ') :
    Twin (fun _ => Eq) (fun u v => u.1 = v.1 ∧ u.2.keys = m.keys ∧ v.2 = { u.2 with keys := κ' })
      (Nilas.host Y.P Y.I a x m) (Nilas.host Y.P Y.I a x { m with keys := κ' }) := by
  have run {α : Type} (ℓ) (f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)) :
      Twin (fun _ => Eq) (fun u v => u.1 = v.1 ∧ u.2.keys = m.keys ∧ v.2 = { u.2 with keys := κ' })
        (Nilas.onRun Y.P Y.I ℓ m f) (Nilas.onRun Y.P Y.I ℓ { m with keys := κ' } f) := by
    unfold Nilas.onRun
    dsimp only
    split
    · exact Twin.ite (.ret ⟨rfl, rfl, rfl⟩) ((Twin.refl _).bind fun _ _ e => e ▸ .ret ⟨rfl, rfl, rfl⟩)
    · exact .ret ⟨rfl, rfl, rfl⟩
  cases x with
  | point x => exact (Twin.refl _).map fun _ _ e => ⟨e, rfl, rfl⟩
  | offer p L i =>
    rcases h.get p with ⟨e, e'⟩ | ⟨k, k', e, e', c, -⟩
    · simp only [Nilas.host, e, e']; exact .ret ⟨rfl, rfl, rfl⟩
    · simp only [Nilas.host, e, e', c]
      refine Twin.ite (.draw _ fun s => .draw _ fun op => ?_) (.ret ⟨rfl, rfl, rfl⟩)
      refine (Twin.refl (Nilas.lift Y.P Y.I (Nilas.offer Y.P a p L i s op))).bind fun _ _ e => ?_
      subst e; exact .ret ⟨rfl, rfl, rfl⟩
  | «open» ℓ => exact run ..
  | commit ℓ => exact .draw _ fun _ => .draw _ fun _ => run ..
  | finish ℓ ops =>
    refine (run ..).bind fun ⟨v, m₁⟩ ⟨_, _⟩ e => ?_
    obtain ⟨rfl, e, rfl⟩ := e
    cases v with
    | error k => exact .ret ⟨rfl, e, rfl⟩
    | ok v => exact (Twin.refl _).bind fun _ _ c => c ▸ .ret ⟨rfl, e, rfl⟩
  | reveal ℓ n salt ds sum ctx M =>
    refine (run ..).bind fun ⟨v, m₁⟩ ⟨_, _⟩ e => ?_
    obtain ⟨rfl, e, rfl⟩ := e
    refine .ret ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> split <;> first | exact e | rfl
  | answer ℓ => exact run ..
  | other p c M =>
    rcases h.get p with ⟨e, e'⟩ | ⟨k, k', e, e', -⟩
    · simp only [Nilas.host, e, e']; exact .ret ⟨rfl, rfl, rfl⟩
    · simp only [Nilas.host, e, e']
      exact Twin.ite ((Twin.refl _).map fun _ _ e => ⟨e, rfl, rfl⟩) (.ret ⟨rfl, rfl, rfl⟩)
  | corrupt p => cases hx

variable (g : Y.Table) (a : Rho × Mat)
/-- The model's host with leaks, on a table. -/
def hostL (κ : List (Bytes × Kept)) (x : Nilas.Leak.Call Y.P Y.I) (u : Nilas.Leak.Seen Y.P Y.I) :
    PMF (Nilas.Leak.Reply Y.P Y.I x × Nilas.Leak.Seen Y.P Y.I) :=
  Common.fixed g ((Nilas.Leak.host Y.P Y.I a x u).via (Nilas.signing Y.P Y.I κ))
theorem hostL_inl (κ y m lk) : hostL g a κ (.inl y) (m, lk) = (hostAt g a κ y m).map fun w => (w.1, w.2, lk) :=
  (congrArg (Common.fixed g) (Code.via_bind ..)).trans (Code.fixed_bind ..)
theorem hostL_inr (κ ℓ m lk) : hostL g a κ (.inr ℓ) (m, lk) =
    PMF.pure (m.runs ℓ, m, if (m.runs ℓ).isSome then ℓ :: lk else lk) := rfl
def Swapped (κ κ' : List (Bytes × Kept)) (u v : Nilas.Leak.Seen Y.P Y.I) : Prop :=
  u.1.keys = κ ∧ v = ({ u.1 with keys := κ' }, u.2)
theorem swap_relay {κ κ'} (h : Alike' κ κ') {α : Type} (q : Code.Below Y α) (hq : q.Calls isCorrupt 0) : ∀ u v, Swapped κ κ' u v →
    Coupled (fun w w' => w.1 = w'.1 ∧ Swapped κ κ' w.2 w'.2) 1 0 (lawWith (fun y => hostL g a κ (.inl y)) q u)
      (lawWith (fun y => hostL g a κ' (.inl y)) q v) := by
  induction q with
  | ret x => exact fun u v j => Coupled.pure ⟨rfl, j⟩
  | draw l k ih => exact fun u v j => coupled_each l fun b => ih b (hq b) u v j
  | ask y k ih =>
    rintro ⟨m, lk⟩ _ ⟨rfl, rfl⟩
    have hy : isCorrupt y = false := by have := hq.1; cases e : isCorrupt y; rfl; rw [e] at this; cases this
    have one : Coupled (fun w w' => w.1 = w'.1 ∧ Swapped m.keys κ' w.2 w'.2) 1 0 (hostL g a m.keys (.inl y) (m, lk))
        (hostL g a κ' (.inl y) ({ m with keys := κ' }, lk)) := by
      rw [hostL_inl, hostL_inl, hostAt, hostAt, h.signing]
      exact Coupled.map ((twin_coupled g ((twin_keys a hy m h).via fun _ => Twin.refl _)).mono
        (fun w w' e => ⟨e.1, e.2.1, by rw [e.2.2]⟩) le_rfl le_rfl)
    have := one.bind (Rel₂ := fun w w' => w.1 = w'.1 ∧ Swapped m.keys κ' w.2 w'.2) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith (fun y => hostL g a m.keys (.inl y)) (k r.1) r.2)
      (f' := fun r => lawWith (fun y => hostL g a κ' (.inl y)) (k r.1) r.2) fun w w' e => e.1 ▸ ih w.1 (by
        simpa [hy] using hq.2 w.1) w.2 w'.2 e.2
    rwa [one_mul, add_zero] at this
theorem swap_step {κ κ'} (h : Alike' κ κ') (x : Move Y) (u v : Book × Nilas.Leak.Seen Y.P Y.I)
    (j : u.1 = v.1 ∧ Swapped κ κ' u.2 v.2) : Coupled (fun w w' => w.1 = w'.1 ∧ w.2.1 = w'.2.1 ∧ Swapped κ κ' w.2.2 w'.2.2) 1 0
      (lateL (hostL g a κ) x u) (lateL (hostL g a κ') x v) := by
  obtain ⟨b, m, lk⟩ := u
  obtain ⟨_, _⟩ := v
  obtain ⟨rfl, rfl, rfl⟩ := j
  rcases x with x | ℓ
  swap
  · rw [late_leak, late_leak, hostL_inr, hostL_inr, PMF.pure_bind, PMF.pure_bind]
    dsimp only
    split
    · exact Coupled.map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
  by_cases c : ∃ p, x = .corrupt p
  swap
  · have hx := fun p e => c ⟨p, e⟩
    rw [lateL_other _ hx, lateL_other _ hx, lateStep, lateStep, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((swap_relay g a h _ ?_ _ _ ⟨rfl, rfl⟩).mono (fun w w' e => ?_) le_rfl le_rfl)
    · have := relay_calls (fun x => match x with | .corrupt _ => true | _ => false) isCorrupt (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) x b.notes
      cases x <;> first | exact this | exact absurd rfl (hx _)
    · exact ⟨by simp only [comp, e.1], by simp only [comp, e.1], e.2⟩
  obtain ⟨p, rfl⟩ := c
  rw [late_corrupt, late_corrupt, hostL_inl, hostL_inl]
  rcases h.get p with ⟨e, e'⟩ | ⟨k, k', e, e', -, c1, c2⟩
  · simp only [hostAt, Nilas.host, e, e']
    exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ (PMF.pure_bind ..).symm ▸ (PMF.pure_bind ..).symm ▸
      Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hostAt, Nilas.host, e, e']
    refine (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ (PMF.pure_bind ..).symm ▸ (PMF.pure_bind ..).symm ▸ ?_
    refine Coupled.map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨?_, rfl, rfl, rfl⟩) le_rfl le_rfl)
    dsimp only
    rw [c1, c2]
theorem wins_keys {κ'} (o) (m : Nilas.State Y.P Y.I) (h : Alike' m.keys κ') :
    Nilas.wins Y.P Y.I a o { m with keys := κ' } = Nilas.wins Y.P Y.I a o m := by
  unfold Nilas.wins
  dsimp only
  rw [← h.firsts]
  refine congrArg _ (funext fun t => congrArg _ (funext fun d => congrArg _ (funext fun vs => congrArg pure (propext (and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩)))))
  all_goals
    rintro ⟨p, k, e, c, w⟩
    rcases h.get p with ⟨e1, e2⟩ | ⟨k₁, k₂, e1, e2, c1, -⟩
  · cases e2.symm.trans e
  · cases e2.symm.trans e; exact ⟨p, k₁, e1, c, c1 ▸ w⟩
  · cases e1.symm.trans e
  · cases e1.symm.trans e; exact ⟨p, k₂, e2, c, c1.symm ▸ w⟩
end Refine.Nilas.Leaky
