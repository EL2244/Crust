import Gyre.Records.Quantum.Proof.SplitHost
import Gyre.Engine.Proof.Carry
import Gyre.Late.Proof.Mirror
import Common.Tools.Calls
/-! # The shape of honest code: where nonces and keys are read, and what a move keeps -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open Gyre.Engine (leaves_mono leaves_bind_all)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type}

def isNonce : Service p.N π ⊕ In p π → Bool | .inr (.nonce ..) => true | _ => false
/-- A read of a nonce, or at a number that is no point. With a set `A` of addresses, also each read under a key but those of names and streams in `A`. -/
def odd (A : Option (Set Address)) : Service p.N π ⊕ In p π → Bool
  | .inr (.nonce ..) => true
  | .inr (.kappa _ sid i l) | .inr (.stream _ sid i l) => decide (q ≤ i ∨ q ≤ l ∨ ∃ B ∈ A, (sid, i) ∉ B)
  | .inr (.half _ _ i l) | .inr (.tagKey _ _ i l) | .inr (.tag _ _ i l _) | .inr (.pad _ _ i l ..) => decide (q ≤ i ∨ q ≤ l ∨ A.isSome)
  | _ => false
theorem odd_nonce {A} {x : Service p.N π ⊕ In p π} (h : odd A x = false) : isNonce x = false := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | cases h
theorem odd_none {A} (x : Service p.N π ⊕ In p π) (h : odd none x) : odd A x := by
  rcases x with x | x
  · cases h
  · cases x <;> simp_all [odd] <;> tauto
theorem num_lt (c : Committee p) (j : Party p) : ¬ q ≤ num c j := not_le.2 (ZMod.val_lt _)
theorem Proc.num_lt (x : Proc p π) (j : Party p) : ¬ q ≤ x.num j := Lifted.num_lt _ _
/-- The code makes no such read, and its result meets `P`. -/
def Calm (A : Option (Set Address)) (P : α → Prop) (c : Code p π α) : Prop := c.Calls (odd A) 0 ∧ Leaves P c
abbrev Mild (A : Option (Set Address)) (c : Code p π α) : Prop := Calm A (fun _ => True) c
namespace Calm
variable {P : α → Prop} {A : Option (Set Address)}
theorem pure {a : α} (h : P a) : Calm A P (pure a : Code p π α) := ⟨trivial, h⟩
theorem bind {c : Code p π β} {f : β → Code p π α} (h : Mild A c) (hf : ∀ a, Calm A P (f a)) : Calm A P (c >>= f) :=
  ⟨h.1.bind fun a => (hf a).1, Gyre.Late.leaves_seq h.2 fun a _ => (hf a).2⟩
theorem map {c : Code p π β} {f : β → α} (h : Mild A c) (hf : ∀ a, P (f a)) : Calm A P (f <$> c) := h.bind fun a => pure (hf a)
theorem map' {P' : β → Prop} {c : Code p π β} {f : β → α} (h : Calm A P' c) (hf : ∀ a, P' a → P (f a)) : Calm A P (f <$> c) :=
  ⟨h.1.map, Gyre.Late.leaves_seq h.2 hf⟩
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : Calm A P a) (hb : Calm A P b) : Calm A P (if c then a else b) := by split <;> assumption
theorem of {c : Code p π α} (h : c.Calls (odd A) 0) : Mild A c := ⟨h, by
  clear h
  induction c with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih⟩
theorem wide {c : Code p π α} (h : Calm A P c) : Calm none P c := ⟨h.1.of_le odd_none, h.2⟩
theorem ask (x : In p π) (h : odd A (.inr x) = false := by first | rfl | simp [odd, Proc.num_lt, num_lt]) : Mild A (ask x) := of (.call_zero h _)
theorem hash (x : Node p π) : Mild A (hash x) := ask _
theorem use (x : Service p.N π) : Mild A (use x) := of (.call_zero rfl _)
theorem each {n} {f : Fin n → Code p π α} (h : ∀ i, Mild A (f i)) : Mild A (each n f) := of (Calls.each (a := 0) fun i => (h i).1)
theorem elim (x : Option γ) {v : α} {f : γ → Code p π α} (hv : P v) (hf : ∀ a, Calm A P (f a)) : Calm A P (x.elim (Pure.pure v) f) := by
  cases x; exacts [pure hv, hf _]
theorem mapM {f : γ → Code p π α} (h : ∀ i, Mild A (f i)) (l : List γ) : Mild A (l.mapM f) := by
  induction l with
  | nil => exact pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure trivial
theorem foldlM {f : α → γ → Code p π α} (h : ∀ a i, Mild A (f a i)) (l : List γ) (a) : Mild A (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact pure trivial
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind ih
theorem shut (c : Prog Empty Nil α) : Mild A (closed c : Code p π α) := of (by
  induction c with
  | ret => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim)
theorem draw (l : PMF α) : Mild A (sample l : Code p π α) := of fun _ => trivial
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Mild A (signOn enc i u x) := (hash x).bind fun _ => use _
theorem checked (c : Record p π) (i u d s) : Mild A (checked enc c i u d s) := elim _ trivial fun _ => ite (pure trivial) (use _)
theorem signedBy (c : Record p π) (i u s) (x : Node p π) : Mild A (signedBy enc c i u x s) := (hash x).bind fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Mild none (tagsOn x sid y) :=
  each fun _ => elim _ trivial fun _ => (ask _).bind fun _ => (ask _).map fun _ => trivial
theorem valid (x : Proc p π) (b y τ) : Mild none (valid enc x b y τ) := map (each fun i => ite (pure trivial) (by
  split; exacts [(ask _).bind fun _ => (ask _).map fun _ => trivial, checked .., pure trivial])) fun _ => trivial
theorem part (x : Proc p π) (sid d G b a) : Mild none (part x sid d G b a) :=
  foldlM (fun _ _ => (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure trivial) _ _
theorem masked (s c sid i l κ k) : Mild A (masked (p := p) (π := π) s c sid i l κ k) := (ask _).map fun _ => trivial
theorem gamma (sid i d) : Mild A (gamma (p := p) (π := π) sid i d) := (hash _).bind fun _ => by exact ask _
theorem linkTo (σ : Drawn p π) (a i u c ek) : Mild A (linkTo σ a i u c ek) := by
  unfold Typed.linkTo
  split; exacts [elim _ trivial fun _ => use _, elim _ trivial fun _ => use _, use _]
theorem named (c : Record p π) : Mild A (named c) := (hash _).bind fun _ => (hash _).map fun _ => trivial
theorem sound (u) (c : Record p π) (s) : Mild A (sound enc u c s) := (each fun _ => ite (signedBy ..) (pure trivial)).map fun _ => trivial
theorem vetted (c : Record p π) (task M a o) : Mild A (vetted enc c task M a o) :=
  (each fun _ => elim _ trivial fun _ => signedBy ..).bind fun _ =>
    (each fun _ => each fun _ => elim _ trivial fun _ => (signedBy ..).map fun _ => trivial).bind fun _ => pure trivial
theorem unmask (x : Proc p π) (b i w a) : Mild none (unmask x b i w a) := by
  unfold Typed.unmask; dsimp only
  split <;> first | exact (ask _).bind fun _ => (ask _).bind fun _ => pure trivial | exact (use _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure trivial
theorem allowed (c : Record p π) (a k m) (σ : Option (Sigs p π)) : Mild A (allowed enc c a k m σ) := by
  cases σ; exacts [(hash _).map fun _ => trivial, (hash _).bind fun _ => (each fun _ => checked ..).map fun _ => trivial]
theorem test (x : Proc p π) (b D h w s a) : Mild none (test enc mat x b D h w s a) := by
  refine (map (each fun _ => elim _ trivial fun _ => signedBy ..) fun _ => trivial).bind fun _ => ite (pure trivial)
    (bind ((each fun _ => hash _).bind fun _ => (each fun _ => ite (elim _ trivial fun _ => gamma ..) (pure trivial)).bind fun _ => pure trivial) fun _ =>
      ite (pure trivial) ((each fun _ => elim _ trivial fun _ => unmask ..).bind fun _ => ite ?_ ?_))
  · exact (each fun _ => ite (signOn ..) (pure trivial)).bind fun _ => pure trivial
  · refine (each fun _ => ?_).bind fun _ => ite ?_ (pure trivial)
    · split; exacts [(ask _).map fun _ => trivial, pure trivial]
    · split; exacts [(hash _).map fun _ => trivial, ((hash _).map fun _ => trivial).bind fun _ => (hash _).map fun _ => trivial]
theorem reach (σ : Drawn p π) (x) : Mild A (reach σ x) := (each fun _ => ite (linkTo ..) (pure trivial)).map fun _ => trivial
theorem signGifts (i) (d : Duty p π) (sid V w) : Mild A (signGifts enc i d sid V w) :=
  (mapM (fun _ => elim _ trivial fun _ => hash _) _).bind fun _ => (signOn ..).bind fun _ => pure trivial
theorem enlist (σ : Drawn p π) (disk i job c s) : Mild A (enlist enc σ disk i job c s) := by
  have held (name next) : Mild (p := p) (π := π) A ((find disk i name).elim (Pure.pure none) fun k => do
      let d ← Typed.hash (.key k.rho k.t)
      let task ← Typed.hash (.task job k.committee (some d) next)
      Pure.pure (some (⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩ : Duty p π))) :=
    elim _ trivial fun _ => (hash _).bind fun _ => (hash _).bind fun _ => pure trivial
  unfold Typed.enlist; dsimp only
  split
  · exact (held ..).bind fun _ => pure trivial
  · exact (named _).bind fun _ => (sound ..).bind fun _ => ite (((hash _).map fun _ => trivial).bind fun _ => pure trivial) (pure trivial)
  · exact (named _).bind fun _ => (sound ..).bind fun _ => ite ((held ..).bind fun _ => pure trivial) (pure trivial)
theorem welcome (σ : Drawn p π) (disk j who key c s sid V g n) : Mild A (welcome enc σ disk j who key c s sid V g n) := by
  refine (named _).bind fun _ => (named _).bind fun _ => ?_
  dsimp only
  split
  swap; · exact pure trivial
  exact (sound ..).bind fun _ => ite (pure trivial) <| (hash _).bind fun _ => (hash _).bind fun _ =>
    (each fun _ => elim _ trivial fun _ => (hash _).bind fun _ => (signedBy ..).bind fun _ => pure trivial).bind fun _ => (hash _).bind fun _ => pure trivial
end Calm
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem calm_step (n x) (b : Batch p π) (mv s) : Calm none (fun y => y.2.procs.length = s.procs.length) (step enc mat Γ H E n x b mv s) := by
  have sh (l k sid V v) : Mild none (sharing (p := p) (π := π) l k sid V v) := (Calm.hash _).bind fun _ => Calm.hash _
  have mark {c : Prop} [Decidable c] {y f} : (if c then { s with procs := s.procs.set n y, first := f } else
      { s with procs := s.procs.set n y }).procs.length = s.procs.length := by split <;> exact List.length_set
  unfold Typed.step; dsimp only
  split
  · split; exacts [(Calm.signedBy ..).bind fun _ => Calm.ite (Calm.pure rfl) ((Calm.masked ..).bind fun _ => Calm.pure rfl), Calm.pure rfl]
  · exact Calm.ite ((Calm.use _).map fun _ => rfl) (Calm.pure rfl)
  · exact (Calm.hash _).bind fun _ => Calm.ite (Calm.pure rfl) ((Calm.tagsOn ..).map fun _ => List.length_set)
  · exact (Calm.hash _).bind fun _ => (Calm.valid ..).bind fun _ => Calm.pure rfl
  · exact Calm.ite (Calm.pure rfl) ((Calm.test ..).map fun _ => List.length_set)
  · split
    swap; · exact Calm.pure rfl
    have go {f : Digest → Proc p π} {x' : Node p π} : Calm none (fun r : Sent p π × State p π => r.2.procs.length = s.procs.length)
        ((fun y => ({}, { s with procs := s.procs.set n y })) <$> f <$> Typed.hash x') :=
      ((Calm.hash _).map fun _ => trivial).map fun _ => List.length_set
    split
    · refine (Calm.mapM (fun _ => Calm.elim _ trivial fun _ => Calm.hash _) _).bind fun _ => ?_
      split
      swap; · exact Calm.pure rfl
      refine Calm.ite (Calm.pure rfl) ((Calm.mapM (fun _ => ?_) _).bind fun _ => Calm.pure rfl)
      split; exacts [Calm.ite (Calm.part ..) (Calm.pure trivial), Calm.pure trivial]
    · split; exacts [Calm.ite go (Calm.pure rfl), Calm.pure rfl]
    · split; exacts [(Calm.ask _).bind fun _ => go, Calm.pure rfl]
    · refine (Calm.hash _).bind fun _ => ?_
      split; exacts [(Calm.tagsOn ..).map fun _ => List.length_set, Calm.pure rfl]
    · refine (Calm.hash _).bind fun _ => ?_
      split; exacts [(Calm.valid ..).bind fun _ => Calm.ite go (Calm.pure rfl), Calm.pure rfl]
    · refine (Calm.allowed ..).bind fun _ => ?_
      split; exacts [Calm.ite go (Calm.pure rfl), Calm.pure rfl]
    · refine (sh ..).bind fun _ => ?_
      split
      · exact (Calm.tagsOn ..).bind fun _ => Calm.pure mark
      · refine (Calm.reach ..).bind fun _ => ?_
        split
        swap; · exact Calm.pure rfl
        exact (Calm.each fun _ => Calm.elim _ trivial fun _ => (Calm.ask _).map fun _ => trivial).bind fun _ =>
          ((Calm.hash _).map fun _ => trivial).bind fun _ => (Calm.signGifts ..).bind fun _ => Calm.pure mark
      · exact ((Calm.hash _).map fun _ => trivial).bind fun _ => Calm.pure mark
      · exact Calm.pure rfl
    · refine (Calm.each fun _ => sh ..).bind fun _ => ?_
      split
      swap; · exact Calm.pure rfl
      refine (Calm.valid ..).bind fun _ => Calm.ite (Calm.pure rfl) (((Calm.hash _).map fun _ => trivial).bind fun _ => ?_)
      split; exacts [(Calm.hash _).bind fun _ => (Calm.hash _).bind fun _ => Calm.pure List.length_set, Calm.pure List.length_set]
    · exact Calm.pure rfl
/-- The code reads at most one nonce, that of number `n`, and then its result meets `P`. Without it the result meets `P'`. -/
def Fresh (n : ℕ) (P P' : α → Prop) : Code p π α → Prop
  | .ret a => P' a | .draw _ k => ∀ b, Fresh n P P' (k b)
  | .ask x k => (odd none x = false ∧ ∀ v, Fresh n P P' (k v)) ∨
      ∃ i t e, x = .inr (.nonce n i t e) ∧ n < p.procs ∧ ∀ v, Calm none P (k v)
theorem Calm.then {n} {P P' : α → Prop} {c : Code p π β} {f : β → Code p π α} (h : Mild none c) (hf : ∀ a, Fresh n P P' (f a)) :
    Fresh n P P' (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b ⟨h.1 b, h.2 b⟩
  | ask x k ih =>
    have e : odd none x = false := by simpa using h.1.1
    exact .inl ⟨e, fun v => ih v ⟨by simpa [e] using h.1.2 v, h.2 v⟩⟩
theorem Calm.fresh {n} {P P' : α → Prop} {c : Code p π α} (h : Calm none P' c) : Fresh n P P' c := by
  induction c with
  | ret => exact h.2
  | draw l k ih => exact fun b => ih b ⟨h.1 b, h.2 b⟩
  | ask x k ih =>
    have e : odd none x = false := by simpa using h.1.1
    exact .inl ⟨e, fun v => ih v ⟨by simpa [e] using h.1.2 v, h.2 v⟩⟩
theorem Fresh.small {n} {P P' : α → Prop} {c : Code p π α} (h : Fresh n P P' c) : c.Calls (fun x => odd none x && !isNonce x) 0 := by
  induction c with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases h with ⟨e, h⟩ | ⟨i, t, e, rfl, -, h⟩
    · exact ⟨by simp [e], fun v => by simpa using ih v (h v)⟩
    · exact ⟨le_rfl, fun v => (h v).1.of_le fun x hx => (Bool.and_eq_true_iff.1 hx).1⟩
theorem fresh_drive [Inhabited π.kem.EK] (keys : Public p.N π) (mv s) (hd : ∀ n M a o, mv = .deal n M a o → s.procs[n]? = none) :
    Fresh s.procs.length (fun y => y.2.procs.length = s.procs.length + 1) (fun y => y.2.procs.length = s.procs.length)
      (drive enc mat Γ H E keys mv s) := by
  unfold Typed.drive
  split
  · refine Calm.fresh (Calm.bind ((Calm.elim _ trivial fun _ => Calm.hash _).bind fun _ => Calm.hash _) fun _ => ?_)
    split
    swap; · exact Calm.pure rfl
    refine Calm.bind (Calm.use _) fun _ => ?_
    exact (Calm.signOn ..).bind fun _ => Calm.pure rfl
  · refine Calm.fresh ?_; exact (Calm.use _).map fun _ => rfl
  · refine Calm.fresh ?_
    split
    exacts [Calm.pure rfl, (Calm.hash _).bind fun _ => (Calm.signOn ..).bind fun _ => Calm.pure rfl]
  · refine (Calm.enlist ..).then fun _ => ?_
    split
    swap; · exact rfl
    split
    · exact rfl
    · rename_i h
      exact (Calm.shut _).then fun _ => .inr ⟨_, _, _, rfl, not_not.1 h, fun _ => (Calm.signOn ..).bind fun _ => Calm.pure (by simp)⟩
  · refine Calm.fresh ((Calm.welcome ..).bind fun _ => ?_)
    split
    swap; · exact Calm.pure rfl
    refine Calm.bind (Calm.each fun _ => Calm.elim _ trivial fun _ => Calm.bind (Calm.use _) fun _ => ?_) fun _ => ?_
    · exact (Calm.ask _).bind fun _ => Calm.pure trivial
    split
    exacts [((Calm.signOn ..).map fun _ => trivial).map fun _ => rfl, Calm.pure rfl]
  · exact rfl
  · split; exacts [Calm.fresh ((Calm.hash _).map fun _ => List.length_set), rfl]
  · rename_i hx
    simp [Move.proc, hd _ _ _ _ rfl] at hx
  · refine Calm.fresh ?_; exact Calm.elim _ rfl fun _ => calm_step enc mat Γ H E _ _ _ _ _
  · exact rfl
theorem leaves_of_map {Q : Type} {R : Q → Type} {P : β → Prop} {f : α → β} {c : Prog Q R α} (h : Leaves P (f <$> c)) : Leaves (P ∘ f) c := by
  induction c with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem Fresh.of_map {n} {P P' : β → Prop} {f : α → β} {c : Code p π α} (h : Fresh n P P' (f <$> c)) : Fresh n (P ∘ f) (P' ∘ f) c := by
  induction c with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    exact h.imp (fun a => ⟨a.1, fun v => ih v (a.2 v)⟩) fun ⟨i, t, e, a, hn, h⟩ => ⟨i, t, e, a, hn, fun v => ⟨(h v).1.of_map, leaves_of_map (h v).2⟩⟩
theorem fresh_driveM [Inhabited π.kem.EK] (keys : Public p.N π) (mv) (s : Flagged p π) (hd : ∀ n M a o, mv = .deal n M a o → s.procs[n]? = none) :
    Fresh s.procs.length (fun y => y.2.procs.length = s.procs.length + 1) (fun y => y.2.procs.length = s.procs.length)
      (driveM enc mat Γ H E keys mv s) :=
  (driveM_drive enc mat Γ H E keys mv s ▸ fresh_drive enc mat Γ H E keys mv s.toState hd).of_map
end Gyre.Records.Typed.Lifted
