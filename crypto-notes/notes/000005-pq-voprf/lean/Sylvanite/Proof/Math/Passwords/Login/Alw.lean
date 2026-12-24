import Sylvanite.Proof.Math.Passwords.RecoverHonestDefs
import Sylvanite.Proof.Math.Passwords.EncRun
/-! Unary rules for parties whose calls are answered within a relation `G`, and traces of calls. -/
namespace Sylvanite.Pw
open Final Recover
variable {K St SK α β : Type}

/-- Calls with their answers, newest first. -/
abbrev Trace {Q : Type} (R : Q → Type) := List (Σ q, R q)
def traced {Q : Type} {R : Q → Type} : ∀ q : Q, Trace R → Comp Q R (R q × Trace R) :=
  fun q t => (fun r => (r, ⟨q, r⟩ :: t)) <$> Comp.ask q

theorem traced_suffix {Q : Type} {R : Q → Type} (c : Comp Q R α) (t : Trace R) :
    Always (fun _ _ => True) (fun o => t <:+ o.2) (c.sim traced t) := by
  induction c generalizing t with
  | pure a => exact .pure _ (List.suffix_refl _)
  | query q k ih => exact .query _ _ fun r _ => (ih r _).mono fun _ h => (List.suffix_cons _ _).trans h
  | sample p k ih => exact .sample _ _ fun b _ => ih b t

theorem Recover.Always.and {Q : Type} {R : Q → Type} {G : ∀ q : Q, R q → Prop} {Φ Ψ : α → Prop} {c : Comp Q R α}
    (h : Always G Φ c) (h' : Always G Ψ c) : Always G (fun a => Φ a ∧ Ψ a) c := by
  induction h with
  | pure a h => cases h'; exact .pure _ ⟨h, ‹_›⟩
  | query q k _ ih => cases h'; exact .query _ _ fun r e => ih r e (by apply_assumption; exact e)
  | sample p k _ ih =>
    generalize e : Comp.sample p k = c at h'
    cases h' with
    | sample p' k' h' => cases e; exact .sample _ _ fun b hb => ih b hb (h' b hb)
    | _ => cases e

/-- If every answer in the trace is in `G`, the result is in `Φ`. -/
theorem Recover.Always.trace {Q : Type} {R : Q → Type} {G : ∀ q : Q, R q → Prop} {Φ : α → Prop} {c : Comp Q R α}
    (h : Always G Φ c) (t : Trace R) :
    Always (fun _ _ => True) (fun o => (∀ e ∈ o.2, G e.1 e.2) → Φ o.1) (c.sim traced t) := by
  induction h generalizing t with
  | pure a h => exact .pure _ fun _ => h
  | query q k _ ih =>
    refine .query _ _ fun r _ => ?_
    by_cases e : G q r
    · exact ih r e _
    · exact (traced_suffix (k r) _).mono fun o ho hG => absurd (hG ⟨q, r⟩ (ho.subset (.head _))) e
  | sample p k _ ih => exact .sample _ _ fun b hb => ih b hb t

variable (G : ∀ q : Call K St SK, q.Ans → Prop)

/-- The result, if there is one, is in `Φ`; if `total`, there is one. -/
def Ends (total : Bool) (c : Party K St SK α) (Φ : α → Prop) : Prop :=
  Always G (fun r => match r with | .ok a => Φ a | .error _ => total = false) c.run

/-- Hash and Argon2id calls are answered by functions, and random strings have the length asked. -/
structure Fixes (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) : Prop where
  block : ∀ s r, G (.block s) r → r = f s
  rand : ∀ n r, G (.rand n) r → r.length = n
  hard : ∀ c a y r, G (.hard c a y) r → r = hard c a y

namespace Ends
variable {G} {b : Bool} {Φ : α → Prop} {Ψ : β → Prop}
theorem pure {a : α} (h : Φ a) : Ends G b (Pure.pure a) Φ := Always.pure _ h
theorem bind {c : Party K St SK α} {f : α → Party K St SK β} (h : Ends G b c Φ) (hf : ∀ a, Φ a → Ends G b (f a) Ψ) :
    Ends G b (c >>= f) Ψ := Always.bind h fun r hr => by
  cases r with
  | ok a => exact hf a hr
  | error e => exact .pure _ hr
theorem mono {c : Party K St SK α} {Φ' : α → Prop} (h : Ends G b c Φ) (hm : ∀ a, Φ a → Φ' a) : Ends G b c Φ' :=
  Always.mono h fun r hr => by cases r; exacts [hr, hm _ hr]
theorem map {c : Party K St SK α} {f : α → β} (h : Ends G b c fun a => Ψ (f a)) : Ends G b (f <$> c) Ψ := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure
theorem call (q : Call K St SK) : Ends G b (Pw.call q) (G q) := Always.query _ _ fun _ h => .pure _ h
/-- One step whose result is known. -/
theorem step {c : Party K St SK α} {a : α} {f : α → Party K St SK β} (h : Ends G b c (· = a)) (hf : Ends G b (f a) Ψ) :
    Ends G b (c >>= f) Ψ := h.bind (by rintro _ rfl; exact hf)
theorem need {e} {o : Option α} {a} (h : o = some a) : Ends G b (Pw.need e o) (· = a) := h ▸ pure rfl
theorem check {e} {p : Bool} (h : p = true) : Ends G b (Pw.check e p) (· = ()) := h ▸ pure rfl
theorem lift {e : Except Err α} {a} (h : e = .ok a) : Ends G b (Pw.lift e) (· = a) := h ▸ Always.pure _ rfl
theorem mapM {γ : Type} {f : γ → Party K St SK α} {P : γ → α → Prop} (l : List γ) (h : ∀ a ∈ l, Ends G b (f a) (P a)) :
    Ends G b (l.mapM f) (List.Forall₂ P l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun b hb => (ih fun a ha => h a (by simp [ha])).bind fun _ hs => pure (.cons hb hs)
theorem mapM_eq {γ : Type} {f : γ → Party K St SK α} (g : γ → α) (l : List γ) (h : ∀ a ∈ l, Ends G b (f a) (· = g a)) :
    Ends G b (l.mapM f) (· = l.map g) := (mapM l h).mono fun r hr => by
  clear h; induction hr with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

variable {f hard} (P : Fixes G f hard)
include P
theorem hash (n l fs) : Ends G b (Pw.hash n l fs) (· = hashF f n l fs) :=
  map ((call (.block _)).mono fun _ h => congrArg _ (P.block _ _ h))
theorem rand (n) : Ends G b (Pw.rand n) fun r => r.length = n ∧ G (.rand n) r :=
  (call (.rand n)).mono fun _ h => ⟨P.rand _ _ h, h⟩
theorem mask (l fs d) : Ends G b (Pw.mask l fs d) (· = maskF f l fs d) :=
  step (mapM_eq _ _ fun _ _ => hash P ..) (pure rfl)
theorem input (pw) : Ends G b (Pw.input pw) (· = hashF f num(digestBytes) "input" [pw]) := hash P ..
theorem rw (c k t x y) : Ends G b (Pw.rw c k t x y) (· = rwF f hard c k t x y) :=
  step (hash P ..) (step ((call (.hard ..)).mono fun _ h => P.hard _ _ _ _ h) (hash P ..))
theorem enclose (k c s) : Ends G b (Pw.enclose k c s) fun e => ∃ n, n.length = 32 ∧ e = encloseF f k c s n :=
  (rand P _).bind fun n hn => step (mask P ..) (step (hash P ..) (pure ⟨n, hn.1, rfl⟩))
theorem disclose {k c s n} (hs : s.length = 32) (hn : n.length = 32) :
    Ends G b (Pw.disclose k c (encloseF f k c s n)) (· = s) := by
  have h := discloseF_encloseF f k c hs hn
  unfold discloseF at h
  split_ifs at h with e
  refine step (check (by simpa using e.1)) (step (hash P ..) (step (check (by simpa using e.2)) ?_))
  exact (mask P ..).mono fun _ e' => e'.trans (Except.ok.inj h)
end Ends

end Sylvanite.Pw
