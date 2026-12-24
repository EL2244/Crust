import Gyre.Keyed.Quantum.Proof.SplitHost
import Gyre.Keyed.Quantum.Proof.Values
import Gyre.Keyed.Quantum.Proof.Count
import Gyre.Late.Proof.Mirror
/-! # The shape of honest code: where nonces are read, and what a move keeps -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
variable {p : Setup} {π : Primitives} {α β γ : Type}

def isNonce : Service p.N π ⊕ In p π → Bool | .inr (.nonce ..) => true | _ => false
/-- The code reads no nonce, and its result meets `P`. -/
def Calm (P : α → Prop) (c : Code p π α) : Prop := c.Calls isNonce 0 ∧ Leaves P c
namespace Calm
variable {P : α → Prop}
theorem pure {a : α} (h : P a) : Calm P (pure a : Code p π α) := ⟨trivial, h⟩
theorem bind {c : Code p π β} {f : β → Code p π α} (h : Calm (fun _ => True) c) (hf : ∀ a, Calm P (f a)) : Calm P (c >>= f) :=
  ⟨h.1.bind fun a => (hf a).1, Late.leaves_seq h.2 fun a _ => (hf a).2⟩
theorem map {c : Code p π β} {f : β → α} (h : Calm (fun _ => True) c) (hf : ∀ a, P (f a)) : Calm P (f <$> c) := h.bind fun a => pure (hf a)
theorem map' {P' : β → Prop} {c : Code p π β} {f : β → α} (h : Calm P' c) (hf : ∀ a, P' a → P (f a)) : Calm P (f <$> c) :=
  ⟨h.1.map, Late.leaves_seq h.2 hf⟩
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : Calm P a) (hb : Calm P b) : Calm P (if c then a else b) := by split <;> assumption
theorem of {c : Code p π α} (h : c.Calls isNonce 0) : Calm (fun _ => True) c := ⟨h, leaves_all _ fun _ => trivial⟩
theorem ask (x : In p π) (h : isNonce (.inr x) = false := by rfl) : Calm (fun _ => True) (ask x) := of (.call_zero h _)
theorem hash (x : Node p π) : Calm (fun _ => True) (hash x) := ask _
theorem use (x : Service p.N π) : Calm (fun _ => True) (use x) := of (.call_zero rfl _)
theorem each {n} {f : Fin n → Code p π α} (h : ∀ i, Calm (fun _ => True) (f i)) : Calm (fun _ => True) (each n f) := of (Calls.each (a := 0) fun i => (h i).1)
theorem elim (x : Option γ) {v : α} {f : γ → Code p π α} (hv : P v) (hf : ∀ a, Calm P (f a)) : Calm P (x.elim (Pure.pure v) f) := by
  cases x; exacts [pure hv, hf _]
theorem mapM {f : γ → Code p π α} (h : ∀ i, Calm (fun _ => True) (f i)) (l : List γ) : Calm (fun _ => True) (l.mapM f) :=
  of (Busy.mapM (n := 0) (fun i => (h i).1) l)
theorem shut (c : Prog Empty Nil α) : Calm (fun _ => True) (closed c : Code p π α) := of (Busy.closed' c 0)
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Calm (fun _ => True) (signOn enc i u x) := (hash x).bind fun _ => use _
theorem checked (i u d s) : Calm (fun _ => True) (checked (p := p) (π := π) enc i u d s) := elim _ trivial fun _ => use _
theorem signedBy (i u s) (x : Node p π) : Calm (fun _ => True) (signedBy enc i u x s) := (hash x).bind fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Calm (fun _ => True) (tagsOn x sid y) :=
  each fun _ => elim _ trivial fun _ => (ask _).bind fun _ => (ask _).map fun _ => trivial
theorem valid (x : Proc p π) (b y τ) : Calm (fun _ => True) (valid enc x b y τ) := map (each fun i => by
  split; exacts [(ask _).bind fun _ => (ask _).map fun _ => trivial, checked .., pure trivial]) fun _ => trivial
theorem part (x : Proc p π) (sid d G b a) : Calm (fun _ => True) (part x sid d G b a) :=
  of (Busy.foldlM (n := 0) (fun _ _ => ((ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure (P := fun _ => True) trivial).1) _ _)
theorem gamma (sid i d) : Calm (fun _ => True) (gamma (p := p) (π := π) sid i d) := (hash _).bind fun _ => by exact ask _
theorem vetted (c : Record p π) (task M a o) : Calm (fun _ => True) (vetted enc c task M a o) :=
  (each fun _ => elim _ trivial fun _ => signedBy ..).bind fun _ =>
    (each fun _ => each fun _ => elim _ trivial fun _ => (signedBy ..).map fun _ => trivial).bind fun _ => pure trivial
theorem unmask (x : Proc p π) (b i w a) : Calm (fun _ => True) (unmask x b i w a) := by
  unfold Typed.unmask; dsimp only
  split <;> first | exact (ask _).bind fun _ => (ask _).bind fun _ => pure trivial | exact (use _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure trivial
theorem allowed (a k m) (σ : Option (Sigs p π)) : Calm (fun _ => True) (allowed enc a k m σ) := by
  cases σ; exacts [(hash _).map fun _ => trivial, (hash _).bind fun _ => (each fun _ => checked ..).map fun _ => trivial]
/-- The same party in the same batch. -/
def Alike (x y : Proc p π) : Prop := y.party = x.party ∧ y.batch = x.batch
theorem test (c : Record p π) (x b D h w s a) : Calm (fun y => Alike x y.2) (test enc mat c x b D h w s a) := by
  refine (map (each fun _ => elim _ trivial fun _ => signedBy ..) fun _ => trivial).bind fun _ => ite (pure ⟨rfl, rfl⟩)
    (bind ((each fun _ => hash _).bind fun _ => (each fun _ => elim _ trivial fun _ => gamma ..).bind fun _ => pure trivial) fun _ =>
      ite (pure ⟨rfl, rfl⟩) ((each fun _ => elim _ trivial fun _ => unmask ..).bind fun _ => ite ?_ ?_))
  · exact (each fun _ => ite (signOn ..) (pure trivial)).bind fun _ => pure ⟨rfl, rfl⟩
  · refine (each fun _ => ?_).bind fun _ => ite ?_ (pure ⟨rfl, rfl⟩)
    · split; exacts [(ask _).map fun _ => trivial, pure trivial]
    · split; exacts [(hash _).map fun _ => ⟨rfl, rfl⟩, ((hash _).map fun _ => trivial).bind fun _ => (hash _).map fun _ => ⟨rfl, rfl⟩]
end Calm
/-- The processes keep their places, parties and batches. -/
def Framed (s t : State p π) : Prop := t.procs.length = s.procs.length ∧ ∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ Calm.Alike x y
theorem Framed.refl {s t : State p π} (e : t.procs = s.procs) : Framed s t := ⟨by rw [e], fun _ x h => ⟨x, e ▸ h, rfl, rfl⟩⟩
theorem Framed.set {s t : State p π} {n x y} (hx : s.procs[n]? = some x) (e : t.procs = s.procs.set n y) (a : Calm.Alike x y) : Framed s t := by
  refine ⟨by rw [e, List.length_set], fun k w hw => ?_⟩
  rw [e, List.getElem?_set]
  split
  · rename_i h; subst h
    obtain rfl : w = x := Option.some.inj (hw.symm.trans hx)
    exact ⟨y, by simp [(List.getElem?_eq_some_iff.1 hx).1], a⟩
  · exact ⟨w, hw, rfl, rfl⟩
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem calm_step (c n x) (b : Batch p π) (mv s) (hx : s.procs[n]? = some x) : Calm (fun y => Framed s y.2) (step enc mat Γ H E c n x b mv s) := by
  have same : Framed s s := .refl rfl
  have sh (l k sid V v) : Calm (fun _ => True) (sharing (p := p) (π := π) l k sid V v) := (Calm.hash _).bind fun _ => Calm.hash _
  have mark {c : Prop} [Decidable c] {y f} (a : Calm.Alike x y) : Framed s (if c then { s with procs := s.procs.set n y, first := f } else
      { s with procs := s.procs.set n y }) := by split <;> exact .set hx rfl a
  unfold Typed.step; dsimp only
  split
  · split; exacts [(Calm.signedBy ..).bind fun _ => Calm.ite (Calm.pure same) (((Calm.ask _).map fun _ => trivial).bind fun _ => Calm.pure same), Calm.pure same]
  · exact Calm.ite ((Calm.use _).map fun _ => same) (Calm.pure same)
  · exact (Calm.hash _).bind fun _ => Calm.ite (Calm.pure same) ((Calm.tagsOn ..).map fun _ => .set hx rfl ⟨rfl, rfl⟩)
  · exact (Calm.hash _).bind fun _ => (Calm.valid ..).bind fun _ => Calm.pure same
  · exact Calm.ite (Calm.pure same) ((Calm.test ..).map' fun _ a => .set hx rfl a)
  · split
    swap; · exact Calm.pure same
    have go {f : Digest → Proc p π} {x' : Node p π} (hf : ∀ d, Calm.Alike x (f d)) :
        Calm (fun r : Sent p π × State p π => Framed s r.2) ((fun y => ({}, { s with procs := s.procs.set n y })) <$> f <$> Typed.hash x') :=
      ((Calm.hash _).map hf).map' fun _ a => .set hx rfl a
    split
    · refine (Calm.mapM (fun _ => Calm.elim _ trivial fun _ => Calm.hash _) _).bind fun _ => ?_
      split
      swap; · exact Calm.pure same
      refine Calm.ite (Calm.pure same) ((Calm.mapM (fun _ => ?_) _).bind fun _ => Calm.pure same)
      split; exacts [Calm.ite (Calm.part ..) (Calm.pure trivial), Calm.pure trivial]
    · split; exacts [Calm.ite (go fun _ => ⟨rfl, rfl⟩) (Calm.pure same), Calm.pure same]
    · split; exacts [(Calm.ask _).bind fun _ => go fun _ => ⟨rfl, rfl⟩, Calm.pure same]
    · refine (Calm.hash _).bind fun _ => ?_
      split; exacts [(Calm.tagsOn ..).map fun _ => .set hx rfl ⟨rfl, rfl⟩, Calm.pure same]
    · refine (Calm.hash _).bind fun _ => ?_
      split; exacts [(Calm.valid ..).bind fun _ => Calm.ite (go fun _ => ⟨rfl, rfl⟩) (Calm.pure same), Calm.pure same]
    · refine (Calm.allowed ..).bind fun _ => ?_
      split; exacts [Calm.ite (go fun _ => ⟨rfl, rfl⟩) (Calm.pure same), Calm.pure same]
    · refine (sh ..).bind fun _ => ?_
      split
      · exact (Calm.tagsOn ..).bind fun _ => Calm.pure (mark ⟨rfl, rfl⟩)
      · rw [bind_map_left]; exact (Calm.hash _).bind fun _ => Calm.pure (mark ⟨rfl, rfl⟩)
      · exact Calm.pure same
    · refine (Calm.each fun _ => sh ..).bind fun _ => ?_
      split
      swap; · exact Calm.pure same
      refine (Calm.valid ..).bind fun _ => Calm.ite (Calm.pure same) ?_
      rw [bind_map_left]
      refine (Calm.hash _).bind fun _ => ?_
      split; exacts [(Calm.hash _).bind fun _ => (Calm.hash _).bind fun _ => Calm.pure (.set hx rfl ⟨rfl, rfl⟩), Calm.pure (.set hx rfl ⟨rfl, rfl⟩)]
    · exact Calm.pure same
/-- The code reads at most one nonce, that of number `n`, and then its result meets `P`. Without it the result meets `P'`. -/
def Fresh (n : ℕ) (P P' : α → Prop) : Code p π α → Prop
  | .ret a => P' a | .draw _ k => ∀ b, Fresh n P P' (k b)
  | .ask (.inr (.nonce m i t e)) k => m = n ∧ n < p.procs ∧ ∀ v, Calm P (k v)
  | .ask _ k => ∀ v, Fresh n P P' (k v)
theorem Calm.fresh {n} {P P' : α → Prop} {c : Code p π α} (h : Calm P' c) : Fresh n P P' c := by
  induction c with
  | ret => exact h.2
  | draw l k ih => exact fun b => ih b ⟨h.1 b, h.2 b⟩
  | ask x k ih =>
    rcases x with x | x
    · exact fun v => ih v ⟨h.1.2 v, h.2 v⟩
    · cases x <;> first | exact fun v => ih v ⟨h.1.2 v, h.2 v⟩ | exact absurd h.1.1 (by simp [isNonce])
theorem Calm.then {n} {P P' : α → Prop} {c : Code p π β} {f : β → Code p π α} (h : Calm (fun _ => True) c) (hf : ∀ a, Fresh n P P' (f a)) :
    Fresh n P P' (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b ⟨h.1 b, h.2 b⟩
  | ask x k ih =>
    rcases x with x | x
    · exact fun v => ih v ⟨h.1.2 v, h.2 v⟩
    · cases x <;> first | exact fun v => ih v ⟨h.1.2 v, h.2 v⟩ | exact absurd h.1.1 (by simp [isNonce])
theorem fresh_drive (keys : Public p.N π) (mv s) (hd : ∀ n M a o, mv = .deal n M a o → s.record = none ∨ s.procs[n]? = none) :
    Fresh s.procs.length (fun y => ∃ x, y.2.procs = s.procs ++ [x] ∧ x.batch = none) (fun y => Framed s y.2) (drive enc mat Γ H E keys mv s) := by
  have same : Framed s s := .refl rfl
  unfold Typed.drive
  split
  · refine Calm.fresh ?_; exact Calm.ite ((Calm.signOn ..).map fun _ => .refl rfl) (Calm.pure same)
  · refine Calm.fresh ?_; exact Calm.ite ((Calm.each fun _ => by exact Calm.use _).map fun _ => .refl rfl) (Calm.pure same)
  · refine Calm.fresh ?_; exact (Calm.use _).map fun _ => same
  · refine Calm.fresh ?_; exact Calm.elim _ same fun _ => (Calm.hash _).bind fun _ => (Calm.signOn ..).bind fun _ => Calm.pure (.refl rfl)
  · refine (Calm.each fun _ => Calm.signedBy ..).then fun _ => ?_
    dsimp only
    split
    swap; · exact Framed.refl rfl
    split
    · exact Framed.refl rfl
    · rename_i h
      refine Calm.then (by unfold naming; split; exacts [(Calm.hash _).map fun _ => trivial, (Calm.hash _).bind fun _ => (Calm.hash _).map fun _ => trivial])
        fun _ => (Calm.shut _).then fun _ => ⟨rfl, (not_not.1 h).2.1, fun _ => (Calm.signOn ..).bind fun _ => Calm.pure ⟨_, rfl, rfl⟩⟩
  · exact same
  · rename_i hx
    split; exacts [((Calm.hash _).map fun _ => .set hx rfl ⟨rfl, rfl⟩).fresh, same]
  · rename_i hr hx
    rcases hd _ _ _ _ rfl with h | h
    exacts [by simp [h] at hr, by simp [Move.proc, h] at hx]
  · refine Calm.fresh ?_; exact Calm.elim _ same fun _ => calm_step enc mat Γ H E _ _ _ _ _ _ ‹_›
  · exact same
end Gyre.Keyed.Typed.Lifted
