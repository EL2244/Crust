import Gyre.Keyed.Proof.TypedDefs
import Common.Tools.Calls
/-! # The extractor's calls of the game below -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] {α β : Type}

section General
variable {Q Z : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool}
theorem calls_closed (c : Prog Empty Nil α) (n : ℕ) : (closed c : Prog Q R α).Calls o n := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem calls_after {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o 0) (hf : ∀ a, (f a).Calls o n) :
    (c >>= f).Calls o n := h.bind_le hf (by omega)
theorem calls_before {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o n) (hf : ∀ a, (f a).Calls o 0) :
    (c >>= f).Calls o n := h.bind_le hf (by omega)
theorem calls_service (z : Seeds p.N π) (x b n) : (service (Q := Q) (R := R) p.C True True z x b).Calls o n := by
  cases x <;> simp only [service, serveWith]
  case decaps => split; exacts [trivial, .map (by cases uniformKey .. <;> trivial)]
  all_goals repeat' first | exact trivial | exact .map (calls_closed ..) | split
theorem calls_private (ν : (z : Z) → PMF (V z)) {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (h : c.Calls (Sum.elim o fun _ => false) n) :
    (aside ν c).Calls o n := by
  have := Prog.Calls.serve (o' := o) (k := 1) (h := keeps ν) (fun x T => by
    cases x with
    | inl x => simpa [keeps] using (Prog.Calls.call x).map
    | inr x => simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) h fun _ => none
  exact .map (by simpa using this)
end General

/-- Calls of the oracle below if `k` is false, and moves below if it is true. -/
def mark (k : Bool) : (Keyed.In p π.bare ⊕ Keyed.Move p π.bare) ⊕ In p π → Bool :=
  Sum.elim (if k then Sum.isRight else Sum.isLeft) fun _ => false
/-- From each state the code makes at most `a` calls of the oracle below and `b` moves. -/
structure Cost (c : Ex p π α) (a b : ℕ) : Prop where
  out : ∀ s, (c s).Calls (mark false) a ∧ (c s).Calls (mark true) b
def asksFirst : Service p.N π ⊕ In p π → Bool | .inr (.hash (.first ..)) => true | _ => false
def asksRoute : Service p.N π ⊕ In p π → Bool | .inr (.hash _) | .inr (.nonce ..) | .inl _ => false | _ => true
theorem routed_calls (c : Core p π) (x : In p π) :
    (routed c x).Calls (mark false) (asksRoute (.inr x)).toNat ∧ (routed c x).Calls (mark true) 0 := by
  unfold routed
  split
  · rename_i y hy
    refine ⟨.map ((Prog.Calls.call_one _).mono ?_), .map (.call_zero rfl _)⟩
    cases x <;> first | exact le_rfl | simp [Core.route] at hy
  · exact ⟨.call_zero rfl _, .call_zero rfl _⟩
theorem expand_calls (x : In p π) :
    (expand x).Calls (fun y => asksRoute (.inr y.1)) (p.N * (asksFirst (.inr x)).toNat + (asksRoute (.inr x)).toNat) := by
  unfold expand
  split
  · rename_i h _
    exact .bind_le (.each (a := 1) fun i => by cases h i; exacts [trivial, calls_after (.call_zero rfl _) fun _ => .call_one _])
      (fun _ => .call_zero rfl 0) (by simp [asksFirst])
  · exact (Prog.Calls.call _).mono (Nat.le_add_left _ _)
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem note_calls (x : In p π) (c : Core p π) :
    (note mat Γ H E routed x c).Calls (mark false) (p.N * (asksFirst (.inr x)).toNat + (asksRoute (.inr x)).toNat) ∧
    (note mat Γ H E routed x c).Calls (mark true) 0 :=
  ⟨(Prog.Calls.serve (k := 1) (fun y c => .map ((routed_calls c y.1).1.mono (by omega))) (expand_calls x) c).mono (by omega),
    (Prog.Calls.serve (k := 0) (fun y c => .map ((routed_calls c y.1).2.mono (by omega))) (expand_calls x) c).mono (by omega)⟩
/-- The code hashes at most `a` first views, and makes at most `b` calls that have a route. -/
def Routes (c : Code p π α) (a b : ℕ) : Prop := c.Calls asksFirst a ∧ c.Calls asksRoute b
namespace Routes
variable (enc : Use × Digest → Bytes)
theorem pure (a : α) : Routes (Pure.pure a : Code p π α) 0 0 := ⟨trivial, trivial⟩
theorem bind {c : Code p π α} {f : α → Code p π β} {b} (h : Routes c 0 0) (hf : ∀ x, Routes (f x) 0 b) : Routes (c >>= f) 0 b :=
  ⟨h.1.bind fun x => (hf x).1, calls_after h.2 fun x => (hf x).2⟩
theorem map {c : Code p π α} {f : α → β} (h : Routes c 0 0) : Routes (f <$> c) 0 0 := ⟨h.1.map, h.2.map⟩
theorem each {n b} {f : Fin n → Code p π α} (h : ∀ i, Routes (f i) 0 b) : Routes (Common.each n f) 0 (n * b) :=
  ⟨Prog.Calls.each fun i => (h i).1, Prog.Calls.each fun i => (h i).2⟩
theorem mapM {γ : Type} {f : γ → Code p π α} (h : ∀ i, Routes (f i) 0 0) (l : List γ) : Routes (l.mapM f) 0 0 := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem elim {γ : Type} (x : Option γ) {v : α} {f : γ → Code p π α} {b} (hf : ∀ a, Routes (f a) 0 b) : Routes (x.elim (Pure.pure v) f) 0 b := by
  cases x; exacts [⟨trivial, trivial⟩, hf _]
theorem use (x : Service p.N π) : Routes (use x) 0 0 := ⟨.call_zero rfl _, .call_zero rfl _⟩
theorem hash (x : Node p π) (h : asksFirst (.inr (.hash x)) = false := by rfl) : Routes (hash x) 0 0 := ⟨.call_zero h _, .call_zero rfl _⟩
theorem checked (i u d s) : Routes (checked (p := p) (π := π) enc i u d s) 0 0 := elim _ fun _ => use _
theorem signedBy (i u s) (x : Node p π) (h : asksFirst (.inr (.hash x)) = false := by rfl) : Routes (signedBy enc i u x s) 0 0 :=
  (hash x h).bind fun _ => checked ..
theorem signOn (i u) (x : Node p π) (h : asksFirst (.inr (.hash x)) = false := by rfl) : Routes (signOn enc i u x) 0 0 :=
  (hash x h).bind fun _ => use _
theorem gamma (sid i d) : Routes (gamma (p := p) (π := π) sid i d) 0 1 := (hash _).bind fun _ => ⟨.call_zero rfl _, .call_one _⟩
theorem proofs (y) (τ : Proofs p π) : Routes (proofs enc y τ) 0 0 := each (b := 0) fun i => by
  split; exacts [pure _, map (checked ..), pure _]
theorem signed (sid h) (s : Sigs p π) : Routes (signed enc sid h s) 0 0 := map (each (b := 0) fun _ => elim _ fun _ => signedBy ..)
theorem vetted (c : Record p π) (task M a o) : Routes (vetted enc c task M a o) 0 0 :=
  bind (each (b := 0) fun _ => elim _ fun _ => signedBy ..) fun _ =>
    bind (each (b := 0) fun _ => each (b := 0) fun _ => elim _ fun _ => map (signedBy ..)) fun _ => pure _
theorem opened (j r) (b : Batch p π) (D h w) : Routes (opened j r b D h w) 0 p.N :=
  bind (each (b := 0) fun _ => hash _) fun _ =>
    have := each (b := 1) fun i => elim (h i) (v := 0) fun k => gamma (π := π) b.sid i k.digests
    ⟨calls_before this.1 fun _ => trivial, calls_before (this.2.mono (by omega)) fun _ => trivial⟩
theorem vouching (l sid V) : Routes (vouching (p := p) (π := π) l sid V) 0 0 := hash _
theorem sharing (l k sid V v) : Routes (sharing (p := p) (π := π) l k sid V v) 0 0 := (hash _).bind fun _ => hash _
theorem allowed (a k m) (σ : Option (Sigs p π)) : Routes (allowed enc a k m σ) 0 0 := by
  cases σ; exacts [map (hash _), (hash _).bind fun _ => map (each (b := 0) fun _ => checked ..)]
theorem naming (c : Record p π) (job k) : Routes (naming c job k) 0 0 := by
  cases job; exacts [map (hash _), (hash _).bind fun _ => map (hash _)]
theorem linksSigned (c : Record p π) : Routes (linksSigned enc c) 0 0 := each (b := 0) fun _ => signedBy ..
end Routes
namespace Cost
theorem mono {c : Ex p π α} {a b a' b' : ℕ} (h : Cost c a b) (l : a ≤ a' := by omega) (l' : b ≤ b' := by omega) : Cost c a' b' :=
  ⟨fun s => ⟨(h.out s).1.mono l, (h.out s).2.mono l'⟩⟩
theorem pure (x : α) (a b) : Cost (Pure.pure x : Ex p π α) a b := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem bind {c : Ex p π α} {f : α → Ex p π β} {a b a' b' : ℕ} (h : Cost c a b) (hf : ∀ x, Cost (f x) a' b') :
    Cost (c >>= f) (a + a') (b + b') :=
  ⟨fun s => ⟨(h.out s).1.bind fun r => ((hf r.1).out r.2).1, (h.out s).2.bind fun r => ((hf r.1).out r.2).2⟩⟩
theorem bind0 {c : Ex p π α} {f : α → Ex p π β} {a b : ℕ} (h : Cost c 0 0) (hf : ∀ x, Cost (f x) a b) : Cost (c >>= f) a b :=
  (h.bind hf).mono
theorem move (mv : Keyed.Move p π.bare) : Cost (move mv) 0 1 :=
  ⟨fun _ => ⟨calls_before (.call_zero rfl _) fun _ => trivial, calls_before (.call_one _) fun _ => trivial⟩⟩
theorem bindM {mv : Keyed.Move p π.bare} {f : _ → Ex p π β} {a b : ℕ} (hf : ∀ x, Cost (f x) a b) : Cost (Typed.move mv >>= f) a (b + 1) :=
  ((move mv).bind hf).mono
theorem map {c : Ex p π α} {f : α → β} {a b : ℕ} (h : Cost c a b) : Cost (f <$> c) a b := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _ 0 0
theorem each {n} {f : Fin n → Ex p π α} (h : ∀ i, Cost (f i) 0 1) : Cost (Common.each n f) 0 n := by
  induction n with
  | zero => exact pure ..
  | succ n ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _ 0 0).mono
theorem get : Cost (MonadState.get : Ex p π _) 0 0 := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem modify (f) (a b) : Cost (_root_.modify f : Ex p π _) a b := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem setFace (n) (x : Face p π) : Cost (setFace n x) 0 0 := modify _ _ _
variable (z : Seeds p.N π)
theorem own {c : Code p π α} {a b} (h : Routes c a b) : Cost (own z mat Γ H E c) (p.N * a + b) 0 := ⟨fun s => by
  constructor
  · refine Prog.Calls.mono (a := ∑ k : Bool, (if k then p.N else 1) * if k then a else b) ?_ (by simp)
    refine Prog.Calls.serve_sum (univ : Finset Bool) (fun b => if b then asksFirst else asksRoute) (fun b => if b then p.N else 1) (fun x s => ?_)
      (m := fun k => if k then a else b) (fun k _ => by cases k; exacts [h.2, h.1]) s
    cases x with
    | inl x => cases x <;> first | exact trivial | exact .map (calls_service ..)
    | inr x => exact .map ((note_calls x _).1.mono (by simp))
  · exact Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x s => by
      cases x with
      | inl x => cases x <;> first | exact trivial | exact .map (calls_service ..)
      | inr x => exact .map ((note_calls x _).2.mono (by simp))) (.none _ _) s⟩
theorem free {c : Code p π α} (h : Routes c 0 0) : Cost (Typed.own z mat Γ H E c) 0 0 := (own z h).mono
theorem follow (n x sid old) : Cost (follow z mat Γ H E n x sid old) 0 1 := by
  unfold Typed.follow
  refine bindM fun _ => ?_
  repeat' first
    | with_reducible first | exact pure .. | exact setFace .. | exact modify .. | apply bind0 | intro _
    | exact free z (.hash _)
    | exact free z (.bind (.hash _) fun _ => .hash _)
    | split
theorem act (enc c n x b old mv) : Cost (act z enc mat Γ H E c n x b old mv) (2 * p.N) 2 := by
  have fo {α : Type} (x) (v : α) : Cost (Typed.follow z mat Γ H E n x b.sid old >>= fun _ => Pure.pure v) (2 * p.N) 1 :=
    ((follow z n x b.sid old).bind fun _ => pure _ 0 0).mono
  have mo := fun mv : Keyed.Move p π.bare => (map (f := plain) (move (π := π) mv)).mono (a' := 2 * p.N) (b' := 2)
  cases mv <;> simp only [Typed.act]
  case answer =>
    split
    · exact pure ..
    · exact bind0 (free z (.signedBy ..)) fun _ => by split; exacts [mo _, pure ..]
  case attest =>
    refine bind0 get fun _ => ?_
    split
    · exact bindM fun _ => by split; exacts [map ((free z (.use (.sign ..))).mono), pure ..]
    · exact pure ..
  case vote => exact bind0 (free z (.hash _)) fun _ => mo _
  case disclose => exact bind0 (free z (.hash _)) fun _ => bind0 (free z (.proofs ..)) fun _ => mo _
  case test =>
    split
    · exact pure ..
    refine bind0 (free z (.signed ..)) fun _ => ?_
    split
    · exact pure ..
    refine ((own z (.opened ..)).bind (a' := p.N) (b' := 2) fun _ => ?_).mono
    split
    · exact bindM fun _ => pure ..
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => bind0 (free z (.each (b := 0) fun _ => by split; exacts [.signOn .., .pure _])) fun _ => bindM fun _ => ?_
    split
    · refine bind0 (free z (by cases x.job; exacts [.pure _, .map (.hash _)])) fun _ => ?_
      exact ((own z (a := 1) (b := 0) ⟨.call_one _, .call_zero rfl _⟩).bind fun _ => bind0 (setFace ..) fun _ => pure _ 0 0).mono
    · exact pure ..
  all_goals
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    first
      | exact pure .. | exact bindM fun _ => fo _ _
      | exact bind0 (free z (.mapM (fun _ => .elim _ fun _ => .hash _) _)) fun _ => mo _
      | exact bind0 (free z (.vouching ..)) fun _ => mo _
      | exact bind0 (free z (.allowed ..)) fun _ => by split; exacts [bindM fun _ => fo _ _, pure ..]
      | exact bindM fun _ => bind0 (free z (.sharing ..)) fun _ => fo _ _
      | exact bind0 (free z (.vouching ..)) fun _ => bind0 (free z (.proofs ..)) fun _ => bindM fun _ => fo _ _
      | exact bind0 (free z (.each (b := 0) fun _ => .sharing ..)) fun _ => bind0 (free z (.proofs ..)) fun _ => bindM fun _ => fo _ _
theorem mimic (enc mv) : Cost (mimic z enc mat Γ H E mv) (2 * p.N + 1) (p.N + 3) := by
  unfold Typed.mimic
  refine bind0 get fun s => ?_
  dsimp only
  split
  · split
    exacts [pure .., bind0 (free z (.signOn ..)) fun _ => bind0 (modify ..) fun _ => pure ..]
  · split
    · exact pure ..
    · exact ((each fun _ => bind0 (free z (.use _)) fun _ => move _).bind fun _ => bind0 (modify ..) fun _ => pure _ 0 0).mono
  · exact map (free z (.use _)).mono
  · generalize Option.map _ _ = o
    cases o
    exacts [pure .., map (free z (.bind (.hash _) fun _ => .signOn ..)).mono]
  · refine bind0 (free z (.linksSigned ..)) fun _ => ?_
    split
    swap
    · exact pure ..
    split
    · exact pure ..
    refine bind0 (free z (.naming ..)) fun _ => bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => ?_
    split
    · exact bind0 (free z ⟨.call_zero rfl _, .call_zero rfl _⟩) fun _ => bind0 (free z (.signOn ..)) fun _ => bind0 (modify ..) fun _ => pure ..
    · exact pure ..
  · exact bindM fun _ => pure ..
  · split
    exacts [bind0 (free z (.hash _)) fun _ => bind0 (setFace ..) fun _ => pure .., pure ..]
  · refine bind0 (free z (.vetted ..)) fun _ => ?_
    split
    · exact pure ..
    refine bind0 (free z (.hash _)) fun _ => bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => ?_
    split
    · exact bind0 (free z (.mapM (fun _ => .hash _) _)) fun _ => ((own z (.gamma ..)).bind fun _ =>
        bind0 (free z (.signOn ..)) fun _ => bind0 (setFace ..) fun _ => pure _ 0 0).mono
    · exact pure ..
  · generalize Face.batch _ = o
    cases o
    · exact pure ..
    · exact (bindM fun _ => act ..).mono
  · exact pure ..
theorem respond (enc) (x) :
    Cost (respond z enc mat Γ H E x) (if x.isLeft then p.N + 1 else 2 * p.N + 1) (if x.isLeft then 0 else p.N + 3) := by
  rcases x with x | mv
  · have : Cost (Typed.own z mat Γ H E (ask x)) (p.N + 1) 0 := (own z (a := 1) (b := 1) ⟨.call_one _, .call_one _⟩).mono
    cases x <;> first | exact this | exact pure ..
  · exact mimic z enc mv
end Cost
theorem counts : Counts := fun p π _ enc mat Γ H E 𝒜 Q a c keys => by
  have right (k) : (𝒜 k).Calls (!Sum.isLeft ·) a := (c k).2.of_le fun x => by cases x <;> simp
  constructor
  · refine calls_after (calls_closed ..) fun z => calls_private _ (calls_before ?_ fun _ => trivial)
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := mark false) (fun x s => ((Cost.respond _ enc x).out s).1) (c _).1 (right _) _).mono
      (by nlinarith)
  · refine calls_after (calls_closed ..) fun z => calls_private _ (calls_before ?_ fun _ => trivial)
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := mark true) (fun x s => ((Cost.respond _ enc x).out s).2) (c _).1 (right _) _).mono
      (by omega)
end Gyre.Keyed.Typed
