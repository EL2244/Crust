import Gyre.Records.Proof.TypedDefs
import Common.Tools.Calls
/-! # The extractor's calls of the game below -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK] {α β : Type}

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
  case decaps => exact .map (by cases uniformKey .. <;> trivial)
  all_goals repeat' first | exact trivial | exact .map (calls_closed ..) | split
theorem calls_private (ν : (z : Z) → PMF (V z)) {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (h : c.Calls (Sum.elim o fun _ => false) n) :
    (aside ν c).Calls o n := by
  have := Prog.Calls.serve (o' := o) (k := 1) (h := keeps ν) (fun x T => by
    cases x with
    | inl x => simpa [keeps] using (Prog.Calls.call x).map
    | inr x => simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) h fun _ => none
  exact .map (by simpa using this)
theorem calls_sum {n : ℕ} {f : Fin n → Prog Q R α} {w : Fin n → ℕ} (h : ∀ i, (f i).Calls o (w i)) : (each n f).Calls o (∑ i, w i) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ, Fin.sum_univ_succ]; exact (h 0).bind fun _ => calls_before (ih fun i => h i.succ) fun _ => trivial
theorem calls_mapM {γ : Type} {f : γ → Prog Q R α} {a : ℕ} (h : ∀ i, (f i).Calls o a) (l : List γ) : (l.mapM f).Calls o (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact (h x).bind fun _ => calls_before ih fun _ => trivial
end General

/-- Calls of the oracle below if `k` is false, and moves below if it is true. -/
def tally (k : Bool) : (Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π → Bool :=
  Sum.elim (if k then Sum.isRight else Sum.isLeft) fun _ => false
/-- From each state the code makes at most `a` calls of the oracle below and `b` moves. -/
structure Cost (c : Ex p π α) (a b : ℕ) : Prop where
  out : ∀ s, (c s).Calls (tally false) a ∧ (c s).Calls (tally true) b
def asksFirst : Service p.N π ⊕ In p π → Bool | .inr (.hash (.first ..)) => true | _ => false
def asksRoute : Service p.N π ⊕ In p π → Bool | .inr (.hash _) | .inr (.nonce ..) | .inl _ => false | _ => true
theorem routed_calls (c : Core p π) (x : In p π) :
    (routed c x).Calls (tally false) (asksRoute (.inr x)).toNat ∧ (routed c x).Calls (tally true) 0 := by
  unfold routed
  split
  · rename_i y hy
    refine ⟨.map ((Prog.Calls.call_one _).mono ?_), .map (.call_zero rfl _)⟩
    cases x <;> first | exact le_rfl | simp [Core.route] at hy
  · exact ⟨.call_zero rfl _, .call_zero rfl _⟩
theorem expand_calls (c : Core p π) (x : In p π) :
    (expand c x).Calls (fun y => asksRoute (.inr y.1)) (p.T * (asksFirst (.inr x)).toNat + (asksRoute (.inr x)).toNat) := by
  unfold expand
  split
  · refine .bind_le (b := 0) (calls_mapM (a := 1) (fun _ => ?_) _) (fun _ => .call_zero rfl 0) (by simp [asksFirst])
    exact calls_after (.call_zero rfl _) fun _ => .call_one _
  · exact (Prog.Calls.call _).mono (Nat.le_add_left _ _)
variable {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem note_calls (x : In p π) (c : Core p π) :
    (note pub mat Γ H E routed x c).Calls (tally false) (p.T * (asksFirst (.inr x)).toNat + (asksRoute (.inr x)).toNat) ∧
    (note pub mat Γ H E routed x c).Calls (tally true) 0 :=
  ⟨(Prog.Calls.serve (k := 1) (fun y c => .map ((routed_calls c y.1).1.mono (by omega))) (expand_calls c x) c).mono (by omega),
    (Prog.Calls.serve (k := 0) (fun y c => .map ((routed_calls c y.1).2.mono (by omega))) (expand_calls c x) c).mono (by omega)⟩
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
theorem checked (c : Record p π) (i u d s) : Routes (checked enc c i u d s) 0 0 := elim _ fun _ => by
  split; exacts [pure _, use _]
theorem signedBy (c i u s) (x : Node p π) (h : asksFirst (.inr (.hash x)) = false := by rfl) : Routes (signedBy enc c i u x s) 0 0 :=
  (hash x h).bind fun _ => checked ..
theorem signOn (i u) (x : Node p π) (h : asksFirst (.inr (.hash x)) = false := by rfl) : Routes (signOn enc i u x) 0 0 :=
  (hash x h).bind fun _ => use _
theorem gamma (sid i d) : Routes (gamma (p := p) (π := π) sid i d) 0 1 := (hash _).bind fun _ => ⟨.call_zero rfl _, .call_one _⟩
theorem proofs (c y) (τ : Proofs p π) : Routes (proofs enc c y τ) 0 0 := each (b := 0) fun i => by
  split; exacts [pure _, map (checked ..), pure _]
theorem signed (c sid h) (s : Sigs p π) : Routes (signed enc c sid h s) 0 0 := map (each (b := 0) fun _ => elim _ fun _ => signedBy ..)
theorem vetted (c : Record p π) (task M a o) : Routes (vetted enc c task M a o) 0 0 :=
  bind (each (b := 0) fun _ => elim _ fun _ => signedBy ..) fun _ =>
    bind (each (b := 0) fun _ => each (b := 0) fun _ => elim _ fun _ => map (signedBy ..)) fun _ => pure _
theorem opened (c j r) (b : Batch p π) (D h w) : Routes (opened c j r b D h w) 0 p.T :=
  bind (each (b := 0) fun _ => hash _) fun _ => by
    have one (i : Party p) := elim (h i) (v := 0) fun k => gamma (p := p) (π := π) b.sid (num c i) k.digests
    refine ⟨calls_before (.each (a := 0) fun i => .ite (one i).1 trivial) fun _ => trivial, calls_before
      ((calls_sum (w := fun i => if c.Ok ∧ i ∈ c.members then 1 else 0) fun i => ?_).mono ?_) fun _ => trivial⟩
    · split; exacts [(one i).2, trivial]
    · by_cases ok : c.Ok
      · simpa [ok] using ok.1
      · simp [ok]
theorem vouching (l sid V) : Routes (vouching (p := p) (π := π) l sid V) 0 0 := hash _
theorem sharing (l k sid V v) : Routes (sharing (p := p) (π := π) l k sid V v) 0 0 := (hash _).bind fun _ => hash _
theorem allowed (c a k m) (σ : Option (Sigs p π)) : Routes (allowed enc c a k m σ) 0 0 := by
  cases σ; exacts [map (hash _), (hash _).bind fun _ => map (each (b := 0) fun _ => checked ..)]
theorem named (c : Record p π) : Routes (named c) 0 0 := (hash _).bind fun _ => map (hash _)
theorem sound (u) (c : Record p π) (links) : Routes (sound enc u c links) 0 0 :=
  map (each (b := 0) fun _ => by split; exacts [signedBy .., pure _])
theorem purposeOf (label origin) (old : Option (Digest × List π.kem.EK)) (f T ids) :
    Routes (purposeOf (p := p) label origin old f T ids) 0 0 :=
  (elim _ fun _ => hash _).bind fun _ => hash _
theorem signGifts (i) (d : Duty p π) (sid V parcels) : Routes (signGifts enc i d sid V parcels) 0 0 :=
  (mapM (fun _ => elim _ fun _ => hash _) _).bind fun _ => (signOn ..).bind fun _ => pure _
theorem receipt (k : Held p π) : Routes (receipt enc k) 0 0 := map (signOn ..)
theorem enlist (σ : Drawn p π) (disk i job c links) : Routes (enlist enc σ disk i job c links) 0 0 := by
  have held (k : Option (Held p π)) (next : Option Digest) : Routes (p := p) (π := π) (k.elim (Pure.pure none) fun k => do
      let d ← Typed.hash (.key k.rho k.t)
      let task ← Typed.hash (.task job k.committee (some d) next)
      Pure.pure (some (⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩ : Duty p π))) 0 0 :=
    elim _ fun _ => (hash _).bind fun _ => (hash _).bind fun _ => pure _
  unfold Typed.enlist
  cases job <;> dsimp only
  · exact (named c).bind fun _ => (sound ..).bind fun _ => by
      split; exacts [(map (hash _)).bind fun _ => pure _, (pure _).bind fun _ => pure _]
  · exact (held ..).bind fun _ => pure _
  · exact (named c).bind fun _ => (sound ..).bind fun _ => by
      split; exacts [(held ..).bind fun _ => pure _, (pure _).bind fun _ => pure _]
theorem welcome (σ : Drawn p π) (disk j who key c links sid V gifts n) : Routes (welcome enc σ disk j who key c links sid V gifts n) 0 0 := by
  unfold Typed.welcome
  refine (named _).bind fun _ => (named _).bind fun _ => ?_
  dsimp only
  split
  swap
  · exact pure _
  refine (sound ..).bind fun _ => ?_
  split
  · exact pure _
  exact (hash _).bind fun _ => (hash _).bind fun _ =>
    (each (b := 0) fun _ => elim _ fun _ => (hash _).bind fun _ => (signedBy ..).bind fun _ => pure _).bind fun _ => (hash _).bind fun _ => pure _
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
theorem move (mv : Records.Move p π.bare) : Cost (move mv) 0 1 :=
  ⟨fun _ => ⟨calls_before (.call_zero rfl _) fun _ => trivial, calls_before (.call_one _) fun _ => trivial⟩⟩
theorem bindM {mv : Records.Move p π.bare} {f : _ → Ex p π β} {a b : ℕ} (hf : ∀ x, Cost (f x) a b) : Cost (Typed.move mv >>= f) a (b + 1) :=
  ((move mv).bind hf).mono
theorem map {c : Ex p π α} {f : α → β} {a b : ℕ} (h : Cost c a b) : Cost (f <$> c) a b := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _ 0 0
theorem ite {A : Prop} [Decidable A] {c c' : Ex p π α} {a b : ℕ} (h : Cost c a b) (h' : Cost c' a b) : Cost (if A then c else c') a b := by
  split; exacts [h, h']
theorem get : Cost (MonadState.get : Ex p π _) 0 0 := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem modify (f) (a b) : Cost (_root_.modify f : Ex p π _) a b := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem setFace (n) (x : Face p π) : Cost (setFace n x) 0 0 := modify _ _ _
variable (z : Seeds p.N π)
theorem own {c : Code p π α} {a b} (h : Routes c a b) : Cost (own z mat Γ H E c) (p.T * a + b) 0 := ⟨fun s => by
  constructor
  · refine Prog.Calls.mono (a := ∑ k : Bool, (if k then p.T else 1) * if k then a else b) ?_ (by simp)
    refine Prog.Calls.serve_sum (univ : Finset Bool) (fun b => if b then asksFirst else asksRoute) (fun b => if b then p.T else 1) (fun x s => ?_)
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
theorem act (enc n x b old mv) : Cost (act z enc mat Γ H E n x b old mv) (2 * p.T) 2 := by
  have fo {α : Type} (x) (v : α) : Cost (Typed.follow z mat Γ H E n x b.sid old >>= fun _ => Pure.pure v) (2 * p.T) 1 :=
    ((follow z n x b.sid old).bind fun _ => pure _ 0 0).mono
  have mo := fun mv : Records.Move p π.bare => (map (f := plain) (move (π := π) mv)).mono (a' := 2 * p.T) (b' := 2)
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
    refine ((own z (.opened ..)).bind (a' := p.T) (b' := 2) fun _ => ?_).mono
    split
    · exact bindM fun _ => pure ..
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => bind0 (free z (.each (b := 0) fun _ => by split; exacts [.signOn .., .pure _])) fun _ => bindM fun _ => ?_
    split
    · refine bind0 (free z (by cases x.duty.job; exacts [.pure _, .map (.hash _), .map (.hash _)])) fun _ => ?_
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
      | exact bindM fun _ => bind0 (free z (.sharing ..)) fun _ => Cost.mono ((follow z n x b.sid old).bind (a' := 0) (b' := 0)
          fun _ => ite (free z (.signGifts ..)) (pure ..))
      | exact bind0 (free z (.vouching ..)) fun _ => bind0 (free z (.proofs ..)) fun _ => bindM fun _ => fo _ _
      | exact bind0 (free z (.each (b := 0) fun _ => .sharing ..)) fun _ => bind0 (free z (.proofs ..)) fun _ => bindM fun _ => fo _ _
theorem mimic (enc mv) : Cost (mimic z enc mat Γ H E mv) (2 * p.T + 1) 3 := by
  unfold Typed.mimic
  refine bind0 get fun s => ?_
  dsimp only
  split
  · refine bind0 (free z (.purposeOf ..)) fun _ => ?_
    split
    · exact pure ..
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => ?_
    split
    · exact bind0 (free z (.signOn ..)) fun _ => bind0 (modify ..) fun _ => pure ..
    · exact pure ..
  · exact map (free z (.use _)).mono
  · split
    exacts [pure .., map (free z (.bind (.hash _) fun _ => .signOn ..)).mono]
  · refine bind0 (free z (.enlist ..)) fun _ => ?_
    split
    swap
    · exact pure ..
    split
    · exact pure ..
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => ?_
    split
    · exact bind0 (free z ⟨.call_zero rfl _, .call_zero rfl _⟩) fun _ => bind0 (free z (.signOn ..)) fun _ => bind0 (modify ..) fun _ => pure ..
    · exact pure ..
  · refine bind0 (free z (.welcome ..)) fun _ => ?_
    split
    swap
    · exact pure ..
    refine bind0 get fun _ => ?_
    split
    swap
    · exact pure ..
    refine bindM fun _ => ?_
    split
    · exact bind0 (modify ..) fun _ => (free z (.receipt ..)).mono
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
    Cost (respond z enc mat Γ H E x) (if x.isLeft then p.T + 1 else 2 * p.T + 1) (if x.isLeft then 0 else 3) := by
  rcases x with x | mv
  · have : Cost (Typed.own z mat Γ H E (ask x)) (p.T + 1) 0 := (own z (a := 1) (b := 1) ⟨.call_one _, .call_one _⟩).mono
    cases x <;> first | exact this | exact pure ..
  · exact mimic z enc mv
end Cost
theorem counts : Counts := fun p π _ _ enc mat Γ H E 𝒜 Q a c keys => by
  have right (k) : (𝒜 k).Calls (!Sum.isLeft ·) a := (c k).2.of_le fun x => by cases x <;> simp
  constructor
  · refine calls_after (calls_closed ..) fun z => calls_after (calls_mapM (a := 0) (fun _ => ?_) _) fun _ =>
      calls_private _ (calls_before ?_ fun _ => trivial)
    · exact .call_zero rfl _
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := tally false) (fun x s => ((Cost.respond _ enc x).out s).1) (c _).1 (right _) _).mono
      (by nlinarith)
  · have few : p.C.toList.length * 1 ≤ p.N := by simpa using card_le_univ p.C
    refine calls_after (calls_closed ..) fun z => .bind ?_ fun _ => calls_private _ (calls_before ?_ fun _ => trivial)
    · exact (calls_mapM (a := 1) (fun _ => by exact .call_one _) _).mono few
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := tally true) (fun x s => ((Cost.respond _ enc x).out s).2) (c _).1 (right _) _).mono
      (by omega)
end Gyre.Records.Typed
