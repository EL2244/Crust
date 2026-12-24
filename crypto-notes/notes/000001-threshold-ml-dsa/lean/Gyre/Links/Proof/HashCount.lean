import Gyre.Links.Proof.HashDefs
import Gyre.Links.Proof.Count
/-! # The extractor's calls of the game below -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] {α β : Type}

/-- Calls of the oracle below if `k` is false, and moves below if it is true. -/
def mark (k : Bool) : (Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π → Bool :=
  Sum.elim (if k then Sum.isRight else Sum.isLeft) fun _ => false
/-- From each state the code makes at most `a` calls of the oracle below and `b` moves. -/
structure Cost (c : Ex p π α) (a b : ℕ) : Prop where
  out : ∀ s, (c s).Calls (mark false) a ∧ (c s).Calls (mark true) b
def isFirst : Service p.N π ⊕ In p π → Bool | .inr (.hash (.first ..)) => true | _ => false
def isKeyed : Service p.N π ⊕ In p π → Bool | .inr (.hash _) | .inr (.nonce ..) | .inl _ => false | _ => true
theorem routed_calls (c : Core p π) (x : In p π) :
    (routed c x).Calls (mark false) (isKeyed (.inr x)).toNat ∧ (routed c x).Calls (mark true) 0 := by
  unfold routed
  split
  · rename_i y hy
    refine ⟨.map ((Prog.Calls.call_one _).mono ?_), .map (.call_zero rfl _)⟩
    cases x <;> first | exact le_rfl | simp [Core.route] at hy
  · exact ⟨.call_zero rfl _, .call_zero rfl _⟩
theorem note_calls (x : In p π) (c : Core p π) :
    (note routed x c).Calls (mark false) (p.N * (isFirst (.inr x)).toNat + (isKeyed (.inr x)).toNat) ∧
    (note routed x c).Calls (mark true) 0 := by
  have last (k) (n) (h : (routed (c.before x) x).Calls (mark k) n) (γ) : (do
      let v ← routed (c.before x) x
      pure (v, c.after x γ v) : Prog _ (Below p π) _).Calls (mark k) n := calls_bindL h fun _ => trivial
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _
  case hash =>
    rcases x with _ | _ | ⟨sid, D, h⟩ | _ | _ | _
    case first =>
      refine ⟨.bind_le (.each (a := 1) fun i => ?_) (fun γ => last _ _ (routed_calls ..).1 γ) (by simp [isFirst]),
        .bind_le (.each (a := 0) fun i => ?_) (fun γ => last _ _ (routed_calls ..).2 γ) (by simp)⟩
      all_goals cases h i
      exacts [trivial, (routed_calls ..).1, trivial, (routed_calls ..).2]
    all_goals exact ⟨(last _ _ (routed_calls ..).1 0).mono (by omega), last _ _ (routed_calls ..).2 0⟩
  all_goals exact ⟨(last _ _ (routed_calls ..).1 0).mono (by omega), last _ _ (routed_calls ..).2 0⟩
/-- The code hashes at most `a` first transcripts, and makes at most `b` calls that have a route. -/
def Asks (c : Code p π α) (a b : ℕ) : Prop := c.Calls isFirst a ∧ c.Calls isKeyed b
namespace Asks
theorem pure (a : α) : Asks (Pure.pure a : Code p π α) 0 0 := ⟨trivial, trivial⟩
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Asks c 0 0) (hf : ∀ x, Asks (f x) 0 0) : Asks (c >>= f) 0 0 :=
  ⟨h.1.bind fun x => (hf x).1, h.2.bind fun x => (hf x).2⟩
theorem map {c : Code p π α} {f : α → β} (h : Asks c 0 0) : Asks (f <$> c) 0 0 := ⟨h.1.map, h.2.map⟩
theorem each {n} {f : Fin n → Code p π α} (h : ∀ i, Asks (f i) 0 0) : Asks (Common.each n f) 0 0 :=
  ⟨(Prog.Calls.each fun i => (h i).1).mono (by simp), (Prog.Calls.each fun i => (h i).2).mono (by simp)⟩
theorem elim {γ : Type} (x : Option γ) {c : Code p π α} {f} (h : Asks c 0 0) (hf : ∀ a, Asks (f a) 0 0) : Asks (x.elim c f) 0 0 := by
  cases x; exacts [h, hf _]
theorem use (x : Service p.N π) : Asks (use x) 0 0 := ⟨.call_zero rfl _, .call_zero rfl _⟩
theorem signedBy (enc : Text p π → Bytes) (i m s) : Asks (signedBy enc i m s) 0 0 := by cases s; exacts [pure _, use _]
theorem hash (x : Node p π) (h : isFirst (.inr (.hash x)) = false := by rfl) : Asks (hash x) 0 0 := ⟨.call_zero h _, .call_zero rfl _⟩
theorem parcels (w : Wires p π.bare) : Asks (Common.each p.N fun l => (w l).elim (Pure.pure none) fun a => some <$> Hashed.hash (.parcel a)) 0 0 :=
  each fun _ => elim _ (pure _) fun _ => map (hash _)
theorem proofs (enc : Text p π → Bytes) (sid y τ) : Asks (proofs enc sid y τ) 0 0 := each fun i => by
  split; exacts [pure _, map (signedBy ..), pure _]
theorem signed (enc : Text p π → Bytes) (sid h s) : Asks (signed enc sid h s) 0 0 := map (each fun _ => elim _ (pure _) fun _ => signedBy ..)
theorem vetted (enc : Text p π → Bytes) (job M a o) : Asks (vetted enc job M a o) 0 0 :=
  bind (each fun _ => elim _ (pure _) fun _ => signedBy ..) fun _ =>
    bind (each fun _ => each fun _ => elim _ (pure _) fun _ => map (signedBy ..)) fun _ => pure _
theorem opened (j sid) (M : Hellos p π) (D h w) : Asks (opened j sid M D h w) 0 p.N := by
  refine ⟨calls_bind0 (parcels w).1 fun _ => calls_bind0 ((Prog.Calls.each (a := 0) fun i => ?_).mono (by simp)) fun _ => trivial,
    calls_bind0 (parcels w).2 fun _ => calls_bindL ((Prog.Calls.each (a := 1) fun i => ?_).mono (by simp)) fun _ => trivial⟩
  all_goals cases h i
  exacts [trivial, .call_zero rfl _, trivial, .call_one _]
end Asks
namespace Cost
theorem mono {c : Ex p π α} {a b a' b' : ℕ} (h : Cost c a b) (l : a ≤ a' := by omega) (l' : b ≤ b' := by omega) : Cost c a' b' :=
  ⟨fun s => ⟨(h.out s).1.mono l, (h.out s).2.mono l'⟩⟩
theorem pure (x : α) (a b) : Cost (Pure.pure x : Ex p π α) a b := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem bind {c : Ex p π α} {f : α → Ex p π β} {a b a' b' : ℕ} (h : Cost c a b) (hf : ∀ x, Cost (f x) a' b') :
    Cost (c >>= f) (a + a') (b + b') :=
  ⟨fun s => ⟨(h.out s).1.bind fun r => ((hf r.1).out r.2).1, (h.out s).2.bind fun r => ((hf r.1).out r.2).2⟩⟩
theorem bind0 {c : Ex p π α} {f : α → Ex p π β} {a b : ℕ} (h : Cost c 0 0) (hf : ∀ x, Cost (f x) a b) : Cost (c >>= f) a b :=
  (h.bind hf).mono
theorem move (mv : Links.Move p π.bare) : Cost (move mv) 0 1 :=
  ⟨fun _ => ⟨calls_bindL (.call_zero rfl _) fun _ => trivial, calls_bindL (.call_one _) fun _ => trivial⟩⟩
theorem bindM {mv : Links.Move p π.bare} {f : _ → Ex p π β} {a b : ℕ} (hf : ∀ x, Cost (f x) a b) : Cost (Hashed.move mv >>= f) a (b + 1) :=
  ((move mv).bind hf).mono
theorem map {c : Ex p π α} {f : α → β} {a b : ℕ} (h : Cost c a b) : Cost (f <$> c) a b := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _ 0 0
theorem get : Cost (MonadState.get : Ex p π _) 0 0 := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem modify (f) : Cost (_root_.modify f : Ex p π _) 0 0 := ⟨fun _ => ⟨trivial, trivial⟩⟩
theorem setFace (n) (x : Face p π) : Cost (setFace n x) 0 0 := modify _
theorem own (z : Seeds p.N π) {c : Code p π α} {a b} (h : Asks c a b) : Cost (own z c) (p.N * a + b) 0 := ⟨fun s => by
  constructor
  · refine Prog.Calls.mono (a := ∑ k : Bool, (if k then p.N else 1) * if k then a else b) ?_ (by simp)
    refine Prog.Calls.serve_sum (univ : Finset Bool) (fun b => if b then isFirst else isKeyed) (fun b => if b then p.N else 1) (fun x s => ?_)
      (m := fun k => if k then a else b) (fun k _ => by cases k; exacts [h.2, h.1]) s
    cases x with
    | inl x => exact .map (service_calls ..)
    | inr x => exact .map ((note_calls x _).1.mono (by simp))
  · exact Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x s => by
      cases x with
      | inl x => exact .map (service_calls ..)
      | inr x => exact .map ((note_calls x _).2.mono (by simp))) (.none _ _) s⟩
theorem free (z : Seeds p.N π) {c : Code p π α} (h : Asks c 0 0) : Cost (Hashed.own z c) 0 0 := (own z h).mono
theorem follow (z : Seeds p.N π) (n x sid old mv body) : Cost (follow z n x sid old mv body) 0 2 := by
  unfold Hashed.follow
  refine bindM fun _ => bindM fun _ => ?_
  repeat' first
    | with_reducible first | exact pure .. | exact setFace .. | apply bind0 | intro _
    | exact free z (.hash _)
    | split
theorem act (z : Seeds p.N π) (enc n x sid M old mv) : Cost (act z enc n x sid M old mv) (2 * p.N) 2 := by
  have fo := fun mv body => (follow z n x sid old mv body).mono (a' := 2 * p.N) (b' := 2)
  have mo := fun mv : Links.Move p π.bare => (map (f := plain) (move (π := π) mv)).mono (a' := 2 * p.N) (b' := 2)
  cases mv <;> simp only [Hashed.act]
  case answer => exact bind0 (free z (.signedBy ..)) fun _ => by split; exacts [mo _, pure ..]
  case attest =>
    refine bind0 get fun _ => ?_
    split
    · exact bindM fun _ => by split; exacts [map ((free z (.use (.sign ..))).mono), pure ..]
    · exact pure ..
  case vote => exact mo _
  case disclose => exact bind0 (free z (.proofs ..)) fun _ => mo _
  case test =>
    split
    · exact pure ..
    refine bind0 (free z (.signed ..)) fun _ => ?_
    split
    · exact pure ..
    refine ((own z (.opened ..)).bind (a' := p.N) (b' := 2) fun _ => ?_).mono
    split
    · exact bindM fun _ => pure ..
    refine bind0 get fun _ => bindM fun _ => bind0 (free z (.each fun _ => by split; exacts [.use _, .pure _])) fun _ => bindM fun _ => ?_
    split
    · exact ((own z (a := 1) (b := 0) ⟨.call_one _, .call_zero rfl _⟩).bind fun _ => bind0 (setFace ..) fun _ => pure _ 0 0).mono
    · exact pure ..
  all_goals
    split
    · exact pure ..
    first
      | exact pure .. | exact mo _ | exact fo _ _ | exact bind0 (free z (.proofs ..)) fun _ => fo _ _
      | exact bind0 (free z (.each fun _ => .hash _)) fun _ => bind0 (free z (.proofs ..)) fun _ => fo _ _
theorem mimic (z : Seeds p.N π) (enc mv) : Cost (mimic z enc mv) (2 * p.N) 3 := by
  unfold Hashed.mimic
  refine bind0 get fun s => ?_
  split
  · exact bind0 (free z (.use _)) fun _ => (map (move _)).mono
  · split
    · refine bindM fun _ => ?_
      split
      · exact bind0 (free z ⟨.call_zero rfl _, .call_zero rfl _⟩) fun _ => bind0 (free z (.use _)) fun _ => bind0 (modify _) fun _ => pure ..
      · exact pure ..
    · exact pure ..
  · refine bind0 (free z (.vetted ..)) fun _ => ?_
    split
    · exact pure ..
    refine bind0 (free z (.hash _)) fun _ => bind0 get fun _ => ?_
    split
    · refine bindM fun _ => ?_
      split
      · exact bind0 (free z (.parcels _)) fun _ => bind0 (free z (.use _)) fun _ => bind0 (setFace ..) fun _ => pure ..
      · exact pure ..
    · exact pure ..
  · rename_i x _ _ _ _
    cases x.batch
    · exact pure ..
    · exact bindM fun _ => act ..
  · exact pure ..
theorem respond (z : Seeds p.N π) (enc) (x) : Cost (respond z enc x) (if x.isLeft then p.N + 1 else 2 * p.N) (if x.isLeft then 0 else 3) := by
  rcases x with x | mv
  · have : Cost (Hashed.own z (ask x)) (p.N + 1) 0 := (own z (a := 1) (b := 1) ⟨.call_one _, .call_one _⟩).mono
    cases x <;> first | exact this | exact pure ..
  · exact mimic z enc mv
end Cost
theorem counts : Counts := fun p π _ enc 𝒜 Q a c keys => by
  have right (k) : (𝒜 k).Calls (!Sum.isLeft ·) a := (c k).2.of_le fun x => by cases x <;> simp
  constructor
  · refine calls_bind0 (closed_calls ..) fun z => calls_aside _ (calls_bindL ?_ fun _ => trivial)
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := mark false) (fun x s => ((Cost.respond _ enc x).out s).1) (c _).1 (right _) _).mono
      (by nlinarith)
  · refine calls_bind0 (closed_calls ..) fun z => calls_aside _ (calls_bindL ?_ fun _ => trivial)
    exact (Prog.Calls.serve_two (o := Sum.isLeft) (o' := mark true) (fun x s => ((Cost.respond _ enc x).out s).2) (c _).1 (right _) _).mono
      (by omega)
end Gyre.Links.Hashed
