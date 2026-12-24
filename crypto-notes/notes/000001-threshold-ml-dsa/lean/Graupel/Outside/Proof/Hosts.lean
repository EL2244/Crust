import Graupel.Outside.Proof.Move
import Graupel.Outside.Proof.Couple
/-! The answers of both games on fixed oracles -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval noDraw_pure noDraw_bind noDraw_map noDraw_via noDraw_call)

section General
variable {Q Q' Z Z' α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
theorem serve_at {h : (c : Q) → σ → Prog Q' R' (R c × σ)} {s : σ} {f : (c : Q) → Prog Q' R' (R c)}
    (e : ∀ c, h c s = (·, s) <$> f c) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via f := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc c k ih => simp only [serve_seq, serve_call, via_bind, via_call, e, bind_map_left, _root_.map_bind, ih]
theorem keeps_inl (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T) :
    (p.via fun z => call (R := Two V V') (.inl z)).serve (keeps ν) T = (·, T) <$> p := by
  rw [serve_via, serve_at (f := call) (fun c => serve_call _ _ _), via_self]
theorem fixed_unit (g : (z : Z) → V z) (f : Unit → Prog Z V α) : fixed g (sample (pure ()) >>= f) = fixed g (f ()) :=
  PMF.pure_bind _ _
section Shapes
variable {β γ δ ε : Type} (g : (z : Z) → V z) (ν : (z : Z') → PMF (V' z))
theorem shape_left (p : Prog Z V α) (T) (f₁ : α → β) (f₂ : β → γ) (f₃ : γ → δ) (f₄ : δ × _ → ε) :
    fixed g (f₄ <$> (f₃ <$> ((f₁ <$> p.via fun z => call (R := Two V V') (.inl z)) >>= fun y => pure (f₂ y))).serve (keeps ν) T) =
      (fixed g p).map fun a => f₄ (f₃ (f₂ (f₁ a)), T) := by
  simp only [serve_map, keeps_inl, Functor.map_map, bind_map_left, bind_pure_comp, fixed_image]
theorem shape_ask (p : Prog Z V α) (T) (f₁ : α → β) (f₂ : β → γ) (f₃ : γ → δ) (f₄ : δ × _ → ε) :
    fixed g (f₄ <$> (f₃ <$> f₂ <$> f₁ <$> p.via fun z => call (R := Two V V') (.inl z)).serve (keeps ν) T) =
      (fixed g p).map fun a => f₄ (f₃ (f₂ (f₁ a)), T) := by
  simp only [serve_map, keeps_inl, Functor.map_map, fixed_image]
theorem shape_own (h : (c : Q) → σ → Prog Z V (R c × σ)) (T) (b : σ) (p : Prog (Q ⊕ Z') (Two R V') α) (p' : Prog Z V α)
    (e : (p.serve (keeps ν) T).serve h b = (fun a => ((a, T), b)) <$> p') (f₁ : α → β) (f₂ : β × _ → γ) (f₃ : γ × σ → δ) :
    fixed g (f₃ <$> (f₂ <$> (f₁ <$> p).serve (keeps ν) T).serve h b) = (fixed g p').map fun a => f₃ (f₂ (f₁ a, T), b) := by
  simp only [serve_map, e, Functor.map_map, fixed_image]
theorem shape_base (p : Prog Z V α) (f₁ : α → β) (f₂ : β → γ) (f₃ : γ → δ) :
    fixed g (f₃ <$> ((f₁ <$> p) >>= fun y => pure (f₂ y))) = (fixed g p).map fun a => f₃ (f₂ (f₁ a)) := by
  simp only [Functor.map_map, bind_map_left, bind_pure_comp, fixed_image]
theorem shape_send (m : Q) (h : (c : Q) → σ → Prog Z V (R c × σ)) (T) (b : σ) (f₁ : R m → β) (f₂ : β × _ → γ) (f₃ : γ × σ → δ) :
    fixed g (f₃ <$> (f₂ <$> (f₁ <$> call (R := Two R V') (.inl m)).serve (keeps ν) T).serve h b) =
      (fixed g (h m b)).map fun y => f₃ (f₂ (f₁ y.1, T), y.2) := by
  simp only [serve_map, serve_call, keeps, Functor.map_map, fixed_image]
theorem shape_first (h : (c : Q) → σ → Prog Z V (R c × σ)) (T) (b : σ) (p : Prog (Q ⊕ Z') (Two R V') α) (p' : Prog Z V α)
    (e : (p.serve (keeps ν) T).serve h b = (fun a => ((a, T), b)) <$> p') (a : α) (e' : fixed g p' = .pure a)
    (K : α → Prog (Q ⊕ Z') (Two R V') β) (f₂ : β × _ → γ) (f₃ : γ × σ → δ) :
    fixed g (f₃ <$> (f₂ <$> (p >>= K).serve (keeps ν) T).serve h b) =
      fixed g (f₃ <$> (f₂ <$> (K a).serve (keeps ν) T).serve h b) := by
  simp only [serve_map, serve_seq, _root_.map_bind, e, bind_map_left, fixed_seq, e', PMF.pure_bind]
end Shapes
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Config S)
theorem answer_goes {i r x} (h : ¬ w.log.Corrupt i ∧ M.allows w.log i r x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i r t)) :
    M.answer (.step i r x) w = sample S.coins >>= fun c => (S.step i r x c (w.state i)).serve (S.link w.log.Corrupt i) w.shared >>=
      fun y => pure (some y.1.1, ⟨w.log.add (.step i r x y.1.1.1 y.1.1.2), update w.state i y.1.2, y.2⟩) := if_pos h
theorem answer_stops {i r x} (h : ¬ (¬ w.log.Corrupt i ∧ M.allows w.log i r x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i r t))) :
    M.answer (.step i r x) w = pure (none, w) := if_neg h
theorem answer_asks {c x} (h : ∀ i ∈ c, w.log.Corrupt i) : M.answer (.ideal c x) w =
    (fun r => (some r.1, { w with shared := r.2 })) <$> S.ideal w.log.Corrupt c x w.shared := if_pos h
theorem answer_shuts {c x} (h : ¬ ∀ i ∈ c, w.log.Corrupt i) : M.answer (.ideal c x) w = pure (none, w) := if_neg h
end General

variable {Λ : Form} {D : Finset Member} {C : Finset Party} (g : (z : Oracle) → z.Ans) (k : Λ.W.Dealt)
/-- A function with a new value at i, as the game writes it. -/
def setAt {β : Type} (f : Party → β) (i : Party) (b : β) : Party → β := @update _ _ (fun a b => propDecidable (a = b)) f i b
theorem setAt_self {β : Type} (f : Party → β) (i b) : setAt f i b i = b := @update_self _ _ (fun a b => propDecidable (a = b)) _ _ _
theorem setAt_of_ne {β : Type} {f : Party → β} {i j b} (h : j ≠ i) : setAt f i b j = f j :=
  @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ h _ _
abbrev TabG := (z : G) → Option z.Ans
def testAt (i : Party) (c : Λ.Test) : Prop := Λ.W.test k.1 (k.2.2 i) c.1 i c.2.1 c.2.2
/-- A party's code as a program on Graupel's oracles. -/
def flat {α : Type} (i : Party) (x : Λ.W.Entries) (keys : Party → Key) (p : Λ.Code α) : Prog Oracle Oracle.Ans α :=
  p.via (Λ.calls call (fun c => pure (testAt k i c)) x keys)
theorem fixed_flat {α : Type} (i x keys) (p : Λ.Code α) : fixed g (flat k i x keys p) = fixed (ψ g x keys (testAt k i)) p := by
  unfold flat
  rw [fixed_via_quiet]
  · congr 1; funext c; rcases c with (_ | _ | _) | _ <;> rfl
  · rintro ((_ | _ | _) | _)
    exacts [fun _ => trivial, trivial, trivial, trivial]
theorem fixed_primitives {α : Type} (x keys) (p : Graupel.Code Λ.E α) :
    fixed g (p.via (primitives (Λ.named x) keys)) = fixed (φ g x keys) p := by
  rw [fixed_via_quiet]
  · congr 1; funext c; rcases c with _ | _ | _ <;> rfl
  · rintro (_ | _ | _)
    exacts [fun _ => trivial, trivial, trivial]
/-- The resource as a program on Graupel's oracles. -/
def resource (D : Finset Member) (bad : Party → Prop) (c : Option Party) (x : Λ.Ask) (l : List (Hashed Λ.V Λ.W.Entries)) :=
  Λ.serve D call (fun c => (Λ.W.answer k c).via fun z => pure (z.dist.support_nonempty.some)) (Λ.W.shown (· ∈ D) bad k) bad c x l
theorem serve_eq {Z : Type} {R : Z → Type} (ora : (z : Oracle) → Prog Z R z.Ans) (lab : (z : G) → Prog Z R z.Ans) (bad c x l) :
    Λ.serve D ora (fun c => (Λ.W.answer k c).via lab) (Λ.W.shown (· ∈ D) bad k) bad c x l = (resource k D bad c x l).via ora := by
  unfold resource
  rcases x with _ | _ | _ <;> simp only [Form.serve]
  · rfl
  · split_ifs
    · rw [via_bind, via_self]
      exact congrArg _ (funext fun | (_, none) => rfl | (_, some _) => rfl)
    · rfl
  · rcases c with _ | i
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl

variable (D) in
abbrev Left := (Config (Λ.scheme D) × List Release.Entry) × TabG
def answerL (x : Move (Λ.scheme D)) (s : Config (Λ.scheme D) × List Release.Entry) :
    Prog (Oracle ⊕ G) Form.Ans (x.Reply × Config (Λ.scheme D) × List Release.Entry) :=
  (fun r => (r.1, r.2, Λ.entries D s.1 x r.1 ++ s.2)) <$> (Λ.model D).answer x s.1
def hostL (x : Move (Λ.scheme D)) (s : Left (Λ := Λ) D) : PMF (x.Reply × Left (Λ := Λ) D) :=
  fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (answerL x s.1).serve (keeps G.dist) s.2)
def Goes (w : Log (Λ.scheme D)) (i : Party) (r : ℕ) (c : Command types ⊕ Input × Λ.Added) : Prop :=
  ¬ w.Corrupt i ∧ (Λ.model D).allows w i r c ∧ (c.isLeft → ∀ t, ¬ w.Started i r t)
theorem entries_none (s : Config (Λ.scheme D)) (i r c) : Λ.entries D s (.step i r c) none = [] := by
  rcases c with _ | ⟨y, _⟩
  · rfl
  · cases y <;> rfl
theorem hostL_step (s : Left (Λ := Λ) D) (i r c) : hostL g (.step i r c) s = if Goes s.1.1.log i r c then
    (fixed (ψ g (s.1.1.state i).entries (s.1.1.state i).base.secrets.keys (testAt s.1.1.shared.1 i))
      (Λ.move i r c (s.1.1.state i))).map fun y => (some (y.1, notes y.1),
        (⟨s.1.1.log.add (.step i r c y.1 (notes y.1)), setAt s.1.1.state i y.2, s.1.1.shared⟩,
          Λ.entries D s.1.1 (.step i r c) (some (y.1, notes y.1)) ++ s.1.2), s.2)
    else .pure (none, s) := by
  unfold hostL answerL
  split_ifs with go
  swap
  · rw [answer_stops _ _ go]; simp only [map_pure, serve_pure, entries_none]; rfl
  rw [answer_goes _ _ go]
  have e : ((Λ.scheme D).step i r c () (s.1.1.state i)).serve ((Λ.scheme D).link s.1.1.log.Corrupt i) s.1.1.shared =
      (fun y => (((y.1, notes y.1), y.2), s.1.1.shared)) <$> (flat s.1.1.shared.1 i (s.1.1.state i).entries
        (s.1.1.state i).base.secrets.keys (Λ.move i r c (s.1.1.state i))).via fun z => call (R := Form.Ans) (.inl z) := by
    unfold flat
    simp only [Form.scheme]
    rw [serve_map, serve_via, serve_at, via_via, Functor.map_map]
    rintro ((_ | _ | _) | _)
    · exact serve_call _ _ _
    · rfl
    · rfl
    · refine (serve_call _ _ _).trans ?_
      simp only [Scheme.link, Form.serve, Option.elim]
      erw [if_neg go.1]; rfl
  refine (PMF.pure_bind () _).trans ?_
  show fixed g (_ <$> (_ <$> ((((Λ.scheme D).step i r c () (s.1.1.state i)).serve ((Λ.scheme D).link s.1.1.log.Corrupt i)
    s.1.1.shared) >>= _)).serve (keeps G.dist) s.2) = _
  rw [e, ← fixed_flat]
  exact (shape_left g _ _ _ _ _ _ _).trans rfl
theorem hostL_ideal (s : Left (Λ := Λ) D) (c x) : hostL g (.ideal c x) s = if ∀ i ∈ c, s.1.1.log.Corrupt i then
    (fixed g (resource s.1.1.shared.1 D s.1.1.log.Corrupt c x s.1.1.shared.2)).map fun y =>
      (some y.1, ({ s.1.1 with shared := (s.1.1.shared.1, y.2) }, s.1.2), s.2) else .pure (none, s) := by
  unfold hostL answerL
  split_ifs with go
  · have e : (Λ.scheme D).ideal s.1.1.log.Corrupt c x s.1.1.shared = (fun y => (y.1, s.1.1.shared.1, y.2)) <$>
        (resource s.1.1.shared.1 D s.1.1.log.Corrupt c x s.1.1.shared.2).via fun z => call (R := Form.Ans) (.inl z) :=
      congrArg (_ <$> ·) (serve_eq s.1.1.shared.1 (fun z => call (R := Form.Ans) (.inl z)) (fun z => call (R := Form.Ans) (.inr z)) _ c x _)
    rw [answer_asks _ _ go, e]
    exact (shape_ask g _ _ _ _ _ _ _).trans rfl
  · rw [answer_shuts _ _ go]; rfl

abbrev Base (x : Λ.W.Entries) := Config (Graupel.scheme (Λ.named x) Λ.T Λ.N) × List Release.Entry
abbrev Right (x : Λ.W.Entries) := (((Party → Seen) × List (Hashed Λ.V Λ.W.Entries)) × TabG) × Base x
variable (table : Table)
def inner (D : Finset Member) (C : Finset Party) (k : Λ.W.Dealt) (table : Table) (x : Move (Λ.scheme D)) (u : ((Party → Seen) × List (Hashed Λ.V Λ.W.Entries)) × TabG) :
    Prog (Move (Graupel.scheme (Λ.named k.1) Λ.T Λ.N)) Move.Reply (x.Reply × ((Party → Seen) × List (Hashed Λ.V Λ.W.Entries)) × TabG) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Λ.lifting D C k table x u.1).serve (keeps G.dist) u.2
def hostR (D : Finset Member) (C : Finset Party) (g : (z : Oracle) → z.Ans) (k : Λ.W.Dealt) (table : Table) (x : Move (Λ.scheme D)) (w : Right k.1) : PMF (x.Reply × Right k.1) :=
  fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (inner D C k table x w.1).serve (Release.answer (Λ.named k.1) Λ.T Λ.N) w.2)
theorem below_oracles {α : Type} (x : Λ.W.Entries) (p : Prog Oracle Oracle.Ans α) (T : TabG) (b : Base x) :
    (((p.via fun z : Oracle => (call (Sum.inl (Move.oracle z)) : Λ.Below x z.Ans)).serve (keeps G.dist) T).serve
      (Release.answer (Λ.named x) Λ.T Λ.N) b) = (fun a => ((a, T), b)) <$> p := by
  have e : (p.via fun z : Oracle => (call (Sum.inl (Move.oracle z)) : Λ.Below x z.Ans)) =
    (p.via fun z => call (R := Move.Reply (S := Graupel.scheme (Λ.named x) Λ.T Λ.N)) (.oracle z)).via
      fun z => call (R := Two _ G.Ans) (.inl z) := by rw [via_via]; rfl
  rw [e, keeps_inl, serve_map, serve_via, serve_at (f := call), via_self, Functor.map_map]
  intro z
  refine (serve_call _ _ _).trans ?_
  simp only [Release.answer, Model.answer, Functor.map_map]; rfl
def GoesB {x : Λ.W.Entries} (w : Log (Graupel.scheme (Λ.named x) Λ.T Λ.N)) (i : Party) (r : ℕ) (c : Command types ⊕ Input) : Prop :=
  ¬ w.Corrupt i ∧ (Graupel.model (Λ.named x) Λ.T Λ.N).allows w i r c ∧ (c.isLeft → ∀ t, ¬ w.Started i r t)
theorem base_entries_none {x : Λ.W.Entries} (s) (i r c) : Release.entries (Λ.named x) Λ.T Λ.N s (.step i r c) none = [] := by
  rcases c with _ | y
  · rfl
  · cases y <;> rfl
theorem base_step {x : Λ.W.Entries} (b : Base x) (i r c) : fixed g (Release.answer (Λ.named x) Λ.T Λ.N (.step i r c) b) =
    if GoesB b.1.log i r c then (fixed (φ g x (b.1.state i).secrets.keys) (baseMove (b.1.state i) r c)).map fun y =>
      (some (y.1, notes y.1), ⟨b.1.log.add (.step i r c y.1 (notes y.1)), setAt b.1.state i y.2, ()⟩,
        Release.entries (Λ.named x) Λ.T Λ.N b.1 (.step i r c) (some (y.1, notes y.1)) ++ b.2)
    else .pure (none, b) := by
  unfold Release.answer
  split_ifs with go
  swap
  · rw [answer_stops _ _ go]; simp only [map_pure, base_entries_none]; rfl
  rw [answer_goes _ _ go]
  have e : ((Graupel.scheme (Λ.named x) Λ.T Λ.N).step i r c () (b.1.state i)).serve
      ((Graupel.scheme (Λ.named x) Λ.T Λ.N).link b.1.log.Corrupt i) b.1.shared = (fun y => (((y.1, notes y.1), y.2), ())) <$>
        (baseMove (b.1.state i) r c).via (primitives (Λ.named x) (b.1.state i).secrets.keys) := by
    simp only [Graupel.scheme, onOracles, baseMove]
    rw [serve_via, serve_at (f := call) (fun c => serve_call _ _ _), via_self]
    cases input (b.1.state i).secrets c
    · rfl
    · exact Functor.map_map ..
  refine (PMF.pure_bind () _).trans ?_
  show fixed g (_ <$> ((((Graupel.scheme (Λ.named x) Λ.T Λ.N).step i r c () (b.1.state i)).serve
      ((Graupel.scheme (Λ.named x) Λ.T Λ.N).link b.1.log.Corrupt i) b.1.shared) >>= _)) = _
  rw [e, ← fixed_primitives]
  exact (shape_base g _ _ _ _).trans rfl
theorem hostR_step (w : Right k.1) (p : Secrets) (e : p.table = table) (r c) : let c' := handed g k.1 p (w.1.1.1 p.id) r (testAt k p.id) c
    hostR D C g k table (.step p.id r c) w = (fixed g (Release.answer (Λ.named k.1) Λ.T Λ.N (.step p.id r c'.1) w.2)).map fun y =>
      (y.1, ((update w.1.1.1 p.id ((w.1.1.1 p.id).after r c'.2 c'.1 y.1), w.1.1.2), w.1.2), y.2) := by
  subst e
  have send (c' live) : fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun y => (y, update w.1.1.1 p.id ((w.1.1.1 p.id).after r live c' y), w.1.1.2)) <$>
        (call (Sum.inl (Move.step p.id r c')) : Λ.Below k.1 _)).serve (keeps G.dist) w.1.2).serve
        (Release.answer (Λ.named k.1) Λ.T Λ.N) w.2) = (fixed g (Release.answer (Λ.named k.1) Λ.T Λ.N (.step p.id r c') w.2)).map
      fun y => (y.1, ((update w.1.1.1 p.id ((w.1.1.1 p.id).after r live c' y.1), w.1.1.2), w.1.2), y.2) := shape_send ..
  unfold hostR inner
  rcases c with c | ⟨y, z⟩
  · exact send _ _
  simp only [handed, Form.lifting]
  by_cases l : p.id ∈ Λ.light
  swap
  · rw [if_neg l]; erw [if_neg l]; exact send _ _
  rw [if_pos l]; erw [if_pos l]
  have e : (check p.table p.id (w.1.1.1 p.id) r y z).via (Λ.calls (fun z => (call (Sum.inl (Move.oracle z)) : Λ.Below k.1 z.Ans))
      (fun c => (Λ.W.answer k (.test c.1 p.id c.2.1 c.2.2)).via fun z => call (Sum.inr z)) k.1 0) =
      (flat k p.id k.1 0 (check p.table p.id (w.1.1.1 p.id) r y z)).via fun z => call (Sum.inl (Move.oracle z)) := by
    unfold flat; rw [via_via]; congr 1; funext c; rcases c with (_ | _ | _) | _ <;> rfl
  rw [e]
  exact (shape_first g _ _ _ _ _ _ (below_oracles ..) _ ((fixed_flat ..).trans (fixed_eval _ (quiet_check _ _ _ _ _ _))) ..).trans
    (send _ _)
theorem hostR_ideal (w : Right k.1) (c x) : hostR D C g k table (.ideal c x) w = if ∀ i ∈ c, i ∈ C then
    (fixed g (resource k D (· ∈ C) c x w.1.1.2)).map fun y => (some y.1, ((w.1.1.1, y.2), w.1.2), w.2) else .pure (none, w) := by
  unfold hostR inner
  simp only [Form.lifting]
  split_ifs
  · erw [serve_eq]
    exact (shape_own g _ _ _ _ _ _ (below_oracles ..) _ _ _).trans rfl
  · rfl
end Graupel.Outside
