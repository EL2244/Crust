import RobustTables.Proof.Ahead.Fixed
import RobustTables.Proof.Ahead.Diag
import RobustTables.Proof.Ahead.Pairs.Rear

/-! # The simulation in the middle game, on cells and on fixed cells -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy Sound)
open scoped ENNReal
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) {τ : Type} (h : Hasher τ)

/-! ## On cells -/
/-- The state of the simulation, of the middle game and of the host of `H`. -/
abbrev Far (X : Firm p) (τ : Type) := X.Grove × After.Left X τ
/-- The record after a lock, from the rows of attempt, salt and leaf. -/
def lockedGrove (G : X.Grove) (j : p.Party) (b : Name) (rows : List (Name × Salt × Dig)) : X.Grove := { G with
  front := { G.front.move j b .locked with formed := update G.front.formed j (rows.foldl (fun g x => update g x.1 (x.2.1, 0)) (G.front.formed j)) }
  leaf := update G.leaf j (rows.foldl (fun g x => update g x.1 x.2.2) (G.leaf j)) }
/-- The host of the run of the simulation. -/
def runHost : (x : Bytes ⊕ X.Move) → X.Grove × Spare × X.Held × Vault p →
    X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.Grove × Spare × X.Held × Vault p)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z)))
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> inside C C' Q ν key (aheadMove C C' x s.1) s.2
/-- One move of the simulation on cells. -/
def plain (x : Bytes ⊕ X.Move) (s : Far X τ) : Code X (Two (fun _ => Out) Firm.Move.Reply x × Far X τ) :=
  (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> spread h true (runHost C C' Q ν key x (s.1, s.2.1)) s.2.2
/-- The same, with the salts read from their cells. -/
def salted : (x : Bytes ⊕ X.Move) → Far X τ → Code X (Two (fun _ => Out) Firm.Move.Reply x × Far X τ)
  | .inr (.lock j b), s => if s.1.front.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => do pure (a, (← cell .salt (.salt j a) : Salt), ← sample (unif Dig))
      let r : Dig ← table (.root b j (rows.map (·.2.2)))
      pure (some r, lockedGrove s.1 j b rows, s.2)
    else pure (none, s)
  | x, s => plain C C' Q ν key h x s

/-! ## On fixed cells -/
variable (g : Values X)
/-- The oracles of Frazil on messages as the caller reads them, and as the middle game reads them. -/
def basesOf : Wires X := fun z => g (.base (.inl z), .unit)
def wiresOf : Wires X
  | .pads (.commit a) => fun e => g (.pad, .wire a e)
  | z => g (.base (.inl z), .unit)
def latesOf : Lates X := fun z => g (.base (.inr z), .unit)
def aheadOf : (z : X.Ahead) → z.Val | .inl z => tableAt g z | .inr a => keysAt g a
/-- The host of the code of the simulation. -/
abbrev aheadBy := After.beside (V := Firm.Ahead.Val) (After.left C C' Q ν key h (wiresOf g) (latesOf g)) (aheadOf g)
/-- The simulation with the salts `σ`. -/
def aheadAt (σ : p.Party → Name → Salt) : (x : Bytes ⊕ X.Move) → X.Grove → X.AheadCode (Two (fun _ => Out) Firm.Move.Reply x × X.Grove)
  | .inl z, G => (·, G) <$> lift (call (R := Two (fun _ => Out) Mid.Reply) (.inl z))
  | .inr (.lock j b), G => if G.front.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => (fun L : Dig => (a, σ j a, L)) <$> sample (unif Dig)
      let r : Dig ← drawnEarly (.root b j (rows.map (·.2.2)))
      pure (some r, lockedGrove G j b rows)
    else pure (none, G)
  | .inr x, G => aheadMove C C' x G
def saltAt (j : p.Party) (a : Name) : Salt := g (.salt, .salt j a)
/-- One move of the simulation. -/
def far (x : Bytes ⊕ X.Move) (s : Far X τ) : PMF (Two (fun _ => Out) Firm.Move.Reply x × Far X τ) :=
  under (aheadBy C C' Q ν key h g) (aheadAt C C' (saltAt g)) x s
/-- The law of code of the caller on the tables. -/
def ev {β : Type} (q : Ops X β) : PMF β := fixed g (q.via (onTables ν C))
/-- One move of the caller. -/
def near (x : Bytes ⊕ X.Move) (s : St X τ) : PMF (Two (fun _ => Out) Firm.Move.Reply x × St X τ) := ev C ν g (Ahead.beside C C' Q h .late key x s)

/-! ## Invariants -/
/-- The set `K` of the batch holds the attempt. -/
def Inside (F : X.Front) (a : Name) : Prop := ∃ K ∈ F.chosen (X.batch (.attempt a)), a ∈ K
/-- What holds of the state of the caller. -/
structure Inv (F : X.Front) (W : X.Held) (V : Vault p) : Prop where
  base : Base C F W
  sound : Sound C C' key (basesOf g) (latesOf g) W V
  named : ∀ k m, W.desk.named k = some m → F.names k = some m
  keyed : W.desk.book.key = none ∨ W.desk.book.key = some key.pub
  bare : W.desk.book.key = none → W.desk.book.made = ∅
/-- The two states hold one record, but for the salts and the items that were used or shown. -/
structure Tie (s : St X τ) (s' : Far X τ) : Prop where
  front : s'.1.front = { s.1.front with formed := s'.1.front.formed }
  leaf : s'.1.leaf = s.1.leaf
  set : s'.1.set = s.1.set
  held : s'.2.1.2.1 = s.2.1
  vault : s'.2.1.2.2 = s.2.2.1
  hash : s'.2.2 = s.2.2.2
  salt : ∀ j a, Busy (s.1.front.stage j (X.batch (.attempt a))) → j ∈ members a → (s'.1.front.formed j a).1 = saltAt g j a
  used : ∀ y ∈ s'.2.1.1.used, X.batch y ∈ s.1.front.live ∧ ∀ a, y = .attempt a → Outside s.1.front a
  shown : ∀ y ∈ s'.2.1.1.shown, X.batch y ∈ s.1.front.spoiled ∨ ∃ a, y = .attempt a ∧ Inside s.1.front a
/-- On this move both sides give one reply. What the move leaves as it was may be used for the new states. -/
def Matches (x : X.Move) : Prop := ∀ (s : St X τ) (s' : Far X τ), Inv C C' key g s.1.front s.2.1 s.2.2.1 → Tie g s s' →
  Coupled (fun r r' => r.1 = r'.1 ∧ (Grows C x s.1 s.2.1 s.2.2.1 r.2.1 r.2.2.1 r.2.2.2.1 → Tie g r.2 r'.2)) 1 0
    (near C C' Q ν key h g (.inr x) s) (far C C' Q ν key h g (.inr x) s')

/-! ## The steps -/
/-- A claim in all settings. -/
def Each (P : (p : Profile) → (X : Firm p) → (C C' : Finset p.Party) → ℕ → (Shares → PMF Pair) → Key → (τ : Type) → Hasher τ → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (τ : Type) (h : Hasher τ),
    X.Fine C C' ε → P p X C C' Q ν key τ h
/-- A preparer locks once, so its salts may be read from cells. -/
def Salts : Prop := Each fun _ X C C' Q ν key _ h => ∀ (α : Type) (A : X.Player α) t,
  Ahead.drawn ν (A.serve (salted C C' Q ν key h) ({}, ({}, {}, {}), t)) = Ahead.drawn ν (A.serve (plain C C' Q ν key h) ({}, ({}, {}, {}), t))
/-- The simulation on fixed cells. -/
def Sem : Prop := Each fun _ X C C' Q ν key τ h => ∀ (g : Values X) x (s : Far X τ), fixed g (salted C C' Q ν key h x s) = far C C' Q ν key h g x s
/-- No move after the message reads a pad of Commit of an honest pair. -/
def StepSame : Prop := Each fun _ X C C' Q _ key _ h => ∀ (g : Values X) x W V t, (∀ e ∈ W.opened, Meets C e) →
  lawWith (rearBy h (wiresOf g) (latesOf g)) (step C C' Q key x (W, V)) t = lawWith (rearBy h (basesOf g) (latesOf g)) (step C C' Q key x (W, V)) t
/-- Each move of the caller keeps the invariant. -/
def Holds : Prop := Each fun _ X C C' Q ν key τ h => ∀ (g : Values X) x (s : St X τ), Inv C C' key g s.1.front s.2.1 s.2.2.1 →
  ∀ r ∈ (near C C' Q ν key h g (.inr x) s).support, Inv C C' key g r.2.1.front r.2.2.1 r.2.2.2.1
def Commits : Prop := Each fun _ X C C' Q ν key _ h => ∀ (g : Values X) j a, Matches C C' Q ν key h g (.commit j a)
def Audits : Prop := Each fun _ X C C' Q ν key _ h => ∀ (g : Values X) j a,
  Matches C C' Q ν key h g (.audit j a) ∧ (∀ s, Matches C C' Q ν key h g (.sums j a s)) ∧ Matches C C' Q ν key h g (.single j a)
def Locks : Prop := Each fun _ X C C' Q ν key _ h => ∀ (g : Values X) j b, Matches C C' Q ν key h g (.lock j b)

/-! ## Rules -/
section Rules
variable {C ν g} {β γ : Type}
theorem ev_pure (a : β) : ev C ν g (pure a) = .pure a := rfl
theorem ev_seq (q : Ops X β) (f : β → Ops X γ) : ev C ν g (q >>= f) = (ev C ν g q).bind fun a => ev C ν g (f a) := by
  rw [ev, via_bind', fixed_seq]; rfl
theorem ev_map (f : β → γ) (q : Ops X β) : ev C ν g (f <$> q) = (ev C ν g q).map f := ev_seq q _
theorem ev_op (x : Op X) : ev C ν g (op x) = fixed g (onTables ν C x) := congrArg (fixed g) (via_call _ x)
theorem ev_sample (l : PMF β) : ev C ν g (sample l) = l := PMF.bind_pure l
theorem ev_each {n : ℕ} {f : Fin n → Ops X β} {v : Fin n → β} (e : ∀ i, ev C ν g (f i) = .pure (v i)) : ev C ν g (each n f) = .pure v := by
  rw [ev, via_each]; exact fixed_each g e
theorem ev_ask (z : X.Early) : ev C ν g (op (.ask z)) = .pure (tableAt g z) := rfl
theorem ev_known (a : Name) : ev C ν g (op (.known a)) = .pure (knownAt C g a) := (ev_op _).trans (fixed_knownKeys C g a)
theorem ev_keys (a : Name) : ev C ν g (op (.keys a)) = .pure (keysAt g a) := (ev_op _).trans (fixed_allKeys g a)
theorem ev_salt (j a) : ev C ν g (op (.salt j a)) = .pure (saltAt g j a) := rfl
theorem ev_noise (j a c) : ev C ν g (op (.noise j a c)) = .pure (tableAt g (.noise a j (keysAt g a (.inl j)) c)) := rfl
theorem ev_pad (a e) : ev C ν g (op (.pad a e)) = .pure (tableAt g (.pad a e (keysAt g a (.inr e)))) := rfl
theorem ev_wire (a e) : ev C ν g (op (.wire a e)) = .pure (wiresOf g (.pads (.commit a)) e) := rfl
theorem ev_draw (j a c) : ev C ν g (op (.draw j a c)) = ν (fun i => some (c.1 i).val, fun i => some (c.2 i).val) := (ev_op _).trans (fixed_sample g _)
theorem ev_fresh (j a m) : ev C ν g (op (.fresh j a m)) = unif Dig := (ev_op _).trans (fixed_sample g _)
theorem ev_rear (c : X.Rear β) (t : τ) : ev C ν g (rear h c t) = lawWith (rearBy h (basesOf g) (latesOf g)) c t := by
  rw [ev, rear, via_serve', Common.fixed_serve]
  refine congrArg (lawWith · c t) (funext₂ fun z t => ?_)
  rcases z with (z | z) | z
  · exact fixed_sample g _
  · rfl
  · rfl
theorem ends_ev {P : β → Prop} {q : Ops X β} (e : Ends P q) : ∀ r ∈ (ev C ν g q).support, P r := fun r hr => by
  rw [ev, fixed_via] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact e.law _ _ u hu
variable {C' Q key h}
/-- A call of the middle game, and a call of the oracles of the simulation. -/
theorem by_mid (y : X.Mid) (u : After.Left X τ) : lawWith (aheadBy C C' Q ν key h g) (mid y) u =
    (lawWith (rearBy h (wiresOf g) (latesOf g)) (midMove C C' Q ν key y u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [mid, Pairs.law_lift, lawWith_call]; rfl
theorem by_early (z : X.Early) : After.Gives (aheadBy C C' Q ν key h g) (drawnEarly z) (tableAt g z) := Pairs.gives_own (aheadOf g) (.inl z)
theorem by_keys (a : Name) : After.Gives (aheadBy C C' Q ν key h g) (drawnKeys a) (keysAt g a) := Pairs.gives_own (aheadOf g) (.inr a)
theorem by_core (u : After.Left X τ) : lawWith (aheadBy C C' Q ν key h g) (mid .core) u = .pure (u.1.2.1.toCore.still, u) := by
  rw [by_mid]; exact PMF.pure_map _ _
theorem by_reveal (y : Item) (U W V t) : lawWith (aheadBy C C' Q ν key h g) (mid (.reveal y)) ((U, W, V), t) =
    .pure ((U.reveal W.desk.book.made y (hidden V y)).1, ((U.reveal W.desk.book.made y (hidden V y)).2, W, V), t) := by
  rw [by_mid]; exact PMF.pure_map _ _
/-- The tie after a move that is no lock. -/
theorem Tie.grow {x : X.Move} {s r : St X τ} {s' r' : Far X τ} (e : Tie g s s') (w : Grows C x s.1 s.2.1 s.2.2.1 r.1 r.2.1 r.2.2.1)
    (nl : ∀ j b, x = .lock j b → ¬ s.1.front.MayLock C j b) (front : r'.1.front = { r.1.front with formed := r'.1.front.formed })
    (formed : r'.1.front.formed = s'.1.front.formed) (leaf : r'.1.leaf = r.1.leaf) (set : r'.1.set = r.1.set) (held : r'.2.1.2.1 = r.2.1)
    (vault : r'.2.1.2.2 = r.2.2.1) (hash : r'.2.2 = r.2.2.2)
    (used : ∀ y ∈ r'.2.1.1.used, y ∈ s'.2.1.1.used ∨ X.batch y ∈ s.1.front.live ∧ ∀ a, y = .attempt a → Outside s.1.front a)
    (shown : ∀ y ∈ r'.2.1.1.shown, y ∈ s'.2.1.1.shown ∨ X.batch y ∈ s.1.front.spoiled ∨ ∃ a, y = .attempt a ∧ Inside s.1.front a) : Tie g r r' := by
  refine ⟨front, leaf, set, held, vault, hash, fun j a b m => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [formed]; exact e.salt j a ((w.busy j _ b).resolve_right fun c => nl _ _ c.1 c.2) m
  · obtain ⟨a, b⟩ := (used y hy).elim (e.used y) id
    exact ⟨w.live a, fun c u => (b c u).imp fun K k => ⟨w.chosen _ K k.1, k.2⟩⟩
  · rcases (shown y hy).elim (e.shown y) id with a | ⟨a, u, K, k⟩
    exacts [.inl (w.spoiled a), .inr ⟨a, u, K, w.chosen _ K k.1, k.2⟩]
end Rules

end RobustTables.Ahead.Feigned
