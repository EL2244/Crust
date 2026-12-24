import RobustTables.Proof.Coded.Plan
import RobustTables.Proof.Sworn.Tower

/-! # The simulator on finite data: both towers as equations -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
open RobustTables.Sworn (lowered logged)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Sim
section General
variable {Q Z Z' α β σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
theorem serve_lift {h : (x : Q ⊕ Z) → σ → Prog Z' V' (Two R V x × σ)} {g : (z : Q) → Prog Z' V' (R z)} (s : σ) (e : ∀ z, h (.inl z) s = (·, s) <$> g z)
    (x : Prog Q R α) : (lift x).serve h s = (·, s) <$> x.via g := by
  induction x using Prog.induction_do with
  | hp a => rfl
  | hs γ l k ih => simp only [lift, via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind] at ih ⊢; simp only [ih]
  | hc z k ih => simp only [lift, via_bind, via_call, serve_seq, serve_call, _root_.map_bind] at ih ⊢; simp only [e, bind_map_left, ih]
theorem via_foldlM (g : (z : Q) → Prog Z V (R z)) (f : σ → β → Prog Q R σ) (l : List β) (s : σ) :
    (l.foldlM f s).via g = l.foldlM (fun s b => (f s b).via g) s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_service {Γ : Scheme} {n : ℕ} (g : (z : Q) → Prog Z V (R z)) (logs : Prop) (x : Γ.Call n) (b : Γ.Book n) :
    (Scheme.serve logs x b : Prog Q R _).via g = Scheme.serve logs x b := by
  cases x <;> simp only [Scheme.serve, Scheme.serveBy, via_pure, via_map, via_sample]
theorem talk_lift {G : Checks} {W : G.Rg → Type} {Dg : Type} (S : Sheets G W) (hash : ℕ → Dg → Part G → Prog Q R (Dg × G.Coins)) (next : Talk G → Prog Q R (Part G))
    (g : (z : Q) → Prog Z V (R z)) (k : ℕ) (d : Dg) (t : Talk G) :
    (talk S hash next k d t).via g = talk S (fun r d e => (hash r d e).via g) (fun t => (next t).via g) k d t := by
  induction k generalizing d t with
  | zero => rfl
  | succ k ih => simp only [talk, via_bind, via_ite, via_pure, ih]
theorem talk_lift' {G : Checks} {Dg : Type} (S : G.Statement) (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)) (next : G.Talk → Prog Q R G.Part)
    (g : (z : Q) → Prog Z V (R z)) (k : ℕ) (d : Dg) (t : G.Talk) :
    (Checks.talk S hash next k d t).via g = Checks.talk S (fun r d e => (hash r d e).via g) (fun t => (next t).via g) k d t := by
  induction k generalizing d t with
  | zero => rfl
  | succ k ih => simp only [Checks.talk, via_bind, via_ite, via_pure, ih]
theorem talk_lifted {G : Checks} {Dg : Type} (S : G.Statement) (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)) (next : G.Talk → PMF G.Part)
    (k : ℕ) (d : Dg) (t : G.Talk) : Checks.talk S (fun r d e => lift (V := V) (hash r d e)) (fun t => sample (next t)) k d t =
      lift (Checks.talk S hash (fun t => sample (next t)) k d t) := by
  rw [lift, talk_lift']; rfl
theorem yields_bind {P : β → Prop} {I : α → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Yields I x) (k : ∀ a, I a → Yields P (f a)) : Yields P (x >>= f) := by
  induction x with
  | ret a => exact k a h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih => exact fun v => ih v (h v)
theorem yields_true (x : Prog Q R α) : Yields (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l c ih => exact fun b _ => ih b
  | ask z c ih => exact fun v => ih v
theorem yields_seq {P : β → Prop} (x : Prog Q R α) {f : α → Prog Q R β} (k : ∀ a, Yields P (f a)) : Yields P (x >>= f) := yields_bind (yields_true x) fun a _ => k a
theorem yields_map {P : β → Prop} (x : Prog Q R α) {f : α → β} (k : ∀ a, P (f a)) : Yields P (f <$> x) := by
  rw [← bind_pure_comp]; exact yields_seq x k
theorem yields_via {P : α → Prop} {x : Prog Q R α} (h : Yields P x) (g : (z : Q) → Prog Z V (R z)) : Yields P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih => exact yields_seq (g z) fun v => ih v (h v)
end General

/-- Code of the simulator of the game on functions. -/
abbrev Below (Y : X.Ledger) (C : Finset p.Party) := Prog (Y.Inner C) Ledger.Inner.Val
/-- A step of the chain, in the table of the simulator. -/
def stepOf {Y : X.Ledger} {C : Finset p.Party} (r : ℕ) (g : Y.Dg) (e : (Y.accounting C).Part) : Below Y C (Y.Dg × (Y.accounting C).Coins) :=
  own (V := Ledger.Extra.Val) (.inl (.step r g e))
variable {α β : Type} (T : Y.Streams C)
/-- Code on data, with accounts and signatures simulated and the known streams at hand. -/
def low (c : Over Y C (Inner Y C) Inner.Val α) (L : (Y.accounting C).veils.Said) (b : Y.Γ.Book p.N) : Below Y C ((α × (Y.accounting C).veils.Said) × Y.Γ.Book p.N) :=
  (feignedSteps c L b).via (feignedBy T)
section Low
variable (L : (Y.accounting C).veils.Said) (b : Y.Γ.Book p.N)
theorem low_pure (a : α) : low T (pure a) L b = pure ((a, L), b) := rfl
theorem low_seq (c : Over Y C (Inner Y C) Inner.Val α) (f : α → Over Y C (Inner Y C) Inner.Val β) :
    low T (c >>= f) L b = low T c L b >>= fun r => low T (f r.1.1) r.1.2 r.2 := by
  simp only [low, feignedSteps, serve_seq, via_bind]
theorem low_map (c : Over Y C (Inner Y C) Inner.Val α) (f : α → β) : low T (f <$> c) L b = (fun r => ((f r.1.1, r.1.2), r.2)) <$> low T c L b := by
  simp only [low, feignedSteps, serve_map, via_map]
theorem low_ite (c : Prop) [Decidable c] (x y : Over Y C (Inner Y C) Inner.Val α) : low T (if c then x else y) L b = if c then low T x L b else low T y L b := by
  split <;> rfl
theorem low_port (x : Prog (Inner Y C) Inner.Val α) : low T (port x) L b = (fun a => ((a, L), b)) <$> x.via (feignedBy T) := by
  rw [low, feignedSteps, port, serve_lift (g := call) L fun _ => rfl, via_self, serve_map, serve_lift (g := call) b fun _ => rfl, via_self]
  simp only [via_map, Functor.map_map]
theorem low_service (x : Y.Γ.Call p.N) : low T (service x) L b = (fun r => ((r.1, L), r.2)) <$> Scheme.serve True x b := by
  rw [low, feignedSteps, service, serve_lift (g := call) L fun _ => rfl, via_self, serve_map, own, serve_call, via_map, via_service]
theorem low_answer (j sm l K y) : low T (act (.answer j sm l K y)) L b = (fun u => let m := L.next j sm l (fun l' => y 0 l') u
    ((m, L.note j sm l m), b)) <$> sample (unif (Y.accounting C).veils.Vals) := by
  rw [low, feignedSteps, act, own, serve_call]
  rfl
theorem low_prove (j st S h) : low T (act (.prove j st S h)) L b = (fun t => ((t, L), b)) <$>
    talk S (fun r g e => stepOf r g e.mark) (fun t => sample (Coded.drawn S t)) (depth S + 2) st [] := by
  rw [low, feignedSteps, act, own, serve_call]
  have e : talk S (fun r g e => lift (V := Scheme.Call.Reply Y.Γ p.N) (inner (Y := Y) (C := C) (.inr (.inl (.inl (.step r g e)))))) (fun t => sample (Coded.drawn S t)) (depth S + 2) st [] =
      lift (talk S (fun r g e => inner (Y := Y) (C := C) (.inr (.inl (.inl (.step r g e))))) (fun t => sample (Coded.drawn S t)) (depth S + 2) st []) := by
    rw [lift, talk_lift]; rfl
  simp only [Coded.ideal]
  rw [e, serve_map, serve_lift (g := call) b fun _ => rfl, via_self]
  simp only [via_map, Functor.map_map, talk_lift, via_sample, inner, via_call]
  rfl
end Low

/-- The same for code on functions. -/
def high (c : Y.Over C (Y.Inner C) Ledger.Inner.Val α) (L : (Y.accounting C).Log) (b : Y.Γ.Book p.N) : Below Y C ((α × (Y.accounting C).Log) × Y.Γ.Book p.N) :=
  lowered (own (V := Ledger.Extra.Val)) c L b
section High
omit [X.Letters] [Y.Letters]
variable (L : (Y.accounting C).Log) (b : Y.Γ.Book p.N)
theorem high_pure (a : α) : high (pure a) L b = pure ((a, L), b) := rfl
theorem high_seq (c : Y.Over C (Y.Inner C) Ledger.Inner.Val α) (f : α → Y.Over C (Y.Inner C) Ledger.Inner.Val β) :
    high (c >>= f) L b = high c L b >>= fun r => high (f r.1.1) r.1.2 r.2 := by
  simp only [high, lowered, serve_seq]
theorem high_map (c : Y.Over C (Y.Inner C) Ledger.Inner.Val α) (f : α → β) : high (f <$> c) L b = (fun r => ((f r.1.1, r.1.2), r.2)) <$> high c L b := by
  simp only [high, lowered, serve_map]
theorem high_ite (c : Prop) [Decidable c] (x y : Y.Over C (Y.Inner C) Ledger.Inner.Val α) : high (if c then x else y) L b = if c then high x L b else high y L b := by
  split <;> rfl
theorem high_port (x : Below Y C α) : high (Ledger.port x) L b = (fun a => ((a, L), b)) <$> x := by
  rw [high, lowered, Ledger.port, serve_lift (g := call) L fun _ => rfl, via_self, serve_map, serve_lift (g := call) b fun _ => rfl, via_self]
  simp only [Functor.map_map]
theorem high_service (x : Y.Γ.Call p.N) : high (Ledger.service x) L b = (fun r => ((r.1, L), r.2)) <$> Scheme.serve True x b := by
  rw [high, lowered, Ledger.service, serve_lift (g := call) L fun _ => rfl, via_self, serve_map, own, serve_call]
  rfl
theorem high_answer (j sm l y) : ∃ N : (Y.accounting C).veils.Vals → (Y.accounting C).Log, (∀ m, (N m).said = L.said.note j sm l m) ∧
    high (Ledger.act (.answer j sm l y)) L b = (fun u => let m := L.said.next j sm l (fun l' => y 0 l') u
      ((m, N m), b)) <$> sample (unif (Y.accounting C).veils.Vals) := by
  refine ⟨RobustTables.Sworn.answered L j sm l y, fun _ => rfl, ?_⟩
  rw [high, lowered, Ledger.act, own, serve_call]
  rfl
theorem high_prove (j st S h) : ∃ N : Option (Y.accounting C).Talk → (Y.accounting C).Log, (∀ m, (N m).said = L.said) ∧
    high (Ledger.act (.prove j st S h)) L b = (fun t => ((t, N t), b)) <$> Checks.talk (G := (Y.accounting C).toChecks) S
      stepOf (fun t => sample (Accounting.drawn S t)) (Checks.depth (G := (Y.accounting C).toChecks) S + 2) st [] := by
  refine ⟨RobustTables.Sworn.proved L j st S h, fun _ => rfl, ?_⟩
  rw [high, lowered, Ledger.act, own, serve_call]
  simp only [RobustTables.Sworn.feignedActs, Accounting.ideal, bind_pure_comp]
  refine (serve_map ..).trans ?_
  rw [talk_lifted, serve_lift (g := call) b fun _ => rfl, via_self, Functor.map_map]
  rfl
end High

/-! ## The ports -/
variable (F : X.Front)
theorem via_play (x : X.Move) : (play x).via (feignedBy T) = Ledger.play x := by
  simp only [play, inner, via_call, Ledger.play, lift]; rfl
theorem via_early (z) : ((falsePorts F).early z).via (feignedBy T) = (Ledger.falsePorts F).early z := via_play T _
theorem via_late (z) : ((falsePorts F).late z).via (feignedBy T) = (Ledger.falsePorts F).late z := via_play T _
theorem via_told (j c) : ((falsePorts F).told j c).via (feignedBy T) = (Ledger.falsePorts F).told j c := by cases c <;> exact via_play T _
theorem via_holds (j n l) : ((falsePorts F).holds j n l).via (feignedBy T) = (Ledger.falsePorts F).holds j n l := via_play T _
theorem via_known (z) : ((falsePorts F).known z).via (feignedBy T) = pure (tab T z) := via_call _ _
theorem via_world (src side) : ((falsePorts F).world src side).via (feignedBy T) = (Ledger.falsePorts F).world src side := by
  simp only [falsePorts, Ledger.falsePorts, via_bind, via_foldlM, via_map, play, inner, via_call]; rfl
theorem via_pairs : ((falsePorts F).extra (.inr ())).via (feignedBy T) = (Ledger.falsePorts F).extra (.inr ()) := via_call _ _
theorem via_name (j c) : ((falsePorts F).extra (.inl (.name j c))).via (feignedBy T) = (Ledger.falsePorts F).extra (.inl (.name j c)) := via_call _ _
theorem via_step (r g e) : ((falsePorts F).extra (.inl (.step r g e))).via (feignedBy T) = (Ledger.falsePorts F).extra (.inl (.step r g e.mark)) := via_call _ _
theorem via_summary (s) : ((falsePorts F).extra (.inl (.summary s))).via (feignedBy T) = (Ledger.falsePorts F).extra (.inl (.summary s.read)) := via_call _ _
theorem via_sketch (e d) : ((falsePorts F).extra (.inl (.sketch e d))).via (feignedBy T) = (Ledger.falsePorts F).extra (.inl (.sketch e d)) := via_call _ _
theorem via_pad (l e k) : ((falsePorts F).extra (.inl (.pad l e k))).via (feignedBy T) = (Ledger.falsePorts F).extra (.inl (.pad l e k)) := by
  simp only [falsePorts, Ledger.falsePorts, via_bind, via_ite, via_map, play, inner, via_call]; rfl
theorem via_masksAt (n : Names Y C) (z) : (masksAt (falsePorts F) n z).via (feignedBy T) = pure ((n.streams T).1 z.1 z.2) := by
  simp only [masksAt, Names.streams]
  cases n.masks.lookup z
  · exact via_known T F _
  · rfl
theorem via_veilAt (n : Names Y C) (z) : (veilAt (falsePorts F) n z).via (feignedBy T) = pure ((n.streams T).2 z.1 z.2) := by
  simp only [veilAt, Names.streams]
  cases n.veils.lookup z
  · exact via_known T F _
  · rfl
theorem via_statement (j c) : (statement (falsePorts F).early (falsePorts F).late F j c).via (feignedBy T) =
    statement (Y := Y) (Ledger.falsePorts (Y := Y) (C := C) F).early (Ledger.falsePorts F).late F j c := by
  rcases c with (_ | _) | (_ | _) <;> simp only [statement, via_map, via_pure]
  exacts [congrArg _ (via_early T F _), congrArg _ (via_late T F _), congrArg _ (via_late T F _)]

/-! ## Code on data beside code on functions -/
section Pair
variable {α' β' γ : Type}
/-- Both give one law of the views `f` and `f'` of their results, of the answers and of the keys, and the result on data meets `P`. -/
def Pair (c : Over Y C (Inner Y C) Inner.Val α) (c' : Y.Over C (Y.Inner C) Ledger.Inner.Val α') (f : α → γ) (f' : α' → γ) (P : α → Prop) : Prop :=
  ∀ (L : (Y.accounting C).Log) (b : Y.Γ.Book p.N), ((fun r => (f r.1.1, r.1.2, r.2)) <$> low T c L.said b).Same ((fun r => (f' r.1.1, r.1.2.said, r.2)) <$> high c' L b) ∧
    Yields (fun r => P r.1.1) (low T c L.said b)
variable {T} {f : α → γ} {f' : α' → γ} {P : α → Prop}
theorem pair_pure {a : α} {a' : α'} (e : f a = f' a') (h : P a) : Pair T (pure a) (pure a') f f' P := fun L b =>
  ⟨.of_eq (by simp only [low_pure, high_pure, map_pure, e]), h⟩
theorem pair_ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {x y x' y'} (e : c ↔ c') (h : c → Pair T x x' f f' P) (k : ¬ c → Pair T y y' f f' P) :
    Pair T (if c then x else y) (if c' then x' else y') f f' P := by
  by_cases a : c
  · rw [if_pos a, if_pos (e.1 a)]; exact h a
  · rw [if_neg a, if_neg (mt e.2 a)]; exact k a
theorem pair_port {x : Prog (Inner Y C) Inner.Val β} {x' : Below Y C β} {k k'} (e : x.via (feignedBy T) = x') (h : ∀ a, Pair T (k a) (k' a) f f' P) :
    Pair T (port x >>= k) (Ledger.port x' >>= k') f f' P := fun L b => by
  rw [low_seq, high_seq, low_port, high_port, e, bind_map_left, bind_map_left, _root_.map_bind, _root_.map_bind]
  exact ⟨.right _ fun a => (h a L b).1, yields_seq _ fun a => (h a L b).2⟩
theorem pair_known {x : Prog (Inner Y C) Inner.Val β} {v : β} {k c'} (e : x.via (feignedBy T) = pure v) (h : Pair T (k v) c' f f' P) :
    Pair T (port x >>= k) c' f f' P := fun L b => by
  rw [low_seq, low_port, e, map_pure, pure_bind]
  exact h L b
theorem pair_service {x : Y.Γ.Call p.N} {k k'} (h : ∀ a, Pair T (k a) (k' a) f f' P) : Pair T (service x >>= k) (Ledger.service x >>= k') f f' P := fun L b => by
  rw [low_seq, high_seq, low_service, high_service, bind_map_left, bind_map_left, _root_.map_bind, _root_.map_bind]
  exact ⟨.right _ fun a => (h a.1 L a.2).1, yields_seq _ fun a => (h a.1 L a.2).2⟩
theorem pair_map {c : Over Y C (Inner Y C) Inner.Val β} {c' : Y.Over C (Y.Inner C) Ledger.Inner.Val β'} {g : β → α} {g' : β' → α'}
    (h : Pair T c c' (fun a => f (g a)) (fun a => f' (g' a)) fun a => P (g a)) : Pair T (g <$> c) (g' <$> c') f f' P := fun L b => by
  rw [low_map, high_map, Functor.map_map, Functor.map_map]
  refine ⟨(h L b).1, ?_⟩
  rw [← bind_pure_comp]
  exact yields_bind (h L b).2 fun _ a => a
theorem pair_map_left {c : Over Y C (Inner Y C) Inner.Val β} {c' : Y.Over C (Y.Inner C) Ledger.Inner.Val α'} {g : β → α}
    (h : Pair T c c' (fun a => f (g a)) f' fun a => P (g a)) : Pair T (g <$> c) c' f f' P := by
  have := pair_map (g' := id) (f' := f') h
  rwa [id_map] at this
theorem pair_port_end {x : Prog (Inner Y C) Inner.Val α} {x' : Below Y C α} {f f' : α → γ} (e : x.via (feignedBy T) = x') (h : ∀ a, f a = f' a ∧ P a) :
    Pair T (port x) (Ledger.port x') f f' P := by
  have := pair_port (k := pure) (k' := pure) e fun a => pair_pure (h a).1 (h a).2
  rwa [bind_pure, bind_pure] at this
theorem pair_service_end {x : Y.Γ.Call p.N} {f f' : x.Reply → γ} {P : x.Reply → Prop} (h : ∀ a, f a = f' a ∧ P a) :
    Pair T (service x) (Ledger.service x) f f' P := by
  have := pair_service (T := T) (x := x) (k := pure) (k' := pure) fun a => pair_pure (h a).1 (h a).2
  rwa [bind_pure, bind_pure] at this
end Pair
/-- The claim on a call, from a pair. -/
theorem call_of_pair {C' : Finset p.Party} {x : Bytes ⊕ Deed Y C} {s : X.Front × Set Item × Prop} {O : Oath Y C}
    (h : Pair T (feigned C' x (s, O)) ((decoding T x).serve (feigned' C') (s, O.read T)) (fun r => (r.1, r.2.1, r.2.2.read T)) id fun r => r.2.2.Good)
    (L : (Y.accounting C).Log) (b : Y.Γ.Book p.N) :
    let left := (feignedSteps (feigned C' x (s, O)) L.said b).via (feignedBy T)
    ((fun r => (r.1.1.1, r.1.1.2.1, r.1.1.2.2.read T, r.1.2, r.2)) <$> left).Same ((fun r => (r.1.1.1, r.1.1.2.1, r.1.1.2.2, r.1.2.said, r.2)) <$>
      RobustTables.Sworn.lowered (own (V := Ledger.Extra.Val)) ((decoding T x).serve (feigned' C') (s, O.read T)) L b) ∧ Yields (fun r => r.1.1.2.2.Good) left := by
  refine ⟨?_, (h L b).2⟩
  have := (h L b).1.map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
  rwa [Functor.map_map, Functor.map_map] at this
end Sim
end RobustTables.Coded.Sworn
