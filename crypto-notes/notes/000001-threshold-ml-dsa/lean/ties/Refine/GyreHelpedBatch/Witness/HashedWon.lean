import Refine.GyreHelpedBatch.Witness.PlayWon
import Refine.GyreHelpedBatch.Statement.Play.Hashed
/-! # The game under one random function can be won -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg KeyDone DrawsKey Off relayKey Fix)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok calm_off cooked nothing tables_support)
open MeasureTheory
open scoped ENNReal
variable {c : Scene} {α β : Type} {key : Keys c} {g : (z : Point) → z.V} {ω : Table c.p lock} {F : Fix c.p lock} {st : State c}

section Along
variable {Z : Type} {V : Z → Type} (u : (z : Z) → V z)
def Along : Prog (Empty ⊕ Z) (Two (fun _ => Unit) V) α → (α → Prop) → Prop
  | .ret a, Φ => Φ a
  | .draw l k, Φ => ∀ x ∈ l.support, Along (k x) Φ
  | .ask (.inl e) _, _ => e.elim
  | .ask (.inr z) k, Φ => Along (k (u z)) Φ
theorem Along.can {ν : (z : Z) → PMF (V z)} (hu : ∀ z, u z ∈ (ν z).support) {q} {Φ : α → Prop} (h : Along u q Φ) :
    ∃ a, Φ a ∧ Can a (aside ν q) ∧ ∀ (f : α → Prog _ _ β) b, f a = pure b → Can b (aside ν (q >>= f)) := by
  have go (q) (h : Along u q Φ) (T : (x : Z) → Option (V x)) (hT : ∀ x v, T x = some v → v = u x) :
      ∃ a T', Φ a ∧ Can (a, T') (q.serve (keeps ν) T) := by
    induction q generalizing T with
    | ret a => exact ⟨a, T, h, .pure rfl⟩
    | draw l k ih =>
      obtain ⟨x, hx⟩ := l.support_nonempty
      obtain ⟨a, T', h1, h2⟩ := ih x (h x hx) T hT
      exact ⟨a, T', h1, Can.bind (p := sample l) (.sample hx) h2⟩
    | ask z k ih =>
      rcases z with e | z
      · exact e.elim
      cases e : T z with
      | some v =>
        obtain rfl := hT z v e
        obtain ⟨a, T', h1, h2⟩ := ih _ h T hT
        refine ⟨a, T', h1, Can.bind (p := keeps ν (.inr z) T) (a := (u z, T)) ?_ h2⟩
        simp only [keeps, e]; exact .pure rfl
      | none =>
        obtain ⟨a, T', h1, h2⟩ := ih _ h (update T z (some (u z))) fun x v hv => by
          by_cases s : x = z
          · subst s; rw [update_self] at hv; exact (Option.some.inj hv).symm
          · rw [update_of_ne s] at hv; exact hT x v hv
        refine ⟨a, T', h1, Can.bind (p := keeps ν (.inr z) T) (a := (u z, update T z (some (u z)))) ?_ h2⟩
        simp only [keeps, e]
        exact Can.bind (p := sample _) (.sample (hu z)) (.pure rfl)
  obtain ⟨a, T, h1, h2⟩ := go q h (fun _ => none) fun _ _ e => by cases e
  have m {γ δ : Type} {u : Pg γ} {x} (f : γ → δ) (h : Can x u) : Can (f x) (f <$> u) := Can.bind (f := fun y => pure (f y)) h (.pure rfl)
  refine ⟨a, h1, m Prod.fst h2, fun f b e => m Prod.fst (x := (b, T)) ?_⟩
  rw [serve_bind']
  exact Can.bind h2 (by rw [e]; exact .pure rfl)
end Along
/-- A path on answers inside the supports has a positive chance. -/
theorem can_aside {p L} {F : Fix p L} (hF : F.Ok) {q : Engine.Witness.Inner p L α} {Φ : α → Prop} (h : Goes F q Φ) :
    ∃ a, Φ a ∧ Can a (aside Oracle.law q) ∧ ∀ (f : α → Engine.Witness.Inner p L β) b, f a = pure b → Can b (aside Oracle.law (q >>= f)) := by
  refine Along.can F hF ?_
  induction q with
  | ret a => exact h
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]

abbrev Asks (c : Scene) := Prog (Query c) Query.Reply
/-- A move of key generation as a request. -/
def pass (mv : Move c.p lock) : Asks c mv.Reply :=
  if h : Keyed mv then call (R := Query.Reply) (.inl ⟨.model ⟨mv, h.1⟩, fun _ e => by cases e; exact h⟩) else pure (nothing mv)
def unkeyed (mv : Move c.p lock) : Bool := decide ¬ Keyed mv
def first : State c := ⟨.empty, ⟨fun _ => none, fun _ _ => none⟩, 0, 0, [], [], False, False⟩
/-- Every path of the requests against the game's host. -/
def Plays (key : Keys c) (g : (z : Point) → z.V) (ω : Table c.p lock) (F : Fix c.p lock) (q : Asks c α) (st : State c)
    (Φ : α → State c → Prop) : Prop := Goes F (q.serve (host key g ω) st : Host c _) fun y => Φ y.1 y.2
theorem Plays.bind {q : Asks c α} {f : α → Asks c β} {Φ Ψ} (h : Plays key g ω F q st Φ)
    (h' : ∀ a st', Φ a st' → Plays key g ω F (f a) st' Ψ) : Plays key g ω F (q >>= f) st Ψ := by
  unfold Plays; rw [serve_bind']; exact Engine.Witness.goes_bind.2 (Engine.Witness.Goes.mono h fun y hy => h' _ _ hy)
theorem Plays.mono {q : Asks c α} {Φ Ψ} (h : Plays key g ω F q st Φ) (i : ∀ a st', Φ a st' → Ψ a st') : Plays key g ω F q st Ψ :=
  Engine.Witness.Goes.mono h fun _ hy => i _ _ hy
theorem host_model (mv h) (st : State c) : host key g ω (.inl ⟨.model mv, h⟩) st =
    (fun y => (y.1, { st with record := y.2 })) <$> answer H GyreHelped.expand slots ω mv.1 st.record := by rw [host]
theorem serve_pass (mv : Move c.p lock) (f : Keyed mv) (st : State c) : (pass mv).serve (host key g ω) st =
    (fun y => (y.1, { st with record := y.2 })) <$> answer H GyreHelped.expand slots ω mv st.record := by
  rw [pass, dif_pos f, serve_call, host_model]
theorem goes_keyed {q : Prg c.p lock α} (hq : q.Calls unkeyed 0) {Φ} (h : Must F H GyreHelped.expand slots ω q st.record Φ) :
    Plays key g ω F (q.via pass) st fun a s => Φ a s.record ∧ s = { st with record := s.record } := by
  induction q generalizing st with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun x hx => ih x (hq x) (h x hx)
  | ask mv k ih =>
    have f : Keyed mv := by have := hq.1; simpa [unkeyed] using this
    refine Plays.bind (q := pass mv) (Φ := fun v s => Must F H GyreHelped.expand slots ω (k v) s.record Φ ∧ s = { st with record := s.record }) ?_
      fun v s hv => (ih v (by simpa using hq.2 v) hv.1).mono fun a s' e => ⟨e.1, by rw [e.2, hv.2]⟩
    unfold Plays
    rw [serve_pass mv f]
    exact Engine.Witness.goes_bind.2 (Engine.Witness.Goes.mono h fun y hy => ⟨hy, rfl⟩)
theorem serve_same {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {Z : Type} {V : Z → Type} (f : (z : Z) → Prog Q R (V z))
    {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ z s, (f z).serve h s = (f z).serve h' s) (q : Prog Z V α) (s : σ) :
    (q.via f).serve h s = (q.via f).serve h' s := by
  induction q generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask z k ih =>
    show (f z >>= fun v => (k v).via f).serve _ s = (f z >>= fun v => (k v).via f).serve _ s
    rw [serve_bind', serve_bind', e]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem serve_ret {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (pure a : Prog Q R α).serve h s = pure (a, s) := rfl
/-- Such requests read neither the function nor the keys. -/
theorem serve_keyed (q : Prg c.p lock α) (key' g') (st : State c) :
    (q.via pass).serve (host key g ω) st = (q.via pass).serve (host key' g' ω) st := by
  refine serve_same _ (fun mv s => ?_) q st
  by_cases f : Keyed mv
  · rw [serve_pass mv f, serve_pass mv f]
  · rw [pass, dif_neg f, serve_ret, serve_ret]
theorem relayKey_keyed (w : Engine.Witness.Own c.p lock) (r : Run c.p) : (relayKey GyreHelped.expand slots w r).Calls unkeyed 0 := by
  have z {Q R} {β β' : Type} {o} {q : Prog Q R β} {f : β → Prog Q R β'} (hq : q.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
      (q >>= f).Calls o 0 := hq.bind_le hf le_rfl
  have one (mv : Move c.p lock) (h : Keyed mv) : (Engine.Witness.move mv).Calls unkeyed 0 := ⟨by simp [unkeyed, h], fun _ => trivial⟩
  have step (st : Engine.Witness.Step c.p) (n : ℕ) : (st.ask (.inr n) : Prg c.p lock _).Calls unkeyed 0 := by
    cases st <;> exact one _ ⟨rfl, trivial⟩
  have all {n} {β} {f : Fin n → Prg c.p lock β} (h : ∀ i, (f i).Calls unkeyed 0) : (each n f).Calls unkeyed 0 := by
    simpa using Prog.Calls.each h
  have drive {γ} (ns hold) (P : Plan 1 Unit γ) (D) :
      ((Engine.Witness.keyCrew (L := lock) r ns hold).drive GyreHelped.expand slots w P D).Calls unkeyed 0 := by
    have ask (D st) : ((Engine.Witness.keyCrew (L := lock) r ns hold).askAll GyreHelped.expand slots w D st).Calls unkeyed 0 :=
      all fun j => (Prog.Calls.pure _ _).ite (step _ _)
    have tell (st) : ((Engine.Witness.keyCrew (L := lock) r ns hold).tellAll st).Calls unkeyed 0 :=
      all fun j => (Prog.Calls.pure _ _).ite (step _ _)
    induction P generalizing D with
    | deal r n k ih => exact z (ask _ _) fun _ => ih _
    | take k ih => exact z (tell _) fun _ => ih _
    | «show» v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | echo k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _
    | list v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | sealed v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | coin t k ih => exact z (one _ ⟨trivial, trivial⟩) fun _ => z (tell _) fun _ => ih _ _
    | pass a => trivial
    | stop => trivial
  refine z (all fun j => (Prog.Calls.pure _ _).ite (one _ ⟨trivial, trivial⟩)) fun ns => z (all fun i => (Prog.Calls.pure _ _).ite
    ((Prog.Calls.pure _ _).ite (z (one _ ⟨trivial, trivial⟩) fun _ => step _ _))) fun hold => z (drive _ _ _ _) fun y =>
    z (all fun i => (Prog.Calls.pure _ _).ite (one _ ⟨trivial, trivial⟩)) fun _ => trivial
/-- The relay of one key generation. -/
def relay (c : Scene) (r : Run c.p) := (relayKey GyreHelped.expand slots (Play.Witness.own c) r).via pass
theorem key_made (r : Run c.p) {k} (hk : DrawsKey ((Play.Witness.own c).lanes ω 1 r (.inr ()) 1) k) :
    Plays key g ω (cooked calm) (relay c r) first fun K s =>
      KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k K s.record ∧ s = { first with record := s.record } := by
  refine goes_keyed (relayKey_keyed _ r) (Engine.Witness.key_relays H _ slots _ c.ok ?_ (by decide) r ω k _ hk calm_ok calm_off)
  have := c.valid.1.2.2
  have := c.valid.2.2.1.2
  exact le_trans (show c.M + c.N ≤ 2 ^ 11 by omega) (Nat.pow_le_pow_right (by decide) (by decide))
/-- A table on which the run draws the key `k`. -/
theorem some_table (r : Run c.p) (h : 1 ≤ c.groups) (k) : ∃ ω, DrawsKey ((Play.Witness.own c).lanes ω 1 r (.inr ()) 1) k :=
  let ⟨ω, _, hd, _⟩ := Engine.Witness.exists_table (Play.Witness.own c) c.ok 0 ⟨r, ⟨1, by show 1 < c.groups + 1; omega⟩, 0⟩ rfl GyreHelped.expand k
    (0, 0, 0, 0); ⟨ω, hd⟩

/-- The keys and the function of a draw. -/
abbrev keysAt (named : Keys c) (γ : (z : Seat c) → z.V) : Keys c := keysOf named fun x y r => γ (.inr (r, x, y))
abbrev funAt (γ : (z : Seat c) → z.V) : (z : Point) → z.V := fun z => γ (.inl z)
/-- The game in which only a signature wins: a failed call is a loss. -/
def strict (named : Keys c) (count n : ℕ) (B : Forger c) (γ : (z : Seat c) → z.V) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), st) ← aside Oracle.law (B.serve (host (keysAt named γ) (funAt γ) ω) first)
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (¬ st.void ∧ ¬ st.failed ∧ (∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ st.Signed r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, #(st.lanes r') ≤ n)
theorem chance_mono {run run' : ((z : Seat c) → z.V) → W.Prog Prop} (h : ∀ γ, W.env.law (run γ) True ≤ W.env.law (run' γ) True) :
    chance run ≤ chance run' := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    (le_iInf fun G => le_iInf fun m => le_iInf fun b => iInf_le_of_le G (iInf_le_of_le m (iInf_le _ fun γ => (h γ).trans (b γ))))
  exact iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const ((iInf_le _ fun γ => PMF.coe_le_one _ _).trans (by simp)))
theorem chance_const (p : W.Prog Prop) : chance (c := c) (fun _ => p) = W.Pr p := by
  refine congrArg ENNReal.toReal (le_antisymm (iInf_le_of_le (fun _ => W.env.law p True) (iInf_le_of_le measurable_const
    ((iInf_le _ fun _ => le_rfl).trans (by simp)))) (le_iInf fun G => le_iInf fun _ => le_iInf fun b => ?_))
  exact le_trans (by simp) (lintegral_mono b)
theorem strict_le (named : Keys c) (count n : ℕ) (B : Forger c) : chance (strict named count n B) ≤ chance (game named count n B) :=
  chance_mono fun γ => (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    (show W.Pr (strict named count n B γ) ≤ W.Pr (game named count n B γ) from
      Prog.Below.pr (.right _ fun _ => .right _ fun _ => .pure fun h => And.intro h.1 (.inr h.2.2)) _)

theorem strict_same {named : Keys c} {count n : ℕ} {B : Forger c} {γ γ'} (e : ∀ ω, B.serve (host (keysAt named γ) (funAt γ) ω) first =
    B.serve (host (keysAt named γ') (funAt γ') ω) first) : strict named count n B γ = strict named count n B γ' := by
  unfold strict
  exact congrArg _ (funext fun ω => by rw [e])
/-- **The game can be won** by a signature that the translated verifier accepts, with no failed call and no void key: a forger that
relays one key generation and hands in a published signature does so with positive chance. -/
theorem winnable [Wide] (c : Scene) (named : Keys c) (r : Run c.p) (h : 1 ≤ c.groups) (n : ℕ) :
    ∃ B : Forger c, 0 < chance (strict named 1 n B) ∧ chance (strict named 1 n B) ≤ chance (game named 1 n B) := by
  obtain ⟨k, m, sig, hk⟩ := Play.Witness.drawn
  obtain ⟨ω, hd⟩ := some_table r h k
  refine ⟨relay c r >>= fun _ => pure (r, m, sig), ?_, strict_le _ _ _ _⟩
  let γ₀ : (z : Seat c) → z.V := fun z => (Seat.law z).support_nonempty.some
  rw [show strict named 1 n (relay c r >>= fun _ => pure (r, m, sig)) = fun _ => strict named 1 n (relay c r >>= fun _ => pure (r, m, sig)) γ₀ from
    funext fun γ => strict_same fun ω => by
      rw [serve_bind', serve_bind', relay, serve_keyed _ (keysAt named γ₀) (funAt γ₀)]
      exact congrArg _ (funext fun y => by rw [serve_ret, serve_ret]), chance_const]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  obtain ⟨⟨_, st⟩, ⟨rfl, K, done, e⟩, can, -⟩ := can_aside (β := Unit) calm_ok (q := (relay c r >>= fun _ => pure (r, m, sig)).serve (host (keysAt named γ₀) (funAt γ₀) ω) first)
    (Φ := fun y => y.1 = (r, m, sig) ∧ ∃ K, KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k K y.2.record ∧
      y.2 = { first with record := y.2.record }) ((key_made r hd).bind (Ψ := fun a s => a = (r, m, sig) ∧ ∃ K,
      KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k K s.record ∧ s = { first with record := s.record }) fun K s hy => ⟨rfl, K, hy⟩)
  refine (PMF.mem_support_iff _ _).1 (Can.bind (.sample (tables_support ω)) (Can.bind can (.pure (eq_true ?_).symm)))
  obtain ⟨⟨pub, hp⟩, ver⟩ := hk c r
  dsimp only at done e
  refine ⟨by rw [e]; exact id, by rw [e]; exact id, ?_, by rw [done.rest]; simp, ?_, by rw [done.rest]; simp, fun _ _ => ?_⟩
  · simp only [done.key]; exact ⟨pub, hp, ver pub hp⟩
  · rintro ⟨x, hx, -⟩; rw [e] at hx; cases hx
  · rw [e]; simp [State.lanes, first]
end Refine.GyreHelpedBatch.Play.Hashed.Witness
