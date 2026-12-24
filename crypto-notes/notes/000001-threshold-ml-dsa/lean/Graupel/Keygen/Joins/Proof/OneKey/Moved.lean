import Graupel.Keygen.Joins.Proof.OneKey.Form
import Graupel.Keygen.Joins.Proof.OneKey.Steps
import Graupel.Keygen.Joins.Proof.Staged.Over
/-! # The ideal exchange moves into the later game, which draws the keys late -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Program (rules)
open Links.Join (beneath dealer public_via Dealer)
open KeyChain (publicSide)

section
variable {Y Y' ρ τ γ β δ : Type} {V : Y → Type} {V' : Y' → Type} {h : (x : Y) → ρ → Prog Y' V' (V x × ρ)} {h' : (x : Y) → τ → Prog Y' V' (V x × τ)}
  {now : ρ → PMF γ} {put : ρ → γ → τ}
/-- A step, and then the late draw, is the draw and then the step. -/
def Late (now : ρ → PMF γ) (put : ρ → γ → τ) (u : ρ) (a : Prog Y' V' (β × ρ)) (b : γ → Prog Y' V' (β × τ)) : Prop := ∀ κ : β × τ → Prog Y' V' Prop,
  (a >>= fun r => sample (now r.2) >>= fun g => κ (r.1, put r.2 g)).Same (sample (now u) >>= fun g => b g >>= κ)
theorem Late.serve (e : ∀ x u, Late now put u (h x u) fun g => h' x (put u g)) (p : Prog Y V β) (u : ρ) :
    Late now put u (p.serve h u) fun g => p.serve h' (put u g) := fun κ => by
  induction p using Prog.induction_do generalizing u with
  | hp a => exact .refl _
  | hs _ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact (Prog.Same.right _ fun b => ih b u).trans (.sample_swap _ _ _)
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact (Prog.Same.right (h x u) fun r => ih r.1 r.2).trans (e x u fun r : V x × τ => (k r.1).serve h' r.2 >>= κ)
theorem Late.still {u a b} (q : Prog Y' V' δ) (f : δ → β) (t : δ → ρ) (m : δ → γ → γ) (ea : a = (fun v => (f v, t v)) <$> q)
    (eb : ∀ g, b g = (fun v => (f v, put (t v) (m v g))) <$> q) (law : ∀ v, now (t v) = (now u).map (m v)) : Late now put u a b := fun κ => by
  simp only [ea, eb, bind_map_left, law]
  exact (Prog.Same.right _ fun v => .sample_map _ _ _).trans (Prog.Same.sample_comm _ _ _).symm
theorem Late.drawn {u a b} (q : γ → Prog Y' V' δ) (f : γ → δ → β) (t : γ → δ → ρ) (m : γ → δ → γ)
    (ea : a = sample (now u) >>= fun g => (fun v => (f g v, t g v)) <$> q g) (eb : ∀ g, b g = (fun v => (f g v, put (t g v) (m g v))) <$> q g)
    (law : ∀ g v, now (t g v) = .pure (m g v)) : Late now put u a b := fun κ => by
  simp only [ea, eb, LawfulMonad.bind_assoc, bind_map_left, law]
  exact .right _ fun g => .right _ fun v => .sample_pure _ _
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α K₀ P : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (H : K₀ → P × Fin σ.U × κ.CT → Key) (s : Crs (Program.setup T N C R))
/-- The exchange is a draw, and then a host for the further calls. -/
theorem judged_eq {Z : Type} (F₀ : K₀ → Half κ σ (KeyChain.Context J.plan κ σ Z) → Key) {F : After J.late.Hist α}
    (p : Named.Open (Own.Later J loads F Q) J.engine (Crossed.Asks.Ans J.plan κ σ Z Key) Prop) :
    Crossed.judged party F₀ (named p) = sample drawAll >>= fun w => (Prod.fst <$> p.serve
      (beneath (Own.Later J loads F Q) (dealer (π := J.plan) party F₀ w)) (fun _ => none, fun _ => none)).via Own.inward := by
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [via_map, via_serve, serve_map, serve_serve_pair, named, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  iterate 3 rfl
  · simp only [beneath, dealer, via_map, public_via]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
  · rfl

abbrev Cut (J : Joint (Program.setup T N C R)) := Crossed.Cutter J.plan (Outer J) Outer.Ans Broad
abbrev Both (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) (P : Type) := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key
abbrev One (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) := Crossed.Asks.Ans J.plan κ σ (Sender J κ) Key
abbrev Sides (J : Joint (Program.setup T N C R)) (κ : Capsule K₀) (σ : Slots) := Crossed.Side J.plan → Option (Crossed.Held κ σ)
variable (loads Q) in
def outgoing : (y : Oracle ⊕ Channels.Public κ σ P) →
    Named.Open (Own.Later J loads (real F H) Q) J.engine (Both J κ σ P) (Two Oracle.Ans (Exchanged κ σ P) y)
  | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr y => relabeled .inr (fun y => .ask (.inr (.inl (.inl y))) .ret) y
/-- The host of reading. -/
def opening : (x : Own.Ask J loads (real F H) Q _) → Own.State J loads (real F H) Q →
    Named.Open (Own.Later J loads (real F H) Q) J.engine (Both J κ σ P) (x.Ans (One J κ σ) × Own.State J loads (real F H) Q)
  | .inl (.inl (.base (.inl (.later x)))), ((w, ((m, o, g, k), l), e), p) =>
      (fun r => (some r.1, (w, ((m, o, r.2, k), l), e), p)) <$> (F.answer x g).via (outgoing loads Q H)
  | .inl x, u => Own.host (RX := Both J κ σ P) J loads (real F H) Q L n s (.inl x) u
  | .inr (.inl y), u => (·, u) <$> relabeled .inl (fun y => .ask (.inr (.inl (.inl y))) .ret) y
  | .inr (.inr y), u => (·, u) <$> .ask (.inr (.inl (.inr y))) .ret
abbrev Moving := Prog (Own.Ask J loads (ideal F party G H) Q (Crossed.Side J.plan)) (Own.Ask.Ans fun _ => Unit)
def move (x : (ideal F party G H).Q) (d : (ideal F party G H).R x) : Moving (loads := loads) (F := F) (Q := Q) party G H ((ideal F party G H).R x) :=
  .ask (.inl (.inl (.base (.inl (.later x))))) fun r => .ret (r.getD d)
/-- The host of absorbed. -/
def absorbing : (x : Own.Ask J loads (real F H) Q _) → Sides J κ σ → Moving (loads := loads) (F := F) (Q := Q) party G H (x.Ans (One J κ σ) × Sides J κ σ)
  | .inl (.inl (.base (.inl (.pub z)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.pub z))))) .ret
  | .inl (.inl (.base (.inl (.name s)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.name s))))) .ret
  | .inl (.inl (.base (.inl (.within _ (.inl _))))), t => pure (some none, t)
  | .inl (.inl (.base (.inl (.within s (.inr (.inl x)))))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inl x))))))) .ret
  | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inl x))))))), t =>
      (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inr (.inl x)))))))) .ret
  | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inr x))))))), t =>
      (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inr (.inr x)))))))) .ret
  | .inl (.inl (.base (.inl (.later x)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.later (.inl x)))))) .ret
  | .inl (.inl (.base (.inr x))), t => (·, t) <$> .ask (.inl (.inl (.base (.inr x)))) .ret
  | .inl (.inl (.start j x)), t => (·, t) <$> .ask (.inl (.inl (.start j x))) .ret
  | .inl (.inl (.begin c x)), t => (·, t) <$> .ask (.inl (.inl (.begin c x))) .ret
  | .inl (.inl (.reply c r held sum tags)), t => (·, t) <$> .ask (.inl (.inl (.reply c r held sum tags))) .ret
  | .inl (.inl (.pass c v tags)), t => (·, t) <$> .ask (.inl (.inl (.pass c v tags))) .ret
  | .inl (.inl (.key a i j k)), t => (·, t) <$> .ask (.inl (.inl (.key a i j k))) .ret
  | .inl (.inl (.G x)), t => (·, t) <$> .ask (.inl (.inl (.G x))) .ret
  | .inl (.inr x), t => (·, t) <$> .ask (.inl (.inr x)) .ret
  | .inr (.inl x), t => (·, t) <$> move party G H (.inr x) (opens (fun _ _ => 0) (drawAll (κ := κ) (σ := σ)).support_nonempty.some x)
  | .inr (.inr (s, a, u, c)), t => if Crossed.Free party t s a u then do
      let p := Crossed.held s a u (← move party G H (.inr (.send a)) ((drawAll (κ := κ) (σ := σ)).support_nonempty.some.2 a).1) c
      (·, update t s p) <$> if ∃ q ∈ t s.peer, q.both ≠ p.both then .ask (.inr s) .ret else pure ()
    else pure ((), t)
variable (loads F Q) in
abbrev Left := (Own.State J loads (real F H) Q × Dealer J.plan κ σ (Sender J κ ⊕ P) Key) × Drawn κ σ
variable (loads F Q) in
abbrev Right := Sides J κ σ × Own.State J loads (ideal F party G H) Q
def dealt (w : Drawn κ σ) := beneath (Γ := J.engine) (Own.Later J loads (real F H) Q) (dealer (π := J.plan) party (joint party G H) w)
def left (x : Own.Ask J loads (real F H) Q _) (u : Left loads F Q H) : Cut J (x.Ans (One J κ σ) × Left loads F Q H) :=
  (fun r => (r.1.1, (r.1.2, r.2), u.2)) <$> ((opening L n H s x u.1.1).serve (dealt party G H u.2) u.1.2).via Own.inward
def right (x : Own.Ask J loads (real F H) Q _) (u : Right loads F Q party G H) : Cut J (x.Ans (One J κ σ) × Right loads F Q party G H) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((absorbing party G H x u.1).serve (Own.host J loads (ideal F party G H) Q L n s) u.2).via Own.inward
/-- The answers of the ideal exchange, and the game over them before the draw. -/
def replies (y : Channels.Public κ σ (Sender J κ ⊕ P)) (t : Kept J P κ σ) : Prog Oracle Oracle.Ans (Exchanged κ σ _ y × Kept J P κ σ) :=
  (fun r => (r.1, t.1, r.2)) <$> publicSide (joint party G H) t.1 y t.2
variable (F) in
abbrev eager : After J.late.Hist α := (offering F).under (replies party G H) (drawAll.support_nonempty.some, fun _ => none)
variable (F) in
abbrev first : PMF (eager F party G H).S := drawAll.map fun w => (F.init, w, fun _ => none)
def now (u : Right loads F Q party G H) : PMF (F.S × Kept J P κ σ) := Keygen.Joins.ready (F := eager F party G H) (μ := first F party G H) u.2.1.2.1.1.2.2
def put (u : Right loads F Q party G H) (g : F.S × Kept J P κ σ) : Left loads F Q H :=
  (((rest u.2).beside loads (real F H) Q (g.1, drawAll.support_nonempty.some), u.1, g.2.2), g.2.1)
theorem ready_stores (y) (u : (ideal F party G H).S) : Keygen.Joins.ready (F := eager F party G H) (μ := first F party G H) (stores (F := ideal F party G H) y u) =
    (Keygen.Joins.ready (F := eager F party G H) (μ := first F party G H) u).map (stores (F := eager F party G H) y) := by
  rcases y with _ | y
  · exact (PMF.map_id _).symm
  rcases u with l | g
  · exact (PMF.map_comp ..).symm
  · exact (PMF.pure_map ..).symm
/-- The calls of the later rounds, as the cut game reads them. -/
def inner : (y : (Own.Later J loads (newest J.late.Hist) Q).Z ⊕ Empty ⊕ EngineWire.Read (Program.setup T N C R)) →
    Cut J (Two (Own.Later J loads (newest J.late.Hist) Q).V (Two Empty.elim fun _ => Wide.Ans J.engine) y)
  | .inl z => Own.inward (F := newest _) (loads := loads) (Q := Q) (.inl z) | .inr (.inl e) => e.elim
  | .inr (.inr y) => Own.inward (F := newest _) (loads := loads) (Q := Q) (.inr (.inr y))
theorem raised_left {β : Type} (q : Bare J loads Q β) (w U) : ((q.via (raised J loads (real F H) Q)).serve (dealt party G H w) U).via Own.inward =
    (·, U) <$> q.via inner := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => rcases y with (z | y | y) | e | y <;> first | exact e.elim | exact congrArg (Prog.ask _) (funext fun r => ih _)
omit [AddCommGroup Key] in
theorem raised_right {β : Type} {F : After J.late.Hist α} (q : Bare J loads Q β) : (q.via (raised J loads F Q)).via Own.inward = q.via inner := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => rcases y with (z | y | y) | e | y <;> first | exact e.elim | exact congrArg (Prog.ask _) (funext fun r => ih _)
theorem late_form (x : Step J loads Q) (t c u) {a b}
    (ea : a = (fun r => (r.1, t, r.2)) <$> ((asked J loads (ideal F party G H) Q x).serve (Own.host J loads (ideal F party G H) Q L n s)
      (Rest.beside loads _ Q c u)).via Own.inward)
    (eb : ∀ g : F.S × Kept J P κ σ, b g = (fun r => (r.1.1, (r.1.2, r.2), g.2.1)) <$> (((asked J loads (real F H) Q x).serve
      (Own.host J loads (real F H) Q L n s) (Rest.beside loads _ Q c (g.1, drawAll.support_nonempty.some))).serve (dealt party G H g.2.1) (t, g.2.2)).via Own.inward) :
    Late (now party G H) (put party G H) (t, Rest.beside loads _ Q c u) a b := by
  refine Late.still ((form J loads Q L n s x c).via inner) (·.1) (fun v => (t, v.2.1.beside loads _ Q (stores (F := ideal F party G H) v.2.2 u)))
    (fun v => stores (F := eager F party G H) v.2.2) ?_ (fun g => ?_) fun v => ready_stores party G H ..
  · rw [ea, host_form L n s x c u, via_map, raised_right]
    exact Functor.map_map ..
  · rw [eb]
    erw [host_form (F := real F H) L n s x c, serve_map, via_map, raised_left, Functor.map_map, Functor.map_map]
    refine congrArg₂ (· <$> ·) (funext ?_) rfl
    rintro ⟨_, _, _ | _⟩ <;> rfl
/-- A call of an oracle of signing, in the cut game. -/
def ora (z : Oracle) : Cut J z.Ans := .ask (.inl (.inl (.inl (.inl z)))) .ret
def host (y : Oracle ⊕ Channels.Public κ σ (Sender J κ ⊕ P)) (t : Kept J P κ σ) :
    Prog Oracle Oracle.Ans (Two Oracle.Ans (Exchanged κ σ _) y × Kept J P κ σ) :=
  match y, t with | .inl z, t => (·, t) <$> call z | .inr y, t => replies party G H y t
def wider : (y : Oracle ⊕ Channels.Public κ σ P) → Prog _ (Two Oracle.Ans (Exchanged κ σ (Sender J κ ⊕ P))) (Two Oracle.Ans (Exchanged κ σ P) y)
  | .inl z => call (Sum.inl z) | .inr y => relabeled .inr (fun y => call (Sum.inr y)) y
theorem side_left (y : Channels.Public κ σ (Sender J κ ⊕ P)) (w t O) :
    (dealt (loads := loads) (F := F) (Q := Q) party G H w (.inr (.inl (.inl y))) (t, O)).via Own.inward =
      (fun r => (r.1, t, r.2.2)) <$> (replies party G H y (w, O)).via ora := by
  simp only [dealt, beneath, dealer, replies, via_map, public_via, Functor.map_map]
theorem keys_stay (y) (t : Kept J P κ σ) : replies party G H y t = (fun r => (r.1, t.1, r.2.2)) <$> replies party G H y t := by
  rw [replies, Functor.map_map]
/-- The later game's own calls meet the same exchange on both sides. -/
theorem same_exchange {β : Type} (q : Prog _ (Two Oracle.Ans (Exchanged κ σ P)) β) (w t O) :
    ((q.via (outgoing loads Q H)).serve (dealt (F := F) party G H w) (t, O)).via Own.inward =
      (fun r => (r.1, t, r.2.2)) <$> ((q.via wider).serve (host party G H) (w, O)).via ora ∧
    (q.via wider).serve (host party G H) (w, O) = (fun r => (r.1, w, r.2.2)) <$> (q.via wider).serve (host party G H) (w, O) := by
  induction q using Prog.induction_do generalizing O with
  | hp a => exact ⟨rfl, rfl⟩
  | hs _ l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact ⟨bind_congr fun b => (ih b O).1, bind_congr fun b => (ih b O).2⟩
  | hc x k ih =>
    have e : ((outgoing loads Q H x).serve (dealt (F := F) party G H w) (t, O)).via Own.inward =
        (fun r => (r.1, t, r.2.2)) <$> ((wider x).serve (host party G H) (w, O)).via ora ∧
        (wider x).serve (host party G H) (w, O) = (fun r => (r.1, w, r.2.2)) <$> (wider x).serve (host party G H) (w, O) := by
      rcases x with z | _ | _ | _
      · exact ⟨rfl, rfl⟩
      all_goals
        refine ⟨(congrArg (Prog.via _) (serve_call ..)).trans ((side_left ..).trans (congrArg (_ <$> Prog.via _ ·) (serve_call (host party G H) (.inr _) _).symm)),
          (serve_call ..).trans ((keys_stay ..).trans (congrArg _ (serve_call (host party G H) (.inr _) _).symm))⟩
    simp only [via_bind, via_call, serve_seq, _root_.map_bind]
    rw [e.1, e.2]
    simp only [via_map, bind_map_left, Functor.map_map]
    exact ⟨bind_congr fun r => (ih r.1 _).1, bind_congr fun r => (ih r.1 _).2⟩
omit [AddCommGroup Key] in
theorem ask_cut {F : After J.late.Hist α} {β : Type} (x : F.Q) (f : Option (F.R x) → β) (c : Rest J) (u : F.S) :
    ((Prog.ask (.inl (.inl (.base (.inl (.later x))))) fun r => .ret (f r) : Prog (Own.Ask J loads F Q (Crossed.Side J.plan)) (Own.Ask.Ans fun _ => Unit) β).serve
      (Own.host J loads F Q L n s) (c.beside loads F Q u)).via Own.inward =
      (fun r => (f (some r.1), c.beside loads F Q r.2)) <$> (F.answer x u).via ora := by
  have e : Own.host (RX := fun _ : Crossed.Side J.plan => Unit) J loads F Q L n s (.inl (.inl (.base (.inl (.later x))))) (c.beside loads F Q u) =
      (fun r => (r.1, r.2, c.passes)) <$> Named.host J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl (.inl (.base (.inl (.later x)))))
        (c.net, ((c.name, c.owner, u), c.sittings), c.tossed) := rfl
  erw [net_base] at e
  refine (congrArg (fun q => Prog.via _ (Prog.bind q _)) e).trans ?_
  dsimp only
  generalize F.answer x u = q
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
omit [AddCommGroup Key] in
theorem drawn_cut {γ β S S' δ : Type} (μ : PMF γ) (a : γ → Prog Oracle Oracle.Ans (β × S)) (m : β × S → S') (f : β × S' → δ) :
    f <$> ((sample μ >>= fun g => a g >>= fun r => pure (r.1, m r)).via ora : Cut J _) =
      sample μ >>= fun g => (fun r => f (r.1, m r)) <$> (a g).via ora := by
  simp only [via_bind, via_sample, via_map, _root_.map_bind, bind_pure_comp, Functor.map_map]
theorem eager_own (y : F.Q) (g) : (eager F party G H).answer (.inl y) g =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((F.answer y g.1).via wider).serve (host party G H) g.2 := by
  show _ <$> Prog.serve _ (Prog.via _ _) _ = _
  congr 2
  funext x _; cases x <;> rfl
theorem eager_side (y g) : (eager F party G H).answer (.inr y) g =
    (fun r => (r.1, g.1, r.2)) <$> (relabeled .inl (fun y => call (Sum.inr y)) y).serve (host party G H) g.2 := by
  have e : (eager F party G H).answer (.inr y) g = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((·, g.1) <$> relabeled .inl (fun y => call (Sum.inr y)) y).serve (host party G H) g.2 := by
    show _ <$> Prog.serve _ _ _ = _
    congr 2
    funext x _; cases x <;> rfl
  rw [e, serve_map]
  exact Functor.map_map ..
theorem eager_last (a g) : (eager F party G H).last a g = Prod.fst <$> ((F.last a g.1).via wider).serve (host party G H) g.2 := by
  show _ <$> Prog.serve _ (Prog.via _ _) _ = _
  congr 2
  funext x _; cases x <;> rfl
def upd (t : Sides J κ σ) (d : Crossed.Side J.plan) (p : Crossed.Held κ σ) : Sides J κ σ := @update _ _ (Classical.decEq _) t d (some p)
omit [AddCommGroup Key] in
theorem update_upd {i} (t : Sides J κ σ) (d p) : @update _ _ i t d (some p) = upd t d p := by rw [upd, Subsingleton.elim i]
variable {t : Sides J κ σ} {c : Rest J} {u : (ideal F party G H).S}
theorem side_right (y : Channels.Public κ σ (Sender J κ)) (d) :
    ((move party G H (.inr y) d).serve (Own.host J loads (ideal F party G H) Q L n s) (c.beside loads _ Q u)).via Own.inward =
      sample (Keygen.Joins.ready (F := eager F party G H) (μ := first F party G H) u) >>= fun g =>
        (fun r => (r.1, c.beside loads (ideal F party G H) Q (.inr (g.1, g.2.1, r.2.2)))) <$>
          ((relabeled .inl (fun y => call (Sum.inr y)) y).serve (host party G H) g.2).via ora := by
  refine (ask_cut L n s (F := ideal F party G H) (.inr y) (·.getD d) c u).trans ((drawn_cut _ ((eager F party G H).answer (.inr y))
    (fun r => Sum.inr r.2) _).trans (bind_congr fun g => ?_))
  rw [eager_side]
  rcases y with _ | _ | _
  iterate 2 rfl
  show _ <$> Prog.via _ (_ <$> Prog.serve (host party G H) (call _) g.2) = _ <$> Prog.via _ (Prog.serve (host party G H) (call _) g.2)
  rw [serve_call, host, keys_stay]
  generalize replies party G H _ g.2 = q
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
abbrev Steps (x : Own.Ask J loads (real F H) Q (Crossed.Asks J.plan κ σ (Sender J κ))) (u : Right loads F Q party G H) : Prop :=
  Late (now party G H) (put party G H) u (right L n party G H s x u) fun g => left L n party G H s x (put party G H u g)
theorem plain {β : Type} (q : Moving (loads := loads) (F := F) (Q := Q) party G H β) (v) : (fun r => (r.1.1, r.1.2, r.2)) <$>
    (((·, t) <$> q).serve (Own.host J loads (ideal F party G H) Q L n s) v).via Own.inward =
    (fun r => (r.1, t, r.2)) <$> (q.serve (Own.host J loads (ideal F party G H) Q L n s) v).via Own.inward := by
  rw [serve_map, via_map, Functor.map_map]
theorem same {x : Own.Ask J loads (real F H) Q _} (g : F.S × Kept J P κ σ) {v} :
    (fun r => (r.1.1, (r.1.2, r.2), g.2.1)) <$> ((Own.host (RX := Both J κ σ P) J loads (real F H) Q L n s x v).serve (dealt party G H g.2.1) (t, g.2.2)).via
      Own.inward = (fun r => (r.1.1, (r.1.2, r.2), g.2.1)) <$> (((call x).serve (Own.host J loads (real F H) Q L n s) v).serve
        (dealt party G H g.2.1) (t, g.2.2)).via Own.inward := by rw [serve_call]
attribute [local irreducible] Named.host in
theorem steps_unfit (d y) : Steps L n party G H s (.inl (.inl (.base (.inl (.within d (.inl y)))))) (t, c.beside loads _ Q u) := by
  refine Late.still (pure ()) (fun _ => some none) (fun _ => (t, c.beside loads _ Q u)) (fun _ => id) rfl (fun g => ?_) fun _ => (PMF.map_id _).symm
  have e := net_base (RX := Both J κ σ P) J loads (real F H) Q L n s (.within d (.inl y)) c.net
    (((c.name, c.owner, g.1, drawAll.support_nonempty.some), c.sittings), c.tossed)
  have e' : (many J.late T N C loads (real F H) Q).answer (.within d (.inl y)) ((c.name, c.owner, g.1, drawAll.support_nonempty.some), c.sittings) =
      pure (none, (c.name, c.owner, g.1, drawAll.support_nonempty.some), c.sittings) := by
    dsimp only; split
    exacts [if_neg id, rfl]
  rw [e'] at e
  exact congrArg (fun q => (fun r => (r.1.1, (r.1.2, r.2), g.2.1)) <$>
    (((fun r => (r.1, r.2, c.passes)) <$> q).serve (dealt party G H g.2.1) (t, g.2.2)).via Own.inward) e
attribute [local irreducible] Own.host in
theorem steps_later (y) : Steps L n party G H s (.inl (.inl (.base (.inl (.later y))))) (t, c.beside loads _ Q u) := by
  refine Late.drawn (fun g => (((F.answer y g.1).via wider).serve (host party G H) g.2).via ora) (fun _ v => some v.1.1)
    (fun g v => (t, c.beside loads _ Q (.inr (v.1.2, g.2.1, v.2.2)))) (fun g v => (v.1.2, g.2.1, v.2.2)) ?_ (fun g => ?_) fun _ _ => rfl
  · refine (congrArg _ (ask_cut L n s (F := ideal F party G H) (.inl y) (·, t) c u)).trans ((Functor.map_map ..).trans
      ((drawn_cut _ ((eager F party G H).answer (.inl y)) (fun r => Sum.inr r.2) _).trans (bind_congr fun g => ?_)))
    erw [eager_own, (same_exchange (loads := loads) (F := F) (Q := Q) party G H (F.answer y g.1) g.2.1 t g.2.2).2]
    generalize Prog.serve (host party G H) _ (g.2.1, g.2.2) = q
    induction q with
    | ret a => rfl
    | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  · show _ <$> Prog.via _ (Prog.serve (dealt party G H g.2.1) (_ <$> (F.answer y g.1).via (outgoing loads Q H)) (t, g.2.2)) = _
    rw [serve_map, via_map, (same_exchange party G H (F.answer y g.1) g.2.1 t g.2.2).1, Functor.map_map, Functor.map_map]
    rfl
attribute [local irreducible] Own.host in
theorem steps_side (y) : Steps L n party G H s (.inr (.inl y)) (t, c.beside loads _ Q u) := by
  refine Late.drawn (fun g => ((relabeled .inl (fun y => call (Sum.inr y)) y).serve (host party G H) g.2).via ora) (fun _ v => v.1)
    (fun g v => (t, c.beside loads _ Q (.inr (g.1, g.2.1, v.2.2)))) (fun g v => (g.1, g.2.1, v.2.2)) ?_ (fun g => ?_) fun _ _ => rfl
  · show _ <$> Prog.via _ (Prog.serve _ (_ <$> move party G H (.inr y) _) (c.beside loads _ Q u)) = _
    erw [serve_map, via_map, side_right, Functor.map_map, _root_.map_bind]
    exact bind_congr fun g => Functor.map_map ..
  · rcases y with _ | _ | _
    iterate 2 rfl
    show _ <$> Prog.via _ (Prog.serve (dealt party G H g.2.1) (_ <$> call _) (t, g.2.2)) = _ <$> Prog.via _ (Prog.serve (host party G H) (call _) g.2)
    rw [serve_map, serve_call, serve_call, via_map, side_left]
    simp only [Functor.map_map]; rfl
attribute [local irreducible] Own.host in
theorem steps_give (d a i b) : Steps L n party G H s (.inr (.inr (d, a, i, b))) (t, c.beside loads _ Q u) := by
  by_cases h : Crossed.Free party t d a i
  swap
  · refine Late.still (pure ()) (fun _ => ()) (fun _ => (t, c.beside loads _ Q u)) (fun _ => id) ?_ (fun g => ?_) fun _ => (PMF.map_id _).symm
    · rw [right, absorbing, if_neg h]; rfl
    · show _ <$> Prog.via _ (Prog.via _ (dealer party _ _ (.inr (d, a, i, b)) (t, _)) >>= _) = _
      rw [dealer, if_neg h]; rfl
  refine Late.drawn (fun g => if ∃ q ∈ t d.peer, q.both ≠ (Crossed.held d a i (g.2.1.2 a).1 b).both then .ask (.inr (.inl d)) .ret else pure ())
    (fun _ _ => ()) (fun g _ => (upd t d (Crossed.held d a i (g.2.1.2 a).1 b), c.beside loads _ Q (.inr g))) (fun g _ => g) ?_ (fun g => ?_) fun _ _ => rfl
  · rw [right, absorbing, if_pos h]
    simp only [update_upd]
    erw [serve_seq, via_bind, side_right]
    refine congrArg (Prog.draw _) (funext fun g => ?_)
    show _ <$> Prog.via _ (Prog.serve _ (_ <$> if ∃ q ∈ t d.peer, q.both ≠ (Crossed.held d a i (g.2.1.2 a).1 b).both then _ else _) _) =
      _ <$> if ∃ q ∈ t d.peer, q.both ≠ (Crossed.held d a i (g.2.1.2 a).1 b).both then _ else _
    split_ifs
    · unfold Own.host; rfl
    · rfl
  · show _ <$> Prog.via _ (Prog.via _ (dealer party _ _ (.inr (d, a, i, b)) (t, _)) >>= _) = _
    rw [dealer, if_pos h]
    simp only [update_upd]
    show _ <$> Prog.via _ (Prog.via _ (_ <$> if ∃ q ∈ t d.peer, q.both ≠ (Crossed.held d a i (g.2.1.2 a).1 b).both then _ else _) >>= _) = _
    split_ifs <;> rfl
attribute [local irreducible] Own.host Late in
theorem steps (x) (v : Right loads F Q party G H) : Steps L n party G H s x v := by
  obtain ⟨t, ⟨w, ⟨⟨m, o, u⟩, l⟩, e⟩, p⟩ := v
  let c : Rest J := ⟨w, m, o, l, e, p⟩
  rcases x with ((y | ⟨j, d⟩ | ⟨k, ns⟩ | ⟨k, r, h, v, d⟩ | ⟨k, v, tags⟩ | y | ⟨a, i, j, k⟩) | y) | y | ⟨d, a, i, b⟩
  · rcases y with (z | d | ⟨d, y | z | z | z⟩ | y) | y
    · exact late_form L n party G H s (.inl (.inl (.base (.inl (.pub z))))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inl (.pub z)))))) _) fun g => same L n party G H s g
    · exact late_form L n party G H s (.inl (.inl (.base (.inl (.name d))))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inl (.name d)))))) _) fun g => same L n party G H s g
    · exact steps_unfit (c := c) L n party G H s d y
    · exact late_form L n party G H s (.inl (.inl (.base (.inl (.within d (.inr (.inl z))))))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inl (.within d (.inr (.inl z)))))))) _) fun g => same L n party G H s g
    · exact late_form L n party G H s (.inl (.inl (.base (.inl (.within d (.inr (.inr (.inl z)))))))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inl (.within d (.inr (.inr (.inl z))))))))) _) fun g => same L n party G H s g
    · exact late_form L n party G H s (.inl (.inl (.base (.inl (.within d (.inr (.inr (.inr z)))))))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inl (.within d (.inr (.inr (.inr z))))))))) _) fun g => same L n party G H s g
    · exact steps_later (c := c) L n party G H s y
    · exact late_form L n party G H s (.inl (.inl (.base (.inr y)))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.base (.inr y))))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.start j d))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.start j d)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.begin k ns))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.begin k ns)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.reply k r h v d))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.reply k r h v d)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.pass k v tags))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.pass k v tags)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.G y))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.G y)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inl (.key a i j k))) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inl (.key a i j k)))) _) fun g => same L n party G H s g
  · exact late_form L n party G H s (.inl (.inr y)) t c u
        (plain L n party G H s (asked J loads _ Q (.inl (.inr y))) _) fun g => same L n party G H s g
  · exact steps_side (c := c) L n party G H s y
  · exact steps_give (c := c) L n party G H s d a i b
end Graupel.Keygen.Links.Joins.OneKey
