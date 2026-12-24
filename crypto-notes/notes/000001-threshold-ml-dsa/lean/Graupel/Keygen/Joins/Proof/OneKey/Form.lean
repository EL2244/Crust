import Graupel.Keygen.Joins.Proof.OneKey.Faces
import Graupel.Keygen.Joins.Proof.Own.Top
/-! # A move that is no move of the later game has one form for all later games -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Program (rules)
open Links.Own (via_mapM)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {α : Type}
  (F : After J.late.Hist α) (Q : ℕ) (L : Limits) (n : ℕ) {X : Type} {RX : X → Type} (s : Crs (Program.setup T N C R))

/-- The later game that keeps the newest store. -/
@[reducible] def newest (D : Type) : After D Unit :=
  { S := Option (Stored D), Q := Empty, R := Empty.elim, isOracle := nofun, init := none, answer := nofun, store y _ := some y, last _ _ := pure True }
/-- The state of the game but for the later game. -/
structure Rest where
  (net : EngineWire.Whole J.engine) (name : J.late.Name) (owner : Option J.late.Name) (sittings : List (J.late.Name × Sitting J.late))
  (tossed : Moulin.Engine.Tossed (Program.setup T N C R)) (passes : J.late.Name × Party → Option (List J.late.Past))
variable {J} in
abbrev Rest.beside (c : Rest J) (g : F.S) : Own.State J loads F Q := ((c.net, ((c.name, c.owner, g), c.sittings), c.tossed), c.passes)
variable {J loads F Q} in
def rest (u : Own.State J loads F Q) : Rest J := ⟨u.1.1, u.1.2.1.1.1, u.1.2.1.1.2.1, u.1.2.1.2, u.1.2.2, u.2⟩
abbrev Step := (Move (face J loads (newest J.late.Hist) Q) J.engine ⊕ Small J.engine) ⊕ Empty
/-- The same move before F. -/
def asked : (x : Step J loads Q) → Prog (Own.Ask J loads F Q X) (Own.Ask.Ans RX) (Own.Ask.Ans (X := Empty) Empty.elim x)
  | .inl (.inl (.base (.inl (.pub z)))) => .ask (.inl (.inl (.base (.inl (.pub z))))) .ret
  | .inl (.inl (.base (.inl (.name t)))) => .ask (.inl (.inl (.base (.inl (.name t))))) .ret
  | .inl (.inl (.base (.inl (.within _ (.inl e))))) => e.elim
  | .inl (.inl (.base (.inl (.within t (.inr (.inl x)))))) => .ask (.inl (.inl (.base (.inl (.within t (.inr (.inl x))))))) .ret
  | .inl (.inl (.base (.inl (.within t (.inr (.inr (.inl x))))))) => .ask (.inl (.inl (.base (.inl (.within t (.inr (.inr (.inl x)))))))) .ret
  | .inl (.inl (.base (.inl (.within t (.inr (.inr (.inr x))))))) => .ask (.inl (.inl (.base (.inl (.within t (.inr (.inr (.inr x)))))))) .ret
  | .inl (.inl (.base (.inl (.later e)))) => e.elim
  | .inl (.inl (.base (.inr x))) => .ask (.inl (.inl (.base (.inr x)))) .ret
  | .inl (.inl (.start j x)) => .ask (.inl (.inl (.start j x))) .ret
  | .inl (.inl (.begin c x)) => .ask (.inl (.inl (.begin c x))) .ret
  | .inl (.inl (.reply c r held sum tags)) => .ask (.inl (.inl (.reply c r held sum tags))) .ret
  | .inl (.inl (.pass c v tags)) => .ask (.inl (.inl (.pass c v tags))) .ret
  | .inl (.inl (.key a i j k)) => .ask (.inl (.inl (.key a i j k))) .ret
  | .inl (.inl (.G x)) => .ask (.inl (.inl (.G x))) .ret
  | .inl (.inr x) => .ask (.inl (.inr x)) .ret
  | .inr e => e.elim
abbrev Bare := Named.Open (Own.Later J loads (newest J.late.Hist) Q) J.engine (X := Empty) Empty.elim
def raised : (y : (Own.Later J loads (newest J.late.Hist) Q).Z ⊕ Empty ⊕ EngineWire.Read (Program.setup T N C R)) → Named.Open (Own.Later J loads F Q) J.engine RX
    (Two (Own.Later J loads (newest J.late.Hist) Q).V (Two Empty.elim fun _ => Wide.Ans J.engine) y)
  | .inl z => .ask (.inl z) .ret | .inr (.inl e) => e.elim | .inr (.inr y) => .ask (.inr (.inr y)) .ret
def stores {D : Type} {F : After D α} (y : Option (Stored D)) (g : F.S) : F.S := y.elim g (F.store · g)

theorem net_base (y w k) : Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl (.inl (.base (.inl y)))) (w, k) =
    (fun r => (some r.1, w, r.2, k.2)) <$> ((many J.late T N C loads F Q).answer y k.1).via fun y => .ask (.inl y) .ret := by
  rw [Named.host, Active.lines_base (F := face J loads F Q) (x := .inl y) _ _ _ _ rfl, Apart.ask_serve, Named.atop, Moulin.Engine.After.around]
  erw [via_map]
  exact (Functor.map_map ..).trans (Functor.map_map ..)
theorem sit_form {Λ : Tools} {F : After Λ.Hist α} (i o y g) : sit Λ T N C loads F (.inr (.inr (.inr (i, o)))) y g =
    (fun r => (r.1, r.2.1, stores r.2.2 g)) <$> sit Λ T N C loads (newest _) (.inr (.inr (.inr (i, o)))) y none := by
  simp only [sit, wire, front]
  split_ifs
  swap; · rfl
  erw [serve_map, serve_map, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
  refine congrArg₂ (· <$> ·) (funext ?_) rfl
  rintro ⟨⟨_, _ | _, _⟩, _⟩ <;> rfl
theorem order_form {Λ : Tools} {F : After Λ.Hist α} (t i o m w g l) :
    (many Λ T N C loads F Q).answer (.within t (.inr (.inr (.inr (i, o))))) ((m, w, g), l) =
      (fun r => (r.1, (r.2.1.1, r.2.1.2.1, stores r.2.1.2.2 g), r.2.2)) <$>
        (many Λ T N C loads (newest _) Q).answer (.within t (.inr (.inr (.inr (i, o))))) ((m, w, none), l) := by
  dsimp only
  split
  swap; · rfl
  have e : Call.Fits (F := F) t (.inr (.inr (.inr (i, o)))) = Call.Fits (F := newest _) t (.inr (.inr (.inr (i, o)))) := by cases o <;> rfl
  rw [e]
  split_ifs
  swap; · rfl
  rw [sit_form]
  generalize sit Λ T N C loads (newest _) _ _ _ = q
  refine (Functor.map_map ..).trans (Eq.trans (congrArg (· <$> q) (funext fun r => ?_)) (Functor.map_map ..).symm)
  dsimp only
  split_ifs <;> rfl
/-- The form of a move: its reply, the rest of the state, and the store that it hands on. -/
def form (x : Step J loads Q) (c : Rest J) : Bare J loads Q (Own.Ask.Ans (X := Empty) Empty.elim x × Rest J × Option (Stored J.late.Hist)) :=
  (fun r => (r.1, rest r.2, r.2.1.2.1.1.2.2)) <$> Own.host J loads (newest _) Q L n s x (c.beside loads (newest _) Q none)
/-- The move x before F has the form of the move y. -/
def Formed {β : Type} (p : Named.Open (Own.Later J loads F Q) J.engine RX (β × Own.State J loads F Q))
    (q : Bare J loads Q (β × Own.State J loads (newest J.late.Hist) Q)) (g : F.S) : Prop :=
  p = (fun r => (r.1, r.2.1.beside loads F Q (stores r.2.2 g))) <$>
    ((fun r => (r.1, rest r.2, r.2.1.2.1.1.2.2)) <$> q).via (raised J loads F Q)
variable {J loads F Q} {w : EngineWire.Whole J.engine} {m o l e p} {g : F.S}
theorem formed_base {β : Type} {a : Base J.late (β × (J.late.Name × Option J.late.Name × F.S) × List (J.late.Name × Sitting J.late))}
    {b : Base J.late (β × (J.late.Name × Option J.late.Name × Option (Stored J.late.Hist)) × List (J.late.Name × Sitting J.late))}
    (h : a = (fun r => (r.1, (r.2.1.1, r.2.1.2.1, stores r.2.1.2.2 g), r.2.2)) <$> b) :
    Formed (RX := RX) J loads F Q ((fun r => (r.1, r.2, p)) <$> (fun r => (some r.1, w, r.2, e)) <$> a.via fun y => .ask (.inl y) .ret)
      ((fun r => (r.1, r.2, p)) <$> (fun r => (some r.1, w, r.2, e)) <$> b.via fun y => .ask (.inl y) .ret) g := by
  subst h
  induction b with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext ih)
theorem formed_calm (x) : Formed (RX := RX) J loads F Q ((fun r => (r.1, r.2, p)) <$> (fun r => (r.1, r.2, ((m, o, g), l), e)) <$>
      Faces.calm (rules T N C R n) L s J.wider (fun y => .ask (.inr (.inr y)) .ret) x w)
    ((fun r => (r.1, r.2, p)) <$> (fun r => (r.1, r.2, ((m, o, none), l), e)) <$>
      Faces.calm (rules T N C R n) L s J.wider (fun y => .ask (.inr (.inr y)) .ret) x w) g := by
  unfold Faces.calm
  generalize Named.lines J.wider (rules T N C R n) L s x w = q
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih =>
    rcases y with (e | _ | e) | y
    exacts [e.elim, congrArg (Prog.draw _) (funext ih), e.elim, congrArg (Prog.ask _) (funext ih)]
theorem seq_form {Y Y' β γ δ ε : Type} {V : Y → Type} {V' : Y' → Type} {h : (y : Y) → Prog Y' V' (V y)} {a : Prog Y' V' β} {b : Prog Y V β}
    {f : β → ε} {f' : β → γ} {u : γ → δ} {u' : δ → ε} (e : a = b.via h) (e' : ∀ t, f t = u' (u (f' t))) :
    (a >>= fun t => pure (f t)) = u' <$> (u <$> (b >>= fun t => pure (f' t))).via h := by
  simp only [e, e', via_map, bind_pure_comp, Functor.map_map]
theorem formed_pass (c v tags) : Formed (RX := RX) J loads F Q
    (Own.host J loads F Q L n s (.inl (.inl (.pass c v tags))) ((w, ((m, o, g), l), e), p))
    (Own.host J loads (newest _) Q L n s (.inl (.inl (.pass c v tags))) ((w, ((m, o, none), l), e), p)) g := by
  simp only [Formed, Own.host]
  split
  swap; · rfl
  split
  swap; · rfl
  split_ifs
  swap; · rfl
  refine seq_form ((congrArg (List.mapM · _) (funext fun j => ?_)).trans (via_mapM ..).symm) fun t => ?_
  · unfold Own.expected; dsimp only; split_ifs <;> rfl
  · split_ifs <;> rfl
theorem Formed.cast {β : Type} {a a' : Named.Open (Own.Later J loads F Q) J.engine RX (β × Own.State J loads F Q)} {b b'}
    (h : Formed J loads F Q a' b' g) (e : a = a') (e' : b = b') : Formed J loads F Q a b g := e ▸ e' ▸ h
theorem Formed.net {β : Type} {a a' : Named.Open (Own.Later J loads F Q) J.engine RX (β × EngineWire.Whole J.engine × (Own.Later J loads F Q).σ)}
    {b b' : Bare J loads Q (β × EngineWire.Whole J.engine × (Own.Later J loads (newest J.late.Hist) Q).σ)}
    (h : Formed J loads F Q ((fun r => (r.1, r.2, p)) <$> a') ((fun r => (r.1, r.2, p)) <$> b') g) (e : a = a') (e' : b = b') :
    Formed J loads F Q ((fun r => (r.1, r.2, p)) <$> a) ((fun r => (r.1, r.2, p)) <$> b) g := e ▸ e' ▸ h
attribute [local irreducible] Named.host Formed Faces.calm in
theorem host_form (x : Step J loads Q) (c : Rest J) (g : F.S) :
    Formed J loads F Q ((asked (RX := RX) J loads F Q x).serve (Own.host J loads F Q L n s) (c.beside loads F Q g))
      (Own.host J loads (newest _) Q L n s x (c.beside loads (newest _) Q none)) g := by
  obtain ⟨w, m, o, l, e, p⟩ := c
  have up {Y : Type} {RY : Y → Type} {γ : Type} (F' : After J.late.Hist γ) (x k) := Faces.host_up (RX := RY) (face J loads F' Q) (rules T N C R n) L s J.wider
    (Own.Later J loads F' Q) x w k
  have order (t i a) := Formed.net (formed_base (RX := RX) (w := w) (e := e) (p := p) (order_form loads Q t i a m o g l))
    (net_base J loads F Q L n s (.within t (.inr (.inr (.inr (i, a))))) w (((m, o, g), l), e))
    (net_base J loads (newest _) Q L n s (.within t (.inr (.inr (.inr (i, a))))) w (((m, o, none), l), e))
  rcases x with ((y | ⟨j, t⟩ | ⟨c, ns⟩ | ⟨c, r, h, u, t⟩ | ⟨c, v, tags⟩ | y | ⟨a, i, j, k⟩) | y) | y
  case inr => exact y.elim
  case inl.inl.base =>
    rcases y with (z | t | ⟨t, y | z | z | ⟨i, a⟩⟩ | y) | y
    case inl.within.inl => exact y.elim
    case inl.later => exact y.elim
    all_goals refine Formed.cast ?_ (serve_call ..) rfl
    · exact .net (formed_base (by rfl)) (net_base J loads F Q L n s (.pub z) w (((m, o, g), l), e))
        (net_base J loads (newest _) Q L n s (.pub z) w (((m, o, none), l), e))
    · unfold Formed; rfl
    iterate 2
      refine Formed.net (formed_base ?_) (net_base J loads F Q L n s (.within t _) w (((m, o, g), l), e))
        (net_base J loads (newest _) Q L n s (.within t _) w (((m, o, none), l), e))
      dsimp only
      split
      swap; · rfl
      erw [if_pos trivial, if_pos trivial]
      refine congrArg (Prog.ask _) (funext fun r => ?_)
      show Prog.ret _ = Prog.ret _
      dsimp only
      split_ifs <;> rfl
    · cases a with
      | begin =>
        simp only [Own.host]
        cases p (t, i)
        exacts [by unfold Formed; rfl, order ..]
      | reply => exact order ..
    · refine Formed.net (a' := pure (none, w, ((m, o, g), l), e)) (b' := pure (none, w, ((m, o, none), l), e)) (by unfold Formed; rfl) ?_ ?_
      · rw [Named.host, Links.Split.lines_inner (F := face J loads F Q) (x := .inr y) _ _ _ _ nofun]; rfl
      · rw [Named.host, Links.Split.lines_inner (F := face J loads (newest _) Q) (x := .inr y) _ _ _ _ nofun]; rfl
  all_goals refine Formed.cast ?_ (serve_call ..) rfl
  case inl.inl.pass => exact formed_pass (F := F) L n s c v tags
  · exact .net (formed_calm L n s (.inl (.start j t))) ((serve_call ..).symm.trans (up F (.inl (.start j t)) _)) ((serve_call ..).symm.trans (up (newest _) (.inl (.start j t)) _))
  · exact .net (formed_calm L n s (.inl (.begin c ns))) ((serve_call ..).symm.trans (up F (.inl (.begin c ns)) _)) ((serve_call ..).symm.trans (up (newest _) (.inl (.begin c ns)) _))
  · exact .net (formed_calm L n s (.inl (.reply c r h u t))) ((serve_call ..).symm.trans (up F (.inl (.reply c r h u t)) _)) ((serve_call ..).symm.trans (up (newest _) (.inl (.reply c r h u t)) _))
  · exact .net (formed_calm L n s (.inl (.G y))) ((serve_call ..).symm.trans (up F (.inl (.G y)) _)) ((serve_call ..).symm.trans (up (newest _) (.inl (.G y)) _))
  · exact .net (formed_calm L n s (.inl (.key a i j k))) ((serve_call ..).symm.trans (up F (.inl (.key a i j k)) _)) ((serve_call ..).symm.trans (up (newest _) (.inl (.key a i j k)) _))
  · exact .net (formed_calm L n s (.inr y)) ((serve_call ..).symm.trans (up F (.inr y) _)) ((serve_call ..).symm.trans (up (newest _) (.inr y) _))
end Graupel.Keygen.Links.Joins.OneKey
