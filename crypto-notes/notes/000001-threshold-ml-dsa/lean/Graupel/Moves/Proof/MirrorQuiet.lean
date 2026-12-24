import Graupel.Adaptive.Whole.Proof.MirrorCellsQuiet
import Graupel.Moves.Proof.MirrorTidy
/-! # Across resharing: the steps of both sides draw nothing but the string -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.Aid
open Graupel.Falls.Wide (noDraw_ite noDraw_elim)
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each draw of the program is that of a string. -/
def Strung : Prog Q R α → Prop
  | .ret _ => True
  | .draw (β := β) _ k => Seed = β ∧ ∀ b, Strung (k b)
  | .ask _ k => ∀ r, Strung (k r)
theorem strung_of {p : Prog Q R α} (h : NoDraw p) : Strung p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem Strung.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Strung p) (h' : ∀ a, Strung (f a)) : Strung (p >>= f) := by
  show Strung (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact fun r => ih r (h r)
theorem Strung.map {p : Prog Q R α} (f : α → β) (h : Strung p) : Strung (f <$> p) := h.bind fun _ => trivial
theorem Strung.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Strung p) (hr : ∀ x, NoDraw (r x)) : Strung (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact (strung_of (hr x)).bind fun v => ih v (h v)
theorem Strung.fed {p : Prog Q R α} (h : Strung p) (z) : NoDraw (fed z p) := by
  induction p with
  | ret a => trivial
  | draw p k ih => rw [Moves.fed, dif_pos h.1]; exact ih _ (h.2 _)
  | ask x k ih => exact fun r => ih r (h r)
theorem strung_sign (s : State E) (r x) : Strung (step s r x) := by
  rcases Falls.Mirror.stepWith_cases s r x with ⟨t, e, rfl⟩ | ⟨h, -⟩
  · simp only [step, e]; split_ifs
    exacts [⟨rfl, fun _ _ _ _ => trivial⟩, trivial]
  · exact strung_of (Falls.Mirror.noDraw_step s r h)
theorem noDraw_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Reshare.Steps E L CT α} (h : ∀ k, NoDraw (f k)) : NoDraw (whenever p f) :=
  noDraw_each fun _ => noDraw_ite (noDraw_map _ (h _)) trivial
theorem noDraw_tags (r) (o : Role L) (P rid name view) : NoDraw (o.tags (E := E) (CT := CT) r P rid name view) :=
  noDraw_whenever fun _ => noDraw_call _
theorem noDraw_heard (r) (o : Role L) (P rid name view t) : NoDraw (o.heard (E := E) (CT := CT) r P rid name view t) :=
  noDraw_map _ (noDraw_whenever fun _ => noDraw_call _)
theorem noDraw_advance (c : Core E L) (r) (x : Msg CT) : NoDraw (advance c r x) := by
  have key (y : KeyCall L CT) : NoDraw (keys (E := E) y) := noDraw_call _
  have hash (y) : NoDraw (digestOf (E := E) (L := L) (CT := CT) y) := noDraw_call _
  unfold advance
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine noDraw_ite ?_ ?_
    | with_reducible exact noDraw_tags ..
    | with_reducible exact noDraw_heard ..
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine noDraw_whenever fun _ => ?_
    | with_reducible refine noDraw_each fun _ => ?_
    | with_reducible refine noDraw_elim ?_ fun _ => ?_
    | with_reducible exact key _
    | with_reducible exact hash _
    | with_reducible exact noDraw_call _
    | exact trivial
theorem strung_step {EK : Type} (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Strung (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · trivial
  · cases c.held
    exacts [trivial, Strung.map _ ((strung_sign ..).via fun y => by cases y <;> exact noDraw_call _)]
  · split_ifs
    · rename_i q _ _
      cases c.role q
      exacts [trivial, Strung.map _ ⟨rfl, fun _ _ _ => strung_of (noDraw_bind (f := fun _ => pure _) (noDraw_whenever fun _ => noDraw_call _) fun _ => trivial)⟩]
    · trivial
  · exact Strung.map _ (strung_of (noDraw_advance ..))
variable (F : Prims E L kem.CT)
theorem noDraw_store (i) (x : KeyCall L kem.CT) (g) : NoDraw (store F i x g) := by
  have coin (me : Number) (y : PrfIn kem.CT) : NoDraw ((if me.val < 128 then fun x => call (Need.prf (.held i) (g.held i) x)
      else fun x => call (Need.prf .hk g.hk x) : (x : PrfIn kem.CT) → Prog (Need L kem.CT) Need.Ans x.Ans) y) := by
    split_ifs <;> exact noDraw_call _
  cases x
  case draw => exact noDraw_map _ (coin ..)
  case send => exact noDraw_bind (coin ..) fun _ _ => trivial
  case link => exact noDraw_elim trivial fun _ _ _ _ => trivial
  case tag ref _ => cases ref <;> exact fun _ => trivial
  case test ref _ _ => cases ref <;> exact fun _ => trivial
  case keep => exact noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_call _)) fun _ _ => trivial
  all_goals exact fun _ => trivial
theorem noDraw_history (m : Machine E L kem) : ∀ l, NoDraw (history F m l)
  | [] => trivial
  | _ :: l => noDraw_bind (noDraw_history m l) fun _ => noDraw_map _ (noDraw_serve ((strung_step ..).fed _) (fun x _ => by
      cases x
      exacts [fun _ => trivial, trivial, noDraw_via (noDraw_store ..) fun y => by cases y <;> first | exact noDraw_call _ | trivial]) _)
theorem noDraw_oracles (z : Query kem.CT) : NoDraw (oracles (L := L) z) := by cases z <;> exact noDraw_call _
theorem noDraw_serving (h s ek b) (x : Ask E L kem.CT) (l) : NoDraw (serving F h s ek b x l) := by
  cases x
  · exact fun _ => trivial
  · trivial
  · exact noDraw_map _ (noDraw_ite (noDraw_bind (by split <;> first | exact noDraw_call _ | trivial) fun _ => noDraw_call _) trivial)
theorem noDraw_secret (v : Vault L kem) (h k x) : NoDraw ((relayed (E := E)).secret v h k x) := by
  rcases x with _ | _ | _ | _ | ⟨_, _, d, _⟩ | _ | _ | _ <;> (try cases d) <;> rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;>
    first | exact noDraw_call _ | exact noDraw_ite (fun _ => trivial) (noDraw_call _)
theorem noDraw_ask (v : Vault L kem) (k x) : NoDraw (v.ask (relayed (E := E)) k x) :=
  noDraw_map _ (noDraw_elim (noDraw_call _) fun _ => noDraw_secret ..)
theorem noDraw_read (v : Vault L kem) (s u k x) {f : Label L kem.CT → Lower E L kem α} (h : ∀ y, NoDraw (f y)) (g) :
    NoDraw (v.read relayed s u k x f g) := by
  unfold Vault.read; split
  exacts [noDraw_ite (noDraw_map _ (h _)) (noDraw_map _ (noDraw_ask ..)), noDraw_map _ (noDraw_ask ..)]
theorem noDraw_relayed (x : Door L kem) (v) : NoDraw (stores F (relayed (E := E)) x v) := by
  cases x
  · refine noDraw_map _ (noDraw_serve (noDraw_store ..) (fun y _ => ?_) _)
    cases y
    exacts [noDraw_read _ _ _ _ _ (fun _ => noDraw_secret ..) _, trivial, trivial]
  · exact noDraw_ask ..
  all_goals trivial
theorem noDraw_relay (z) : NoDraw (relay (E := E) (L := L) (kem := kem) z) := by cases z <;> exact noDraw_call _
theorem noDraw_querying (z) (v : Vault L kem) : NoDraw (querying (E := E) z v) := by
  cases z; exacts [noDraw_map _ (noDraw_relay _), noDraw_ask ..]
theorem noDraw_doing (s ek b) (x : Chore E L kem.CT) (v) : NoDraw (doing F s ek b x v) := by
  rcases x with (_ | _ | _) | _ | _ | _
  · exact noDraw_map _ (noDraw_relay _)
  · trivial
  · exact noDraw_relayed F (.key ..) _
  · exact fun _ => trivial
  · simp only [doing]; split <;> first | trivial | exact fun _ _ => trivial
  · exact noDraw_read _ _ _ _ _ (fun _ => noDraw_pure _) _
theorem noDraw_own {p : Reshare.Steps E L CT α} (h : NoDraw p) : NoDraw (own p) := noDraw_via h fun _ => noDraw_call _
theorem noDraw_thin (P : Wide.Setting E) (c : L.Place) (s : State E) (g r x z) : NoDraw (thin (CT := CT) P c s g r x z) := by
  have ask (y) : NoDraw (wide (E := E) (L := L) (CT := CT) y) := noDraw_call _
  have note (j y) : NoDraw (touch (E := E) (L := L) (CT := CT) j y) := noDraw_call _
  have pad (j S k y) : NoDraw (pads (E := E) (L := L) (CT := CT) j S k y) := noDraw_forM (fun _ => noDraw_call _) _
  have all {β γ : Type} {l : ByAttempt β} {f : Attempt → β → Chores E L CT (Option γ)} (h : ∀ a v, NoDraw (f a v)) : NoDraw (along l f) :=
    noDraw_each fun a => noDraw_elim trivial (h a)
  unfold thin
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine noDraw_ite ?_ ?_
    | with_reducible refine noDraw_elim ?_ fun _ => ?_
    | with_reducible exact World.noDraw_tidy _
    | with_reducible exact pad ..
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine all fun _ _ => ?_
    | with_reducible refine noDraw_forM (fun _ => ?_) _
    | with_reducible exact ask _
    | with_reducible exact note ..
    | split
    | exact trivial
theorem noDraw_lean (c : Core E L) (r) (x : Msg CT) : NoDraw (lean c r x) := by
  have ask (y) : NoDraw (hand (E := E) (L := L) (CT := CT) y) := noDraw_call _
  have key (y : KeyCall L CT) : NoDraw (keys (E := E) y) := noDraw_call _
  unfold lean
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine noDraw_ite ?_ ?_
    | with_reducible refine noDraw_own ?_
    | with_reducible exact noDraw_tags ..
    | with_reducible exact noDraw_heard ..
    | with_reducible exact noDraw_advance ..
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine noDraw_each fun _ => ?_
    | with_reducible exact ask _
    | with_reducible exact key _
    | with_reducible exact noDraw_call _
    | split
    | exact trivial
theorem noDraw_slim (c f g r) (x : Input' L kem) (z) : NoDraw (slim F c f g r x z) := by
  have plain : NoDraw ((fun y => (y.1, y.2, g)) <$> own (fed z (c.step r x))) := noDraw_map _ (noDraw_own ((strung_step ..).fed _))
  unfold slim
  dsimp only
  split
  exacts [noDraw_ite (noDraw_map _ (noDraw_thin ..)) plain, noDraw_ite (noDraw_map _ (noDraw_lean ..)) plain, plain]
theorem noDraw_falling (g : Notes E L) (s) (past : Past L kem) : NoDraw (falling g s past) :=
  noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ =>
    noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ => noDraw_bind (noDraw_forM World.noDraw_tidy _) fun _ =>
    noDraw_bind (noDraw_forM (fun _ => noDraw_forM (fun _ => noDraw_call _) _) _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
/-- A program under a host of programs, under a host with no draw. -/
theorem go_serve (h : (y : Q') → τ → R' y × τ) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    go h (p.serve g s) t = let r := go (fun x (u : σ × τ) => let y := go h (g x u.1) u.2; (y.1.1, y.1.2, y.2)) p (s, t)
      ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact ih ..
  | ask x k ih => exact (go_bind h (g x s) _ t).trans (ih ..)
end Graupel.Reshare.Moves.Mirror.Aid
