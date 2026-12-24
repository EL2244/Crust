import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Rounds.Stages
import Graupel.Adaptive.Keys.Proof.SignLabel
open Common.Hop Common.Hop.Key
/-! # The way back: the layers between the table and the simulated signer, at a fixed table of all oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Round
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign
open Common (Game Layer Nothing)
open Graupel.Adaptive.After (oracles)
open Graupel.Tamper (Named any wider run_passing)
open Graupel.Proof.Up (Fix avg_under)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {Δ σ τ : Type}

abbrev strings := Signer.late caps Graupel.engine
abbrev labels := Signer.toInner caps
abbrev tables := Signer.toCore caps Graupel.engine
/-- The two layers on fresh blocks above the game G, as one game that takes the change. -/
abbrev stack (G : Game Sign.Given InReply Sign.Output) (mv : Δ → G.σ → G.σ) :=
  Tamper.late (labels.comp (strings.comp G)) Signer.Call.isOra any false fun d s => pure (true, s.1, s.2.1, mv d s.2.2)
theorem strings_profile : strings.Profile Signer.Call.isOra Sign.Call.isOra (max · 1) := fun x s hx => by
  have below (z : Inner) (k) : Weigh Sign.Call.isOra k (call (R := Two InReply Nothing) (Sum.inl (Sign.Call.ora z))) (max k 1) :=
    weigh_below rfl (le_max_left ..)
  rcases x with ((y | ⟨t, j, sd⟩) | z) | _ | _ | _
  · exact ⟨_, rfl, below _⟩
  · simp only [strings, Signer.late]
    split
    · split
      exacts [⟨pure _, rfl, fun _ => trivial⟩, ⟨_, rfl, below _⟩]
    · exact ⟨_, rfl, below _⟩
  · exact ⟨_, rfl, below _⟩
  all_goals cases hx
theorem stack_eq (D : After.Drift After.ideal) (G : Game Sign.Given InReply Sign.Output) (mv : D.Δ → G.σ → G.σ) (Y) :
    Game.chance (Tamper.late G Sign.Call.isOra any false fun d s => pure (true, mv d s)) ((After.toStatic D).run ((After.toInner D).run Y)) =
      Game.chance (stack G mv) Y :=
  congrArg (fun p : Unit → Closed Bool => odds (p ())) ((run_passing strings G _ _ _ _ none false strings_profile (fun _ => trivial) id
    (fun _ s => pure s) _ _).trans (run_passing labels (strings.comp G) _ _ _ _ none false (Signer.Moved.inner_profile caps) (fun _ => trivial) id
      (fun _ s => pure s) _ _))

/-! ## At a fixed table -/
abbrev Oracles := Fixed ⊕ Label ⊕ Empty ⊕ Inner
abbrev Oracles.Ans : Oracles → Type := Two (Fixed.Ans Graupel.engine.toEngine) (Two Label.Ans (Two Nothing Inner.Ans))
variable (g : (z : Oracles) → z.Ans) (f : Prog Inner Inner.Ans (Sign.Given × σ))
  (h : (x : Sign.Call Inner (Fin 8)) → σ → Prog Inner Inner.Ans (InReply x × σ)) (l : Sign.Output → σ → Prog Inner Inner.Ans Bool)
abbrev base := Fix.on (fun z => g (.inr (.inr (.inr z)))) f h l
abbrev middle := ((base g f h l).under strings fun z => g (.inr (.inr (.inl z)))).under labels fun z => g (.inr (.inl z))
abbrev lowest (mv : Δ → σ → σ) := (middle g f h l).late Signer.Call.isOra any fun d s => .pure (true, s.1, s.2.1, mv d s.2.2)
abbrev Above (Δ : Type) := Prog (((Signer.Call Mid Sign.Batch) ⊕ Δ) ⊕ Fixed) (Two (Named (Signer.MidReply caps) Δ) (Fixed.Ans Graupel.engine.toEngine))
theorem fix_eq {I Q α : Type} {R : Q → Type} (ν : (z : Fixed) → PMF (z.Ans Graupel.engine.toEngine)) (first : Sign.Given → Above Δ (I × τ))
    (host : (x : Q) → τ → Above Δ (R x × τ)) (last : α → τ → Above Δ Sign.Output) (mv : Δ → σ → σ) :
    let L : Layer I R α Sign.Given (Named (Signer.MidReply caps) Δ) Sign.Output := ⟨τ, Fixed, _, ν, first, host, last⟩
    Game.fix (L.comp (stack (.on Inner.dist f h l) mv)) g = (lowest g f h l mv).under L fun z => g (.inl z) := by
  intro L
  refine (Up.fix_comp L (stack (.on Inner.dist f h l) mv) g).trans (congrArg (Fix.under · L _) ((Tamper.fix_late ..).trans ?_))
  have same {I Q α σ D : Type} {R : Q → Type} {f f' h h' l l'} (e : (⟨σ, f, h, l⟩ : Fix I R α) = ⟨σ, f', h', l'⟩) (o no)
      (mv : D → σ → PMF (Bool × σ)) : Fix.late ⟨σ, f, h, l⟩ o no mv = Fix.late ⟨σ, f', h', l'⟩ o no mv := by cases e; rfl
  exact same ((Up.fix_comp labels (strings.comp (Game.on Inner.dist f h l)) fun z => g (.inr z)).trans (congrArg (Fix.under · labels _)
    ((Up.fix_comp strings (.on Inner.dist f h l) fun z => g (.inr (.inr z))).trans (congrArg (Fix.under · strings _) (Up.fix_on ..))))) ..
/-- The first state of the two layers. -/
abbrev start (s : σ) : Marks × Signer.Late × σ := (fun _ => none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, s)
theorem first_below (mv : Δ → σ → σ) (F) : avg (lowest g f h l mv).first F =
    avg (Common.fixed (fun z => g (.inr (.inr (.inr z)))) f) fun y => F (y.1, none, start y.2) :=
  (Hyb.avg_map ..).trans ((Up.first_under ..).trans ((Up.first_under ..).trans
    (congrArg _ (funext fun _ => (val_ret ..).trans (val_ret ..)))))
/-- The answers before the change. -/
def heard (P : Plant Graupel.engine.toEngine) : (x : Signer.Call Sign.Top Sign.Batch) → Signer.Reply caps Graupel.engine x
  | .ora (.inl (.inl z)) => g (.inr (.inr (.inr z)))
  | .ora (.inl (.inr z)) => g (.inr (.inl z))
  | .ora (.inr (.a rho)) => if rho = P.rho then P.A else g (.inl (.a rho))
  | .ora (.inr (.main seed)) => if seed = P.seed then P.main else g (.inl (.main seed))
  | .ora (.inr (.sub seed)) => if seed = P.seed then P.sub else g (.inl (.sub seed))
  | x => any x
variable {h} {s : σ} (ora : ∀ z, h (.ora z) s = (·, s) <$> call z)
include ora in
theorem early_fixed (mv : Δ → σ → σ) (t : τ) (P : Plant Graupel.engine.toEngine) (x F) : val (Up.beside (fun z => g (.inl z)) (lowest g f h l mv).host) F
    (oracles (wider tables Δ).host x (t, P)) (none, start s) = F (heard g P x, t, P) (none, start s) := by
  rcases x with ((z | z) | z) | _ | _ | _
  · refine (Hyb.val_map ..).trans ((val_ask ..).trans ((Hyb.avg_map ..).trans ((avg_under ..).trans ((val_ask ..).trans
      ((avg_under ..).trans ?_)))))
    have e : strings.host (.ora z) (start s).2.1 = .ask (.inl (.ora z)) fun v => .ret (v, (start s).2.1) := by
      rcases z with (_ | _) | _ <;> rfl
    refine (congrArg (val _ _ · s) e).trans ((val_ask ..).trans ((congrArg (fun p => avg (Common.fixed _ p) _) (ora z)).trans
      ((avg_pure ..).trans ((val_ret ..).trans ((val_ret ..).trans (val_ret ..))))))
  · exact (Hyb.val_map ..).trans ((val_ask ..).trans ((Hyb.avg_map ..).trans ((avg_under ..).trans ((val_ask ..).trans
      ((avg_pure ..).trans ((val_ret ..).trans (val_ret ..)))))))
  · refine (Hyb.val_map ..).trans ?_
    rcases z with z | z | z <;> simp only [wider, tables, Signer.toCore, Plant.read, heard] <;> split_ifs <;>
      first | exact val_ret .. | exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  all_goals exact val_ret ..
/-- The calls that reach the signer after the change. -/
def flat (P : Plant Graupel.engine.toEngine) (q : Prog (Signer.Call Sign.Top Sign.Batch) (Signer.Reply caps Graupel.engine) Sign.Output) :
    Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output :=
  peel strings (fun z => g (.inr (.inr (.inl z)))) (peel labels (fun z => g (.inr (.inl z))) (peel tables (fun z => g (.inl z)) q P)
    fun _ => none) (start ()).2.1
theorem after_change (mv : Δ → σ → σ) (d : Δ) (P : Plant Graupel.engine.toEngine) (q) : val (Up.beside (fun z => g (.inl z)) (lowest g f h l mv).host)
    (fun r w => After.rest (Up.beside (fun z => g (.inl z)) (lowest g f h l mv).host) (lowest g f h l mv).fin (wider tables Δ).host
      (fun y s => if r.1 then (wider tables Δ).last y s else pure none) q r.2 w)
    ((fun _ => (true, P)) <$> call (Sum.inl (Sum.inr d))) (none, start s) =
      val (base g f h l).host (base g f h l).fin (flat g P q) (mv d s) := by
  refine (val_ask ..).trans ((Hyb.avg_map ..).trans ((avg_pure ..).trans ((val_ret ..).trans ?_)))
  refine (val_peel (lowest g f h l mv) (wider tables Δ) _ q P _).trans ((Tamper.val_live ..).trans ?_)
  exact (congrArg (Tamper.after _ · _) (erase_peel tables (fun z => g (.inl z)) q P)).trans ((val_peel ..).trans (val_peel ..))
theorem lost_below (none' : ∀ s, l none s = pure false) (mv : Δ → σ → σ) (t) : (lowest g f h l mv).fin none t = 0 := by
  show ite _ _ _ = _
  split_ifs
  · refine (val_ret ..).trans ((val_ret ..).trans ?_)
    exact (congrArg (Common.fixed _ · true) (none' _)).trans (PMF.pure_apply_of_ne _ _ nofun)
  · rfl
end Graupel.Adaptive.Keygen.Back.Round
