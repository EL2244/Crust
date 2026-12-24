import Rime.Estimates.Repair.Witness.Controls.Spec
import Rime.Estimates.Repair.Witness.Live.KeyEval
import Rime.Estimates.Witness.Controls.CoinBase
import Rime.Witness.Live.Base
open Common Rime.Estimates.Repair.Live
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Goes onGame fixed_lower ev ev_bind ev_map fixed_of_noDraw noDraw_bind noDraw_map)
variable {α β ι : Type}
export Rime.Estimates.Control (Avoids Avoids.fixed Avoids.bind Avoids.map Avoids.each)
variable {G : Setting} {T : Signer G} {z : Ora T}
def Skips (z : Ora T) (p : Y T α) : Prop := Avoids z p.run
theorem Skips.pure (a : α) : Skips z (Pure.pure a : Y T α) := trivial
theorem Skips.failure : Skips z (Alternative.failure : Y T α) := trivial
theorem Skips.bind {p : Y T α} {f : α → Y T β} (h : Skips z p) (h' : ∀ a, Skips z (f a)) : Skips z (p >>= f) :=
  Avoids.bind (p := p.run) h fun | none => trivial | some a => h' a
theorem Skips.map {p : Y T α} (f : α → β) (h : Skips z p) : Skips z (f <$> p) := h.bind fun _ => trivial
theorem Skips.H {x : Point G} (h : .h x ≠ z) : Skips z (Repair.H x : Y T _) := ⟨h, fun _ => trivial⟩
theorem Skips.expand {r : Key} (h : .a r ≠ z) : Skips z (expandA r : Y T _) := ⟨h, fun _ => trivial⟩
theorem Skips.need (o : Option α) : Skips z (Repair.need o : Y T α) := trivial
theorem Skips.test (p : Prop) : Skips z (Repair.test p : Y T Unit) := by unfold Repair.test; split <;> trivial
theorem Skips.sample (q : PMF α) : Skips z (OptionT.lift (Common.sample q) : Y T α) := fun _ => trivial
theorem Skips.ite {c : Prop} [Decidable c] {p p' : Y T α} (h : Skips z p) (h' : Skips z p') : Skips z (if c then p else p') := by
  split <;> assumption
theorem Skips.mapMem (l : List ι) {f : ι → Y T α} (h : ∀ a ∈ l, Skips z (f a)) : Skips z (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (ih fun b hb => h b (by simp [hb])).bind fun _ => trivial
theorem Skips.mapM (l : List ι) {f : ι → Y T α} (h : ∀ a, Skips z (f a)) : Skips z (l.mapM f) := .mapMem l fun a _ => h a
theorem Skips.all (l : List ι) {f : ι → Y T Unit} (h : ∀ a, Skips z (f a)) : Skips z (Repair.all l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Skips.bind (h a) fun _ => ih

variable {pid : Dig} {j : Party G} {c : Key}
attribute [local irreducible] Skips
theorem skips_start (p : Description G) (s) {i : Party G} (h : i ≠ j) : Skips (T := T) (.h (.coin pid j c)) (start p s i) := by
  unfold start dealSeeds
  repeat' first
    | exact Skips.H (by simp [h]) | exact Skips.pure _ | exact Skips.sample _ | apply Skips.bind | apply Skips.mapM | intro _
theorem skips_one (p : Description G) (s i) (a : Run G) (e) : Skips (T := T) (.h (.coin pid j c)) (a.step p s i (.one e)) := by
  cases a <;> unfold Run.step <;> (try unfold view identitySign) <;>
  repeat' first
    | exact Skips.H (by simp) | exact Skips.pure _ | exact Skips.failure | exact Skips.test _ | exact Skips.need _
    | apply Skips.bind | apply Skips.all | apply Skips.mapM | intro _
theorem spill_one (i) (a : Run G) (e) : a.spill (T := T) i (.one e) = pure (.failed [] 0 []) := by cases a <;> rfl
def Before : Call T → Prop | .name _ | .start _ | .step _ (.one _) => True | _ => False
theorem table_eq (g : Table T) : (fun | .inl _ => () | .inr z => g z : (z : Empty ⊕ Ora T) → Two Nothing Ora.Ans z) = onGame g := by
  funext z; cases z <;> rfl
variable [M : Caps]
theorem avoids_answer (hj : ¬ Honest j) {x : Call T} (h : Before x) (s : State T) : Avoids (.h (.coin pid j c)) (answer x s) := by
  cases x with
  | name p => trivial
  | start i =>
    rw [answer.eq_def]; dsimp only; split
    · split
      · rename_i hi; have := skips_start (T := T) (pid := pid) (j := j) (c := c) ‹_› (s.seed i) (i := i) fun e => hj (e ▸ hi.1)
        rw [Skips] at this; exact this.map _
      · trivial
    · trivial
  | step m r =>
    cases r <;> try exact h.elim
    rw [answer.eq_def]; dsimp only; split
    · rename_i e _ _ p i a _ _
      have := skips_one (T := T) (pid := pid) (j := j) (c := c) p (s.seed i) i a e
      rw [Skips] at this
      refine this.bind fun o => Avoids.map _ ?_
      cases o
      · rw [spill_one]; trivial
      · trivial
    · trivial
  | _ => exact h.elim
def opening (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key)); let more ← sample (unif (Fin M.devices → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, [], fun k => if h : k < M.devices then more ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
theorem fixed_first (g : Table T) : fixed (V := Two Nothing Ora.Ans) (fun | .inl _ => () | .inr z => g z)
    ((game T .weak).first ()) = fixed g (opening T) :=
  (congrArg (fun t => fixed (V := Two Nothing Ora.Ans) t (Hop.lower (opening T))) (table_eq g)).trans (fixed_lower g (opening T))
theorem avoids_opening {x : Point G} (hx : ∀ s, .identity s ≠ x) : Avoids (.h x) (opening T) := by
  refine Avoids.bind (p := sample _) (fun _ => trivial) fun _ => Avoids.bind (p := sample _) (fun _ => trivial) fun _ =>
    Avoids.bind (Avoids.each _ _ fun i => ?_) fun _ => trivial
  split
  · exact ⟨fun e => hx _ (Ora.h.inj e), fun _ => trivial⟩
  · trivial
theorem Reach.opened {g : Table T} {x : Point G} (hx : ∀ s, .identity s ≠ x) (v : x.Ans) {y}
    (h : y ∈ (fixed (V := Two Nothing Ora.Ans) (fun | .inl _ => () | .inr z => g z) ((game T .weak).first ())).support) :
    Reach (update g (.h x) v) [] y.2 := by
  have e := (fixed_first (update g (.h x) v)).trans (((avoids_opening (T := T) hx).fixed g v).trans (fixed_first g).symm)
  exact .start ((congrArg PMF.support e).ge h)
theorem Reach.goes {g : Table T} {l s l' s'} (h : Reach g l s) (h' : Goes g answer s l' s') : Reach g (l ++ l') s' := by
  induction h' generalizing l with
  | nil s => rwa [List.append_nil]
  | cons e _ ih => simpa using ih (h.next e)
theorem Reach.recoin (hj : ¬ Honest j) {g : Table T} {l s} (h : Reach g l s) (b : ∀ x ∈ l, Before x.1) (d : Coin) :
    Reach (update g (.h (.coin pid j c)) d) l s := by
  induction h with
  | start h => exact Reach.opened (x := .coin pid j c) (fun _ => by simp) d h
  | @next l s x r s' _ e ih =>
    refine (ih fun x hx => b x (List.mem_append_left _ hx)).next ?_
    rw [(avoids_answer hj (b ⟨x, r⟩ (by simp)) _).fixed]; exact e

omit M in
theorem val_two_differs (g : Table T) (p : Description G) (s i σ rs V₁ e₁ mine e) (j : Party G)
    (h : g (.h (.coin (g (.h (.description p))) j (e j).1.coin)) ≠ (e₁ j).coin) :
    Live.val g ((Run.two σ rs V₁ e₁ mine).step p s i (.two e)) = none := by
  have : Live.val g (all (parties G) fun j => do test ((← H (.coin (g (.h (.description p))) j (e j).1.coin)) = (e₁ j).coin)) = none := by
    rw [val_all, if_neg fun a => h (by simpa using a j (List.mem_finRange j))]
  simp only [Run.step, val_bind, val_H, Option.bind_some, this, Option.bind_none, Option.bind_fun_none]
end Rime.Estimates.Repair.Control
