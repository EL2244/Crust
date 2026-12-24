import Common.Laws
import Moulin.Engine.Network
import MoulinUnaided.Proof.Whole.Channels.MarkCountPace
open Common.Coin
noncomputable section
namespace Moulin.Engine.Pace
open Classical Finset
variable {G : Setup} {F : Face G} {α β Q : Type} {R : Q → Type} {w : Q → ℕ} {D N n m r : ℕ}

def Cost (w : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .coin _ k, n, P => 0 < n ∧ ∀ i, Cost w (k i) (n - 1) P
  | .ask x k, n, P => w x ≤ n ∧ ∀ y, Cost w (k y) (n - w x) P
theorem Cost.mono {p : Prog Q R α} {P P' : α → Prop} (h : Cost w p n P) (l : n ≤ m) (i : ∀ a, P a → P' a) : Cost w p m P' := by
  induction p generalizing n m with
  | ret a => exact i a h
  | coin j k ih => exact ⟨h.1.trans_le l, fun y => ih y (h.2 y) (Nat.sub_le_sub_right l 1)⟩
  | ask x k ih => exact ⟨h.1.trans l, fun y => ih y (h.2 y) (Nat.sub_le_sub_right l _)⟩
theorem Cost.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Cost w p n P)
    (hf : ∀ a, P a → Cost w (f a) m P') : Cost w (p >>= f) (n + m) P' := by
  induction p generalizing n with
  | ret a => exact (hf a h).mono (Nat.le_add_left ..) fun _ => id
  | coin j k ih => exact ⟨Nat.add_pos_left h.1 _, fun y => Nat.sub_add_comm h.1 ▸ ih y (h.2 y)⟩
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun y => Nat.sub_add_comm h.1 ▸ ih y (h.2 y)⟩
theorem Cost.map {p : Prog Q R α} {f : α → β} {P : α → Prop} {P' : β → Prop} (h : Cost w p n P) (hf : ∀ a, P a → P' (f a)) :
    Cost w (f <$> p) n P' := h.bind (m := 0) hf

def price (N : ℕ) : Top F → ℕ | .base _ => 0 | .draw .. => 1 | .enter .. => N
theorem Draws.advance {p : PartyProg G α} (h : Draws p n) (e : Bool) : Cost (price N) (Engine.advance (F := F) e p) n fun _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | coin j k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | ask x k ih =>
    cases x with
    | draw l => exact ⟨h.1, fun z => ih z (h.2 z)⟩
    | send s => exact h.elim
theorem Paced.advance {p : PartyProg G (Option α)} (h : Paced D p n r) (e : Bool) :
    Cost (price N) (Engine.advance (F := F) e p) n fun y => ∀ z ∈ y.getRight?, ∀ g, Paced D (z.2 g) D r := by
  induction p generalizing n with
  | ret a => exact nofun
  | coin j k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | ask x k ih =>
    cases x with
    | draw l => exact ⟨h.1, fun z => ih z (h.2 z)⟩
    | send s => exact fun _ e => Option.some.inj e ▸ h

def Waits (D : ℕ) (l : List (Run G)) : Prop := ∀ a ∈ l, ∀ y ∈ a.wait, ∀ g, Paced D (y.2 g).run D 0
theorem Waits.set {l : List (Run G)} (h : Waits D l) (c : ℕ) {b : Run G} (hb : ∀ y ∈ b.wait, ∀ g, Paced D (y.2 g).run D 0) :
    Waits D (l.set c b) := fun a ha => (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ hb
theorem cost_settle (μ : Mode F) {u : World G} (h : Waits D u.runs) (c a) {p : Steps G (Kept G)} (hp : Paced D p.run n 0) :
    Cost (price N) (u.settle μ c a p) n fun y => Waits D y.2.runs := by
  refine (hp.advance _).bind (m := 0) fun y hy => ?_
  rcases y with (_ | kept) | ⟨s, k⟩
  · exact h.set c nofun
  · show Waits D (Prod.snd (ite _ _ _ : _ × World G)).runs
    split_ifs <;> exact h.set c nofun
  · exact h.set c fun _ e => Option.some.inj e ▸ hy _ rfl
def load (D N : ℕ) : Move F → ℕ | .start .. | .reply .. => D | .pass .. => N | _ => 0
variable (hD : 192 * 16384 + 1 ≤ D) (hb : ∀ ρ v, Cost (price N) (inTop F (F.box none (.toss ρ v))) 0 fun _ => True)
include hb in
theorem cost_four (μ : Mode F) (u : World G) (d) : Cost (price N) (u.four μ d) 0 fun y => y.2.runs = u.runs := by
  unfold World.four
  split
  exacts [rfl, (hb ..).map fun _ _ => rfl]
include hD hb
attribute [local irreducible] World.settle World.four advance drawn inTop Paced Draws Scene.party newcomer in
theorem cost_answer (ρ : Rules G) (s) (y : Move F) {u : World G} (h : Waits D u.runs) :
    Cost (price N) (answer ρ s (real ρ s) y u) (load D N y) fun z => Waits D z.2.runs := by
  cases y with
  | base x => rw [answer]; split_ifs; exacts [⟨le_rfl, fun _ => h⟩, h]
  | start j t =>
    have new (x : FirstDraws G) : Waits D (u.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩]) := fun a ha =>
      (List.mem_append.1 ha).elim (h a) fun e => List.mem_singleton.1 e ▸ nofun
    rw [answer]
    dsimp only
    split_ifs
    any_goals exact h
    all_goals
      refine Cost.mono (n := 3044422 + 0) (Cost.bind ((Draws.drawn j).advance _) fun y _ => ?_) (show _ ≤ D by omega) fun _ => id
      rcases y with x | _
      · first | exact cost_settle _ (new x) _ _ (.member hD ..) | exact cost_settle _ (new x) _ _ (.newcomer ..)
      · exact h
  | audit c =>
    rw [answer]
    cases u.runs[c]?.filter (·.kept.isNone)
    exacts [h, h.set c nofun]
  | coin e d =>
    rw [answer]
    split_ifs
    exacts [(cost_four hb ..).map fun _ e => e ▸ h, h, h]
  | pass c v =>
    rw [answer]
    split
    · split_ifs
      · refine Cost.map (P := fun _ => True) ?_ fun _ _ => by dsimp only; split_ifs <;> exact h
        show Cost _ (Option.elim _ _ _) _ _
        cases u.entry ρ s _
        exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
      · exact h
    · exact h
  | reply c g held off =>
    rw [answer]
    split
    · next a ha =>
      split
      · next e k hk =>
        have go (z) : Paced D (k z).run D 0 := h a (List.mem_of_getElem? ha) _ hk z
        split_ifs
        any_goals exact h.set c nofun
        any_goals exact cost_settle _ h _ _ (go _)
        all_goals
          refine Cost.mono (n := 0 + D) (Cost.bind (cost_four hb ..) fun _ e => ?_) (Nat.zero_add D).le fun _ => id
          exact cost_settle _ (e ▸ h) _ _ (go _)
      · exact h
    · exact h
  | look => exact h
end Moulin.Engine.Pace
