import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.JoinTake
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Wired
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
variable {G : Setup} {α β γ : Type} {k : Kit G} {X : Tables} {ch : Pick} {P : Wires G → Prop}

variable (k X ch) in
def Hold (P : Wires G → Prop) (x : W G α) (V : α → Prop) : Prop :=
  ∀ w b f, P w → P (runW k X ch x w b f).1.2 ∧ ∀ a, (runW k X ch x w b f).1.1 = some a → V a
abbrev Still (k : Kit G) (X : Tables) (ch : Pick) (P : Wires G → Prop) (x : W G α) : Prop := Hold k X ch P x fun _ => True
theorem hold_pure {V : α → Prop} {a : α} (h : V a) : Hold k X ch P (pure a) V :=
  fun _ _ _ hw => ⟨hw, fun _ e => Option.some.inj e ▸ h⟩
theorem hold_fail {V : α → Prop} : Hold k X ch P failure V := fun _ _ _ hw => ⟨hw, nofun⟩
theorem hold_bind {x : W G α} {g : α → W G β} {V V'} (hx : Hold k X ch P x V) (hg : ∀ a, V a → Hold k X ch P (g a) V') :
    Hold k X ch P (x >>= g) V' := by
  intro w b f hw
  have := hx w b f hw
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [⟨this.1, nofun⟩, hg a (this.2 a rfl) w' b' f' this.1]
theorem still_bind {x : W G α} {g : α → W G β} {V'} (hx : Wired.Still k X ch P x) (hg : ∀ a, Hold k X ch P (g a) V') :
    Hold k X ch P (x >>= g) V' := hold_bind hx fun a _ => hg a
theorem still_down (v : Vault G) : Wired.Still k X ch P (MoulinMajority.down v) := fun _ _ _ hw => ⟨hw, fun _ _ => trivial⟩
theorem still_hash (s p) : Wired.Still k X ch P (Hash s p) := still_down _
theorem still_need (p : Prop) : Wired.Still k X ch P (need' p) := by
  unfold need'; split
  exacts [hold_pure trivial, hold_fail]
theorem still_map {x : W G α} (g : α → β) (hx : Wired.Still k X ch P x) : Wired.Still k X ch P (g <$> x) := by
  rw [map_eq_pure_bind]; exact still_bind hx fun _ => hold_pure trivial
theorem still_modify {g : Wires G → Wires G} (h : ∀ w, P w → P (g w)) : Wired.Still k X ch P (modify g : W G PUnit) :=
  fun w _ _ hw => ⟨h w hw, fun _ _ => trivial⟩
theorem still_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Wired.Still k X ch P (g x)) : Wired.Still k X ch P (l.mapM g) := by
  induction l with
  | nil => exact hold_pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact still_bind (hg a) fun _ => still_bind ih fun _ => hold_pure trivial
theorem still_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Wired.Still k X ch P (g x)) : Wired.Still k X ch P (l.filterM g) := by
  have aux : ∀ (l acc : List α), Wired.Still k X ch P (List.filterAuxM g l acc) := by
    intro l
    induction l with
    | nil => exact fun _ => hold_pure trivial
    | cons a l ih => exact fun _ => still_bind (hg a) fun _ => ih _
  exact still_bind (aux _ _) fun _ => hold_pure trivial
theorem still_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Wired.Still k X ch P (l.entry b f) := by
  cases f <;> try exact hold_pure trivial
  simp only [Link.entry]
  split
  exacts [still_map _ (still_mapM fun _ => still_down _), still_map _ (still_mapM fun _ => still_down _), still_down _]
theorem still_message (l : Link G) (b : Message G) : Wired.Still k X ch P (l.message b) := by
  refine still_map _ (still_mapM fun f => still_bind (still_entry l b f) fun x => ?_)
  split
  exacts [still_map _ (still_mapM fun _ => still_down _), still_map _ (still_mapM fun _ => still_down _), hold_pure trivial]
theorem still_spoiled (l : Link G) (x : Cut G) : Wired.Still k X ch P (l.spoiled x) := by
  refine still_map _ (still_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [still_map _ (still_down _), still_map _ (still_down _), hold_pure trivial]
theorem hold_keyed (l : Link G) (x : Cut G) (s : Wires G) :
    Hold k X ch P (l.keyed k x s) fun l' => l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧ l'.n = l.n := by
  unfold Link.keyed
  dsimp only
  have rest (y : Bytes) := fun (g : _ → W G (Link G)) V (hg : ∀ a, Hold k X ch P (g a) V) => still_bind (g := g) (still_mapM (l := x.ps)
    (g := fun ((_, j), ct) => do
      need' (k.K.ct ct)
      let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
      (j, ·) <$> MoulinMajority.down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
        ([l.task.part j, l.task.part l.party, y] ++ c)))) fun ⟨⟨_, _⟩, _⟩ => still_bind (still_need _) fun _ => still_map _ (still_down _)) hg
  split
  · exact still_bind (hold_pure trivial) fun y => rest y _ _ fun _ =>
      still_bind (still_mapM fun _ => still_map _ (still_down _)) fun _ => hold_pure ⟨rfl, rfl, rfl, rfl⟩
  · exact still_bind (still_hash _ _) fun y => rest y _ _ fun _ =>
      still_bind (still_mapM fun _ => still_map _ (still_down _)) fun _ => hold_pure ⟨rfl, rfl, rfl, rfl⟩

def LinkAt (c : ℕ) (F : Link G → Prop) (w : Wires G) : Prop := ∀ l, w.links[c]? = some l → F l
theorem linkAt_set {c F} {w : Wires G} {l} (h : F l) : LinkAt c F { w with links := w.links.set c l } := by
  intro l' e
  rw [List.getElem?_set_self'] at e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h
theorem linkAt_add {c F} {w : Wires G} {l} (hw : LinkAt c F w) (h : F l) : LinkAt c F { w with links := w.links ++ [l] } := by
  intro l' e
  rw [List.getElem?_append] at e
  split at e
  exacts [hw _ e, by obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e); exact h]
theorem still_put {c F} (l : Link G) (said : Response G) (h : ∀ b o, F { l with last := b, isOpen := o }) :
    Wired.Still k X ch (LinkAt c F) (l.put c said) := by
  cases said
  case sent b => exact still_bind (still_modify fun _ _ => linkAt_set (h ..)) fun _ => still_message _ _
  all_goals exact still_bind (still_modify fun _ _ => linkAt_set (h l.last false)) fun _ => hold_pure trivial
theorem still_put_other {c} (l : Link G) (said : Response G) (hs : ∀ b, said ≠ .sent b) :
    Wired.Still k X ch (LinkAt c (·.isOpen = false)) (l.put c said) := by
  cases said
  case sent b => exact absurd rfl (hs b)
  all_goals exact still_bind (still_modify fun _ _ => linkAt_set rfl) fun _ => hold_pure trivial
theorem tail_closed {c t} (l : Link G) (r before) (said : Response G) (hs : ∀ b, said ≠ .sent b) :
    Wired.Still k X ch (LinkAt c (·.isOpen = false)) (replyTail c t l r before said) := by
  unfold replyTail
  refine still_bind (still_down _) fun _ => ?_
  dsimp only
  split
  exacts [still_bind (still_modify fun _ h => h) fun _ => still_put_other _ _ hs,
    still_bind (hold_pure trivial) fun _ => still_put_other _ _ hs]
theorem reply_moves (l : Link G) (c common private' w b f) (hl : w.links[c]? = some l) (hk : l.task.slots = 0) :
    LinkAt c (fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧ l'.n = l.n + 1)
      (runW k X ch (l.reply k c common private') w b f).1.2 := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  rw [runW_bind, runW_get]; dsimp only
  rw [runW_bind, runW_need]
  by_cases ho : l.isOpen = true
  swap
  · rw [if_neg ho]; intro l' e o; rw [hl] at e; cases e; exact absurd o ho
  rw [if_pos ho]; dsimp only
  rw [runW_bind, runW_modify]; dsimp only
  refine (?_ : Wired.Still k X ch _ _) _ b f (linkAt_set nofun) |>.1
  have rest (x bad) : Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧
      l'.n = l.n + 1) (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1) :
        Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧
          l'.n = l.n + 1) (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => ?_
      dsimp only
      split
      exacts [still_bind (still_modify fun _ h => h) fun _ => still_put _ _ fun _ _ _ => by
          simp only [hk, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact h,
        still_bind (hold_pure trivial) fun _ => still_put _ _ fun _ _ _ => by
          simp only [hk, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact h]
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine post _ _ ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | assumption
      | rw [pure_bind] | with_reducible refine hold_bind (hold_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine still_bind (still_down _) fun _ => ?_
      | with_reducible refine still_bind (still_hash _ _) fun _ => ?_ | split
  split
  · split
    · exact still_bind (still_entry _ _ _) fun _ => still_bind (still_need _) fun _ => still_bind (still_spoiled _ _) fun _ => rest _ _
    · exact still_bind (still_spoiled _ _) fun _ => rest _ _
  · exact hold_fail
theorem reply_moves_all (l : Link G) (c common private' w b f) (hl : w.links[c]? = some l) :
    LinkAt c (fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
      (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ l'.runBelow.isRight = true))
      (runW k X ch (l.reply k c common private') w b f).1.2 := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  rw [runW_bind, runW_get]; dsimp only
  rw [runW_bind, runW_need]
  by_cases ho : l.isOpen = true
  swap
  · rw [if_neg ho]; intro l' e o; rw [hl] at e; cases e; exact absurd o ho
  rw [if_pos ho]; dsimp only
  rw [runW_bind, runW_modify]; dsimp only
  refine (?_ : Wired.Still k X ch _ _) _ b f (linkAt_set nofun) |>.1
  have rest (x bad) : Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
      (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ l'.runBelow.isRight = true)) (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1) :
        Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
          (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ l'.runBelow.isRight = true)) (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => ?_
      dsimp only
      split
      exacts [still_bind (still_modify fun _ h => h) fun _ => still_put _ _ fun _ _ _ => by split_ifs <;> simp_all,
        still_bind (hold_pure trivial) fun _ => still_put _ _ fun _ _ _ => by split_ifs <;> simp_all]
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine post _ _ ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | assumption
      | rw [pure_bind] | with_reducible refine hold_bind (hold_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine still_bind (still_down _) fun _ => ?_
      | with_reducible refine still_bind (still_hash _ _) fun _ => ?_ | split
  split
  · split
    · exact still_bind (still_entry _ _ _) fun _ => still_bind (still_need _) fun _ => still_bind (still_spoiled _ _) fun _ => rest _ _
    · exact still_bind (still_spoiled _ _) fun _ => rest _ _
  · exact hold_fail
end Wired
end Refine.MoulinMajorityFull
