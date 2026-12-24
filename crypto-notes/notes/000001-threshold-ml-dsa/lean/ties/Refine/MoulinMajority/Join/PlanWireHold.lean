import Refine.MoulinMajority.Join.OnlineWire
import Refine.MoulinMajority.Join.Take
open Refine.Moulin
noncomputable section
namespace MoulinMajority
namespace Tie
namespace Wired
open Classical Finset Shared.Games Moulin.Proof Common Refine.Moulin.Msg
variable {G : Setup} {α β γ : Type} {k : Kit G} {X : Tables} {ch : _root_.Refine.Moulin.Pick} {P : Wires G → Prop}

variable (k X ch) in
def _root_.Refine.Moulin.Wired.Hold (P : Wires G → Prop) (x : W G α) (V : α → Prop) : Prop :=
  ∀ w b f, P w → P (runW k X ch x w b f).1.2 ∧ ∀ a, (runW k X ch x w b f).1.1 = some a → V a
abbrev _root_.Refine.Moulin.Wired.Still (k : Kit G) (X : Tables) (ch : _root_.Refine.Moulin.Pick) (P : Wires G → Prop) (x : W G α) : Prop := Wired.Hold k X ch P x fun _ => True
theorem _root_.Refine.Moulin.Wired.hold_pure {V : α → Prop} {a : α} (h : V a) : Wired.Hold k X ch P (pure a) V :=
  fun _ _ _ hw => ⟨hw, fun _ e => Option.some.inj e ▸ h⟩
theorem _root_.Refine.Moulin.Wired.hold_fail {V : α → Prop} : Wired.Hold k X ch P failure V := fun _ _ _ hw => ⟨hw, nofun⟩
theorem _root_.Refine.Moulin.Wired.hold_bind {x : W G α} {g : α → W G β} {V V'} (hx : Wired.Hold k X ch P x V) (hg : ∀ a, V a → Wired.Hold k X ch P (g a) V') :
    Wired.Hold k X ch P (x >>= g) V' := by
  intro w b f hw
  have := hx w b f hw
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [⟨this.1, nofun⟩, hg a (this.2 a rfl) w' b' f' this.1]
theorem _root_.Refine.Moulin.Wired.still_bind {x : W G α} {g : α → W G β} {V'} (hx : Wired.Still k X ch P x) (hg : ∀ a, Wired.Hold k X ch P (g a) V') :
    Wired.Hold k X ch P (x >>= g) V' := Wired.hold_bind hx fun a _ => hg a
theorem _root_.Refine.Moulin.Wired.still_down (v : Vault G) : Wired.Still k X ch P (down v) := fun _ _ _ hw => ⟨hw, fun _ _ => trivial⟩
theorem _root_.Refine.Moulin.Wired.still_hash (s p) : Wired.Still k X ch P (Hash s p) := Wired.still_down _
theorem _root_.Refine.Moulin.Wired.still_need (p : Prop) : Wired.Still k X ch P (need' p) := by
  unfold need'; split
  exacts [Wired.hold_pure trivial, Wired.hold_fail]
theorem _root_.Refine.Moulin.Wired.still_map {x : W G α} (g : α → β) (hx : Wired.Still k X ch P x) : Wired.Still k X ch P (g <$> x) := by
  rw [map_eq_pure_bind]; exact Wired.still_bind hx fun _ => Wired.hold_pure trivial
theorem _root_.Refine.Moulin.Wired.still_modify {g : Wires G → Wires G} (h : ∀ w, P w → P (g w)) : Wired.Still k X ch P (modify g : W G PUnit) :=
  fun w _ _ hw => ⟨h w hw, fun _ _ => trivial⟩
theorem _root_.Refine.Moulin.Wired.still_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Wired.Still k X ch P (g x)) : Wired.Still k X ch P (l.mapM g) := by
  induction l with
  | nil => exact Wired.hold_pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact Wired.still_bind (hg a) fun _ => Wired.still_bind ih fun _ => Wired.hold_pure trivial
theorem _root_.Refine.Moulin.Wired.still_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Wired.Still k X ch P (g x)) : Wired.Still k X ch P (l.filterM g) := by
  have aux : ∀ (l accept : List α), Wired.Still k X ch P (List.filterAuxM g l accept) := by
    intro l
    induction l with
    | nil => exact fun _ => Wired.hold_pure trivial
    | cons a l ih => exact fun _ => Wired.still_bind (hg a) fun _ => ih _
  exact Wired.still_bind (aux _ _) fun _ => Wired.hold_pure trivial
theorem _root_.Refine.Moulin.Wired.still_entry (l : Link G) (b : Message G) (f : Field G) : Wired.Still k X ch P (l.entry b f) := by
  cases f <;> try exact Wired.hold_pure trivial
  simp only [Link.entry]
  split
  exacts [Wired.still_map _ (Wired.still_mapM fun _ => Wired.still_down _), Wired.still_map _ (Wired.still_mapM fun _ => Wired.still_down _), Wired.still_down _]
theorem _root_.Refine.Moulin.Wired.still_message (l : Link G) (b : Message G) : Wired.Still k X ch P (l.message b) := by
  refine Wired.still_map _ (Wired.still_mapM fun f => Wired.still_bind (Wired.still_entry l b f) fun x => ?_)
  split
  exacts [Wired.still_map _ (Wired.still_mapM fun _ => Wired.still_down _), Wired.still_map _ (Wired.still_mapM fun _ => Wired.still_down _), Wired.hold_pure trivial]
theorem _root_.Refine.Moulin.Wired.still_spoiled (l : Link G) (x : Cut G) : Wired.Still k X ch P (l.spoiled x) := by
  refine Wired.still_map _ (Wired.still_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [Wired.still_map _ (Wired.still_down _), Wired.still_map _ (Wired.still_down _), Wired.hold_pure trivial]
theorem _root_.Refine.Moulin.Wired.hold_keyed (l : Link G) (x : Cut G) (s : Wires G) :
    Wired.Hold k X ch P (l.keyed k x s) fun l' => l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧ l'.n = l.n := by
  unfold Link.keyed
  dsimp only
  have rest (y : Bytes) := fun (g : _ → W G (Link G)) V (hg : ∀ a, Wired.Hold k X ch P (g a) V) => Wired.still_bind (g := g) (Wired.still_mapM (l := x.ps)
    (g := fun ((_, j), ct) => do
      need' (k.K.ct ct)
      let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
      (j, ·) <$> down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
        ([l.task.part j, l.task.part l.party, y] ++ c)))) fun ⟨⟨_, _⟩, _⟩ => Wired.still_bind (Wired.still_need _) fun _ => Wired.still_map _ (Wired.still_down _)) hg
  split
  · exact Wired.still_bind (Wired.hold_pure trivial) fun y => rest y _ _ fun _ =>
      Wired.still_bind (Wired.still_mapM fun _ => Wired.still_map _ (Wired.still_down _)) fun _ => Wired.hold_pure ⟨rfl, rfl, rfl, rfl⟩
  · exact Wired.still_bind (Wired.still_hash _ _) fun y => rest y _ _ fun _ =>
      Wired.still_bind (Wired.still_mapM fun _ => Wired.still_map _ (Wired.still_down _)) fun _ => Wired.hold_pure ⟨rfl, rfl, rfl, rfl⟩

def _root_.Refine.Moulin.Wired.LinkAt (c : ℕ) (F : Link G → Prop) (w : Wires G) : Prop := ∀ l, w.links[c]? = some l → F l
theorem _root_.Refine.Moulin.Wired.linkAt_set {c F} {w : Wires G} {l} (h : F l) : Wired.LinkAt c F { w with links := w.links.set c l } := by
  intro l' e
  rw [List.getElem?_set_self'] at e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h
theorem _root_.Refine.Moulin.Wired.linkAt_add {c F} {w : Wires G} {l} (hw : Wired.LinkAt c F w) (h : F l) : Wired.LinkAt c F { w with links := w.links ++ [l] } := by
  intro l' e
  rw [List.getElem?_append] at e
  split at e
  exacts [hw _ e, by obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e); exact h]
theorem _root_.Refine.Moulin.Wired.still_put {c F} (l : Link G) (said : Response G) (h : ∀ b o, F { l with last := b, isOpen := o }) :
    Wired.Still k X ch (Wired.LinkAt c F) (l.put c said) := by
  cases said
  case sent b => exact Wired.still_bind (Wired.still_modify fun _ _ => Wired.linkAt_set (h ..)) fun _ => Wired.still_message _ _
  all_goals exact Wired.still_bind (Wired.still_modify fun _ _ => Wired.linkAt_set (h l.last false)) fun _ => Wired.hold_pure trivial
theorem _root_.Refine.Moulin.Wired.still_put_other {c} (l : Link G) (said : Response G) (hs : ∀ b, said ≠ .sent b) :
    Wired.Still k X ch (Wired.LinkAt c (·.isOpen = false)) (l.put c said) := by
  cases said
  case sent b => exact absurd rfl (hs b)
  all_goals exact Wired.still_bind (Wired.still_modify fun _ _ => Wired.linkAt_set rfl) fun _ => Wired.hold_pure trivial
theorem _root_.Refine.Moulin.Wired.tail_closed {c t} (l : Link G) (r before) (said : Response G) (hs : ∀ b, said ≠ .sent b) :
    Wired.Still k X ch (Wired.LinkAt c (·.isOpen = false)) (replyTail c t l r before said) := by
  unfold replyTail
  refine Wired.still_bind (Wired.still_down _) fun _ => ?_
  dsimp only
  split
  exacts [Wired.still_bind (Wired.still_modify fun _ h => h) fun _ => Wired.still_put_other _ _ hs,
    Wired.still_bind (Wired.hold_pure trivial) fun _ => Wired.still_put_other _ _ hs]
theorem _root_.Refine.Moulin.Wired.reply_moves (l : Link G) (c common private' w b f) (hl : w.links[c]? = some l) (hk : l.task.slots = 0) :
    Wired.LinkAt c (fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧ l'.n = l.n + 1)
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
  refine (?_ : Wired.Still k X ch _ _) _ b f (Wired.linkAt_set nofun) |>.1
  have rest (x bad) : Wired.Still k X ch (Wired.LinkAt c fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧
      l'.n = l.n + 1) (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1) :
        Wired.Still k X ch (Wired.LinkAt c fun l' => l'.isOpen = true → l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧
          l'.n = l.n + 1) (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine Wired.still_bind (Wired.still_down _) fun _ => Wired.still_bind (Wired.still_down _) fun _ => Wired.still_bind (Wired.still_down _) fun _ => ?_
      dsimp only
      split
      exacts [Wired.still_bind (Wired.still_modify fun _ h => h) fun _ => Wired.still_put _ _ fun _ _ _ => by
          simp only [hk, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact h,
        Wired.still_bind (Wired.hold_pure trivial) fun _ => Wired.still_put _ _ fun _ _ _ => by
          simp only [hk, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact h]
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine post _ _ ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | assumption
      | rw [pure_bind] | with_reducible refine Wired.hold_bind (Wired.hold_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine Wired.still_bind (Wired.still_down _) fun _ => ?_
      | with_reducible refine Wired.still_bind (Wired.still_hash _ _) fun _ => ?_ | split
  split
  · split
    · exact Wired.still_bind (Wired.still_entry _ _ _) fun _ => Wired.still_bind (Wired.still_need _) fun _ => Wired.still_bind (Wired.still_spoiled _ _) fun _ => rest _ _
    · exact Wired.still_bind (Wired.still_spoiled _ _) fun _ => rest _ _
  · exact Wired.hold_fail
theorem _root_.Refine.Moulin.Wired.reply_moves_all (l : Link G) (c common private' w b f) (hl : w.links[c]? = some l) :
    Wired.LinkAt c (fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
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
  refine (?_ : Wired.Still k X ch _ _) _ b f (Wired.linkAt_set nofun) |>.1
  have rest (x bad) : Wired.Still k X ch (Wired.LinkAt c fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
      (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ l'.runBelow.isRight = true)) (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1) :
        Wired.Still k X ch (Wired.LinkAt c fun l' => l'.isOpen = true → l'.party = l.party ∧ l'.attempts = l.attempts ∧
          (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ l'.runBelow.isRight = true)) (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine Wired.still_bind (Wired.still_down _) fun _ => Wired.still_bind (Wired.still_down _) fun _ => Wired.still_bind (Wired.still_down _) fun _ => ?_
      dsimp only
      split
      exacts [Wired.still_bind (Wired.still_modify fun _ h => h) fun _ => Wired.still_put _ _ fun _ _ _ => by split_ifs <;> simp_all,
        Wired.still_bind (Wired.hold_pure trivial) fun _ => Wired.still_put _ _ fun _ _ _ => by split_ifs <;> simp_all]
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine post _ _ ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | assumption
      | rw [pure_bind] | with_reducible refine Wired.hold_bind (Wired.hold_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine Wired.still_bind (Wired.still_down _) fun _ => ?_
      | with_reducible refine Wired.still_bind (Wired.still_hash _ _) fun _ => ?_ | split
  split
  · split
    · exact Wired.still_bind (Wired.still_entry _ _ _) fun _ => Wired.still_bind (Wired.still_need _) fun _ => Wired.still_bind (Wired.still_spoiled _ _) fun _ => rest _ _
    · exact Wired.still_bind (Wired.still_spoiled _ _) fun _ => rest _ _
  · exact Wired.hold_fail
end Wired
open Refine.Moulin.Wired Refine.Moulin.Msg
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)
theorem _root_.Refine.Moulin.wave_link' {s : OnState G} {c data l₀} (h : s.1.1.links[c]? = some l₀) (f : Feed) {l}
    (e : (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2.1.1.links[s.1.1.links.length]? = some l) :
    l.task = l₀.task ∧ l.party = l₀.party := by
  rw [wireAt_online] at e
  unfold act at e
  rw [runW_bind, online_runW_get] at e
  simp only [h] at e
  have z : LinkAt s.1.1.links.length (fun l => l.task = l₀.task ∧ l.party = l₀.party) s.1.1 := fun _ e => by simp at e
  refine ((?_ : Wired.Still k X ch _ _) _ _ _ z).1 l e
  split
  swap
  · exact hold_fail
  refine still_bind (still_need _) fun _ => still_bind (still_down _) fun _ => still_bind (still_down _) fun said => ?_
  split
  swap
  · exact hold_fail
  exact still_bind (still_hash _ _) fun _ => still_bind (fun _ _ _ _ => ⟨linkAt_add z ⟨rfl, rfl⟩, fun _ _ => trivial⟩)
    fun _ => still_put _ _ fun _ _ => ⟨rfl, rfl⟩
end Tie
end MoulinMajority
