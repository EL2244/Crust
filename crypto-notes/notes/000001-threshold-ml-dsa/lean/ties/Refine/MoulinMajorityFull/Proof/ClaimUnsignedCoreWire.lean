import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreVault
import Refine.MoulinMajorityFull.Proof.JoinTakePre
import Refine.MoulinMajorityFull.Proof.StartOpen
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Opening
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Cored
open Refine.MoulinMajorityFull (WaitsClean OpenNew VClean vault_open)
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

variable (k X ch) in
def Kw (x : W G α) : Prop := ∀ w b f, WaitsClean b.1.2 → WaitsClean (runW k X ch x w b f).2.1.1.2 ∧
  OpenNew b.1.2 (runW k X ch x w b f).2.1.1.2 (fun _ => False) (fun _ => False)
theorem kw_pure {a : α} : Kw k X ch (pure a) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_fail : Kw k X ch (failure : W G α) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_fail_bind {g : α → W G β} : Kw k X ch (failure >>= g) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_bind {x : W G α} {g : α → W G β} (hx : Kw k X ch x) (hg : ∀ a, Kw k X ch (g a)) : Kw k X ch (x >>= g) := by
  intro w b f h
  have := hx w b f h
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  · exact this
  · have u := hg a w' b' f' this.1
    exact ⟨u.1, this.2.trans u.2⟩
theorem kw_down (v : Vault G) (hv : VClean v) : Kw k X ch (MoulinMajority.down v) := fun _ b f h => vault_open k X ch v hv b f h
theorem kw_sec (g : Fun) : Kw k X ch (MoulinMajority.down (.sec (.ask g))) := kw_down _ trivial
theorem kw_hash (s p) : Kw k X ch (Hash s p) := kw_down _ trivial
theorem kw_need (p : Prop) : Kw k X ch (need' p) := by
  unfold need'; split
  exacts [kw_pure, kw_fail]
theorem kw_map {x : W G α} (g : α → β) (hx : Kw k X ch x) : Kw k X ch (g <$> x) := by
  rw [map_eq_pure_bind]; exact kw_bind hx fun _ => kw_pure
theorem kw_modify {g : Wires G → Wires G} : Kw k X ch (modify g : W G PUnit) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_get : Kw k X ch (get : W G (Wires G)) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_set (s : Wires G) : Kw k X ch (set s : W G PUnit) := fun _ _ _ h => ⟨h, OpenNew.refl _ _ _⟩
theorem kw_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Kw k X ch (g x)) : Kw k X ch (l.mapM g) := by
  induction l with
  | nil => exact kw_pure
  | cons a l ih => rw [List.mapM_cons]; exact kw_bind (hg a) fun _ => kw_bind ih fun _ => kw_pure
theorem kw_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Kw k X ch (g x)) : Kw k X ch (l.filterM g) := by
  have aux : ∀ (l acc : List α), Kw k X ch (List.filterAuxM g l acc) := by
    intro l
    induction l with
    | nil => exact fun _ => kw_pure
    | cons a l ih => exact fun _ => kw_bind (hg a) fun _ => ih _
  exact kw_bind (aux _ _) fun _ => kw_pure
theorem kw_ite {p : Prop} [Decidable p] {x y : W G α} (hx : Kw k X ch x) (hy : Kw k X ch y) : Kw k X ch (if p then x else y) := by
  split; exacts [hx, hy]
theorem kw_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Kw k X ch (l.entry b f) := by
  cases f <;> try exact kw_pure
  simp only [Link.entry]
  split
  exacts [kw_map _ (kw_mapM fun _ => kw_down _ trivial), kw_map _ (kw_mapM fun _ => kw_down _ trivial), kw_down _ trivial]
theorem kw_message (l : Link G) (b : Message G) : Kw k X ch (l.message b) := by
  refine kw_map _ (kw_mapM fun f => kw_bind (kw_entry l b f) fun x => ?_)
  split
  exacts [kw_map _ (kw_mapM fun _ => kw_down _ trivial), kw_map _ (kw_mapM fun _ => kw_down _ trivial), kw_pure]
theorem kw_spoiled (l : Link G) (x : Cut G) : Kw k X ch (l.spoiled x) := by
  refine kw_map _ (kw_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [kw_map _ (kw_down _ trivial), kw_map _ (kw_down _ trivial), kw_pure]
theorem kw_keyed (l : Link G) (x : Cut G) (s : Wires G) : Kw k X ch (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine kw_bind (by first | exact kw_pure | exact kw_hash _ _) fun y =>
    kw_bind (kw_mapM fun ⟨⟨_, _⟩, _⟩ => kw_bind (kw_need _) fun _ => kw_map _ (kw_down _ trivial)) fun _ =>
      kw_bind (kw_mapM fun _ => kw_map _ (kw_down _ trivial)) fun _ => kw_pure
theorem kw_put (l : Link G) (c : ℕ) (said : Response G) : Kw k X ch (l.put c said) := by
  cases said
  case sent b => exact kw_bind kw_modify fun _ => kw_message _ _
  all_goals exact kw_bind kw_modify fun _ => kw_pure
theorem kw_post (c t) (l₁ : Link G) (x r bad) (hr : r.request.1 = []) : Kw k X ch (replyPost c t l₁ x r bad) := by
  unfold replyPost
  refine kw_bind (kw_down _ trivial) fun _ => kw_bind (kw_down _ hr) fun _ => kw_bind (kw_down _ trivial) fun v => ?_
  dsimp only
  split
  · exact kw_bind kw_modify fun _ => kw_put _ _ _
  · exact kw_bind kw_pure fun _ => kw_put _ _ _
theorem kw_wRest (l : Link G) (common w x bad) {κ : MoulinMajority.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β}
    (post : ∀ l₁ r, r.request.1 = [] → Kw k X ch (κ l.task l₁ x r bad)) : Kw k X ch (wRest k l common κ w x bad) := by
  unfold wRest
  dsimp only
  repeat' with_reducible first
    | exact post _ _ rfl | refine kw_ite ?_ ?_ | refine kw_bind ?_ fun _ => ?_
    | exact kw_pure | exact kw_keyed _ _ _ | exact kw_sec _ | exact kw_hash _ _
theorem kw_reply (l : Link G) (c common private') : Kw k X ch (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have rest (w x bad) := kw_wRest (k := k) (X := X) (ch := ch) l common w x bad fun l₁ r hr => kw_post c l.task l₁ x r bad hr
  refine kw_bind kw_get fun _ => kw_bind (kw_need _) fun _ => kw_bind kw_modify fun _ => ?_
  split
  · split
    · exact kw_bind (kw_entry _ _ _) fun _ => kw_bind (kw_need _) fun _ => kw_bind (kw_spoiled _ _) fun _ => rest _ _ _
    · exact kw_bind (kw_spoiled _ _) fun _ => rest _ _ _
  · exact kw_fail
theorem kw_keyHash (key : KeyInfo) : Kw k X ch (keyHash key : W G Bytes) :=
  kw_bind (kw_down _ trivial) fun _ => kw_bind (kw_hash _ _) fun _ => kw_hash _ _
theorem kw_rest (s : Wires G) (j parts t keys) : Kw k X ch (openRest k s j parts t keys) := by
  unfold openRest
  refine kw_bind (kw_down _ trivial) fun _ => kw_bind (kw_down _ trivial) fun _ => ?_
  split
  swap
  · exact kw_fail
  refine kw_bind (kw_down _ trivial) fun _ => kw_bind (kw_mapM fun _ => kw_bind (kw_need _) fun _ =>
    kw_bind (kw_down _ trivial) fun _ => ?_) fun _ => ?_
  · split
    exacts [kw_pure, kw_fail]
  dsimp only
  split
  on_goal 1 => refine kw_bind (kw_down _ trivial) fun _ => ?_
  all_goals
    exact kw_bind (kw_down _ trivial) fun _ => kw_bind (kw_mapM fun _ => kw_down _ trivial) fun _ =>
      kw_bind kw_modify fun _ => kw_put _ _ _
theorem kw_opening (j : Party G) (data) : Kw k X ch (MoulinMajority.startRun k j data) := by
  rw [opening_eq]
  refine kw_bind kw_get fun s => ?_
  unfold openWith
  dsimp only
  repeat' first
    | with_reducible first | exact kw_fail | exact kw_fail_bind | exact kw_rest _ _ _ _ _
    | (with_reducible refine kw_bind ?_ fun _ => ?_
       focus with_reducible first | exact kw_need _ | exact kw_keyHash _)
    | rw [pure_bind]; dsimp only
    | split
theorem kw_act (x : ByteMove G) (hx : ∀ c d, x ≠ .sign c d) : Kw k X ch (act k x) := by
  cases x <;> simp only [act]
  case ora | fn => exact kw_fail
  case start j data => exact kw_opening j data
  case committee => exact kw_bind kw_get fun s => kw_bind (kw_hash _ _) fun _ => kw_bind (kw_need _) fun _ => kw_bind (kw_set _) fun _ => kw_pure
  case outside h ct y i j lo hi =>
    exact kw_bind kw_get fun s => kw_bind (by cases y <;> exact kw_hash _ _) fun _ => kw_bind (kw_need _) fun _ =>
      kw_bind (kw_set _) fun _ => kw_down _ trivial
  case hedge => exact kw_bind (kw_down _ trivial) fun _ => kw_pure
  case reply => exact kw_bind kw_get fun _ => by split; exacts [kw_reply _ _ _ _, kw_fail]
  case abort =>
    refine kw_bind kw_get fun _ => ?_
    split
    · refine kw_bind (kw_need _) fun _ => kw_bind kw_modify fun _ => kw_bind (kw_down _ trivial) fun _ => ?_
      split
      exacts [kw_pure, kw_fail]
    · exact kw_fail
  case refused =>
    refine kw_bind kw_get fun _ => ?_
    split
    exacts [kw_bind (kw_need _) fun _ => kw_map _ (kw_mapM fun _ => kw_down _ trivial), kw_fail]
  case sign c d => exact absurd rfl (hx c d)
end Refine.MoulinMajorityFull.Opening
