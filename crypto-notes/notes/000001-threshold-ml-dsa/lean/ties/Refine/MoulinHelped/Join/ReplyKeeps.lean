import Refine.MoulinHelped.Join.ReplyKeepsCore
import Refine.MoulinHelped.Join.SettleReply
open Refine.Helped.Cored MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
namespace Cored
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {n : ℕ} {z : Under G}

def Steady (n : ℕ) (z : Under G) (w : Wires G) (b : Under G) : Prop := w.links.length = n ∧ (Tidied b.1.1.committed b.1.2 ∧ Waited b.1.2) ∧ Firm z b
variable (k X ch n z) in
def Stays (x : W G α) : Prop := ∀ w b f, Steady n z w b → Steady n z (runW k X ch x w b f).1.2 (runW k X ch x w b f).2.1
theorem st_pure {a : α} : Stays k X ch n z (pure a) := fun _ _ _ h => h
theorem st_fail : Stays k X ch n z (failure : W G α) := fun _ _ _ h => h
theorem st_bind {x : W G α} {g : α → W G β} (hx : Stays k X ch n z x) (hg : ∀ a, Stays k X ch n z (g a)) :
    Stays k X ch n z (x >>= g) := by
  intro w b f h
  have := hx w b f h
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [this, hg a w' b' f' this]
theorem st_down (v : Vault G) (hv : Replying v := by trivial) : Stays k X ch n z (MoulinHelped.down v) := fun _ b f h =>
  ⟨h.1, ⟨vault_tidy v b f h.2.1.1, vault_waited v b f h.2.1.2⟩, h.2.2.trans (vault_firm v hv b f h.2.1.1 h.2.1.2)⟩
theorem st_sec (g : Fun) : Stays k X ch n z (MoulinHelped.down (.sec (.ask g))) := st_down _
theorem st_hash (s p) : Stays k X ch n z (Hash s p) := st_down _
theorem st_need (p : Prop) : Stays k X ch n z (need' p) := by
  unfold need'; split
  exacts [st_pure, st_fail]
theorem st_map {x : W G α} (g : α → β) (hx : Stays k X ch n z x) : Stays k X ch n z (g <$> x) := by
  rw [map_eq_pure_bind]; exact st_bind hx fun _ => st_pure
theorem st_modify {g : Wires G → Wires G} (e : ∀ w, (g w).links.length = w.links.length) :
    Stays k X ch n z (modify g : W G PUnit) := fun w _ _ h => ⟨(e w).trans h.1, h.2⟩
theorem st_get : Stays k X ch n z (get : W G (Wires G)) := fun _ _ _ h => h
theorem st_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Stays k X ch n z (g x)) : Stays k X ch n z (l.mapM g) := by
  induction l with
  | nil => exact st_pure
  | cons a l ih => rw [List.mapM_cons]; exact st_bind (hg a) fun _ => st_bind ih fun _ => st_pure
theorem st_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Stays k X ch n z (g x)) : Stays k X ch n z (l.filterM g) := by
  have aux : ∀ (l accept : List α), Stays k X ch n z (List.filterAuxM g l accept) := by
    intro l
    induction l with
    | nil => exact fun _ => st_pure
    | cons a l ih => exact fun _ => st_bind (hg a) fun _ => ih _
  exact st_bind (aux _ _) fun _ => st_pure
theorem st_entry (l : Link G) (b : Message G) (f : MoulinHelped.Field G) : Stays k X ch n z (l.entry b f) := by
  cases f <;> try exact st_pure
  simp only [Link.entry]
  split
  exacts [st_map _ (st_mapM fun _ => st_down _), st_map _ (st_mapM fun _ => st_down _), st_down _]
theorem st_message (l : Link G) (b : Message G) : Stays k X ch n z (l.message b) := by
  refine st_map _ (st_mapM fun f => st_bind (st_entry l b f) fun x => ?_)
  split
  exacts [st_map _ (st_mapM fun _ => st_down _), st_map _ (st_mapM fun _ => st_down _), st_pure]
theorem st_spoiled (l : Link G) (x : Cut G) : Stays k X ch n z (l.spoiled x) := by
  refine st_map _ (st_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [st_map _ (st_down _), st_map _ (st_down _), st_pure]
theorem st_facts (l : Link G) (x s common) : Stays k X ch n z (l.facts x s common) := fun w b f h => by
  obtain ⟨_, e⟩ := facts_run k X ch w b f l x s common
  rw [e]; exact h
theorem st_keyed (l : Link G) (x : Cut G) (s : Wires G) : Stays k X ch n z (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine st_bind (by first | exact st_pure | exact st_hash _ _) fun y =>
    st_bind (st_mapM fun ⟨⟨_, _⟩, _⟩ => st_bind (st_need _) fun _ => st_map _ (st_down _)) fun _ =>
      st_bind (st_mapM fun _ => st_map _ (st_down _)) fun _ => st_pure
theorem st_put (l : Link G) (c : ℕ) (said : Response G) : Stays k X ch n z (l.put c said) := by
  cases said
  case sent b => exact st_bind (st_modify fun _ => List.length_set) fun _ => st_message _ _
  all_goals exact st_bind (st_modify fun _ => List.length_set) fun _ => st_pure
theorem st_reply (l : Link G) (c common private') : Stays k X ch n z (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have rest (w x bad) : Stays k X ch n z (wRest k l common (replyOwe c) w x bad) := by
    have post (l₁ : Link G) (r) : Stays k X ch n z (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine st_bind (st_down _) fun _ => st_bind (st_down _) fun _ => st_bind (st_down _) fun _ => ?_
      dsimp only
      split
      exacts [st_bind (st_modify fun _ => rfl) fun _ => st_put _ _ _, st_bind st_pure fun _ => st_put _ _ _]
    have owe (l₁ : Link G) (r) : Stays k X ch n z (replyOwe c l.task l₁ x r bad) := fun w b f => by
      obtain ⟨_, _, _, u⟩ := owe_run k X ch w b f c l.task l₁ x r bad
      rw [u]; exact post _ r w b f
    rw [wRest_eq]
    exact st_bind (by split; exacts [st_hash _ _, st_pure]) fun _ => st_bind (st_facts _ _ _ _) fun _ => st_bind (st_hash _ _) fun _ =>
      st_bind (by split; exacts [st_keyed _ _ _, st_pure]) fun _ => st_bind (by split; exacts [st_sec _, st_pure]) fun _ => owe _ _
  refine st_bind st_get fun _ => st_bind (st_need _) fun _ => st_bind (st_modify fun _ => List.length_set) fun _ => ?_
  split
  · split
    · exact st_bind (st_entry _ _ _) fun _ => st_bind (st_need _) fun _ => st_bind (st_spoiled _ _) fun _ => rest _ _ _
    · exact st_bind (st_spoiled _ _) fun _ => rest _ _ _
  · exact st_fail
theorem reply_firm {s : OnState G} (h0 : CoreBare s) (c : ℕ) (common private' : Bytes) (f : Feed) :
    let y := wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f
    y.2.1.1.links.length = s.1.1.links.length ∧ Firm (s.1.2.2, s.2) y.2.1.2 := by
  have h : Steady s.1.1.links.length (s.1.2.2, s.2) s.1.1 (s.1.2.2, s.2) := ⟨rfl, h0.2, .refl _⟩
  rcases hl : s.1.1.links[c]? with _ | l
  · have e : wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f = (none, (s.1.1, s.1.2.2, s.2), f) := by
      show (fun y => (y.1.1, (y.1.2, y.2.1), y.2.2)) (runW k X ch (act k (.reply c common private')) s.1.1 _ f) = _
      simp only [act]
      rw [runW_bind, runW_get]; simp only [hl]; rfl
    rw [e]; exact ⟨rfl, h.2.2⟩
  · rw [wire_reply k X ch c common private' s.1.1 _ f l hl]
    exact (st_reply l c common private' _ _ f h).imp_right (·.2)
end Cored
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem wire_reply_keeps {s : OnState G} (h0 : CoreBare s) (c : ℕ) (common private' : Bytes) (f : Feed) :
    let s' := joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1
    s'.1.1.links.length = s.1.1.links.length ∧ s'.1.2.2.2.sessions = s.1.2.2.2.sessions ∧ s'.1.2.2.2.attemptsSpent = s.1.2.2.2.attemptsSpent ∧
      (∀ e ∈ s.1.2.2.2.runs, ∃ e' ∈ s'.1.2.2.2.runs, e'.transcript.task = e.transcript.task) ∧
      ∃ new, s'.1.2.2.2.reports = new ++ s.1.2.2.2.reports :=
  (Cored.reply_firm h0 c common private' f).imp_right (·.1)
theorem wire_reply_below {s : OnState G} (h0 : CoreBare s) (c : ℕ) (common private' : Bytes) (f : Feed) :
    let s' := joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1
    s'.1.2.2.1.runs.length = s.1.2.2.1.runs.length ∧
      (∀ P : Party G → MoulinHelped.Task G → Bool, s'.1.2.2.1.runs.countP (fun a => P a.party a.transcript.task) = s.1.2.2.1.runs.countP fun a => P a.party a.transcript.task) ∧
      s'.2.2 = s.2.2 ∧ s'.2.1.pk = s.2.1.pk := by
  obtain ⟨-, -, e, u⟩ := Cored.reply_firm (k := k) (X := X) (ch := ch) h0 c common private' f
  refine ⟨by simpa [joined, indexed] using congrArg List.length e, fun P => ?_, u⟩
  simpa [joined, indexed, List.countP_map, Function.comp_def] using congrArg (List.countP fun y => P y.1 y.2) e
end Refine.Helped
