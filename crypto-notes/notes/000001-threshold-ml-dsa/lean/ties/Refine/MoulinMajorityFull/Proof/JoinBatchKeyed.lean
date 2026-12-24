import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.JoinStep
import Refine.MoulinMajorityFull.Proof.JoinTakePre
import Refine.MoulinMajorityFull.Proof.StartOpenTests
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
namespace Keyed
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {L : List (Party G × Bytes × KeyInfo × (Party G → ℕ))} {c : ℕ} {l : Link G}

def Has (L : List (Party G × Bytes × KeyInfo × (Party G → ℕ))) (t : MoulinMajority.Task G) (j : Party G) : Prop :=
  ∀ S key K, t = .batch S key K → j ∈ S → ∃ y ∈ L, y.1 = j ∧ y.2.2.1 = key
def Ok (L : List (Party G × Bytes × KeyInfo × (Party G → ℕ))) (_ : ℕ) (l : Link G) : Prop := Has L l.task l.party
def Kept (L : List (Party G × Bytes × KeyInfo × (Party G → ℕ))) (w : Wires G) : Prop :=
  (∀ y ∈ L, y ∈ w.stored) ∧ ∀ c l, w.links[c]? = some l → Ok L c l
variable (k X ch L) in
def Tr (Q : α → Prop) (x : W G α) : Prop := ∀ w b f, Kept L w →
  Kept L (runW k X ch x w b f).1.2 ∧ ∀ a, (runW k X ch x w b f).1.1 = some a → Q a
abbrev Any (k : Kit G) (X : Tables) (ch : Pick) (L : List (Party G × Bytes × KeyInfo × (Party G → ℕ))) (x : W G α) : Prop := Tr k X ch L (fun _ => True) x
theorem tr_pure {Q : α → Prop} {a : α} (h : Q a) : Tr k X ch L Q (pure a) := fun _ _ _ u => ⟨u, fun _ e => by cases e; exact h⟩
theorem tr_fail {Q : α → Prop} : Tr k X ch L Q (failure : W G α) := fun _ _ _ u => ⟨u, nofun⟩
theorem tr_bind {P : α → Prop} {Q : β → Prop} {x : W G α} {g : α → W G β} (hx : Tr k X ch L P x)
    (hg : ∀ a, P a → Tr k X ch L Q (g a)) : Tr k X ch L Q (x >>= g) := by
  intro w b f h
  have := hx w b f h
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [⟨this.1, nofun⟩, hg a (this.2 a rfl) w' b' f' this.1]
theorem any_bind {Q : β → Prop} {x : W G α} {g : α → W G β} (hx : Any k X ch L x) (hg : ∀ a, Tr k X ch L Q (g a)) :
    Tr k X ch L Q (x >>= g) := tr_bind hx fun a _ => hg a
theorem any_pure {a : α} : Any k X ch L (pure a) := tr_pure trivial
theorem any_down (v : Vault G) : Any k X ch L (MoulinMajority.down v) := fun _ _ _ h => ⟨h, fun _ _ => trivial⟩
theorem any_hash (s p) : Any k X ch L (Hash s p) := any_down _
theorem any_need (p : Prop) : Any k X ch L (need' p) := by
  unfold need'; split
  exacts [any_pure, tr_fail]
theorem any_map {x : W G α} (g : α → β) (hx : Any k X ch L x) : Any k X ch L (g <$> x) := by
  rw [map_eq_pure_bind]; exact any_bind hx fun _ => any_pure
theorem tr_get : Tr k X ch L (Kept L) (get : W G (Wires G)) := fun _ _ _ h => ⟨h, fun _ e => by cases e; exact h⟩
theorem any_modify {g : Wires G → Wires G} (e : ∀ w, Kept L w → Kept L (g w)) : Any k X ch L (modify g : W G PUnit) :=
  fun w _ _ h => ⟨e w h, fun _ _ => trivial⟩
theorem any_set {w : Wires G} (e : Kept L w) : Any k X ch L (set w : W G PUnit) := fun _ _ _ _ => ⟨e, fun _ _ => trivial⟩
theorem any_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Any k X ch L (g x)) : Any k X ch L (l.mapM g) := by
  induction l with
  | nil => exact any_pure
  | cons a l ih => rw [List.mapM_cons]; exact any_bind (hg a) fun _ => any_bind ih fun _ => any_pure
theorem any_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Any k X ch L (g x)) : Any k X ch L (l.filterM g) := by
  have aux : ∀ (l acc : List α), Any k X ch L (List.filterAuxM g l acc) := by
    intro l
    induction l with
    | nil => exact fun _ => any_pure
    | cons a l ih => exact fun _ => any_bind (hg a) fun _ => ih _
  exact any_bind (aux _ _) fun _ => any_pure

theorem Kept.set {w : Wires G} (h : Kept L w) (o : Ok L c l) : Kept L { w with links := w.links.set c l } := by
  refine ⟨h.1, fun c' l' e => ?_⟩
  by_cases u : c = c'
  · subst u
    rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact o
  · exact h.2 c' l' (by rwa [List.getElem?_set_ne u] at e)
theorem Kept.snoc {w : Wires G} (h : Kept L w) (o : Ok L 0 l) : Kept L { w with links := w.links ++ [l] } := by
  refine ⟨h.1, fun c l' e => ?_⟩
  rcases List.mem_append.1 (List.mem_of_getElem? e) with u | u
  · obtain ⟨c', u⟩ := List.getElem?_of_mem u
    exact h.2 c' l' u
  · exact List.mem_singleton.1 u ▸ o

theorem any_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Any k X ch L (l.entry b f) := by
  cases f <;> try exact any_pure
  simp only [Link.entry]
  split
  exacts [any_map _ (any_mapM fun _ => any_down _), any_map _ (any_mapM fun _ => any_down _), any_down _]
theorem any_message (l : Link G) (b : Message G) : Any k X ch L (l.message b) := by
  refine any_map _ (any_mapM fun f => any_bind (any_entry l b f) fun x => ?_)
  split
  exacts [any_map _ (any_mapM fun _ => any_down _), any_map _ (any_mapM fun _ => any_down _), any_pure]
theorem any_spoiled (l : Link G) (x : Cut G) : Any k X ch L (l.spoiled x) := by
  refine any_map _ (any_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [any_map _ (any_down _), any_map _ (any_down _), any_pure]
theorem tr_keyed (o : Ok L c l) (x : Cut G) (s : Wires G) :
    Tr k X ch L (fun l' => Ok L c l' ∧ l'.task = l.task ∧ l'.party = l.party) (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine any_bind (by first | exact any_pure | exact any_hash _ _) fun y =>
    any_bind (any_mapM fun ⟨⟨_, _⟩, _⟩ => any_bind (any_need _) fun _ => any_map _ (any_down _)) fun _ =>
      any_bind (any_mapM fun _ => any_map _ (any_down _)) fun _ => tr_pure ⟨o, rfl, rfl⟩
theorem Has.after {t : MoulinMajority.Task G} {j : Party G} (h : Has L t j) : Has L t.afterCommit j := by
  rintro S key K e hj
  match t, e with
  | .batch S0 key0 ⟨K0, k0 + 1, w0⟩, e =>
    simp only [Task.afterCommit] at e
    cases e
    refine h S0 _ _ rfl ?_
    simp only [Task.signers, List.mem_toFinset] at hj
    exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  | .batch S0 key0 ⟨K0, 0, w0⟩, e => exact h S key K e hj
  | .keygen _, e => simp [Task.afterCommit] at e
  | .reshare .., e => simp [Task.afterCommit] at e
theorem any_put (o : Ok L c l) (said : Response G) : Any k X ch L (l.put c said) := by
  cases said
  case sent b => exact any_bind (any_modify fun _ h => h.set o) fun _ => any_message _ _
  all_goals exact any_bind (any_modify fun _ h => h.set o) fun _ => any_pure
theorem any_reply (o : Ok L c l) (common private' : Bytes) : Any k X ch L (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have rest (w x bad) : Any k X ch L (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (o : Ok L c l₁) (ht : l₁.task = l.task) (r) : Any k X ch L (replyPost c l.task l₁ x r bad) := by
      have oI (p : Prop) [Decidable p] : Ok L c (if p then { l₁ with task := l.task.afterCommit, n := 17 } else l₁) := by
        split_ifs
        · have o2 : Has L l.task l₁.party := ht ▸ (o : Has L l₁.task l₁.party)
          exact Has.after o2
        · exact o
      unfold replyPost
      refine any_bind (any_down _) fun _ => any_bind (any_down _) fun _ => any_bind (any_down _) fun _ => ?_
      dsimp only
      split
      · refine any_bind (any_modify fun _ h => ⟨fun y u => List.mem_append_right _ (h.1 y u), h.2⟩) fun _ => any_put ?_ _
        exact fun a e => oI _ a e
      · refine any_bind any_pure fun _ => any_put ?_ _
        exact fun a e => oI _ a e
    unfold wRest
    dsimp only
    repeat' first
      | ((with_reducible refine post _ ?_ ?_ _); (exact fun a e => ‹Ok L c _› a e); rfl)
      | ((with_reducible refine post _ ?_ ?_ _); (exact fun a e => hP.1 a e); exact hP.2.1)
      | rw [pure_bind] | ((with_reducible refine tr_bind (tr_keyed (c := c) ?_ _ _) fun _ hP => ?_); focus exact fun a e => o a e)
      | with_reducible refine any_bind (any_down _) fun _ => ?_
      | with_reducible refine any_bind (any_hash _ _) fun _ => ?_ | split
  refine any_bind (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ => any_bind (any_need _) fun _ =>
    any_bind (any_modify fun _ h => h.set o) fun _ => ?_
  split
  · split
    · exact any_bind (any_entry _ _ _) fun _ => any_bind (any_need _) fun _ => any_bind (any_spoiled _ _) fun _ => rest _ _ _
    · exact any_bind (any_spoiled _ _) fun _ => rest _ _ _
  · exact tr_fail

theorem any_rest (w : Wires G) {j t} (o : Has L t j) (parts keys) : Any k X ch L (openRest k w j parts t keys) := by
  unfold openRest
  refine any_bind (any_down _) fun _ => any_bind (any_down _) fun _ => ?_
  split
  swap
  · exact tr_fail
  refine any_bind (any_down _) fun _ => any_bind (any_mapM fun _ => any_bind (any_need _) fun _ => any_bind (any_down _) fun _ => ?_)
    fun _ => ?_
  · split
    exacts [any_pure, tr_fail]
  dsimp only
  split
  on_goal 1 => refine any_bind (any_down _) fun _ => ?_
  on_goal 2 => try rw [pure_bind]
  all_goals
    exact any_bind (any_down _) fun _ => any_bind (any_mapM fun _ => any_down _) fun _ =>
      any_bind (any_modify fun _ h => h.snoc (by exact o)) fun _ => any_put (by exact o) _
theorem has_tests {w : Wires G} {j data parts t keys} (e : testsOf X w j data = some (parts, t, keys)) : Has w.stored t j := by
  rintro S key K rfl hj
  unfold testsOf at e
  split at e
  swap
  · cases e
  dsimp only at e
  split at e
  swap
  · cases e
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none] at e
  split at e
  · split_ifs at e; cases e
  · next hx _ =>
    split_ifs at e
    cases e
    exact ⟨_, List.mem_of_find?_eq_some hx, (of_decide_eq_true (List.find?_some hx :)).2.2 hj, rfl⟩
  · next hx _ =>
    split_ifs at e
    cases e
    exact ⟨_, List.mem_of_find?_eq_some hx, (of_decide_eq_true (List.find?_some hx :)).2.2 hj, rfl⟩
  · split at e
    · split_ifs at e <;> cases e
    · cases e
  · cases e

theorem any_act (x : ByteMove G) (hx : ∀ j d, x ≠ .start j d) : Any k X ch L (act k x) := by
  cases x <;> simp only [act]
  case ora | fn => exact tr_fail
  case committee =>
    exact tr_bind tr_get fun _ h => any_bind (any_hash _ _) fun _ => any_bind (any_need _) fun _ =>
      any_bind (any_set (by exact h)) fun _ => any_pure
  case outside i ct y a d lo hi =>
    exact tr_bind tr_get fun _ h => any_bind (by cases y <;> exact any_hash _ _) fun _ =>
      any_bind (any_need _) fun _ => any_bind (any_set (by exact h)) fun _ => any_down _
  case hedge => exact any_bind (any_down _) fun _ => any_pure
  case start => exact absurd rfl (hx _ _)
  case reply c p q =>
    refine tr_bind tr_get fun w h => ?_
    split
    · next l hl => exact any_reply (h.2 c l hl) p q
    · exact tr_fail
  case abort c =>
    refine tr_bind tr_get fun w h => ?_
    split
    · next l hl =>
      refine any_bind (any_need _) fun _ => any_bind (any_modify fun _ u => u.set (by exact h.2 c l hl)) fun _ =>
        any_bind (any_down _) fun _ => ?_
      split
      exacts [any_pure, tr_fail]
    · exact tr_fail
  case sign c data =>
    refine tr_bind tr_get fun w h => ?_
    split
    swap
    · exact tr_fail
    rename_i l hl
    have o := h.2 c l hl
    split
    swap
    · exact tr_fail
    refine any_bind (any_need _) fun _ => any_bind (any_down _) fun _ => any_bind (any_down _) fun _ => ?_
    split
    swap
    · exact tr_fail
    exact any_bind (any_hash _ _) fun _ => any_bind (any_set (h.snoc (by exact o))) fun _ => any_put (by exact o) _
  case refused c o =>
    refine tr_bind tr_get fun w h => ?_
    split
    · exact any_bind (any_need _) fun _ => any_map _ (any_mapM fun _ => any_down _)
    · exact tr_fail

theorem kept_move (x : ByteMove G) (w : Wires G) (h : Kept w.stored w) (b) (f : Feed) : Kept w.stored (wireAt k X ch x w b f).2.1.1 := by
  cases x
  case ora => exact h
  case fn =>
    simp only [wireAt, Wires.answer]
    rw [map_eq_pure_bind, runC_bind]
    exact h
  case start j data =>
    show Kept w.stored (runW k X ch (openWith w j data (openRest k w j)) w b f).1.2
    rw [open_tests]
    split
    · next e => exact (any_rest w (has_tests e) _ _ w b f h).1
    · exact h
  all_goals exact (any_act _ (fun _ _ e => by cases e) w b f h).1
end Keyed
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def BatchKeyed (s : OnState G) : Prop := ∀ (c : ℕ) (l : Link G) S key K, s.1.1.links[c]? = some l → l.task = .batch S key K →
  l.party ∈ S → ∃ y ∈ s.1.1.stored, y.1 = l.party ∧ y.2.2.1 = key
theorem batchKeyed_nil {s : OnState G} (h : s.1.1.links = []) : BatchKeyed s := fun c l _ _ _ e => by simp [h] at e
theorem batchKeyed_wire {s : OnState G} (h : BatchKeyed s) (x : ByteMove G) (f : Feed) :
    BatchKeyed (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1) := fun c l S key K e t m => by
  obtain ⟨sub, ok⟩ := Keyed.kept_move (k := k) (X := X) (ch := ch) x s.1.1
    ⟨fun _ u => u, fun c l e S key K t m => h c l S key K e t m⟩ (s.1.2.2, s.2) f
  obtain ⟨y, u, v⟩ := ok c l e S key K t m
  exact ⟨y, sub y u, v⟩
end Refine.MoulinMajorityFull
