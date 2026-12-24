import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.OnceCalm
import Rime.Proof.OpenSessions.OnceRel
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q : Type} {R : Q → Type} (C' : PieceSet (setting ℓ W))
  (h : (x : Pt ℓ W) → Kept ℓ W → Prog Q R x.Ans) (f : Bytes → Prog Q R Out)
abbrev Passes (ℓ : Line) (W : World ℓ.n) := List (Set ℓ W × Dig × (Parties ℓ → W.identity.Sig))
theorem passed_closed (P : Passes ℓ W) : Closed (drawn h f) (drawn h f)
    fun p _ => Post (·.passed = P) p fun _ K => K.passed = P where
  pure _ := Post.pure fun _ k => k
  bind a b := Post.bind a b
  look _ := Post.look _ _ fun _ _ _ k => k
  ask _ := Post.ask _ _
  mu _ _ := Post.muOf _ _ _ fun _ _ _ k => k
  number _ := fun _ k => k
  close _ _ _ := fun _ k => Hop.leaves_map _ fun _ => k
  «show» _ _ _ := fun _ k => k
  renew _ _ _ _ := fun _ k => k
  results _ _ _ _ _ _ := Post.up _
  eager _ _ _ _ _ _ := Post.up _
def Verified (g : Group (setting ℓ W)) (i : Parties ℓ) (S : Set ℓ W) (ct : Dig) (sig : Parties ℓ → W.identity.Sig) : Prop :=
  ∀ j ∈ S.1.erase i, ∃ v ∈ g.vs j, W.identity.verify v (ascii "rime/open-65/session") (signed g.gid (_root_.Rime.number (G := setting ℓ W) j) ct) (sig j)
def Facts (g : Group (setting ℓ W)) (i : Parties ℓ) (s : Link ℓ W) (P : Passes ℓ W) (s' : Link ℓ W)
    (l : List (Note (setting ℓ W))) (P' : Passes ℓ W) : Prop :=
  (∀ k c, s'.other = some (k, some c) → s.other = some (k, some c) ∨ ∃ S msg, Note.bind S c.ct msg ∈ l) ∧
  (P' = P ∨ ∃ k c sig, s.other = some (k, some c) ∧ Verified g i k.S c.ct sig ∧ P' = (k.S, c.ct, sig) :: P)
theorem step_facts (g a room x) (s : Link ℓ W) (P : Passes ℓ W) :
    Post (·.passed = P) (step (drawn h f) C' g a room x s) fun r K => Facts g a.i s P r.1.2.1 r.1.2.2 K.passed := by
  have c := passed_closed h f P
  have seeds : Post (·.passed = P) ((drawn h f).seeds g.gid a.i) fun _ K => K.passed = P := Post.up _
  have same {b : Bool} {y : Option x.Rep} : Post (·.passed = P) (pure ((y, s, []), b) : M ℓ W R _) fun r K =>
      Facts g a.i s P r.1.2.1 r.1.2.2 K.passed := Post.pure fun _ k => ⟨fun _ _ e => .inl e, .inl k⟩
  have gone {b : Bool} {y : Option x.Rep} {l} : Post (·.passed = P) (pure ((y, { s with other := none }, l), b) : M ℓ W R _)
      fun r K => Facts g a.i s P r.1.2.1 r.1.2.2 K.passed := Post.pure fun _ k => ⟨fun _ _ e => (nomatch e), .inl k⟩
  obtain ⟨so, st⟩ := s
  cases x with
  | offer =>
    exact Post.ite (fun _ => Post.bind (c.offer g a seeds) fun _ => Post.pure fun _ k => ⟨fun _ _ e => .inl e, .inl k⟩) fun _ => same
  | commit u salt S =>
    rcases so with _ | o
    · exact same
    refine Post.ite (fun _ => Post.bind (c.commit C' g a o salt S fun _ => Post.up _) fun r => ?_) fun _ => same
    rcases r with _ | k
    · exact Post.pure fun _ k => ⟨fun _ _ e => .inl e, .inl k⟩
    · exact Post.bind (c.offer g a seeds) fun _ => Post.pure fun _ k => ⟨fun _ _ e => (nomatch e), .inl k⟩
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c'⟩ <;> [exact same; skip; exact same]
    refine Post.ite (fun _ => Post.ite (fun _ => Post.bind (c.mu _ _) fun mu => Post.bind (c.look _) fun ct =>
      Post.ite (fun _ => Post.bind (Post.up _) fun sig => ?_) fun _ => gone) fun _ => gone) fun _ => same
    rcases sig with _ | sig
    · exact gone
    refine Post.ite (fun _ => Post.bind (c.renew _ _ _ _) fun r => ?_) fun _ => Post.bind (c.pure _) fun r => ?_ <;> rcases r with _ | k'
    any_goals exact gone
    all_goals exact Post.bind (c.shows _ _ _ _ _) fun _ => Post.pure fun _ e =>
      ⟨fun _ _ e => .inr ⟨_, _, by cases e; exact List.mem_singleton.2 rfl⟩, .inl e⟩
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c'⟩ <;> [exact same; exact same; skip]
    have c' := passed_closed h f ((k.S, c'.ct, sig) :: P)
    refine Post.ite (fun _ => Post.bind (Post.each fun _ => Post.ite (fun _ => c.look _) fun _ => c.pure _) fun o =>
      Post.ite (fun t => Post.bind (P' := fun _ K => K.passed = _ :: P) (fun _ e => congrArg _ e) fun _ =>
        Post.bind (Post.each fun _ => c'.ask _) fun _ => Post.bind (Post.up _) fun _ => Post.ite
          (fun _ => Post.bind (c'.outcomes _ _ _ _ _ _) fun _ => ?_) fun _ => ?_) fun _ => gone) fun _ => same
    all_goals exact Post.pure fun _ e => ⟨fun _ _ e => (nomatch e), .inr ⟨_, _, _, rfl, t.2, e⟩⟩
def State.Bound (s : State ℓ W) (j : Parties ℓ) (ct : Dig) : Prop := ∃ S msg, (j, Note.bind S ct msg) ∈ s.log
structure State.Sound (s : State ℓ W) : Prop where
  honest : ∀ i, (s.shares i).isSome → Honest (G := setting ℓ W) i
  keys : ∀ i, Honest (G := setting ℓ W) i → s.vs i = (W.identity.gen (s.ks i)).1
  group : ∀ g ∈ s.group, ∀ j, Honest (G := setting ℓ W) j → g.vs j = some (s.vs j)
  links : ∀ l k c, (s.links l).other = some (k, some c) → s.Bound l.1 c.ct
  passed : ∀ p ∈ s.kept.passed, ∃ g ∈ s.group, ∀ j ∈ p.1.1, Honest (G := setting ℓ W) j → s.Bound j p.2.1 ∨
    W.identity.verify (s.vs j) (ascii "rime/open-65/session") (signed g.gid (_root_.Rime.number (G := setting ℓ W) j) p.2.1) (p.2.2 j)
theorem Calmly.group {s t : State ℓ W} (c : Calmly s t) {g} (e : g ∈ s.group) : g ∈ t.group :=
  c.2.2.2.2.2.2.2.elim (· ▸ e) fun n => by rw [n.1] at e; cases e
theorem State.Sound.calm {s t : State ℓ W} (h : s.Sound) (c : Calmly s t) : t.Sound := by
  have e := c
  obtain ⟨e1, e2, -, e4, e5, e6, e7, e8⟩ := e
  have b (j ct) : s.Bound j ct → t.Bound j ct := by unfold State.Bound; rw [e2]; exact id
  refine ⟨fun i hi => (e7 i hi).elim (h.honest i) id, by rw [e5, e6]; exact h.keys, ?_, fun l k c e => b _ _ (h.links l k c (e1 ▸ e)),
    fun p hp => ?_⟩
  · rw [e6]; exact e8.elim (· ▸ h.group) (·.2)
  · obtain ⟨g, hg, v⟩ := h.passed p (e4 ▸ hp)
    exact ⟨g, c.group hg, fun j hj hh => (v j hj hh).imp (b _ _) (e6 ▸ id)⟩
def State.after (s : State ℓ W) (i : Parties ℓ) (l : ℕ × ℕ) (s' : Link ℓ W) (n : List (Note (setting ℓ W))) (b : Bool)
    (K : Kept ℓ W) : State ℓ W :=
  { s with links := update s.links (i, l) s', log := n.map (i, ·) ++ s.log, lost := s.lost || b, kept := K }
theorem State.Bound.after {s : State ℓ W} {j ct} (h : s.Bound j ct) (i l s' n b K) : (s.after i l s' n b K).Bound j ct :=
  let ⟨S, msg, e⟩ := h; ⟨S, msg, List.mem_append_right _ e⟩
theorem State.Sound.after {s : State ℓ W} (h : s.Sound) {g} (hg : s.group = some g) {i l s' n} (b) {K : Kept ℓ W}
    (F : Facts g i (s.links (i, l)) s.kept.passed s' n K.passed) : (s.after i l s' n b K).Sound := by
  refine ⟨h.honest, h.keys, h.group, fun l' k c e => ?_, fun p hp => ?_⟩
  · by_cases q : l' = (i, l)
    · subst q
      rcases F.1 k c (by simpa [State.after] using e) with o | ⟨S, msg, o⟩
      · exact (h.links _ k c o).after ..
      · exact ⟨S, msg, List.mem_append_left _ (List.mem_map_of_mem o)⟩
    · exact (h.links l' k c (by simpa [State.after, q] using e)).after ..
  · have old (hp : p ∈ s.kept.passed) := (h.passed p hp).imp fun g ⟨e, v⟩ =>
      And.intro e fun j hj hh => (v j hj hh).imp_left fun y => State.Bound.after y i l s' n b K
    rcases F.2 with e | ⟨k, c, sig, o, v, e⟩
    · exact old (e ▸ hp)
    rcases List.mem_cons.1 (e ▸ hp : p ∈ _ :: s.kept.passed) with rfl | hp
    · refine ⟨g, hg, fun j hj hh => ?_⟩
      by_cases q : j = i
      · subst q; exact .inl ((h.links (j, l) k c o).after ..)
      · obtain ⟨w, hw, y⟩ := v j (mem_erase.2 ⟨q, hj⟩)
        obtain rfl : s.vs j = w := Option.some.inj ((h.group g hg j hh).symm.trans hw)
        exact .inr y
    · exact old hp
end Rime.Sess
