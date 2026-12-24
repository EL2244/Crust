import Refine.StatelessKeygen.Proof.OnceBacked
/-! # What a party writes once stays, step by step -/
noncomputable section
namespace Refine.StatelessKeygen.Once
open Common Rust Classical
open nunatak_stateless (Abort)

variable (E : Setting)
/-- The outcome y of a step on p keeps what was written, and its reply has what it needs. -/
def Fine (p : Party) (y : Out Reply) : Prop :=
  Stays p y.2 ∧ ∀ r, y.1 = .ok r → Needs E p y.2 r ∧ (r.GoesOn → y.2.disk.last = p.disk.last)
variable {E}
theorem refused {p q : Party} {a : Abort} (h : Stays p q) : Fine E p (.error a, q) := ⟨h, nofun⟩
theorem plain {p q : Party} {r : Reply} (h : Stays p q) (n : Needs E p q r) (l : r.GoesOn → q.disk.last = p.disk.last) :
    Fine E p (.ok r, q) := ⟨h, fun _ e => by cases e; exact ⟨n, l⟩⟩
theorem mapped {α : Type} {p q : Party} {x : Except Abort α} {f : α → Reply} (h : Stays p q)
    (n : ∀ a, x = .ok a → Needs E p q (f a) ∧ ((f a).GoesOn → q.disk.last = p.disk.last)) : Fine E p (x.map f, q) := by
  cases x
  exacts [refused h, plain h (n _ rfl).1 (n _ rfl).2]
theorem marks (p : Party) : Fine E p (.ok p.marks, p) := plain (refl p) trivial fun _ => rfl
theorem stop {f : Found} {L j r} (h : f.stop L j = some r) {p q : Party} (s : Stays p q) : Fine E p (.ok r, q) := by
  unfold Found.stop at h
  cases c : f.complaint <;> simp only [c, Option.map_none, Option.map_some, Option.none_or, Option.some_or] at h
  · split_ifs at h; cases h; exact plain s trivial nofun
  · cases h; exact plain s trivial nofun
theorem onView {p : Party} {f : View → Out Reply}
    (h : ∀ v, p.view = some v → ¬ E.Elsewhere p (E.lambda v.list) → Fine E p (f v)) : Fine E p (E.onView p f) := by
  unfold Setting.onView
  split
  · split_ifs with c
    exacts [refused (refl p), h _ ‹_› c]
  · exact refused (refl p)
/-- A step on a later state q, with the same final state, is fine for p. -/
theorem later {p q : Party} {y : Out Reply} (s : Stays p q) (l : q.disk.last = p.disk.last) (h : Fine E q y) : Fine E p y := by
  obtain ⟨a1, -, -, a4, a5, a6, -⟩ := s.head
  have b : q.Banned ↔ p.Banned := by unfold Party.Banned; rw [a5, a6, l]
  refine ⟨trans s h.1, fun r e => ⟨?_, fun g => ((h.2 r e).2 g).trans l⟩⟩
  have n := (h.2 r e).1
  cases r <;> simp only [Needs, a1, a4, b] at n ⊢ <;> exact n

variable (E) (p : Party)
theorem onHellos (hs) : Fine E p (E.onHellos p hs) := by
  unfold Setting.onHellos
  split_ifs
  · refine mapped ?_ fun _ _ => ⟨trivial, nofun⟩
    refine fold_rel (fun a b : List Hello × Party => Stays a.2 b.2) (fun b => refl b.2) (fun _ _ _ => trans) _ (fun y h => ?_) hs ([], p)
    split_ifs
    · cases e : E.serve y.2 h
      · exact refl _
      · rw [serve_same E e]; exact stays_served ..
    · exact refl _
  · exact refused (refl p)
theorem onList (L d f ws) : Fine E p (E.onList p L d f ws) := by
  unfold Setting.onList
  dsimp only
  split_ifs with c1 c2 c3 c4
  · exact marks p
  · exact refused (refl p)
  · split
    · exact stop ‹_› (stays_keep ..)
    · exact mapped (trans (stays_keep ..) (stays_view ..)) fun _ _ => ⟨fun b => c4 ⟨‹_›, b⟩, fun _ => rfl⟩
  all_goals exact refused (refl p)
theorem onForward (L h) : Fine E p (E.onForward p L h) := by
  unfold Setting.onForward
  dsimp only
  split_ifs
  · exact marks p
  · exact refused (refl p)
  · split
    · exact refused (refl p)
    · rename_i q e
      exact mapped (serve_same E e ▸ stays_served ..) fun _ _ => ⟨trivial, nofun⟩
  · exact refused (refl p)
theorem onCommit (c o ws) : Fine E p (E.onCommit p c o ws) := onView fun v _ _ => by
  dsimp only
  by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
  · rw [if_pos c1]; exact refused (refl p)
  rw [if_neg c1]
  by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
  · rw [if_pos c2]; exact refused (refl p)
  rw [if_neg c2]
  refine mapped { refl p with mark := fun _ h => mem_or h } fun a e => ⟨⟨fun b => c1 (.inl b), fun x hx => ?_⟩, fun _ => rfl⟩
  split_ifs at e with c3
  all_goals first
    | (cases e; cases hx)
    | (obtain ⟨m, hm, g⟩ := c3
       refine ⟨m, hm, ?_⟩
       rw [g]
       cases s : E.sig p.sk p.disk.me "commit" (E.lambda v.list) <;> rw [s] at e <;> cases e
       cases hx; rfl)
theorem onProve (o ws) : Fine E p (E.onProve p o ws) := onView fun v _ _ => by
  dsimp only
  by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
  · rw [if_pos c]; exact refused (refl p)
  · rw [if_neg c]; exact plain (stays_view ..) trivial fun _ => rfl
theorem onEnds (l) : Fine E p (E.onEnds p l) := onView fun v _ _ => by
  dsimp only
  split_ifs
  · exact plain (refl p) trivial nofun
  · split
    exacts [refused (refl p), plain (stays_view ..) trivial fun _ => rfl]
  · exact refused (refl p)
theorem onSignProof : Fine E p (E.onSignProof p) := onView fun v _ _ => by
  cases v.proof
  exacts [refused (refl p), mapped (refl p) fun _ _ => ⟨trivial, nofun⟩]
theorem onCubes (c e) : Fine E p (E.onCubes p c e) := onView fun v _ _ => by
  dsimp only
  split_ifs
  · exact refused (refl p)
  · exact plain { refl p with commits := fun _ h => mem_or h } trivial fun _ => rfl
  · exact refused (refl p)
theorem onKey (o t) : Fine E p (E.onKey p o t) := onView fun v _ _ => by
  dsimp only
  split_ifs
  · exact refused (refl p)
  · split
    exacts [refused (refl p), plain (stays_view ..) trivial fun _ => rfl]
theorem ending (f r s) : Stays p (E.ending p f r s).2 ∧ ∀ x, (E.ending p f r s).1 = .ok x →
    Needs E p (E.ending p f r s).2 x ∧ ¬ x.GoesOn ∧ ∃ a b, x = .final a b := by
  unfold Setting.ending
  dsimp only
  split_ifs with c
  · exact ⟨refl p, nofun⟩
  split
  · exact ⟨refl p, nofun⟩
  refine ⟨{ refl p with last := fun l h => ?_, final := fun g h => ⟨f, rfl, by_contra fun n => c ⟨g, h, Ne.symm n⟩⟩ }, ?_⟩
  · refine ⟨_, rfl, ?_⟩
    rw [show p.disk.last = some l from h]
    exact ⟨rfl, finals_prefix .., id, fun _ _ _ h => h⟩
  · rintro _ ⟨⟩
    exact ⟨⟨f, rfl, ‹_›⟩, nofun, _, _, rfl⟩
theorem ended {q : Party} (h : Stays p q) (f r s) : Fine E p (E.ending q f r s) := by
  obtain ⟨a, b⟩ := ending E q f r s
  refine ⟨trans h a, fun x e => ?_⟩
  obtain ⟨n, g, _, _, rfl⟩ := b x e
  refine ⟨?_, fun k => absurd k g⟩
  simpa only [Needs, h.head.1, h.head.2.2.2.1] using n
theorem onFinal (o t) : Fine E p (E.onFinal p o t) := onView fun v _ _ => by
  split_ifs
  · exact refused (refl p)
  · split
    exacts [refused (refl p), ended E p (refl p) ..]
theorem onRepair (L d f r s c) : Fine E p (E.onRepair p L d f r s c) := by
  unfold Setting.onRepair
  dsimp only
  split_ifs
  · exact marks p
  · split
    · exact stop ‹_› (stays_keep ..)
    · exact refused (stays_keep ..)
    · exact ended E p (trans (stays_keep ..) (stays_commits ..)) ..
  all_goals exact refused (refl p)
theorem onPairWith (h x) : Fine E p (E.onPairWith p h x) := by
  unfold Setting.onPairWith
  dsimp only
  split
  · exact mapped (stays_parts p _ (keep_higher _ _ _)) fun _ e => ⟨⟨_, ‹_›, e⟩, nofun⟩
  · exact refused (refl p)
theorem onTags (P W) : Fine E p (E.onTags p P W) := by
  unfold Setting.onTags
  split
  · exact refused (refl p)
  · split_ifs
    · exact refused (refl p)
    · cases E.gives p.disk _ P W true
      exacts [refused (refl p), plain (refl p) trivial nofun]
theorem step (s : Step) : Fine E p (E.step p s) := by
  cases s
  exacts [mapped (refl p) fun _ _ => ⟨trivial, nofun⟩, onHellos .., onList .., onForward .., onCommit .., onProve .., onEnds ..,
    onSignProof .., onCubes .., onKey .., onFinal .., onTags .., onRepair .., onPairWith .., marks p]
theorem steps : ∀ (l : List Step) (p : Party), Fine E p (E.steps p l)
  | [], p => refused (refl p)
  | [s], p => step E p s
  | s :: t :: l, p => by
    have h := step E p s
    rw [Setting.steps]
    · split
      · rename_i r q e
        rw [e] at h
        split_ifs with g
        exacts [later h.1 ((h.2 r rfl).2 g) (steps (t :: l) q), h]
      · exact h
    · nofun
theorem request (rq : Request) : Fine E p (E.request p rq) := by
  cases rq
  · exact step ..
  · refine onView fun v _ _ => ?_
    split
    · exact refused (refl p)
    · split_ifs
      exacts [step .., refused (refl p)]
  · exact steps ..
theorem answer (x) : Stays p (E.answer p x).2 := by
  unfold Setting.answer
  split
  exacts [refl p, (request E p _).1]
theorem finish (x) : Stays p (E.finish p x).2 := by
  unfold Setting.finish
  split
  · exact refl p
  · rename_i y f l _ _ hl
    have k (b : Bool) (hb : l.ended → b) : Stays p { p with disk.last := some { l with
        finals := E.addFinals (E.body f) l.finals y.finals, sets := E.takeTags p.disk f y.given l.sets, ended := b } } :=
      { refl p with last := fun m h => ⟨_, rfl, by
          cases hl.symm.trans h
          exact ⟨rfl, finals_prefix .., hb, takeTags_more E _ _ _ _⟩⟩ }
    dsimp only
    split_ifs
    exacts [k _ id, k _ id, k true fun _ => rfl]
  · exact refl p
theorem named (x) : Stays p (E.nameCoordinator p x).2 := by
  unfold Setting.nameCoordinator
  split_ifs
  exacts [refl p, refl p, refl p, { refl p with named := List.prefix_append .. }]

end Refine.StatelessKeygen.Once
