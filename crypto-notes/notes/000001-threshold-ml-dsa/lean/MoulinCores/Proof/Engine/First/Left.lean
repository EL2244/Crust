import MoulinCores.Proof.Engine.First.Client
import MoulinCores.Proof.Engine.First.Owned
import MoulinCores.Proof.Engine.LateLeftForms
import MoulinCores.Proof.Engine.Unread

/-! # The honest parties of the first kind are the client over the left service -/
noncomputable section
namespace MoulinCores.Run.Client.Left
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core AfterMessage
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
open First (More desk Pooled Deposits lot ownGive replies moved poolOf)
open Unread (leaves_bind leaves_map leaves_mono leaves_all leaves_via)

section Tools
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_leaves {P : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
variable [Draws] in
theorem serve_inv (abs : σ → τ) {Inv : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (P : Prog Q R α) {s} (hs : Inv s) : (fun r => (r.1, abs r.2)) <$> P.serve h s = P.serve h' (abs s) := by
  induction P using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun b => ih b hs)
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rw [← e x s hs, bind_map_left]
    exact bind_leaves (keep x s hs) fun a ha => ih a.1 ha
end Tools

variable [D : Draws] {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
  (X : F.Rules C C') {α β : Type} (key : Key)

/-! ## Services -/
theorem up_bind (x : O F C C' α) (k : α → O F C C' β) : up (x >>= k) = up x >>= fun a => up (k a) := via_bind ..
theorem up_map (g : α → β) (x : O F C C' α) : up (g <$> x) = g <$> up x := via_map ..
theorem up_pure (a : α) : up (pure a : O F C C' α) = pure a := rfl
theorem a_bind (c : First.Code F (F.setting C C').Both (Both.Ans _) α) (k : α → First.Code F (F.setting C C').Both (Both.Ans _) β) (f) :
    serveA X (c >>= k) f = serveA X c f >>= fun r => serveA X (k r.1) r.2 := serve_seq ..
theorem a_map (g : α → β) (c : First.Code F (F.setting C C').Both (Both.Ans _) α) (f) :
    serveA X (g <$> c) f = (fun r => (g r.1, r.2)) <$> serveA X c f := serve_map ..
theorem a_pure (a : α) (f) : serveA X (pure a) f = pure (a, f) := rfl
theorem a_after (c : Wire.First.Code F.rings α) (f) : serveA X (First.after c) f = (·, f) <$> onFirst c := by
  rw [serveA, First.after, serve_via, onFirst, ← serve_still]
  congr 1; funext z s; rcases z with z | z <;> simp only [First.outer, Wire.First.look, serve_call]
theorem a_look (z) (f) : serveA X (Wire.First.look z) f = (·, f) <$> onFirst (Wire.First.look z) := by
  simp only [serveA, onFirst, Wire.First.look, serve_call, via_call]
theorem a_user (u : (F.setting C C').User) (f) : serveA X (First.port (call (R := Both.Ans _) (Sum.inl u))) f = up (port (user X.profile u f)) := by
  simp only [First.port, First.outer, via_call, serveA, serve_call]
theorem b_after {σ : Type} (k book e) (c : Wire.First.Code F.rings α) (u : σ) :
    (after (C := C) (C' := C') c).serve (service k book e) u = (·, u) <$> onFirst c := by
  rw [after, serve_via, onFirst, ← serve_still]
  congr 1; funext z s; rcases z with z | z <;> simp only [hashC, core, serve_call, service]
theorem b_extra (x : Extra F) (u) : (extra x).serve (serviceL N X key) u = up (extraL N key x u) := serve_call ..
theorem b_batch (x) (u) : (batch x).serve (serviceL N X key) u = up (left N X key x u) := serve_call ..

/-- Code that calls no oracle of the second kind. -/
def Quiet {Q Z : Type} {A : Q → Type} {V : Z → Type} : Prog (Q ⊕ Z) (Two A V) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Quiet (k b)
  | .ask (.inl _) k => ∀ b, Quiet (k b)
  | .ask (.inr _) _ => False
section Quiet
variable {Q Z : Type} {A : Q → Type} {V : Z → Type}
omit D
theorem Quiet.bind {x : Prog (Q ⊕ Z) (Two A V) α} {k : α → Prog (Q ⊕ Z) (Two A V) β} (h : Quiet x) (h' : ∀ a, Quiet (k a)) : Quiet (x >>= k) := by
  induction x with
  | ret a => exact h' a
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => rcases z with z | z; exacts [fun b => ih b (h b), h.elim]
theorem Quiet.map {x : Prog (Q ⊕ Z) (Two A V) α} (g : α → β) (h : Quiet x) : Quiet (g <$> x) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem quiet_port {Q : Type} {A : Q → Type} (x : Prog Q A α) : Quiet (port (F := F) x) := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask z f ih => exact ih
theorem quiet_forM {ι : Type} {g : ι → Prog (Q ⊕ Z) (Two A V) Unit} (h : ∀ i, Quiet (g i)) (l : List ι) : Quiet (l.forM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (h i).bind fun _ => ih
end Quiet
theorem a_quiet {c : F.Code (F.setting C C').Both (Both.Ans _) α} (h : Quiet c) {g} (hg : ∀ z, g (.inl z) = First.outer z) (f) :
    serveA X (c.via g) f = up (serveRuns X c f) := by
  induction c using Prog.induction_do generalizing f with
  | hp a => rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample, a_bind, LateLeft.serve_bind, LateLeft.serve_sample', up_bind, bind_map_left]
    exact congrArg (sample l >>= ·) (funext fun b => ih b (h b) f)
  | hc x k ih =>
    rcases x with x | x
    · simp only [via_bind, via_call, a_bind, LateLeft.serve_bind, up_bind, hg]
      refine congrArg₂ _ ?_ (funext fun r => ih r.1 (h r.1) r.2)
      rcases x with (x | x) | x <;> simp only [First.outer, serveA, serveRuns, serve_call]
      simp only [up, via_map, hashed, via_call, hashY]
    · exact h.elim
/-- The moves of the second kind that the first kind uses. -/
def Batch : F.Turn (F.setting C C').Adv → Prop | .hash _ | .late .. => False | _ => True
omit D in
theorem quiet_turn (ν') {x : F.Turn (F.setting C C').Adv} (h : Batch x) (s) : Quiet (turnWith ν' N (F.runPorts C C') key x s) := by
  rcases x with z | ⟨x, y⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z <;> simp only [turnWith, turn]
  · exact h.elim
  · split_ifs <;> first | trivial | exact (quiet_forM (fun _ => quiet_port _) _).bind fun _ => trivial
  · split_ifs; exacts [trivial, (quiet_port _).map _]
  · split_ifs
    · split
      · trivial
      · exact fun _ => (quiet_port _).bind fun r => by cases r <;> trivial
    · exact (quiet_port _).map _
  · exact (quiet_port _).map _
  · split
    · split_ifs
      · exact (quiet_port _).bind fun r => by cases r <;> trivial
      · trivial
    · trivial
  · trivial
  · exact h.elim
  · exact (quiet_port _).map _
theorem a_common {x : F.Turn (F.setting C C').Adv} (h : Batch x) (s : First.Home F C C') (f) :
    serveA X (First.common N (D.law p) (First.runPorts F C C') key x s) f =
      (fun r => ((r.1, { s with base := r.2.1 }), r.2.2)) <$> up (left N X key x (s.base, f)) := by
  rw [First.common, a_map, Over.left, up_map, Functor.map_map]
  exact congrArg _ (a_quiet X (quiet_turn N key _ h s.base) (fun _ => rfl) f)

/-! ## The invariant -/
/-- The public memory is in order, and nothing is stored before the key. -/
def Good (u : Left F C C') : Prop := Owned C u.1.toFront ∧
  (¬ u.1.desk.book.keyed → u.1.desk.book.key = none ∧ u.1.salts = 0 ∧ u.2.store = fun _ _ => none)
omit D in
theorem store_adversary (z) (f : (F.setting C C').Func) : Leaves (fun r => r.2.store = f.store) (adversary X.matching z f) := by
  cases z <;> simp only [adversary]
  case hash z => exact fun _ => rfl
  case enter i n e o =>
    repeat' split
    all_goals first | rfl | exact fun _ => rfl
  all_goals
    show _ = _
    repeat' split
    all_goals rfl
theorem store_adv (z) (f : (F.setting C C').Func) : Leaves (fun r => r.2.store = f.store) (adv X z f) := by
  cases z <;> simp only [adv] <;> try exact store_adversary X _ f
  · exact leaves_map (leaves_all _ fun _ => rfl)
  · refine leaves_map (leaves_mono (store_adversary X _ _) fun r e => e.trans ?_)
    unfold fitted; split <;> rfl
omit D in
theorem store_start (j x w) (f : (F.setting C C').Func) : Leaves (fun r => r.2.store = f.store) (user X.profile (.start j x w) f) := by
  simp only [user]
  repeat' split
  · rfl
  · intro rid; show _ = _; split_ifs <;> rfl
  · rfl
omit D in
theorem join_key {s s' : F.Front} {j o} (e : s.join N C j o = some s') : s.desk.book.key ≠ none := fun z => by
  simp only [Front.join] at e
  split_ifs at e with h
  have : (s.list o).desk.book.key = none := by unfold Front.list; split_ifs <;> exact z
  simp only [Front.local', Book.step, this] at h
  cases h.1
theorem good_left {x : F.Turn (F.setting C C').Adv} (h : Batch x) {u : Left F C C'} (g : Good u) : Leaves (fun r => Good r.2) (left N X key x u) := by
  obtain ⟨s, f⟩ := u
  have stay {γ : Type} {y : Prog (F.setting C C').Hash (Hash.Ans _) (γ × (F.setting C C').Func)} (e : Leaves (fun r => r.2.store = f.store) y) :
      Leaves (fun r => Good (s, r.2)) (port (F := F) y) :=
    leaves_via (leaves_mono e fun r e => ⟨g.1, fun z => ⟨(g.2 z).1, (g.2 z).2.1, e.trans (g.2 z).2.2⟩⟩) _
  rcases x with z | ⟨x, y⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · exact h.elim
  · rw [LateLeft.left_key]
    show Good _
    split_ifs <;> first | exact g | exact ⟨g.1.same rfl rfl rfl rfl rfl rfl, fun z => (z trivial).elim⟩
  · rw [LateLeft.left_draw]
    split_ifs with k
    · exact g
    · refine leaves_map (leaves_all _ fun r => ?_)
      dsimp only
      split_ifs <;> exact ⟨g.1.same rfl rfl rfl rfl rfl rfl, fun z => (k (g.2 z).1).elim⟩
  · by_cases hj : j ∈ p.signers o.crew
    · rw [LateLeft.left_signer _ _ _ _ _ hj]
      rcases e : s.join N C j o with _ | s'
      · exact g
      · refine fun y => leaves_map (leaves_mono (stay (store_start X ..)) fun r hr => ?_)
        rcases r with ⟨_ | b, f'⟩
        · exact hr
        · refine ⟨g.1.join e, fun z => (join_key N e (g.2 fun w => z ?_).1).elim⟩
          simp only [Front.join] at e
          split_ifs at e with c
          cases e
          obtain ⟨r, -, -, -, -, e⟩ := local_join _ _ _ c.1
          show (Front.local' ..).2.keyed
          rw [e]
          show (s.list o).desk.book.keyed
          unfold Front.list; split_ifs <;> exact w
    · rw [LateLeft.left_helper _ _ _ _ _ hj]; exact leaves_map (stay (store_start X ..))
  · rw [LateLeft.left_other]; exact g
  · rw [LateLeft.left_collect]
    show Good _
    split
    · next n' r o e₁ e₂ =>
      split_ifs with c
      · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e₁
        obtain ⟨_, e, e'⟩ := Option.map_eq_some_iff.1 e
        cases e'
        exact ⟨g.1.pass _ e c, g.2⟩
      · exact g
    · exact g
  · rw [LateLeft.left_fail]
    show Good _
    rcases s.runs j n with _ | m
    · exact g
    · refine ⟨g.1.fail m j, ?_⟩
      show ¬ (Front.local' ..).2.keyed → (Front.local' ..).2.key = none ∧ _
      rcases local_fail (N := N) (C := C) s.toFront m j with e | ⟨-, e⟩ <;> rw [e] <;> exact g.2
  · exact h.elim
  · rw [LateLeft.left_engine]
    refine leaves_map (stay (leaves_mono (store_adv X z _) fun r e => e.trans ?_))
    cases z <;> rfl

end MoulinCores.Run.Client.Left
