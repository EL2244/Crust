import MoulinUnaided.Proof.Released.Renote
import MoulinUnaided.Proof.Core.All
import MoulinUnaided.Proof.Cheap
import Common.Hops.Proof.Basic
/-! # The book of the core and the book of the signer -/
noncomputable section
namespace MoulinUnaided.Released
open Common Moulin Classical Function Core
open IdealSigner (Oracle)
variable {α : Type} (Q : Caps)

abbrev Signed := IdealSigner.Released.Book
/-- The signer under the key s, with its book. -/
def signer (s : Pair) (x : IdealSigner.Call) (σ : IdealSigner.State × Signed) :
    Prog Oracle Oracle.Answer (x.Reply × IdealSigner.State × Signed) :=
  (fun y => (y.1, y.2, σ.2.note y.2.log.head? x y.1)) <$> IdealSigner.answer Q.signer s x σ.1
/-- The calls that write the signer's book. -/
def loud : IdealSigner.Call → Bool | .commit .. | .release .. => true | _ => false
theorem calm_leaves {s P} {p : Boxed α} (c : p.Calls loud 0) (h : Leaves P p) (σ) (B : Signed) :
    Leaves (fun r => P r.1 ∧ r.2.2 = B) (p.serve (signer Q s) (σ, B)) := by
  induction p generalizing σ with
  | ret a => exact ⟨h, rfl⟩
  | draw d k ih => exact fun b => ih b (c b) (h b) σ
  | ask x k ih =>
    have e (l r) : B.note l x r = B := by
      have := c.1; cases x <;> first | rfl | simp [loud] at this
    show Leaves _ (signer Q s x (σ, B) >>= _)
    rw [signer, bind_map_left]
    exact leaves_seq _ fun y => by simp only [e]; exact ih _ ((c.2 _).mono (Nat.sub_le ..)) (h _) _
open Prog.Calls in
theorem calm (x : Call) (h₁ : ∀ a b c, x ≠ .commit a b c) (h₂ : ∀ a b c d, x ≠ .respond a b c d) (s) : (simulate Q x s).Calls loud 0 := by
  have ora (z) : (viaBox z).Calls loud 0 := call_zero rfl 0
  have msg (y : IdealSigner.Call) (h : loud y = false) : (Common.call y : Boxed y.Reply).Calls loud 0 := call_zero h 0
  obtain ⟨p, n⟩ := s
  cases x <;> simp only [simulate]
  · exact (ora _).map
  · refine Prog.Calls.ite (bind (msg _ rfl) fun _ => bind (msg _ rfl) fun _ => bind (msg _ rfl) (b := 0) fun _ => ?_) (pure _ _)
    split_ifs
    · exact bind (msg _ rfl) fun _ => sample_bind fun _ => pure _ 0
    · exact sample_bind fun _ => sample_bind fun _ => pure _ _
  · split
    · exact bind (calls_check _) fun _ => Prog.Calls.ite (bind (ora _) fun _ => pure _ 0) (pure _ _)
    · exact pure _ _
  · split
    · exact bind (ora _) fun _ => bind (calls_check _) fun _ => pure _ 0
    · exact pure _ _
  · exact Prog.Calls.ite (bind_le (Prog.Calls.each fun _ => msg _ rfl) (fun _ => sample_bind fun _ => pure _ 0) (by omega)) (pure _ _)
  · split
    · exact bind (calls_check _) fun _ => pure _ 0
    · exact pure _ _
  · exact (h₁ _ _ _ rfl).elim
  · split
    · refine bind_le (calls_pickOn ora _ _ _) (fun r => ?_) (b := 0) (by omega)
      split
      · exact bind (msg (.test ..) rfl) fun _ => pure _ 0
      · exact pure _ _
    · exact pure _ _
  · split
    · exact sample_bind fun _ => pure _ _
    · exact pure _ _
  · exact (h₂ _ _ _ _ rfl).elim
/-- No attempt is fresh again. -/
def Onward (p p' : Public) : Prop := ∀ s a, p'.tries s a = .fresh → p.tries s a = .fresh
theorem onward_set (p : Public) (sid a) {x : TryStage} (h : x ≠ .fresh) : Onward p (p.setTry sid a x) := fun s b e => by
  simp only [Public.setTry] at e
  by_cases c : s = sid
  · subst c; rw [update_self] at e
    by_cases d : b = a
    · subst d; rw [update_self] at e; exact (h e).elim
    · rwa [update_of_ne d] at e
  · rwa [update_of_ne c] at e
attribute [local irreducible] pick pickOn digest in
theorem onward (x : Call) (p : Public) (n : Notes) : Leaves (fun r => Onward p r.2.1) (simulate Q x (p, n)) := by
  have same : Onward p p := fun _ _ => id
  cases x <;> simp only [simulate]
  case oracle z => exact leaves_map _ fun _ => same
  case keying sid old => split_ifs <;> first | exact same | (repeat (first | exact same | refine leaves_seq _ fun _ => ?_))
  case seed sid D sd τ =>
    split
    · refine leaves_seq _ fun _ => ?_
      split; exacts [leaves_seq _ fun _ => same, same]
    · exact same
  case opened sid X b t τ =>
    split
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ?_
      simp only [Public.finish]
      split <;> exact same
    · exact same
  case batch => split_ifs; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => same, same]
  case loaded => split; exacts [leaves_seq _ fun _ => same, same]
  case commit =>
    split
    · split_ifs; exacts [leaves_seq _ fun _ => onward_set p _ _ nofun, same]
    · exact same
  case test =>
    split
    · refine leaves_seq _ fun _ => ?_
      split; exacts [leaves_seq _ fun _ => onward_set p _ _ nofun, onward_set p _ _ nofun]
    · exact same
  case mask => split; exacts [leaves_seq _ fun _ => onward_set p _ _ nofun, same]
  case respond =>
    split
    · split_ifs <;> exact leaves_seq _ fun _ => leaves_seq _ fun _ => onward_set p _ _ nofun
    · exact same

/-- What the signer released, the core answered. -/
structure Link (p : Public) (K : Book) (B : Signed) : Prop where
  released : ∀ e ∈ B.released, e.1 ∈ K.answered
  opened : ∀ sid k (a : Slot) e, B.opened (block sid k a.1, a.2) = some e → p.tries sid a ≠ .fresh ∧ K.opened (sid, a) = some e.1
theorem Link.onward {p p' K B} (l : Link p K B) (h : Onward p p') : Link p' K B :=
  ⟨l.released, fun sid k a e q => (l.opened sid k a e q).imp_left (mt (h _ _))⟩
theorem slot_inj {sid sid' k k'} {a a' : Slot} (h : (block sid k a.1, a.2) = (block sid' k' a'.1, a'.2)) : (sid, a) = (sid', a') := by
  have h1 : 8 * sid + a.1.val = 8 * sid' + a'.1.val := congrArg (·.1.1) h
  have := a.1.2; have := a'.1.2
  exact Prod.ext (by dsimp only; omega) (Prod.ext (Fin.ext (by dsimp only; omega)) (congrArg (·.2) h))
attribute [local irreducible] pick digest in
theorem head_commit (C s no j m r p σ) : Leaves (fun y => y.1 = none ∨ ∃ mu, y.2.log.head? = some (m, mu))
    (IdealSigner.answer C s (.commit no j m r p) σ) := by
  simp only [IdealSigner.answer]
  split
  · split_ifs
    · refine leaves_seq _ fun _ => ?_
      refine leaves_seq _ fun _ => ?_
      exact leaves_pure (.inr ⟨_, rfl⟩)
    · exact .inl rfl
  · exact .inl rfl
theorem link_step (s) (x : Call) {p K B} (l : Link p K B) (n σ) :
    Leaves (fun r => Link r.1.2.1 (K.note x r.1.1) r.2.2) ((simulate Q x (p, n)).serve (signer Q s) (σ, B)) := by
  by_cases h : (∀ a b c, x ≠ .commit a b c) ∧ ∀ a b c d, x ≠ .respond a b c d
  · have e (r) : K.note x r = K := by cases x <;> first | rfl | exact (h.1 _ _ _ rfl).elim | exact (h.2 _ _ _ _ rfl).elim
    refine leaves_imp (calm_leaves Q (calm Q x h.1 h.2 _) (onward Q x p n) σ B) fun r q => ?_
    rw [e, q.2]; exact l.onward q.1
  cases x
  case commit sid a msg =>
    simp only [simulate]
    split
    swap; · exact l
    rename_i k pub _ dw _ fresh
    split_ifs
    swap; · exact l
    rw [serve_seq, serve_call, signer, bind_map_left]
    refine Hop.leaves_bind (head_commit _ _ _ _ _ _ _ _) fun y hy => ?_
    have old (sid' k') (a' : Slot) (e) (q : B.opened (block sid' k' a'.1, a'.2) = some e) :
        (p.setTry sid a (.opened msg)).tries sid' a' ≠ .fresh ∧ update K.opened (sid, a) msg (sid', a') = some e.1 := by
      obtain ⟨u, v⟩ := l.opened _ _ _ _ q
      exact ⟨mt (onward_set p sid a (x := .opened msg) nofun _ _) u, (update_of_ne (fun c => by cases c; exact u fresh) ..).trans v⟩
    obtain ⟨_ | w, σ'⟩ := y
    · exact ⟨l.released, old⟩
    obtain ⟨mu, hm⟩ := hy.resolve_left nofun
    refine ⟨l.released, fun sid' k' a' e q => ?_⟩
    by_cases c : (block sid' k' a'.1, a'.2) = (block sid k a.1, a.2)
    · cases slot_inj c
      have q' : σ'.log.head? = some e := by simpa only [IdealSigner.Released.Book.note, c, update_self] using q
      cases q'.symm.trans hm
      exact ⟨by simp [Public.setTry], update_self ..⟩
    · exact old _ _ _ _ ((update_of_ne c ..).symm.trans q)
  case respond sid a τ known =>
    simp only [simulate]
    split
    swap; · exact l
    rename_i old k _ _ _ c _ _
    have more (y) (B' : Signed) (o : B'.opened = B.opened) (r : ∀ e ∈ B'.released, e ∈ B.released ∨ B.opened (block sid k a.1, a.2) = some e) :
        Link (p.setTry sid a .done) (K.note (.respond sid a τ known) (some y)) B' :=
      ⟨fun e he => List.mem_append.2 ((r e he).elim (fun q => .inr (l.released e q)) fun q => .inl (by simp [(l.opened _ _ _ _ q).2])),
        fun _ _ _ _ q => (l.onward (onward_set p sid a (x := .done) nofun)).opened _ _ _ _ (o ▸ q)⟩
    have rest {β : Type} (z : Option β) (f : β → Vec 5 Fp) (σ') (B' : Signed) (o : B'.opened = B.opened)
        (r : ∀ e ∈ B'.released, e ∈ B.released ∨ B.opened (block sid k a.1, a.2) = some e) :
        Leaves (fun r => Link r.1.2.1 (K.note (.respond sid a τ known) r.1.1) r.2.2) (((z.elim (sample (unif _)) fun z => pure (f z)) >>= fun y =>
          (pure (some (Field.z.of y), p.setTry sid a .done, n) : Boxed (Option Val × Public × Notes))).serve (signer Q s) (σ', B')) := by
      cases z; exacts [fun _ => more _ _ o r, more _ _ o r]
    split_ifs
    · rw [serve_seq, serve_map, serve_call, signer, Functor.map_map, bind_map_left]
      refine leaves_seq _ fun y => rest _ _ _ _ ?_ fun e he => ?_
      · rcases y with ⟨_ | _ | _, _⟩ <;> rfl
      · rcases y with ⟨_ | _ | _, _⟩
        exacts [.inl he, .inl he, (List.mem_append.1 he).symm.imp_right Option.mem_toList.1]
    · exact rest (β := Unit) none (fun _ => 0) _ _ rfl fun _ => .inl
  all_goals exact (h ⟨nofun, nofun⟩).elim
end MoulinUnaided.Released
