import Refine.MoulinMajorityFull.Proof.LevelSpec
open MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
open MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}

section
variable (k : Kit G) (X : Tables) (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ))
def heardG (root : Prog (OnBytes.Play G) Play.Reply α) (q : Question G) (p : Prog (OnBytes.Play G) Play.Reply α)
    (hp : Sub p root) (l : OnBytes.Log G) (t : σ) : PMF (ByteBlame.CorruptReply G × (Wait G α root × OnBytes.Log G × σ)) :=
  (distOn h (seg k root q.1.1 p hp l) t).map fun r =>
    match r.1.1 with
    | .acts a e => ({ a with mute := a.mute ∪ r.1.2.cut }, .on e, { r.1.2 with cut := ∅ }, r.2)
    | .ends a => (idle, .done a, r.1.2, r.2)
def resume (root : Prog (OnBytes.Play G) Play.Reply α) (q : Option (Question G)) :
    (p : Prog (OnBytes.Play G) Play.Reply α) → Sub p root → {p' // Sub p' root}
  | .ask (.inr _) g, hp => ⟨g q, (Sub.ask q .self).trans hp⟩
  | .ask (.inl x) g, hp => ⟨.ask (.inl x) g, hp⟩
  | .draw d g, hp => ⟨.draw d g, hp⟩
  | .ret a, hp => ⟨.ret a, hp⟩
def placeOf {root : Prog (OnBytes.Play G) Play.Reply α} (e : Place root) : {p // Sub p root} := (equivShrink _).symm e
def resumeAt (root : Prog (OnBytes.Play G) Play.Reply α) (q : Option (Question G)) (c : {p // Sub p root}) :
    {p' // Sub p' root} := resume root q c.1 c.2
def heardAt (root : Prog (OnBytes.Play G) Play.Reply α) (q : Question G) (c : {p // Sub p root}) (l : OnBytes.Log G) (t : σ) :
    PMF (ByteBlame.CorruptReply G × (Wait G α root × OnBytes.Log G × σ)) := heardG k h root q c.1 c.2 l t
def answersG (root : Prog (OnBytes.Play G) Play.Reply α) :
    (x : ByteMove G ⊕ Option (Question G)) → Wait G α root × OnBytes.Log G × σ →
      PMF (Two ByteMove.Reply (Asks G) x × (Wait G α root × OnBytes.Log G × σ))
  | .inl (.ora z), s => PMF.pure (X.ora z, s)
  | .inl (.fn f), s => PMF.pure (X.call f, s)
  | .inl (.committee ..), (.done a, l, t) | .inl (.outside ..), (.done a, l, t) | .inl (.start ..), (.done a, l, t)
  | .inl (.reply ..), (.done a, l, t) | .inl (.abort _), (.done a, l, t) | .inl (.sign ..), (.done a, l, t)
  | .inl (.hedge ..), (.done a, l, t) | .inl (.refused ..), (.done a, l, t) => PMF.pure (none, .done a, l, t)
  | .inl x, (w, l, t) => (h (.inr x) t).map fun r => (r.1, w, moved k l x r.1, r.2)
  | .inr none, (w, l, t) => PMF.pure (l.parties.length, w, l, t)
  | .inr (some q), (.fresh, l, t) => heardG k h root q root .self l t
  | .inr (some q), (.on e, l, t) => heardAt k h root q (resumeAt root (some q) (placeOf e)) l t
  | .inr (some _), (.done a, l, t) => PMF.pure (idle, .done a, l, t)
def restG (last : α × Option β × Bool → σ → PMF Bool) (root : Prog (OnBytes.Play G) Play.Reply α) (z : β × List ℕ) :
    Wait G α root × OnBytes.Log G × σ → PMF Bool
  | (.done a, _, t) => last (a, none, false) t
  | (.fresh, l, t) => (distOn h (meet k root (.ret z) l) t).bind fun r => last r.1 r.2
  | (.on e, l, t) => (distOn h (meet k (resumeAt root none (placeOf e)).1 (.ret z) l) t).bind fun r => last r.1 r.2
end

def Same (l l' : OnBytes.Log G) : Prop := l.parties = l'.parties ∧ l.dead = l'.dead ∧ l.cut = l'.cut
theorem placeOf_place {root : Prog (OnBytes.Play G) Play.Reply α} (p : Prog (OnBytes.Play G) Play.Reply α)
    (hp : Sub p root) : placeOf (equivShrink _ ⟨p, hp⟩) = ⟨p, hp⟩ := Equiv.symm_apply_apply _ _
theorem Same.refl (l : OnBytes.Log G) : Same l l := ⟨rfl, rfl, rfl⟩
theorem Same.after (k : Kit G) {l l' : OnBytes.Log G} (s : Same l l') (x : Call G) (y : Approvals.Reply x) :
    Same (l.after k x y) (l'.after k x y) := by
  obtain ⟨a, b, c⟩ := s
  rcases l with ⟨s1, d1, c1, o1⟩; rcases l' with ⟨s2, d2, c2, o2⟩
  simp only at a b c; subst a b c
  unfold Log.after; split <;> exact ⟨rfl, rfl, rfl⟩
theorem Same.cut0 {l l' : OnBytes.Log G} (s : Same l l') : Same { l with cut := ∅ } { l' with cut := ∅ } := ⟨s.1, s.2.1, rfl⟩
end Refine.MoulinMajorityFull.Level
