import Refine.MoulinMajorityFull.Proof.LevelStopEnds
open MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node)
variable {G : Setup} {α β γ : Type} (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α)
  (F : β × List ℕ → PMF Bool) (ρ : γ → β × List ℕ)

def SameLog (l l' : OnBytes.Log G) : Prop := l.parties = l'.parties ∧ l.dead = l'.dead ∧ l.cut = l'.cut
theorem SameLog.after {l l' : OnBytes.Log G} (s : SameLog l l') (x : Call G) (y : Reply x) :
    SameLog (l.after k x y) (l'.after k x y) := by
  obtain ⟨a, b, c⟩ := s
  rcases l with ⟨s1, d1, c1, o1⟩; rcases l' with ⟨s2, d2, c2, o2⟩
  simp only at a b c; subst a b c
  unfold Log.after; split <;> exact ⟨rfl, rfl, rfl⟩

theorem distOn_map' {Q σ δ ε : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (φ : δ → ε) (p : Prog Q R δ)
    (s : σ) : distOn ans (φ <$> p) s = (distOn ans p s).map fun r => (φ r.1, r.2) := by
  rw [show φ <$> p = p.bind fun a => .ret (φ a) from rfl, distOn_bind', PMF.map]
  rfl

def coordinatorSide (P : Coordinator.Play G γ) (s : EnvOn k level root) : PMF Bool :=
  (distOn (answersOn k level X root) P s).bind fun e => F (ρ e.1)
def afterSeg (f : ByteBlame.CorruptReply G → Coordinator.Play G γ) (r : (Halt G α root × OnBytes.Log G) × (whole k level).σ) : PMF Bool :=
  match r.1.1 with
  | .acts a e => coordinatorSide k level X root F ρ (f { a with mute := a.mute ∪ r.1.2.cut }) (.on e, { r.1.2 with cut := ∅ }, r.2)
  | .ends a => coordinatorSide k level X root F ρ (f idle) (.done a, r.1.2, r.2)

def UOn (P : Coordinator.Play G γ) : Prop :=
  ∀ (a0 : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (OnBytes.Play G) Play.Reply α)
    (hp : Sub (.ask (.inr a0) g) root) (l l' : OnBytes.Log G) (t : (whole k level).σ), SameLog l l' →
    (distOn (hostAt k level X) (OnBytes.upTo k (fun h s => meetFin k (g (OnBytes.asked h)) h s) (ρ <$> P) l') t).bind (endF k level F) =
      coordinatorSide k level X root F ρ P (.on (equivShrink _ ⟨.ask (.inr a0) g, hp⟩), l, t)
def QOn (q : Question G) (f : ByteBlame.CorruptReply G → Coordinator.Play G γ) : Prop :=
  ∀ (Pa : Prog (OnBytes.Play G) Play.Reply α) (hPa : Sub Pa root) (l l' : OnBytes.Log G) (t : (whole k level).σ), SameLog l l' →
    (distOn (hostAt k level X) (meetFin k Pa (ρ <$> (.ask (.inr (some q)) f : Coordinator.Play G γ)) l') t).bind (endF k level F) =
      (distOn (hostAt k level X) (seg k root q.1.1 Pa hPa l) t).bind (afterSeg k level X root F ρ f)
end Refine.MoulinMajorityFull.Level
