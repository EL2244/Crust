import Refine.MoulinMajority.Join.FedRelay
import Refine.MoulinMajority.Join.KeepsReply
import Refine.MoulinMajority.Join.KeepsSign
import Refine.MoulinMajority.Join.KeepsStart
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.OnBytes.RunBytesDraw
import MoulinMajority.Witness.Spec.SigningOnBytes
open MoulinMajority MoulinMajority.Approvals
/-! # Runs of the code's world, and how a path of the game on bytes leads to one -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority
open Refine.Moulin.Fed hiding beside
variable {G : Setup} (k : Kit G) (X : Tables)

/-- The moves so far with their replies, newest first. -/
abbrev Log (G : Setup) := List (Σ x : Call G, x.Reply)
/-- The moves of the log lead the code's world from its start to w, each on seeds of its own. -/
inductive Plays : Log G → World G → Prop
  | first (seeds) : Plays [] { seeds := seeds }
  | step {log w} (x u) : Plays log w → Plays (⟨x, (World.move k X u x w).1⟩ :: log) (World.move k X u x w).2

/-- The caps of the game leave room for the move. -/
def Roomy (s : OnState G) : Call G → Prop
  | .start j task => Free X s j task | .sign _ request => s.1.2.2.2.attemptsSpent + min 256 (part request 1).length ≤ G.maxAttempts | _ => True
variable {k X} {Ready : sign.Batch → Here G → OutputShares → ReadyBatch → Prop} {Signs : Here G → OutputShares → ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop}
  {M n : ℕ} {w : World G} {t : Count × List (Seen G)} {s : OnState G}
theorem still_relayed (x : Call G) (t) : ByteMove.Run.OnBytes.Still (relayed k x t) := by
  have c {y : ByteMove G} : ByteMove.Run.OnBytes.Still (call y : Prog (ByteMove G) ByteMove.Reply _) := fun _ => trivial
  have m {α β : Type} {f : α → β} {p : Prog (ByteMove G) ByteMove.Reply α} (h : ByteMove.Run.OnBytes.Still p) : ByteMove.Run.OnBytes.Still (f <$> p) := by
    rw [← bind_pure_comp]; exact h.bind fun _ => trivial
  obtain ⟨n, l⟩ := t
  cases x <;> simp only [relayed]
  case ora | fn => exact m c
  case reply =>
    split
    swap; · trivial
    split
    swap; · trivial
    refine ByteMove.Run.OnBytes.Still.bind (by rename_i e _ _; cases e.id; exacts [m c, trivial]) fun _ => ?_
    split
    · trivial
    exact ByteMove.Run.OnBytes.Still.bind (by split; exacts [m c, trivial]) fun _ => c.bind fun _ => c.bind fun _ => trivial
  all_goals split <;> first | trivial | exact m c | exact c.bind fun _ => c.bind fun _ => trivial
theorem path_law {β : Type} {g : ByteMove.Wit.Tab k} {p : Prog (ByteMove G) ByteMove.Reply β} (h : ByteMove.Run.OnBytes.Still p) {s b s'}
    (P : Approvals.Path (ByteMove.Wit.Answers' k g) p s b s') :
    (b, s') ∈ (lawWith (innerDist (ByteMove.Wit.Γ k) (V₀ := Nothing) (fun e => e.elim) g) (p.via fun y => call (Sum.inl y)) s).support := by
  induction p generalizing s with
  | ret a => obtain ⟨rfl, rfl⟩ := P; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw => exact h.elim
  | ask x f ih =>
    obtain ⟨y, z, a, P⟩ := P
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(y, z), by rw [ByteMove.Wit.Answers', ByteMove.Wit.Answers, fixed_raise] at a; exact a, ih y (h y) P⟩
/-- A path of the relay over the game on bytes is a move of the code's world on some seeds. -/
theorem Tied.follows (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (x : Call G) (hn : Roomy X s x)
    {y t' s'} (P : Approvals.Path (ByteMove.Wit.Answers' k (tab k (fun _ _ => pure true) X)) (relayed k x t) s (y, t') s') :
    ∃ u n', (World.move k X u x w).1 = y ∧ Tied k X Ready Signs n' (World.move k X u x w).2 t' s' := by
  have a : (y, t', s') ∈ (fixed (ans1 (tabB k (relayed k) ({}, []) (fun (_ : Unit) _ => pure true) X))
      ((Fed.beside k (relayed k) ({}, []) fun (_ : Unit) _ => pure true).host x (t, s))).support := by
    erw [comp_fixed]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, path_law (still_relayed x t) P, rfl⟩
  obtain ⟨u, -, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((fedMove_mean k (relayed k) _ _ X x (t, s) 2).symm ▸ a :)
  obtain ⟨ch, e⟩ := fedMove_support k _ _ _ X x _ t s _ a
  have K : Kept' k X Ready Signs n w t s ch u x := by
    cases x
    exacts [tied_ora T _, tied_fn T _, tied_committee E T _ _, tied_start' E T _ _ hn, tied_reply E T _ _, tied_stop E T _,
      tied_sign' E T _ _ hn]
  cases e
  exact ⟨u, _, K.1, K.2⟩
/-- The first state of the game on bytes comes from seeds. -/
theorem first_seeds {g : ByteMove.Wit.Tab k} {pk s} (h : (pk, s) ∈ (fixed g (Hop.raise ((ByteMove.Wit.Γ k).first ()))).support) :
    ∃ seeds, s = firstAt k seeds := by
  have e : (ByteMove.Wit.Γ k).first () = Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun x =>
    Prog.ret ((fun h => (k.K.gen (x h)).1), firstAt k x) := rfl
  rw [e] at h
  obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  exact ⟨x, (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h)).2⟩
end Refine.Moulin
