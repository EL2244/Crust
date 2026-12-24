import Graupel.Flat.Proof.Agree.All
import Graupel.Flat.Tamper.Proof.Plan
open Common.Hop
/-! # Flat Graupel after a change, from pads to sums: the run after the change, on the picked handle -/
noncomputable section
namespace Graupel.Flat.Tamper.Handle
open Classical Function Common
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Up (val_lost)
open Graupel.Flat.Agree Graupel.Flat.Agree.Ground
variable {E : Evaluator} (G : Ground E) (h : Digest)

/-- The same ground, where the hash of each sharing is h. -/
abbrev renamed : Ground E := { G with F := handled G.F h }
/-- No sharing was hashed. -/
def Clean (l : List (HashInput E)) : Prop := ∀ x ∈ l, ¬ names (.hash x)
theorem hash_eq {F : Primitives E} {x} (n : ¬ names (.hash x)) : (handled F h).hash x = F.hash x := by
  cases x <;> first | rfl | exact (n rfl).elim
theorem Clean.apart {F : Primitives E} {l} (c : Clean l) (a : Apart F l) : Apart (handled F h) l := fun x m y n e =>
  a x m y n ((hash_eq h (c x m)).symm.trans (e.trans (hash_eq h (c y n))))
theorem Clean.note {s : Record E} (c : Clean s.listed) (g t) {x} (n : ¬ names x) (r) : Clean (s.note g t x r).listed := by
  cases x
  case hash y => exact List.forall_mem_cons.2 ⟨n, c⟩
  case tell => unfold Record.note; dsimp only; split <;> exact c
  all_goals exact c
theorem left_eq {x} (n : ¬ names x) (t) : G.HL x t = (renamed G h).HL x t := by
  cases x
  case hash y => cases y <;> first | rfl | exact (n rfl).elim
  all_goals rfl
theorem right_eq {x} (n : ¬ names x) (t) : G.HR x t = (renamed G h).HR x t := by
  cases x
  case hash y => cases y <;> first | rfl | exact (n rfl).elim
  case ora z => cases z <;> rfl
  all_goals rfl
theorem kept {G : Ground E} {w} : ∀ x, G.Inv w → G.Allows w x → G.Kept w x
  | .ora _, z, _ => kept_ora z | .hash _, z, _ => kept_hash z | .coin .., z, a => kept_coin z a | .reveal .., z, a => kept_reveal z a
  | .test .., z, _ => kept_test z | .fix .., z, a => kept_fix z a | .opens .., z, a => kept_opens z a | .tell .., z, a => kept_tell z a
  | .close .., z, a => kept_close z a
theorem run_le (p : Prog (Op E) Op.Reply Signer.Output) : ∀ w, (renamed G h).Inv w →
    Follows (handled G.F h) G.T G.N G.C G.top G.table p w.log → Law.Calls names p 0 → Clean w.log.listed →
      Hop.val G.HL (leftBox G.F G.T G.C G.g).fin p (G.left w) ≤ Hop.val G.HR (rightBox G.F G.T G.C G.g).fin p (G.right w) := by
  induction p with
  | ret a =>
    intro w z _ _ _
    refine (val_ret ..).trans_le (le_of_le_of_eq ((G.left_fin ..).trans ?_) (val_ret G.HR ..).symm)
    split_ifs with c
    swap; · exact zero_le
    obtain ⟨f, e, a, b⟩ := c.1
    exact (G.right_fin _ (G.right w) ⟨f, e, a, fun u => b ((renamed G h).freed_le z.boxed u)⟩ z.boxed.once).ge
  | draw q k ih =>
    exact fun w z u n c => (val_draw ..).trans_le ((avg_le_avg fun b m => ih b w z (u b) (n b m) c).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro w z u n c
    have no : ¬ names x := fun e => by simpa [e] using n.1
    obtain ⟨ready, next⟩ := kept x z u.1
    refine (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rw [left_eq G h no, right_eq G h no]
    refine sim x ready _ _ fun r w' e => ?_
    have clean : Clean w'.log.listed := e.exact.2 ▸ c.note _ _ no r
    by_cases a : (renamed G h).Alive w'
    · exact ih r w' (next r w' e a) (e.exact.2 ▸ u.2 r e.exact.1) (Nat.zero_sub _ ▸ n.2 r) clean
    · refine (val_lost G.Dead G.stay G.lost _ _ ?_).trans_le zero_le
      by_contra d
      exact a ⟨clean.apart h (not_not.1 fun c => d (.inl c)), fun c => d (.inr c)⟩
end Graupel.Flat.Tamper.Handle
