import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NodesEarly
/-! # The log of honest calls of hashes and nonces: its spots, what keeps it, and counts of calls -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

def valueAt : (z : Spot G) → Below G z → Dig
  | .inl (.inl (.base (.hash _))), y => y | .inl (.inl (.nonce ..)), y => y | .inl (.inr (.base (.cohort ..))), y => widened y | _, _ => 0
def spotOf : Raw ⊕ (Party G × Source) ⊕ Bytes × ℕ → Spot G
  | .inl x => .inl (.inl (.base (.hash x))) | .inr (.inl x) => .inl (.inl (.nonce x.1 x.2)) | .inr (.inr y) => .inl (.inr (.base (.cohort y.1 y.2)))
def spot : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes × ℕ → Spot G
  | .inl x => .inl (.inl (.base (.hash x.raw))) | .inr (.inl x) => .inl (.inl (.nonce x.1 x.2)) | .inr (.inr (.inl c)) => .inl (.inl (.base (.hash (.part c.bytes))))
  | .inr (.inr (.inr y)) => .inl (.inr (.base (.cohort y.1 y.2)))
theorem spot_inj {a b : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes × ℕ} (e : spot a = spot b) : rawOf a = rawOf b := by
  have (a : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes × ℕ) : spot a = spotOf (rawOf a) := by rcases a with _ | _ | _ | _ <;> rfl
  rw [this, this] at e
  generalize rawOf a = x at e; generalize rawOf b = y at e
  rcases x with x | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with y | ⟨_, _⟩ | ⟨_, _⟩ <;> cases e <;> rfl
def Noted (s : Mid G) (L : Hop.Seen (Below G)) : Prop := ∀ a ∈ s.seen, ∃ b ∈ L, b.1 = spot a.1 ∧ valueAt b.1 b.2 = a.2
theorem grows (p : Low G α) (L : Hop.Seen (Below G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watched) L) :=
  leaves_serve (logger watched) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem leaves_under {P : α → Prop} {p : Low G α} (h : Leaves P p) (L : Hop.Seen (Below G)) : Leaves (fun r => P r.1) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun v => ih v (h v) _
theorem leaves_and {P P' : α → Prop} {p : Low G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem noted {s : Mid G} {p : Low G (α × Mid G)} {L} (h : Leaves (fun r => r.2.seen = s.seen) p) (u : Noted s L) :
    Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L) :=
  leaves_imp (leaves_and (leaves_under h L) (grows p L)) fun _ e a m => let ⟨b, mb, v⟩ := u a (e.1 ▸ m); ⟨b, e.2 mb, v⟩
theorem mid_few (s : Mid G) (x : Svc G) (h : ¬ x.marked) : Law.Calls watched (mid false false false x s) (costly x).toNat := by
  obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, u, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, u, t, j, rfl⟩ | ⟨i, y, ρ, rfl⟩ | k := mid_keeps s x
  · exact Law.calls_map.2 (one_look _)
  · exact Law.calls_map.2 (one_look _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simpa [h] using k.few
theorem side_calls {p : Low G α} {n : ℕ} (h : Law.Calls watched p n) : Law.Calls (onSide watched) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le
end Log
end MoulinMajority.Sealed.OnBytes.ChosenMoves
