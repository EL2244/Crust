import Refine.MoulinMajorityFull.Proof.LinkFormGives
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

def Here.msgPiece (H : Here G) (b : Message G) (f : MoulinMajority.Field G) : Prg Bytes := do
  let x ← H.entry b f
  let tags (w : String) (y : Party G → Bytes) : Prg Bytes :=
    (x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)
  match f with
  | .echo w .. => if H.bare then pure x else tags w fun _ => x
  | .batched w _ => if H.bare then pure x else tags w fun j => MoulinMajority.pack (f.piece H.l.task).1 (b.entry j)
  | _ => pure x

theorem Here.message_eq (H : Here G) (b : Message G) :
    H.message b = List.flatten <$> (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).mapM (H.msgPiece b) := rfl

theorem Here.message_gives (H : Here G) (b : Message G) (chunk : MoulinMajority.Field G → Bytes)
    (h : ∀ f ∈ H.l.fields, H.l.party ∈ f.senders H.l.task → Yields X (H.msgPiece b f) (chunk f)) :
    Yields X (H.message b) ((H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap chunk) := by
  rw [Here.message_eq]
  show Yields X _ (List.flatten (List.map chunk _))
  refine gives_map X (gives_mapM X _ fun f hf => ?_) _
  obtain ⟨m, s⟩ := List.mem_filter.1 hf
  exact h f m (by simpa using s)

theorem Here.msgPiece_plain (H : Here G) (b : Message G) (f : MoulinMajority.Field G) (x : Bytes)
    (hf : ∀ w a c d e, f ≠ .echo w a c d e) (hs : ∀ w y, f ≠ .batched w y) (hx : Yields X (H.entry b f) x) :
    Yields X (H.msgPiece b f) x := by
  unfold Here.msgPiece
  refine gives_bind X hx ?_
  cases f <;> first | exact gives_pure X x | (exfalso; first | exact hf _ _ _ _ _ rfl | exact hs _ _ rfl)
end Refine.MoulinMajorityFull
