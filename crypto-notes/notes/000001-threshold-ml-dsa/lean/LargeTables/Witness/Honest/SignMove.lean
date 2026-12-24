import LargeTables.Witness.Honest.SignClose
import LargeTables.Witness.Honest.Game
import LargeTables.Proof.Join.Runs.Natural
import LargeTables.Proof.Join.Keeps.Turn.Desk

/-! # Honest runs at one point: moves read the desk alone -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open LargeTables.Wire (Desk Move With Stock Rings)
open LargeTables.Wire.Calm (below LateTurn clerk_late below_move below_plus calm)
open LargeTables.Wire.Clerk (clerk oracles)
open LargeTables.Signer.Honest (Late serve_late only_bind only_call only_mapM only_map only_forM)
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {Q Z β τ α : Type} {A : Q → Type} {B : Z → Type} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val}
  {k : (z : F.Table) → z.Val} {C' : Finset p.Party} {N : ℕ} {E : Ports F Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {dealer : Bool} {key : KeyOnly.Key}
  {ν : Shares → PMF Pair}

theorem law_answered {X : Type} {Y : X → Type} (o : (x : X) → Y x) (m : Prog X Y α) (u : τ) :
    lawWith h (m.via fun x => (pure (o x) : Prog Q A (Y x))) u = (fixed o m).map (·, u) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw l f ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x f ih => exact ih _
theorem law_moved {C : Finset p.Party} (W : Desk F.rings) (ν : Shares → PMF Pair) (x : Move F.rings) (u : τ) :
    lawWith h (plainOn H g k (W.move C N (Frame.hashed (A := A)) ν x)) u = (fixed (oracles H g) (W.move C N Wire.hashed ν x)).map (·, u) := by
  let γ : (z : Bytes ⊕ Wire.Table F.rings) → F.Code Q A (Two (fun _ => Out) Wire.Table.Val z) := fun | .inl z => Frame.hashed z | .inr z => Wire.look z
  have e : (W.move C N Wire.hashed ν x).via γ = W.move C N (Frame.hashed (A := A)) ν x := Wire.via_move γ (fun _ => rfl) W C N _ ν x
  rw [← e, plainOn, via_via, ← law_answered]
  congr 2; funext z; cases z <;> rfl

/-- Calls of H, and moves. -/
def Moves {R : Rings p} : Bytes ⊕ Wire.Turn R → Prop | .inl _ | .inr (.move _) => True | _ => False
/-- A path of moves in the game on messages is a path in the game on the engine, from the same desk. -/
theorem moves_lift {P : Wire.Player F.rings α} (hP : Only Moves P) (u : τ) : ∀ (s : F.Home) (K : Stock F.rings), s.desk = K.desk → K.desk.book.key = some key.pub →
    ∀ z ∈ (lawWith (belowWith ν H g ∅ N C' key) P K).support, (z.1, { s with desk := z.2.desk }, u) ∈
      (lawWith (stepOn H g k C' N E h dealer key ν) (P.via (movedOn β B)) (s, u)).support := by
  induction P with
  | ret a => intro s K e _ z hz; obtain rfl := mem_lawWith_pure.1 hz; exact mem_lawWith_pure.2 (by rw [← e])
  | draw l f ih =>
    intro s K e hk z hz
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b (hP b hb) s K e hk z hz⟩
  | ask x f ih =>
    intro s K e hk z hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    have step : y.2.desk.book.key = some key.pub ∧ (y.1, { s with desk := y.2.desk }, u) ∈
        (lawWith (stepOn H g k C' N E h dealer key ν) (movedOn β B x) (s, u)).support := by
      rcases x with x | x
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        refine ⟨hk, ?_⟩
        rw [movedOn, lawWith_call, ← e]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩
      rcases x with _ | _ | _ | _ | x <;> try exact hP.1.elim
      rw [belowWith_move] at hy
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine ⟨?_, mem_turned.2 ?_⟩
      · rw [fixed_eq_lawWith] at hw
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        exact ((Over.move_keeps ∅ N _ _ K.desk x).mem _ _ v hv).2.trans hk
      by_cases c : ∃ κ l i, x = .late (.plus κ l i)
      · obtain ⟨κ, l, i, rfl⟩ := c
        rw [Desk.move, Wire.Calm.booked_law] at hw
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        simp only [Book.step, hk, Book.act] at hv
        obtain ⟨y, hx, rfl⟩ := mem_lawWith_map.1 hv
        rw [vault, lawWith_call] at hx
        simp only [turn, plain_map, e]
        exact mem_lawWith_map.2 ⟨(y, u), mem_lawWith_sample.2 ⟨hx, rfl⟩, rfl⟩
      · have t : turn ∅ C' N E (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν (.move x) s =
            (fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move ∅ N Frame.hashed ν x := by
          rcases x with _ | _ | _ | _ | x <;> try rfl
          cases x <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ c
        rw [t, plain_map, mem_lawWith_map, law_moved, e]
        exact ⟨(w, u), (PMF.mem_support_map_iff ..).2 ⟨w, hw, rfl⟩, rfl⟩
    exact mem_lawWith_seq.2 ⟨_, step.2, ih y.1 (hP.2 _) { s with desk := y.2.desk } y.2 rfl step.1 z hz⟩

theorem closing_moves {R : Rings p} (r S pk msg a κ) : Only Moves (closing R r S pk msg a κ) := by
  refine only_bind (only_serve (P := fun | .inr (.commit ..) | .inr (.take ..) => True | _ => False) (fun x T hx => ?_) ?_ _) fun _ =>
    only_map _ (only_serve (fun x T hx => only_mono (fun y hy => ?_) (clerk_late hx T).1) (serve_late ..) _)
  · rcases x with _ | x
    · exact hx.elim
    cases x <;> first | exact hx.elim | simp only [clerk]
    · exact only_bind (only_mapM (fun _ => only_map _ (only_call trivial)) _) fun _ => trivial
    · exact only_map _ (only_call trivial)
  · refine only_bind (only_call trivial) fun _ => only_bind ?_ fun _ => trivial
    refine only_forM (fun _ => ?_) _
    exact ⟨trivial, fun _ => trivial⟩
  · rcases y with _ | _ | _ | _ | _ | _ <;> first | trivial | exact hy.elim

end LargeTables.Witness.Honest
