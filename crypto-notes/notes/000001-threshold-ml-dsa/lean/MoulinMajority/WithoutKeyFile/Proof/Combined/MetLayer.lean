import MoulinMajority.Model.Bytes.Places
import MoulinMajority.Proof.LinkMachBase
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
open Common.Hop MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Nothing Gains Sends onBelow)
open MoulinMajority.ByteBlame (Asks Holds)
open MoulinMajority.OnBytes.Node
variable {G : Setup} {α β : Type} (k : Kit G)

def upToAt : (h : CoordinatorProg G β) → Log G → Prog (Call G) Reply (Node h × Log G)
  | .draw p g, s => .draw p fun b => (fun r => (some ⟨b, r.1⟩, r.2)) <$> upToAt (g b) s
  | .ask (.inl x) g, s => .ask (.inr x) fun y => (fun r => (some ⟨y, r.1⟩, r.2)) <$> upToAt (g y)
      { s.after k (.inr x) y with
        cut := s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j
        odd := s.odd || decide (Rare x y) }
  | .ask (.inr none) g, s => (fun r => (some ⟨s.parties.length, r.1⟩, r.2)) <$> upToAt (g s.parties.length) s
  | p, s => .ret (root p, s)
theorem upTo_eq (f : CoordinatorProg G β → Log G → Prog (Call G) Reply α) (h : CoordinatorProg G β) (s : Log G) :
    upTo k f h s = (upToAt k h s).bind fun r => f (rest h r.1) r.2 := by
  induction h generalizing s with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext fun b => ((Law.map_bind _ _ _).trans (by exact (ih b s).symm)).symm)
  | ask x g ih =>
    rcases x with x | _ | q
    · exact congrArg _ (funext fun y => ((Law.map_bind _ _ _).trans (by exact (ih y _).symm)).symm)
    · exact ((Law.map_bind _ _ _).trans (by exact (ih _ s).symm)).symm
    · rfl
def answered : (h : CoordinatorProg G β) → ByteBlame.CorruptReply G → Log G → Prog (Call G) Reply (Node h × Log G)
  | .ask (.inr (some _)) f, a, s => (fun r => (some ⟨{ a with mute := a.mute ∪ s.cut }, r.1⟩, r.2)) <$>
      upToAt k (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
  | h, _, s => .ret (root h, s)
theorem meet_act (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (Play G) Play.Reply α) (h : CoordinatorProg G (β × List ℕ)) (s : Log G) :
    meet k (.ask (.inr a) g) h s = (answered k h a s).bind fun r => meet k (g (asked (rest h r.1))) (rest h r.1) r.2 := by
  rcases h with _ | _ | ⟨x | _ | q, f⟩
  any_goals rfl
  exact ((Law.map_bind _ _ _).trans (by exact (upTo_eq k (fun h s => meet k (g (asked h)) h s) ..).symm)).symm
def passed (mine : List ℕ) (x : Call G) (s : Log G) : Prog (Call G) Reply (Reply x × Log G) :=
  let go := Prog.ask x fun y => .ret (y, s.after k x y)
  match x, go with
  | .inr z@(.reply ..), go | .inr z@(.abort _), go | .inr z@(.sign ..), go => if Holds mine z then .ret (none, s) else go
  | _, go => go
theorem meet_call (x : Call G) (g : Reply x → Prog (Play G) Play.Reply α) (h : CoordinatorProg G (β × List ℕ)) (s : Log G) :
    meet k (.ask (.inl x) g) h s = (passed k (links h) x s).bind fun r => meet k (g r.1) h r.2 := by
  have e (z : ByteMove G) (p q : Prog (Call G) Reply (Option Bytes × Log G)) (f : _ → Prog (Call G) Reply (α × Option β × Bool)) :
      (if Holds (links h) z then p.bind f else q.bind f) = (if Holds (links h) z then p else q).bind f := by split_ifs <;> rfl
  rcases x with w | x
  · rfl
  · cases x
    case reply | abort | sign => exact Eq.trans (by rfl) (e _ _ _ _)
    all_goals rfl
variable (H : CoordinatorProg G (β × List ℕ))
def served : (x : Play G) → Node H × Log G → Prog (Call G) Reply (Play.Reply x × Node H × Log G)
  | .inl x, z => (fun r => (r.1, z.1, r.2)) <$> passed k (links (rest H z.1)) x z.2
  | .inr a, z => (fun r => (asked (rest (rest H z.1) r.1), Node.below H z.1 r.1, r.2)) <$> answered k (rest H z.1) a z.2
def ended (h : CoordinatorProg G (β × List ℕ)) : Option β := match h with | .ret y => some y.1 | _ => none
theorem meet_eq (p : Prog (Play G) Play.Reply α) (z : Node H × Log G) :
    meet k p (rest H z.1) z.2 = (p.serve (served k H) z).bind fun r => .ret (r.1, ended (rest H r.2.1), r.2.2.odd) := by
  induction p generalizing z with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext fun b => ih b z)
  | ask x g ih =>
    refine Eq.trans ?_ (Law.bind_assoc ..).symm
    rcases x with x | a
    · refine (meet_call ..).trans ((Law.map_bind _ _ _).trans (congrArg _ (funext fun r => ?_))).symm
      exact (ih r.1 (z.1, r.2)).symm
    · refine (meet_act ..).trans ((Law.map_bind _ _ _).trans (congrArg _ (funext fun r => ?_))).symm
      have := ih (asked (rest (rest H z.1) r.1)) (Node.below H z.1 r.1, r.2)
      rw [rest_below] at this
      exact this.symm
/-- The coordinator H beside the adversary, as a layer. Its state is the coordinator's path and the log of the meeting. -/
def meeting (α : Type) : Layer (Party G → Bytes) (Play.Reply (G := G)) α (Party G → Bytes) (Reply (G := G)) (α × Option β × Bool) where
  σ := Node H × Log G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, root H, {})
  host x z := (served k H x z).via fun y => .ask (.inl y) .ret
  last a z := pure (a, ended (rest H z.1), z.2.odd)
theorem meeting_run (A : (Party G → Bytes) → Prog (Play G) Play.Reply α) : (meeting k H α).run A = fun pk => meet k (A pk) H {} := by
  funext pk
  have := meet_eq k H (A pk) (root H, {})
  rw [rest_root] at this
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  rw [this]
  exact ((Hop.via_bind ..).trans (by rw [Hop.via_serve]; rfl)).symm
theorem meeting_profile : (meeting k H α).Profile Play.isOra isOra id := by
  rintro ((w | x) | a) s h
  · cases h
  · cases x
    case ora | fn => exact ⟨.ask (.inl _) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    all_goals cases h
  · cases h
end MoulinMajority.WithoutKeyFile.OnBytes
