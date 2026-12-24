import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Request.Proof.Counts
/-! # After key generation: the game as one run, and code that passes oracle calls on -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold
open Graupel.Tamper (mm mb bm)

namespace Dealt
variable {Aux Mark O D N α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin) (C : Finset Party)
/-- The answers of the model, with an empty side state. -/
def plain (M : Model S) (x : Move S) (g : Config S × Unit) : Prog O RO (x.Reply × Config S × Unit) :=
  (fun r => (r.1, r.2, ())) <$> M.answer x g.1
/-- The three stages around the model. -/
abbrev answering (M : Model S) (note : Noting S N) := K.hosted o (plain M) note fun _ u => u
/-- The change passed, and the goal is reached. -/
def verdict (win : List N → Goal S α) (a : α) (s : Staged (Held S Unit N)) : Prog O RO Prop :=
  (fun w => s.2.1 = some true ∧ w) <$> win s.2.2.2 a s.2.2.1.2.1
theorem chance_eq (M : Model S) (note : Noting S N) (win : List N → Goal S α) (A : Player o S D α) :
    K.chance o C M note win A = (Env.random K.dist).Pr (Hop.play (K.begun C call ()) (K.answering o M note) (verdict win) A) := by
  let last (a : α) (s : Staged (Held S Unit N)) : Prog O RO Prop := s.2.1.elim (pure False) fun _ => verdict win a s
  have one : K.chance o C M note win A = (Env.random K.dist).Pr (Hop.play (K.begun C call ()) (K.answering o M note) last A) := by
    refine Eq.trans ?_ ((K.chance_playing o C K.dist () note (fun _ u => u) call (plain M)
      (fun a l s => (fun b => decide b) <$> win l a s.1) A).trans ?_)
    · simp only [Hop.lower, plain, via_map, via_call]; rfl
    have e : (ended false fun a (s : Held S Unit N) => (fun b => decide b) <$> win s.2 a s.1.2.1) =
        fun a s => (fun b => decide b) <$> last a s := by
      funext a ⟨t, b, s⟩
      rcases b with _ | _ | _
      · exact congrArg pure (by simp)
      all_goals exact (mm ..).trans (Eq.symm ((mm ..).trans (congrArg (· <$> _) (funext fun _ => by simp))))
    rw [e, Hop.play_map, lazy_map, Env.Pr, Env.law_random, PMF.map_apply, tsum_eq_single True (by simp +contextual)]
    simp
  have side (a s) : (last a s).Below (verdict win a s) ∧ (verdict win a s).Below (last a s) := by
    obtain ⟨t, _ | b, s⟩ := s
    · constructor <;> intro σ h u <;> simp [last, verdict, mean_lawWith_map, ind]
    · exact ⟨.refl _, .refl _⟩
  exact one.trans (le_antisymm (Prog.Below.pr (.right _ fun _ => .right _ fun _ => (side ..).1) _)
    (Prog.Below.pr (.right _ fun _ => .right _ fun _ => (side ..).2) _))
theorem chance_alike (M : Model S) (note : Noting S N) (win : List N → Goal S α) {A A' : Player o S D α} (e : ∀ y, Alike (A y) (A' y)) :
    K.chance o C M note win A = K.chance o C M note win A' := by
  rw [chance_eq, chance_eq]
  exact Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
end Dealt

variable {I J Q G α : Type} {R : Q → Type} {RG : G → Type} {o m : Q → Bool} {o' m' : G → Bool} {c : Quantum.Code I R α J RG α}
/-- The code makes no call before or after the caller's run, passes the calls that o marks on, and makes no other such call. -/
structure Passes (o : Q → Bool) (o' : G → Bool) (c : Quantum.Code I R α J RG α) : Prop where
  first : ∀ y, ∃ v, c.first y = pure v
  last : c.last = fun a _ => pure a
  point : Law.Pointwise o o' 1 c.host
  quiet : ∀ x s, Law.Calls o' (c.host x s) (o x).toNat
namespace Passes
variable (h : Passes o o' c)
include h
theorem calls (u : ∀ x s, Law.Calls m' (c.host x s) (m x).toNat) {A : I → Prog Q R α} {n} (v : ∀ x, Law.Calls m (A x) n) (y) :
    Law.Calls m' (c.run A y) n := by
  obtain ⟨w, e⟩ := h.first y
  rw [show c.run A y = Prod.fst <$> (A w.1).serve c.host w.2 by rw [Quantum.Code.run, e, h.last]; rfl]
  exact Law.calls_map.2 (one_mul n ▸ Graupel.OnRequest.calls_serve (k := 1) (fun x s => by simpa using u x s) (v _) _)
variable {B : Quantum.Attacker I Q R α} {j q d n : ℕ} (u : B.Caps o j q d n)
include u
theorem caps : (B.inside c).Caps o' j q d n := ⟨u.1, fun y => by
  obtain ⟨v, e⟩ := h.first y
  simp only [Quantum.Attacker.inside, e, h.last]
  exact Graupel.OnRequest.caps_serve h.quiet (fun f s v => mul_one j ▸ Quantum.plain_served h.point v s) (u.2 _) _⟩
theorem alike (y) : Alike (c.run B.shadow y) ((B.inside c).shadow y) :=
  (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr (Alike.bind_right _ fun _ =>
    Quantum.shadow_serve c.last (u.2 _) (fun _ w => Quantum.stays_plain h.point w) _ _)
end Passes
end Graupel.Turns.Keys
