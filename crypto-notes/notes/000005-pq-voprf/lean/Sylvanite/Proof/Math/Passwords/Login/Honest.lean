import Sylvanite.Proof.Math.Passwords.Login.Draws
import Sylvanite.Proof.Math.Passwords.Login.HonestA
import Sylvanite.Proof.Math.Passwords.BridgeCostParty
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
/-! **Correctness.** The queries and random strings of an honest run. -/
open ENNReal
namespace Sylvanite.Pw.Login
open Final Recover Sylvanite.Comp Privacy Draws

variable {Leak : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

def upH {α} (c : Comp Bytes H α) : Comp DQ DR α := c.subst fun s => Comp.ask (R := DR) (.inl s)

/-- The world with random strings as calls. -/
noncomputable def worldD : ∀ q : Call S.CK S.St S.SK, List Leak → Comp DQ DR (q.Ans × List Leak)
  | .rand n, l => (·, l) <$> Comp.ask (R := DR) (.inr n)
  | q, l => upH (world S hard q l)

theorem down_up {α} (c : Comp Bytes H α) : (upH c).subst down = c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem sim_down {α} (c : Hon S.CK S.St S.SK α) (l) : (c.sim (worldD S hard) l).subst down = c.sim (world S hard) l := by
  induction c generalizing l with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b l)
  | query q k ih =>
    simp only [sim_query, subst_bind, ih]
    congr 1
    rcases q with _ | _ | _ | _
    case rand => rfl
    all_goals exact down_up _

variable {S} {X : S.ClientSim} {cK cL cB cE cF cV : ℕ}

/-- The hash queries of each call. -/
def price (cK cL cB cE cF : ℕ) : Price := { block := 1, gen := cK, load := cL, start := cB, eval := cE, fin := cF }

theorem world_sp (hC : S.Costs X cK cL cB cE cF cV) (q l) : SP (fun _ => 1) (fun _ _ => True)
    (fun o => Call.fit q o.1 ∧ True) (world S hard q l) ((price cK cL cB cE cF).of q) := by
  rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact (SP.coin _).map (fun _ e => ⟨length_bytes e, trivial⟩) le_rfl
  · exact ⟨trivial, trivial⟩
  · exact fun _ _ => (SP.of_cost (hC.keyGen _)).bind (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact ⟨trivial, trivial⟩
  · exact (SP.of_cost (hC.blindEval ..)).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact (SP.of_cost (hC.validate ..)).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact (SP.of_cost (hC.blind ..)).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
  · exact (SP.of_cost (hC.finalize ..)).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl

theorem sp_up {α} {P : α → Prop} {c : Comp Bytes H α} {n} (h : SP (fun _ => 1) (fun _ _ => True) P c n) :
    SP w₁ fit P (upH c) n := h.subst fun s => SP.ask (w := w₁) (fit := fit) (.inl s)

/-- The hash queries of a traced run. -/
theorem traced_sp (hC : S.Costs X cK cL cB cE cF cV) {α} {c : Hon S.CK S.St S.SK α} {P n}
    (h : Sp (price cK cL cB cE cF) P c n) :
    SP w₁ fit (fun _ => True) ((c.sim traced []).sim (worldD S hard) []) n := by
  refine (SP.sim (fun _ => True) (fun q l _ => ?_) (SP.sim (fun _ => True)
      (fun q l _ => (SP.ask q).map (fun _ e => ⟨e, trivial⟩) le_rfl) h trivial) trivial).mono fun _ _ => trivial
  rcases q with _ | _ | _ | _
  case rand => exact (SP.ask (w := w₁) (fit := fit) (.inr _)).map (fun _ e => ⟨e, trivial⟩) le_rfl
  all_goals exact sp_up (world_sp hard hC ..)

end Sylvanite.Pw.Login
