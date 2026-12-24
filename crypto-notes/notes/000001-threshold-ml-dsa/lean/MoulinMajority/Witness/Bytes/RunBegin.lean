import MoulinMajority.Witness.Bytes.CtlGateWalk
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G)

def wbRostered (d : Hosts G) (ρ : ℕ) (data : Bytes) (H : Dig) : Hosts G :=
  { d with seen := encode [label "cohort", data] :: d.seen, committees := (ρ, List.ofFn H) :: d.committees }
theorem wb_roster (ρ : ℕ) (data : Bytes) (d : Hosts G) :
    Approvals.answer k (.inr (.committee ρ data)) d = .ask (.committee ρ data) fun y => match y with
      | none => .ret (none, d)
      | some b => .ask (.fn (.hash (encode [label "cohort", data]))) fun H => .ret (some b, wbRostered d ρ data H) := by
  show Approvals.act k (.committee ρ data) d = _
  unfold Approvals.act
  simp only [Join.d_bind, Approvals.pass, hashed]
  refine congrArg (Prog.ask _) (funext fun y => ?_)
  cases y <;> rfl
def wbGranted (d : Hosts G) (h : Party G) (data : Bytes) (H : Dig) : Hosts G :=
  { d with seen := encode [label "cohort", data] :: d.seen
           grants := ⟨h, true, ⟨[], [], 0, 0, []⟩, List.ofFn H, True⟩ ::
             d.grants.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ List.ofFn H) }
theorem wb_key (h : Party G) (data : Bytes) (d : Hosts G) (hd : d.disk = []) :
    Approvals.answer k (.inl (.key h data)) d = .ask (.fn (.hash (encode [label "cohort", data]))) fun H =>
      .ret (some (), wbGranted d h data H) := by
  show OperatorCall.answer k (.key h data) d = _
  unfold OperatorCall.answer
  simp only [Join.d_bind, hashed, gg_get, gg_ret_bind]
  refine congrArg (Prog.ask _) (funext fun H => ?_)
  have hr : Hosts.read k { d with seen := encode [label "cohort", data] :: d.seen } h (List.ofFn H) = none := by
    simp [Hosts.read, hd]
  beta_reduce
  rw [gg_ret_bind]
  dsimp only
  rw [Approvals.need, if_pos hr]
  rfl
def wbMade (d : Hosts G) (j : Party G) (parts : List Bytes) (γ : Grant G) (roster : Bytes) : Hosts G :=
  { d with grants := d.grants.erase γ, spent := (j, γ) :: d.spent
           traces := d.traces ++ [{ party := j, parts := parts, r := γ.r, new := roster, makes := true, joins := true }] }
theorem wb_make (j : Party G) (data v K roster seats : Bytes) (d : Hosts G) (γ : Grant G)
    (hp : decodeParts data = some [v, [1], K, roster, seats, []]) (hr : (G.committee j, roster) ∈ d.committees)
    (hg : d.grants.find? (fun g => decide (g.host = k.host j ∧ g.joins = true ∧ g.r.name = [] ∧ g.new = roster)) = some γ)
    (ha : γ.apart) :
    Approvals.answer k (.inr (.start j data)) d = .ask (.start j data) fun y => match y with
      | none => .ret (none, d)
      | some b => .ret (some b, wbMade d j [v, [1], K, roster, seats, []] γ roster) := by
  show starting k j data d = _
  unfold starting
  simp (config := { decide := true }) only [Join.d_bind, gg_get, gg_ret_bind, hp, hr, Approvals.need, gg_pure, ite_true,
    ite_false, true_and, decide_true, hg, Option.map]
  have hc : False ∨ ∃ x ∈ some γ, x.apart := .inr ⟨γ, rfl, ha⟩
  rw [if_pos hc, gg_pure, gg_ret_bind]
  refine congrArg (Prog.ask _) (funext fun y => ?_)
  cases y <;> rfl
variable {L : ℕ} (g : Gt k L)
abbrev wbHash (data : Bytes) : Dig := g (.inr (.inr (.inl (.hash (encode [label "cohort", data])))))
theorem wbw_roster (ρ : ℕ) (data b : Bytes) (d : Hosts G) {z z' : (game k L).σ} (st : BStep k L g (.committee ρ data) z (some b) z') :
    Walk k L g (Approvals.answer k (.inr (.committee ρ data)) d) z (some b, wbRostered d ρ data (wbHash k g data)) z' := by
  rw [wb_roster]
  exact ⟨some b, z', st, _, z', gw_hash k g _ z', rfl, rfl⟩
theorem wbw_key (h : Party G) (data : Bytes) (d : Hosts G) (hd : d.disk = []) (z : (game k L).σ) :
    Walk k L g (Approvals.answer k (.inl (.key h data)) d) z (some (), wbGranted d h data (wbHash k g data)) z := by
  rw [wb_key k h data d hd]
  exact ⟨_, z, gw_hash k g _ z, rfl, rfl⟩
theorem wbw_make (j : Party G) (data v K roster seats b : Bytes) (d : Hosts G) (γ : Grant G)
    (hp : decodeParts data = some [v, [1], K, roster, seats, []]) (hr : (G.committee j, roster) ∈ d.committees)
    (hg : d.grants.find? (fun g => decide (g.host = k.host j ∧ g.joins = true ∧ g.r.name = [] ∧ g.new = roster)) = some γ)
    (ha : γ.apart) {z z' : (game k L).σ} (st : BStep k L g (.start j data) z (some b) z') :
    Walk k L g (Approvals.answer k (.inr (.start j data)) d) z (some b, wbMade d j [v, [1], K, roster, seats, []] γ roster) z' := by
  rw [wb_make k j data v K roster seats d γ hp hr hg ha]
  exact ⟨some b, z', st, rfl, rfl⟩
end MoulinMajority.OnBytes.Witness
