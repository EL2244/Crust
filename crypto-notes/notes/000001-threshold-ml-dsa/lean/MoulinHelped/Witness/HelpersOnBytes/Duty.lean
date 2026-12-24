import MoulinHelped.Witness.HelpersOnBytes.Spec
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.Fast.Witb
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Fast.RealW
variable {G : Setup} {β : Type}

theorem d_get_bind (f : Hosts G → D G β) (d : Hosts G) : ((get : D G (Hosts G)) >>= f) d = f d d := rfl
theorem d_need_no {p : Prop} (h : ¬ p) (f : Unit → D G β) (d : Hosts G) : (Approvals.need p >>= f) d = .ret (none, d) := by
  unfold Approvals.need; rw [if_neg h]; rfl
theorem d_need_yes {p : Prop} (h : p) (f : Unit → D G β) (d : Hosts G) : (Approvals.need p >>= f) d = f () d := by
  unfold Approvals.need; rw [if_pos h]; rfl
theorem d_set_bind (f : Unit → D G β) (d d' : Hosts G) : ((set d' : D G Unit) >>= f) d = f () d' := rfl
theorem d_pass_bind (c : ℕ) (data : Bytes) (f : Bytes → D G β) (d : Hosts G) :
    (Approvals.pass (.sign c data) id >>= f) d = .ask (.sign c data) fun y => match y with | some y => f y d | none => .ret (none, d) := by
  show Prog.ask (ByteMove.sign c data) (fun y => (Prog.ret (id y, d)).bind _) = _
  congr 1
  funext y
  rcases y with _ | y <;> rfl
def afterWave (τ : Trace G) (d : Hosts G) : Option Bytes → Prog (ByteMove G) ByteMove.Reply (Option Bytes × Hosts G)
  | some y => .ret (some y, { d with traces := d.traces ++ [τ] })
  | none => .ret (none, d)

theorem keeper_refuses : KeeperRefuses := by
  intro G k d c τ data a b m x hτ hk hd hm
  show Approvals.act k (.sign c data) d = _
  have hn : ¬ (τ.live ∧ ¬ τ.joins ∧ (Keeper τ → (k.host τ.party, τ.r.name, m) ∈ d.approved)) := fun h => hm (h.2.2 hk)
  unfold Keeper at hn
  simp only [Approvals.act, hd]
  rw [d_get_bind]
  simp only [hτ]
  exact d_need_no hn _ d

theorem keeper_passes : KeeperPasses := by
  intro G k d c τ data a b m hτ hl hj hk hd hm
  refine ⟨afterWave τ { d with opened := (τ.party, m) :: d.opened }, ?_, fun y => ?_⟩
  · show Approvals.act k (.sign c data) d = _
    have hy : τ.live ∧ ¬ τ.joins ∧ (Keeper τ → (k.host τ.party, τ.r.name, m) ∈ d.approved) := ⟨hl, hj, fun _ => hm⟩
    unfold Keeper at hy hk
    simp only [Approvals.act, hd]
    rw [d_get_bind]
    simp only [hτ]
    rw [d_need_yes hy]
    simp only [if_pos hk]
    rw [d_set_bind, d_pass_bind]
    congr 1
    funext y
    rcases y with _ | y <;> rfl
  · rcases y with _ | y
    · exact ⟨_, rfl, List.mem_cons_self ..⟩
    · exact ⟨_, rfl, List.mem_cons_self ..⟩

theorem helper_passes : HelperPasses := by
  intro G k d c τ data a b m x hτ hl hj hk hd
  refine ⟨afterWave τ d, ?_, fun y => ?_⟩
  · show Approvals.act k (.sign c data) d = _
    have hy : τ.live ∧ ¬ τ.joins ∧ (Keeper τ → (k.host τ.party, τ.r.name, m) ∈ d.approved) := ⟨hl, hj, fun h => (hk h).elim⟩
    unfold Keeper at hy hk
    simp only [Approvals.act, hd]
    rw [d_get_bind]
    simp only [hτ]
    rw [d_need_yes hy]
    simp only [if_neg hk]
    rw [d_pass_bind]
    congr 1
    funext y
    rcases y with _ | y <;> rfl
  · rcases y with _ | y
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
end MoulinHelped.Fast.Witb
