import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
import MoulinMajority.Proof.Approvals.GateBase
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β σ : Type}

def WpA (act : (x : ByteMove G) → σ → x.Reply → σ → Prop) (p : D G β) (d : Hosts G) (z : σ)
    (P : Option β → Hosts G → σ → Prop) : Prop :=
  ∀ r d' z', Approvals.Path act (p d) z (r, d') z' → P r d' z'
section
variable {act : (x : ByteMove G) → σ → x.Reply → σ → Prop} {d : Hosts G} {z : σ} {P : Option β → Hosts G → σ → Prop}
theorem wpA_ret {r : Option β} {d' : Hosts G} {p : D G β} (e : p d = .ret (r, d')) : WpA act p d z P ↔ P r d' z :=
  ⟨fun u => u r d' z (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ z₁ v => by rw [e] at v; obtain ⟨e₁, rfl⟩ := v; cases e₁; exact u⟩
theorem wpA_pure (a : β) : WpA act (pure a) d z P ↔ P (some a) d z := wpA_ret rfl
theorem wpA_failure : WpA act (failure : D G β) d z P ↔ P none d z := wpA_ret rfl
theorem wpA_set {P : Option Unit → Hosts G → σ → Prop} (d' : Hosts G) : WpA act (set d') d z P ↔ P (some ⟨⟩) d' z :=
  wpA_ret rfl
theorem wpA_need {P : Option Unit → Hosts G → σ → Prop} (c : Prop) :
    WpA act (Approvals.need c) d z P ↔ (c → P (some ()) d z) ∧ (¬ c → P none d z) := by
  unfold Approvals.need; split_ifs with u <;> simp [wpA_pure, wpA_failure, u]
theorem wpA_bind (p : D G α) (f : α → D G β) : WpA act (p >>= f) d z P ↔
    WpA act p d z fun r d₁ z₁ => match r with | some a => WpA act (f a) d₁ z₁ P | none => P none d₁ z₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold WpA; rw [e]; simp only [path_bind]
  constructor
  · intro u r d₁ z₁ v; cases r
    · exact u _ _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' z' w => u _ _ _ ⟨_, _, v, w⟩
  · rintro u r d' z' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ _ v; cases r₁
    · obtain ⟨e₁, rfl⟩ := w; cases e₁; exact this
    · exact this _ _ _ w
theorem wpA_get_bind (f : Hosts G → D G β) : WpA act (get >>= f) d z P ↔ WpA act (f d) d z P := by
  rw [wpA_bind]; exact ⟨fun u => u (some d) d z ⟨rfl, rfl⟩, fun u r d₁ z₁ v => by obtain ⟨e, e'⟩ := v; cases e; cases e'; exact u⟩
theorem wpA_modify_bind (g : Hosts G → Hosts G) (f : Unit → D G β) :
    WpA act (modify g >>= f) d z P ↔ WpA act (f ()) (g d) z P := by
  rw [wpA_bind]; exact ⟨fun u => u (some ()) (g d) z ⟨rfl, rfl⟩, fun u r d₁ z₁ v => by obtain ⟨e, e'⟩ := v; cases e; cases e'; exact u⟩
theorem wpA_set_bind (d' : Hosts G) (f : Unit → D G β) : WpA act (set d' >>= f) d z P ↔ WpA act (f ()) d' z P := by
  rw [wpA_bind, wpA_set]
theorem wpA_pass_bind' (x : ByteMove G) (f : x.Reply → Option α) (g : α → D G β) :
    WpA act (Approvals.pass x f >>= g) d z P ↔ ∀ y z', act x z y z' → match f y with | some v => WpA act (g v) d z' P | none => P none d z' := by
  rw [wpA_bind]
  constructor
  · intro u y z' v; exact u (f y) d z' ⟨y, z', v, rfl, rfl⟩
  · rintro u r d' z' ⟨y, z₁, v, e, e'⟩; obtain ⟨e1, e2⟩ := Prod.mk.inj e; cases e'; subst e1; subst e2; exact u _ _ v
end

theorem gateRun_online {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ} {o : Bytes}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.sign c o)}
    (τ : Trace G) (a a' m : Bytes) (hτ : d.traces[c]? = some τ) (hdec : decodeParts o = some [a, a', m])
    (hneed : τ.live = true ∧ τ.joins = false ∧ (k.host τ.party, τ.r.name, m) ∈ d.approved)
    (h : GateRun k last X (.inl (.inr (.sign c o))) (d, b, l) r (d', b', l')) :
    LowerAct k last X (.sign c o) (b, l) r (b', l') ∧
      d' = { d with opened := (τ.party, m) :: d.opened, traces := if Option.isSome r then d.traces ++ [τ] else d.traces } := by
  have W : WpA (LowerAct k last X) (Approvals.act k (ByteMove.sign c o)) d (b, l) fun r' d'' z'' => LowerAct k last X (.sign c o) (b, l) r' z'' ∧
      d'' = { d with opened := (τ.party, m) :: d.opened, traces := if Option.isSome r' then d.traces ++ [τ] else d.traces } := by
    simp only [Approvals.act]
    rw [wpA_get_bind]
    simp only [hτ, hdec]
    rw [wpA_bind, wpA_need]
    refine ⟨fun _ => ?_, fun hn => absurd ⟨hneed.1, by simp [hneed.2.1], hneed.2.2⟩ hn⟩
    simp only
    rw [wpA_set_bind, wpA_pass_bind']
    intro y z' hy
    cases y with
    | none => exact ⟨hy, rfl⟩
    | some v =>
      simp only [id]
      rw [wpA_modify_bind, wpA_pure]
      exact ⟨hy, rfl⟩
  exact W r d' (b', l') h
end Refine.MoulinMajorityFull
