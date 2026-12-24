import MoulinMajority.WithoutKeyFile.Algorithms.Proof.RowKey
import MoulinMajority.Proof.ManyKeys.Row
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.OnBytes
open Moulin.Proof.Box (X)
open Common (Layer Nothing onBelow)
open Common.Hop (tools lasts)
variable {G : Setup}

abbrev Told' (G : Setup) := LayerOutput G (End G)
abbrev kemBelow (k : Kit G) (level : ℕ) := (probed k level).comp ((safe k false).comp (toMany k))
abbrev kemQuiet (k : Kit G) := manyLayer k (α := Told' G) fun _ _ => pure false
abbrev kemQuietAll (k : Kit G) (n : ℕ) := (meeting k (coordinator (G := G) n) Aim).comp ((approvalLayer k fun o : End G => tested o.1).comp (kemQuiet k))

section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'')
theorem comp_first_eq : (L.comp L').first =
    fun i => right (L'.first i) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (L'.inner L.V) y.2 := rfl
theorem comp_host_eq : (L.comp L').host = Law.nest L.host (L'.inner L.V) := rfl
end
section
variable (f : Told' G × Bool → State G → X Bool) (g : Told' G → State G → X Bool)
theorem core_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (core f).inner V₀ = (core g).inner V₀ := by
  funext y s; rcases y with x | z <;> rfl
theorem low_host : ((vault (G := G) false (Party G → Bytes) (Told' G × Bool)).comp (core f)).host =
    ((vault (G := G) false (Party G → Bytes) (Told' G)).comp (core g)).host :=
  congrArg (Law.nest (vault (G := G) false (Party G → Bytes) (Told' G × Bool)).host) (core_inner f g _)
theorem low_first : ((vault (G := G) false (Party G → Bytes) (Told' G × Bool)).comp (core f)).first =
    ((vault (G := G) false (Party G → Bytes) (Told' G)).comp (core g)).first := by
  rw [comp_first_eq, comp_first_eq, core_inner f g]; rfl
theorem low_inner {Z₀ : Type} (V₀ : Z₀ → Type) : ((vault (G := G) false (Party G → Bytes) (Told' G × Bool)).comp (core f)).inner V₀ =
    ((vault (G := G) false (Party G → Bytes) (Told' G)).comp (core g)).inner V₀ := by
  funext y s; rcases y with x | z
  · dsimp only [Layer.inner]; rw [low_host f g]; rfl
  · rfl
end

section
variable (k : Kit G) (level n : ℕ)
theorem probed_host : (probed k level).host = (above k (α := Told' G) fun _ _ => pure false).host :=
  congrArg (Law.nest (wire k (Told' G)).host) (low_inner _ _ _)
theorem probed_first : (probed k level).first = (above k (α := Told' G) fun _ _ => pure false).first := by
  unfold probed above
  conv_lhs => rw [comp_first_eq]
  conv_rhs => rw [comp_first_eq]
  rw [low_first _ (fun _ _ => pure false), low_inner _ (fun _ _ => pure false)]; rfl
theorem below_host : (kemBelow k level).host = (kemQuiet k).host := by
  rw [comp_host_eq, comp_host_eq, probed_host]; rfl
theorem below_first : (kemBelow k level).first = (kemQuiet k).first := by
  conv_lhs => rw [comp_first_eq]
  conv_rhs => rw [comp_first_eq]
  rw [probed_first]; rfl
theorem below_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (kemBelow k level).inner V₀ = (kemQuiet k).inner V₀ := by
  funext y s; rcases y with x | z
  · show right _ = right _
    rw [below_host]
  · rfl
end

section
variable (k : Kit G) (level n : ℕ)
theorem gate_host : ((approvalLayer k fun o : End G => tested o.1).comp (kemBelow k level)).host =
    ((approvalLayer k fun o : End G => tested o.1).comp (kemQuiet k)).host := by
  rw [comp_host_eq, comp_host_eq, below_inner]; rfl
theorem gate_first : ((approvalLayer k fun o : End G => tested o.1).comp (kemBelow k level)).first =
    ((approvalLayer k fun o : End G => tested o.1).comp (kemQuiet k)).first := by
  conv_lhs => rw [comp_first_eq]
  conv_rhs => rw [comp_first_eq]
  rw [below_first, below_inner]; rfl
theorem gate_inner {Z₀ : Type} (V₀ : Z₀ → Type) : ((approvalLayer k fun o : End G => tested o.1).comp (kemBelow k level)).inner V₀ =
    ((approvalLayer k fun o : End G => tested o.1).comp (kemQuiet k)).inner V₀ := by
  funext y s; rcases y with x | z
  · show right _ = right _
    rw [gate_host]
  · rfl
theorem top_host : (kemLayer k level n).host = (kemQuietAll k n).host := by
  rw [comp_host_eq, comp_host_eq, gate_inner]; rfl
theorem top_first : (kemLayer k level n).first = (kemQuietAll k n).first := by
  conv_lhs => rw [comp_first_eq]
  conv_rhs => rw [comp_first_eq]
  rw [gate_first, gate_inner]; rfl
end

theorem kem_routine : KemRoutine := by
  intro G k level n hk
  refine ⟨fun A => ?_, ?_⟩
  · simp only [kemLayer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, meeting_run, front]
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_gate k 2
  have r3 := ManyKeys.reads_kem k (α := Told' G) fun _ _ => pure false
  have r23 := (tools.solves _ _ _ _ _ _ _ _ _ _ Approvals.isOra ByteMove.isOra _ _ _ r2).2.1 _ _ _ _ _ (kemQuiet k) (fun _ => false) _ _ _ r3
  have rAll := (tools.solves _ _ _ _ _ _ _ _ _ _ Play.isOra Approvals.isOra _ _ _ r1).2.1 _ _ _ _ _ _ (fun _ => false) _ _ _ r23
  obtain ⟨Inv, t1, t2⟩ := above_steps G k (Told' G) (fun _ _ => pure false) hk fun _ _ => trivial
  have sQ := steps_mono (w' := 2 ^ 40) (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k _) ((safe k false).comp (toMany k))
    ByteMove.isOra Linking.Sec.isOra (fun _ => false) (fun _ => 1) Inv (fun _ => True ∧ True) (2 ^ 39) (2 ^ 30) 8 (safeMany_profile k)
    t1 t2 (safeMany_steps k)) (by norm_num)
  have sG := tools.steps _ _ _ _ _ _ _ _ _ _ _ _ _ (kemQuiet k) Approvals.isOra ByteMove.isOra (fun _ => false) _ I2 _ 32 1 (2 ^ 40)
    (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 s2 m2 sQ
  have sAll := steps_mono (w' := 2 ^ 52) (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ Play.isOra Approvals.isOra (fun _ => false) _ I1 _
    (2 ^ 22) 128 _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 s1 m1 sG) (by norm_num)
  refine ⟨fun _ x => Prog.via (readsBoth (fun (t : Unit × Unit) y => Prog.via (readsBoth (ManyKeys.ansK k fun _ _ => pure false) t.2)
      (a2 t.1 y)) ((), ())) (a1 () x), fun s => I1 s.1 ∧ I2 s.2.1 ∧ Inv s.2.2.1 ∧ True ∧ True, ⟨fun s x hx => ((congrFun (congrFun (top_host k level n) x) s).trans (rAll.host s x hx)),
    fun _ x m hx => rAll.weigh ((), (), ()) x m hx⟩, fun i => ?_, fun x s hx hs => ?_⟩
  · rw [top_first]; exact sAll.first i
  · rw [top_host]; exact sAll.host x s hx hs
end MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
