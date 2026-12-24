import MoulinMajority.Algorithms.Statement
import MoulinMajority.Proof.UniformRelay.Top
import MoulinMajority.Proof.UniformRelay.OneTop
import MoulinMajority.Proof.UniformRelay.LightTop
/-! # The solver for one key of ML-KEM, and the light simulator behind the layers in front -/
noncomputable section
namespace MoulinMajority.Algorithms
open Classical Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved
open MoulinMajority.OnBytes OnBytes.SolverCalls OnBytes.KemSolverCalls
open Common.Hop.Made (reads_comp)
variable {G : Setup} {α : Type} {k : Kit G}

theorem key_kind (m h) {I Q : Type} {R : Q → Type} {L : Layer I R α (Party G → Bytes) (SecretCall.Reply (G := G)) Bool}
    (u : Flat L.ν ∧ ∀ z, L.V z ∈ kinds) : let L' := L.comp ((safe k false).comp (toKem k m h)); Flat L'.ν ∧ ∀ z, L'.V z ∈ kinds :=
  kinds_comp u (kinds_comp flat_fun none_kind)
theorem one_key (hk : k.Ok) (m h) (last : α → State G → Box.X Bool) (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) 1024) :
    Approved.Shape ((above k last).comp ((safe k false).comp (toKem k m h))) ByteMove.isOra (fun _ => false)
      (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40) := by
  obtain ⟨Inv, s⟩ := ByteMove.safe_steps_of ByteMove.above_steps G k _ last m h hk hl
  exact ⟨fun A i => by simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; exact fun _ _ _ => rfl,
    ⟨fun _ => 2, rfl, _, Inv, ByteMove.reads_kem k last m h, s, fun _ _ => trivial, False.elim⟩,
    key_kind m h (kinds_comp none_kind (kinds_comp none_kind ora_kind))⟩
theorem safe_alone (k : Kit G) : (safe k false).Profile direct (fun _ => false) fun _ => 1 := fun x s hx => by
  cases x with
  | ask f => exact ⟨.ask (.inr f) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | tag n y => exact ⟨(·.read 0 32) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | check n y τ =>
    exact ⟨(fun u => decide (τ = u.read 0 32)) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
abbrev keyBelow (k : Kit G) (level m : ℕ) (h : Party G) := (probed k level).comp ((safe k false).comp (toKem k m h))
set_option maxHeartbeats 800000 in
theorem key_last (level m h) (o) (s : (keyBelow k level m h).σ) (j : ℕ) (hs : Grown j s.1) :
    Law.Calls (Sum.elim (fun _ => false) fun _ => true) ((keyBelow k level m h).last o s) (2 * j ^ 2 + 2 ^ 19 * j + 2057) := by
  have p : ((safe k false).comp (toKem k m h)).Profile direct (fun _ => false) fun _ => 1 :=
    (tools.passes _ _ _ _ _ _ _ _ (safe k false) direct (fun _ => false) (fun _ => 1) (safe_alone k)).2.2 _ _ _ _ _ _ _
      (ByteMove.kem_profile k m h)
  have st := ByteMove.safe_kem_steps k m h
  have st' : ((safe k false).comp (toKem k m h)).Steps direct (Sum.elim (fun _ => false) fun _ => true) (fun _ => True ∧ True) 8 :=
    ⟨st.first, fun x t hx => st.host x t fun h => hx (by cases x <;> first | rfl | cases h), st.last⟩
  exact Law.calls_bind.2 ((Made.spends_inner (d := 8) p st'
    (Law.calls_iff.1 (calls_true (probed_last k level o s.1 j hs))) (probed_direct k level o s.1) ⟨trivial, trivial⟩
    (by simp only [max_self]; omega)).imp fun r _ e => Made.calls_of_spends
      (Made.spends_right (Law.calls_iff.1 (Law.calls_mono (st.last r.1 r.2 e.2.1) e.2.2))))
set_option maxHeartbeats 800000 in
theorem one_key_counted (hk : k.Ok) (m h level n) : Approved.Counted ((meeting k (coordinator (G := G) n) OnBytes.Aim).comp
    ((layer k fun o : End G => o.1).comp (keyBelow k level m h))) Play.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) own := by
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := OnBytes.Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_approvals k (fun o : End G => o.1) 2
  have g3 := Grows.comp_of (L := probed k level) (Inv := Grown) (ByteMove.safeKem_profile k m h)
    ⟨probed_start k level _, probed_marks k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    ⟨probed_start k level _, probed_sent k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    (.of_steps (ByteMove.safe_kem_steps k m h)) fun a s j u _ => key_last level m h a s j u
  have r₀ := ByteMove.reads_kem k (α := Told' G) (fun _ _ => pure false) m h
  have e : (keyBelow k level m h).host = (ByteMove.kemLayer k (α := Told' G) (fun _ _ => pure false) m h).host := by
    rw [comp_host_eq, comp_host_eq, OnBytes.SolverCalls.probed_host]; rfl
  have r3 : (keyBelow k level m h).Reads ByteMove.isOra (fun _ => false) (fun _ => ()) _ fun _ => 2 :=
    ⟨fun s x hx => (congrFun (congrFun e x) s).trans (r₀.host s x hx), r₀.weigh⟩
  have r23 := reads_comp r2 r3
  have r := reads_comp r1 r23
  have g23 := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  refine ⟨fun _ x => _, fun _ => 2, rfl, ⟨r.host, fun _ => r.weigh ((), (), ())⟩,
    counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => ?_⟩
  have e : (1 + 1 * (128 + 128 * N + 128) + 1) ^ 2 = 16384 * N ^ 2 + 66048 * N + 66564 := by ring
  have e' : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
  simp only [own, id, e, e', max_self, show max 1 2 = 2 from rfl]
  omega
theorem one_key_run (m h level n) : (fun A => (toKem k m h).run ((safe k false).run ((probed k level).run (front k n A)))) =
    ((meeting k (coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp (keyBelow k level m h))).run := by
  funext A; simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _, meeting_run, front]

section
variable {β I' Q' T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' : Q' → Bool} {F} {data : L.σ → T} {fits}
  (hk : k.Ok) (h : LightSimulator.Serves L o' F data fits)
include hk h
theorem served_gated (aim : α → OnBytes.Aim) : Approved.Shape (gated k aim L) Approvals.isOra o'
    (fun A => F (reduced (k := k) fun i => (·.2.1.2) <$> (layer k aim).run A i))
    (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), data s.2.2.2)) (fits ·.2.2.2) (2 ^ 45) :=
  let ⟨e, r⟩ := (shape_gated UniformRelay.claims.1 hk h.2 aim).mono (w' := 2 ^ 45) (by norm_num)
  ⟨fun A i σ g s => (h.1 _ i σ g s).symm.trans (e A i σ g s), r⟩
theorem served_coordinated (n : ℕ) : Approved.Shape (coordinated k n L) Play.isOra o'
    (fun A => F (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i))
    (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2)) (fits ·.2.2.2.2) (2 ^ 52) :=
  let ⟨e, r⟩ := shape_ahead UniformRelay.claims.1 hk h.2 n
  ⟨fun A i σ g s => (h.1 _ i σ g s).symm.trans (e A i σ g s), r⟩
end
end MoulinMajority.Algorithms
