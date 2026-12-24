import MoulinMajority.Algorithms.Proof.More
import MoulinMajority.Proof.UniformRelay.Kem
/-! # The solver for one key of ML-KEM, with no repeated call in its last step -/
open MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.UniformRelay.Approved
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.ByteMove MoulinMajority.ByteMove.YCount MoulinMajority.OnBytes MoulinMajority.OnBytes.SolverCalls MoulinMajority.OnBytes.KemSolverCalls
open Common (Layer Nothing onBelow)
open Common.Hop (tools)
open Common.Hop.Made (reads_comp spends_up)
open MoulinMajority.Algorithms (keyBelow key_last key_kind one_key_run)
variable {G : Setup} (k : Kit G) (level m : ℕ) (p : Party G)
theorem low_grows_key : OnBytes.KemSolverCalls.Grows ((safe k false).comp (toKem k m p)) Sec.isOra (Sum.elim (fun _ => false) fun _ => true)
    (fun j t => t.1.pairs.length ≤ j) 8 8 fun _ => 8 :=
  have st := ByteMove.safe_kem_steps k m p
  ⟨fun i => (spends_ends (P' := fun y : _ × Safe G × _ => y.2.1.pairs.length ≤ 0) (st.first i) (ends_then _ fun _ => show ([] : List Bytes).length ≤ 0 from le_rfl)).imp fun _ _ e => e.2,
    fun x s j hx hs => (spends_ends (P' := fun y : _ × Safe G × _ => y.2.1.pairs.length ≤ s.1.pairs.length + 1) (st.host x s hx ⟨trivial, trivial⟩) (ends_map (ends_serve (safe_pairs k x s.1) _ s.2))).imp
      fun _ _ e => e.2.trans (Nat.succ_le_succ hs), fun a s _ _ => st.last a s ⟨trivial, trivial⟩, fun _ _ h => h.trans (Nat.le_succ _)⟩
theorem low_step_key (y) (S : Finset (kemBelow k level).Z) (t : ((safe k false).comp (toKem k m p)).σ)
    (hS : ∀ n, cell k level y (t.1.pairs.getD n []) ∈ S) (x) (hx : onBelow (!direct ·) x = false) :
    Law.Spends (Sum.elim (fun _ => false) fun x => decide (x ∉ S)) (((safe k false).comp (toKem k m p)).inner (probed k level).V x t)
      (offS y x).toNat fun r _ => r.2 = t := by
  rcases x with x | x
  · cases x with
    | ask g => exact ⟨Bool.toNat_le _, fun _ => rfl⟩
    | tag n x | check n x τ =>
      refine ⟨?_, fun _ => rfl⟩
      by_cases e : x = y
      · subst e; exact (congrArg Bool.toNat (decide_eq_false (not_not.2 (hS n)))).trans_le (Nat.zero_le _)
      · exact (Bool.toNat_le _).trans (by simp [offS, e])
    | _ => cases hx
  · exact ⟨Bool.toNat_le _, fun _ => rfl⟩
theorem lower_calls_key (o s f u) (t : ((safe k false).comp (toKem k m p)).σ) :
    Law.Calls (Sum.elim (fun _ => false) fun x => decide (x ∉ cells k level [text "keyed", u] t.1.pairs))
      (((upper k level o s f u).serve (((safe k false).comp (toKem k m p)).inner (probed k level).V) t).bind fun r =>
        right (((safe k false).comp (toKem k m p)).last r.1 r.2)) (2048 + s.2.2.2.reports.length) := by
  obtain ⟨u1, u2⟩ := upper_calls k level o s f u
  have := KemSolverCalls.serve_still _ _ _ _ t (low_step_key k level m p _ _ t (cell_mem k level _ _)) (d := 0) u2 u1
  exact Law.calls_bind.2 (this.imp fun _ _ _ => trivial)
attribute [local irreducible] Law.Calls upper cells in
theorem once_last_key (o : Told' G) (s : (keyBelow k level m p).σ) : Law.Calls (Sum.elim (fun _ => false) fun _ => true)
    ((noRepeat (keyBelow k level m p)).last o s) (2048 + s.1.2.2.2.reports.length + (s.2.1.pairs.length + 1)) :=
  let ⟨f, e⟩ := probed_draw k level o s.1
  sparing_last (comp_draw e) (fun b => cells k level [text "keyed", List.ofFn b] s.2.1.pairs)
    (fun b => lower_calls_key k level m p o s.1 f (List.ofFn b) s.2) fun _ => cells_card ..
attribute [local irreducible] Law.Calls in
theorem once_grows_key (hk : k.Ok) : ∃ Inv, OnBytes.KemSolverCalls.Grows (noRepeat (keyBelow k level m p)) isOra (Sum.elim (fun _ => false) fun _ => true) Inv
    (8 + (0 * max 1 1 + 0 * 8)) (2 ^ 39 * max 1 1 + 2 ^ 30 * 8) fun j => 2049 + (2 ^ 19 + 2 ^ 30) * j := by
  have g := OnBytes.KemSolverCalls.Grows.comp_of (L := probed k level) (Inv := Grown) (ByteMove.safeKem_profile k m p)
    ⟨probed_start k level _, probed_marks k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    ⟨probed_start k level _, probed_sent k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    (low_grows_key k m p) fun a s j h _ => key_last level m p a s j h
  refine ⟨fun j s => Grown j s.1 ∧ s.2.1.pairs.length ≤ 0 + 2 ^ 30 * j, g.first, g.host, fun a s j h => ?_, g.up⟩
  have num {x y : ℕ} (u : x ≤ 2 ^ 19 * j) (v : y ≤ 0 + 2 ^ 30 * j) : 2048 + x + (y + 1) ≤ 2049 + (2 ^ 19 + 2 ^ 30) * j := by omega
  have := once_last_key k level m p a s
  exact Law.calls_mono this (num h.1.2.2.2 h.2)
theorem key_linear (hk : k.Ok) (n : ℕ) :
    let L := (meeting k (coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp (noRepeat (keyBelow k level m p)))
    (fun A => (toKem k m p).run ((safe k false).run ((probed k level).run (front k n A)))) = L.run ∧
    Counted L Play.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) fun N => 2 ^ 47 * (N + 2) := by
  intro L
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := OnBytes.Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_approvals k (fun o : End G => o.1) 2
  obtain ⟨I3, g3⟩ := once_grows_key k level m p hk
  have r₀ := ByteMove.reads_kem k (α := Told' G) (fun _ _ => pure false) m p
  have e : (keyBelow k level m p).host = (ByteMove.kemLayer k (α := Told' G) (fun _ _ => pure false) m p).host := by
    rw [comp_host_eq, comp_host_eq, OnBytes.SolverCalls.probed_host]; rfl
  have r3 : (noRepeat (keyBelow k level m p)).Reads ByteMove.isOra (fun _ => false) (fun _ => ()) _ fun _ => 2 :=
    ⟨fun s x hx => (congrFun (congrFun e x) s).trans (r₀.host s x hx), r₀.weigh⟩
  have r23 := reads_comp r2 r3
  have r := reads_comp r1 r23
  have g23 := OnBytes.KemSolverCalls.Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := OnBytes.KemSolverCalls.Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  refine ⟨(one_key_run m p level n).trans (funext fun A => ?_), fun _ x => _, fun _ => 2, rfl, ⟨r.host, fun _ => r.weigh ((), (), ())⟩,
    counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => ?_⟩
  · rw [tools.composes, tools.composes, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (meeting k (coordinator n) OnBytes.Aim),
      tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (layer k _), sparing_run]
  · simp only [id, max_self, show max 1 2 = 2 from rfl]
    omega
end MoulinMajority.UniformRelay.Approved
