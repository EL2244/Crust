import MoulinHelped.Witness.PackedOnBytes.ReachWMachSStop
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit

theorem machs_vault_wide (l : Link Tri) (e : ℕ) (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (hn : l.n = 23)
    (ρ : ℕ) (ht : l.task = .keygen ρ) :
    Vault.answer false (.step l r p) = (safely .wideMask >>= fun v => bare (.reply e r { p with named := fun _ => none } (fun _ => 0) v)) := by
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he hn ht
  subst he ht hn
  simp only [Vault.answer, Sum.elim_inl, show ((23 : ℕ) = 1) = False from eq_false (by decide),
    show ((23 : ℕ) = 2) = False from eq_false (by decide), false_and, if_false, decide_false, List.filter_false,
    List.mapM_nil, pure_bind, Bool.false_eq_true, not_false_eq_true, and_true, if_true]
  rfl

theorem machs_step_wide (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g) (l : Link Tri) (e : ℕ)
    (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (hn : l.n = 23) (ρ : ℕ) (ht : l.task = .keygen ρ) (z : GameState Tri)
    (lo lo' : (Lows kit).σ) (v : MoulinMajority.Vals) (hw : (v, (z, lo')) ∈ (fixed tab (raise (lowH kit (.inr .wideMask) (z, lo)))).support)
    (y : Response Tri) (z' : GameState Tri)
    (hd : (y, z') ∈ (fixed g ((StepCall.reply e r { p with named := fun _ => none } 0 v).answer z)).support) :
    (y, (((), z'), lo')) ∈ (fixed tab (raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  rw [machs_vault_wide l e he r p hn ρ ht]
  refine machs_vwalk_bind tab (a := v) (st' := (z, lo')) (vwalk_ask kit tab hw (vwalk_ret kit tab _ _)) ?_
  refine vwalk_ask kit tab (y := Sum.inl (StepCall.reply e r { p with named := fun _ => none } (fun _ => 0) v)) (r := y)
    (st' := (z', lo')) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd
end MoulinHelped.ByteMove.PkWit.R5
