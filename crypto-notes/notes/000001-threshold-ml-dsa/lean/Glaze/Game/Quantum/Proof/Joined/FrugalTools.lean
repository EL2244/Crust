import Glaze.Game.Quantum.Proof.Joined.Plan
/-! # The join with the engine: rules for budgets, and the calls of the argument on all replies -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical Function Sessions.Paid
open Sess (Costs Pays)
section Rules
variable {Q Q' Q'' α β δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {c w : Q → ℕ} {c' : Q' → ℕ} {n n₀ a e : ℕ}

/-- The host need only answer the calls that weigh at most `n₀`, since no other call fits the budget. -/
theorem pays_light {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} {P : α → ℕ → Prop}
    (hh : ∀ x s, w x ≤ n₀ → I s → Pays c' (h x s) (w x) fun r _ => I r.2) {p : Prog Q R α} (hp : Pays w p n P) (l : n ≤ n₀) {s : σ} (hs : I s)
    (le : n + e ≤ a) : Pays c' (p.serve h s) a fun r m => (∃ m', P r.1 m' ∧ m' + e ≤ m) ∧ I r.2 := by
  induction p generalizing n s a with
  | ret x => exact ⟨⟨n, hp, le⟩, hs⟩
  | draw q k ih => exact fun b hb => ih b (hp b hb) l hs le
  | ask x k ih =>
    have := hp.1
    rw [show a = w x + (a - w x) by omega]
    refine (pays_add (hh x s (hp.1.trans l) hs) _).bind ?_
    rintro r _ ⟨m', j, rfl⟩
    exact ih r.1 (hp.2 r.1) (by omega) j (by omega)
theorem costs_light {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, w x ≤ n₀ → Costs c' (h x s) (w x)) {p : Prog Q R α}
    (hp : Costs w p n) (l : n ≤ n₀) (s : σ) : Costs c' (p.serve h s) n :=
  (pays_light (I := fun _ => True) (e := 0) (fun x s u _ => (Pays.of_costs (b := 0) (hh x s u) le_rfl).imp fun _ _ _ => trivial)
    (Pays.of_costs (b := 0) hp le_rfl) l trivial le_rfl).costs
/-- Two hosts as one. -/
def stacked₂ (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (x : Q) (u : σ × τ) :
    Prog Q'' R'' (R x × σ × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve h' u.2
theorem serve_stacked (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (p : Prog Q R α) (s t) :
    (p.serve h s).serve h' t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (stacked₂ h h') (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b s t)
  | ask x f ih =>
    show Prog.serve h' (h x s >>= _) t = _ <$> (stacked₂ h h' x (s, t) >>= _)
    rw [serve_seq, stacked₂, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih ..)
theorem costs_of_calls {p : Prog Q R α} (h : p.Calls (fun _ => true) n) : Costs (fun _ => 1) p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs_via_one {v : (x : Q) → Prog Q' R' (R x)} (hv : ∀ x, Costs c' (v x) 1) {p : Prog Q R α} (h : Costs (fun _ => 1) p n) :
    Costs c' (p.via v) n := h.via hv
variable {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Costs c (node l r) 1)
include hn
theorem costs_grow (d x) : Costs c (HashTree.grow node d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    refine Costs.mono (Costs.bind (ih _) fun _ => Costs.bind (ih _) fun _ => Costs.bind_free (hn _ _) fun _ => trivial) ?_
    have := Nat.two_pow_pos d; omega
theorem costs_climb (d p x s) : Costs c (HashTree.climb node d p x s) d := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact (ih _ _).bind fun _ => Costs.elim trivial fun _ => Costs.map (by split <;> exact hn _ _)
end Rules

variable {Γ : Setting}
attribute [local irreducible] HashTree.grow HashTree.climb each
theorem costs_ora₃ (z : Ora₃ Γ) : Costs (fun _ => 1) (ora₃ z) 1 := Costs.call le_rfl
theorem costs_node (l r) : Costs (fun _ => 1) (ora₃ (Γ := Γ) (.node l r)) 1 := costs_ora₃ _
theorem costs_tree (l r) : Costs (fun _ => 1) (ora₃ (Γ := Γ) (.tree l r)) 1 := costs_ora₃ _
theorem costs_proofCheck (π : Proof) (b : Name Γ) (s d x) : Costs (fun _ => 1) (π.check b s d x) 114693 := by
  refine Costs.bind_le (b := 114692) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114691) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114690)
    (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114689) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 8192 * 14) (costs_ora₃ _) (fun w => ?_)
    (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  exact Costs.bind_free (Costs.each fun p => Costs.elim Costs.pure fun _ =>
    Costs.bind (a := 1) (b := 13) (costs_ora₃ _) fun _ => costs_climb costs_node ..) fun _ => Costs.pure
theorem costs_openingCheck (o : Opening) (r : Root Γ) {B} (hB : depth Γ B ≤ 73) (s) : Costs (fun _ => 1) (o.check r B s) 114840 :=
  Costs.mono (Costs.bind (costs_ora₃ _) fun _ => Costs.bind (costs_climb costs_tree ..) fun _ =>
    Costs.bind (costs_climb costs_tree ..) fun _ => Costs.bind_free (costs_proofCheck ..) fun _ => Costs.pure) (by omega)
theorem costs_work (t : Start Γ) (q v k n) : Costs (fun _ => 1) (work t q v k n) k := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact Costs.bind_le (costs_ora₃ _) (fun _ => Costs.ite Costs.pure (ih _)) (by omega)
attribute [local irreducible] work
theorem costs_madeProve (m : Made) (id) (i : Party Γ.ρ) (s r) : Costs (fun _ => 1) (m.prove id i s r) (2 ^ 20 + 2) := by
  unfold Made.prove
  dsimp only
  split
  · refine Costs.elim Costs.pure fun z => Costs.bind_free ?_ fun _ => Costs.pure
    exact Costs.bind_le (costs_ora₃ _) (fun _ => Costs.bind (costs_ora₃ _) fun _ => Costs.sample_bind fun _ =>
      Costs.bind_free (costs_work ..) fun _ => Costs.pure) (by omega)
  · exact Costs.pure
theorem costs_sealed (x : Sealed) (b : Name Γ) : Costs (fun _ => 1) (x.commit b) 16385 := by
  refine Costs.bind_le (a := 8192 * 1) (b := 8193) (Costs.each fun _ => costs_ora₃ _) (fun _ => ?_) (by norm_num)
  exact Costs.bind_le (costs_grow costs_node 13 _) (fun _ => Costs.bind (costs_ora₃ _) fun _ =>
    Costs.bind_free (costs_ora₃ _) fun _ => Costs.pure) (by norm_num)
theorem costs_commitPool (K : 8 ≤ Γ.ρ.K) (id) (i : Party Γ.ρ) (B e) : Costs (fun _ => 1) (commitPool id i B e) (4000 * (B * Γ.ρ.K)) := by
  refine Costs.mono (Costs.bind (Costs.each (a := 16385) fun _ => Costs.sample_bind fun _ => (costs_sealed ..).map) fun _ =>
    Costs.bind (Costs.each (a := 1) fun _ => Costs.sample_bind fun _ => (costs_ora₃ _).map) fun _ =>
    Costs.bind_free (costs_grow costs_tree ..) fun _ => Costs.pure) ?_
  have := Nat.mul_le_mul_left B K
  rcases Nat.eq_zero_or_pos B with rfl | pos
  · simp [depth]
  have a : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have b : 2 ^ depth Γ B ≤ 2 ^ (depth Γ B - 1) * 2 := by rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
  omega
end Glaze.Game.Quantum.Joining
