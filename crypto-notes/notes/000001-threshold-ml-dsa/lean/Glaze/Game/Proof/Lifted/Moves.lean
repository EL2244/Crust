import Glaze.Game.Proof.Lifted.Relay
/-! # The controls over the argument: the moves and the calls of the network -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {id : B32} {a b c m n : ℕ}
open Relay Proof.Count

/-! ## The pool that the moves name -/
theorem n_move {ok : Move (κ.scheme₃ Γ) → Prop} {x} (h : ok x) (read : x.Reply → Option α) : Only ok (Probe.move₃ x read).run :=
  Relay.only_map _ ⟨h, fun _ => trivial⟩
theorem n_step (x : In₂ Γ) (e : pool₂ x = id) (one : OneBlock₂ x) (read : Said₂ Γ → Option α) (os) :
    Only (Names₃ (κ := κ) P id) (P.step₃ x read os).run := n_move (x := .step P.i 0 (.inr (x, os))) ⟨rfl, rfl, x, os, rfl, e, one⟩ _
theorem n_oracle (y) : Only (Names₃ (κ := κ) P id) (Probe.move₃ (.oracle y) some).run := n_move (x := .oracle y) trivial _
theorem n_proof (p : Code₃ Γ α) : Only (Names₃ P id) (Probe.ofProof κ p).run :=
  Relay.only_map _ (only_via (Run.only_all p) fun _ _ => ⟨trivial, fun _ => trivial⟩)
theorem o_ite {Q : Type} {R : Q → Type} {T : Prog Q R (Option α) → Prop} {c : Prop} [Decidable c] {p q : OptionT (Prog Q R) α} (h : T p.run) (h' : T q.run) :
    T (if c then p else q).run := by split_ifs <;> assumption
theorem n_prepare (st tr) : Only (Names₃ P id) (P.prepare₃ κ st tr id).run := by
  refine o_seq (o_members fun _ _ => ?_) fun _ => o_seq (o_each fun _ => o_members fun _ _ => n_oracle _) fun _ =>
    o_seq (n_move (x := .ideal none _) ⟨rfl, _, _, _, _, rfl⟩ _) fun _ => o_seq (n_step _ (by exact rfl) (by exact rfl) _ _) fun _ =>
    o_seq (o_members fun _ _ => o_seq (n_oracle _) fun _ => o_seq (n_oracle _) fun _ => trivial) fun _ => ?_
  · split_ifs; exacts [o_map _ (n_proof _), trivial]
  iterate 4 refine o_seq (n_step _ (by exact rfl) (by exact trivial) _ _) fun _ => ?_
  iterate 3 refine o_seq (n_oracle _) fun _ => ?_
  iterate 2 refine o_seq (o_members fun _ _ => n_oracle _) fun _ => ?_
  iterate 2 refine o_seq (n_step _ (by exact rfl) (by exact trivial) _ _) fun _ => ?_
  exact n_step _ (by exact rfl) (by exact trivial) _ _
theorem n_hear (pub st mu δ x) : Only (Names₃ P id) (P.hear₃ κ pub st mu id δ x).run := by
  refine o_seq (o_members fun _ _ => n_oracle _) fun _ => o_seq (o_members fun _ _ => o_each fun _ => n_oracle _) fun _ =>
    o_seq (n_step _ (by exact rfl) (by exact trivial) _ _) fun _ => o_seq (n_step _ (by exact rfl) (by exact trivial) _ _) fun _ => o_seq (n_oracle _) fun _ =>
    o_seq (o_seq (o_each fun _ => n_oracle _) fun _ => o_seq (o_each fun _ => o_map _ (n_oracle _)) fun _ => trivial) fun _ =>
    o_seq (o_get _) fun _ => o_seq (n_step _ (by exact rfl) (by exact trivial) _ _) fun _ => o_seq (o_members fun l _ => ?_) fun _ => ?_
  · cases x.1 l; exacts [trivial, o_seq (n_oracle _) fun _ => o_seq (n_oracle _) fun _ => n_proof _]
  · exact o_ite (T := Only _) trivial (o_seq (n_step _ (by exact rfl) (by exact rfl) _ _) fun _ =>
      o_seq (o_seq (o_members fun _ _ => n_oracle _) fun _ => trivial) fun _ => trivial)
theorem n_ask (pub st tr mu) : Only (Names₃ P id) (P.ask₃ κ pub st tr mu id).run := o_seq (n_prepare ..) fun _ => n_hear ..
theorem n_askTwice (pub st tr mu δ) : Only (Names₃ P id) (P.askTwice₃ κ pub st tr mu id δ).run :=
  o_seq (n_prepare ..) fun _ => o_seq (n_hear ..) fun _ => o_seq (n_hear ..) fun _ => trivial

/-! ## The calls of the argument -/
section Argument
variable {δ : Type}
abbrev every : Ora₃ Γ → Bool := fun _ => true
theorem grow_calls {node : δ → δ → Code₃ Γ δ} (h : ∀ l r, (node l r).Calls every 1) (d x) : (HashTree.grow node d x).Calls every (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    refine ((ih _).bind fun _ => (ih _).bind fun _ => (h ..).bind (b := 0) fun _ => .pure ..).mono ?_
    have := Nat.one_le_two_pow (n := d)
    omega
theorem work_calls (t : Game.Start Γ) (q v k n) : (work t q v k n).Calls every k := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact ⟨Nat.le_add_left 1 k, fun w => by change Prog.Calls _ (ite ..) _; split_ifs; exacts [trivial, ih _]⟩
attribute [local irreducible] each HashTree.grow in
theorem commit_calls (row : Γ.ρ ∈ rows) (id i e) : (commitPool (Γ := Γ) id i 1 e).Calls every (2 ^ 15) := by
  have sizes : ∀ ρ ∈ rows, ρ.K ≤ 2 ^ 9 ∧ 2 ^ Nat.clog 2 (1 + 1 * ρ.K) ≤ 2 ^ 9 := by decide +kernel
  obtain ⟨k, d⟩ := sizes _ row
  have one (z : Ora₃ Γ) : (ora₃ z).Calls every 1 := .call_one _
  have block (x : Sealed) (b : Name Γ) : (x.commit b).Calls every (8192 * 1 + (2 ^ 13 - 1 + (1 + (1 + 0)))) := by
    unfold Sealed.commit front
    refine Prog.Calls.bind (Prog.Calls.each fun _ => one _) fun _ => ?_
    refine Prog.Calls.bind (grow_calls (node := fun l r => ora₃ (.node l r)) (fun _ _ => one _) 13 _) fun _ => ?_
    exact Prog.Calls.bind (one _) fun _ => Prog.Calls.bind (one _) fun _ => .pure ..
  unfold commitPool
  refine Prog.Calls.mono (a := 1 * _ + (1 * Γ.ρ.K * 1 + (2 ^ depth Γ 1 - 1 + 0)))
    (Prog.Calls.bind (Prog.Calls.each fun _ => .sample_bind fun _ => (block _ _).map) fun _ => ?_) ?_
  · refine Prog.Calls.bind (Prog.Calls.each fun _ => .sample_bind fun _ => (one _).map) fun _ => ?_
    exact Prog.Calls.bind (grow_calls (node := fun l r => ora₃ (.tree l r)) (fun _ _ => one _) _ _) fun _ => .pure ..
  unfold depth
  omega
theorem prove_calls (m : Made) (id i) (s : FullClaim Γ) (r) : (m.prove id i s r).Calls every (2 ^ 20 + 2) := by
  unfold Made.prove
  dsimp only
  split_ifs
  · cases m.block _ with
    | none => trivial
    | some z =>
      exact (Prog.Calls.bind (b := 0) ((Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => .sample_bind fun _ =>
        (work_calls ..).bind (b := 0) fun _ => .pure ..) fun _ => .pure ..).mono (by norm_num)
  · trivial
end Argument

/-! ## The calls of the network -/
/-- An oracle call counts at most `a`, the first step of a pool at most `c`, and each other move at most `b`. -/
structure Weighs₃ (o : Move (κ.scheme₃ Γ) → Bool) (a b c : ℕ) : Prop where
  oracle : ∀ y, (o (.oracle y)).toNat ≤ a
  first : ∀ i run x, (o (.step i run x)).toNat ≤ c
  step : ∀ i run x, opens (κ := κ) (.step i run x) = false → (o (.step i run x)).toNat ≤ b
  ideal : ∀ l x, (o (.ideal l x)).toNat ≤ b
variable {o : Move (κ.scheme₃ Γ) → Bool} (w : Weighs₃ o a b c)
theorem c_move {x : Move (κ.scheme₃ Γ)} (h : (o x).toNat ≤ m) (read : x.Reply → Option α) : (Probe.move₃ x read).run.Calls o m :=
  ((Prog.Calls.call x).mono h).map
include w
theorem c_step (x : In₂ Γ) (read : Said₂ Γ → Option α) (os) (h : opens (κ := κ) (.step P.i 0 (.inr (x, os))) = false := by rfl) :
    (P.step₃ x read os).run.Calls o b := c_move (x := .step P.i 0 (.inr (x, os))) (w.step _ _ _ h) _
theorem c_oracle (y) : (Probe.move₃ (κ := κ) (Γ := Γ) (.oracle y) some).run.Calls o a := c_move (x := .oracle y) (w.oracle _) _
theorem c_proof {p : Code₃ Γ α} (h : p.Calls every n) : (Probe.ofProof κ p).run.Calls o (a * n) :=
  (Prog.Calls.via (fun _ => (Prog.Calls.call _).mono ((w.oracle _).trans_eq (mul_one _).symm)) h).map
theorem c_prepare (row : Γ.ρ ∈ rows) (st tr id) : (P.prepare₃ κ st tr id).run.Calls o (2 ^ 20 * a + 8 * b + c) := by
  have sizes : ∀ ρ ∈ rows, ρ.N * 2 ^ 15 + ρ.K * ρ.N + 4 * ρ.N + 3 ≤ 2 ^ 20 := by decide +kernel
  refine Prog.Calls.mono (seq (members (m := a * 2 ^ 15) fun _ => ?_) fun _ => seq (all fun _ => members fun _ => c_oracle w _) fun _ =>
    seq (c_move (x := .ideal none _) (w.ideal ..) _) fun _ => seq (c_move (x := .step ..) (w.first ..) _) fun _ =>
    seq (members fun _ => seq (c_oracle w _) fun _ => seq (n := 0) (c_oracle w _) fun _ => trivial) fun _ =>
    seq (c_step w ..) fun _ => seq (c_step w ..) fun _ => seq (c_step w ..) fun _ => seq (c_step w ..) fun _ =>
    seq (c_oracle w _) fun _ => seq (c_oracle w _) fun _ => seq (c_oracle w _) fun _ => seq (members fun _ => c_oracle w _) fun _ =>
    seq (members fun _ => c_oracle w _) fun _ => seq (c_step w ..) fun _ => seq (c_step w ..) fun _ => c_step w ..) ?_
  · split_ifs; exacts [Count.map _ (c_proof w (commit_calls row _ _ _)), trivial]
  · have := Nat.mul_le_mul_right a (sizes _ row)
    nlinarith
theorem c_hear (row : Γ.ρ ∈ rows) (pub st mu id δ x) : (P.hear₃ κ pub st mu id δ x).run.Calls o (21 * 2 ^ 20 * a + 4 * b) := by
  have sizes : ∀ ρ ∈ rows, ρ.N + ρ.N * ρ.K + 129 + ρ.N * (2 ^ 20 + 4) + ρ.N ≤ 21 * 2 ^ 20 := by decide +kernel
  refine Prog.Calls.mono (seq (members fun _ => c_oracle w _) fun _ => seq (members fun _ => all fun _ => c_oracle w _) fun _ => seq (c_step w ..) fun _ =>
    seq (c_step w ..) fun _ => seq (c_oracle w _) fun _ =>
    seq (seq (all fun _ => c_oracle w _) fun _ => seq (n := 0) (all fun _ => map _ (c_oracle w _)) fun _ => trivial) fun _ =>
    seq (get _) fun _ => seq (c_step w ..) fun _ => seq (n := b + (Γ.ρ.N * a + 0 + 0)) (members (m := a + (a + a * (2 ^ 20 + 2))) fun l => ?_) fun _ => ?_) ?_
  · cases x.1 l; exacts [trivial, seq (c_oracle w _) fun _ => seq (c_oracle w _) fun _ => c_proof w (prove_calls _ _ _ _ _)]
  · exact o_ite (T := (·.Calls o _)) trivial (seq (c_step w ..) fun _ => seq (seq (members fun _ => c_oracle w _) fun _ => trivial) fun _ => trivial)
  · have := Nat.mul_le_mul_right a (sizes _ row)
    nlinarith
theorem c_pools (row : Γ.ρ ∈ rows) (pub st tr mu id δ) : (P.ask₃ κ pub st tr mu id).run.Calls o (2 ^ 26 * a + 16 * b + c) ∧
    (P.askTwice₃ κ pub st tr mu id δ).run.Calls o (2 ^ 26 * a + 16 * b + c) :=
  ⟨(seq (c_prepare w row ..) fun _ => c_hear w row ..).mono (by omega),
    (seq (c_prepare w row ..) fun _ => seq (c_hear w row ..) fun _ => seq (n := 0) (c_hear w row ..) fun _ => Prog.Calls.pure ..).mono (by omega)⟩
theorem c_forger {pool : Pool₃ κ Γ} (h : ∀ pub st tr mu id, (pool pub st tr mu id).run.Calls o m) (M' x) :
    (P.forger₃ κ pool M' x).Calls o (m * P.ids.length + 7 * a + b) := by
  have hash (y) : (call (R := Move.Reply) (.oracle (.inl y))).Calls o a := (Prog.Calls.call _).mono (w.oracle _)
  refine (((Prog.Calls.call _).mono (w.step _ _ _ rfl)).bind fun _ => (hash _).bind fun _ => (Prog.Calls.digest hash ..).bind fun _ => (list (h _ _ _ _) _).bind fun _ =>
    ((Prog.Calls.digest hash ..).bind fun _ => (Prog.Calls.challengeOf hash ..).bind (b := 0) fun _ => .pure ..).bind (b := 0) fun _ => .pure ..).mono ?_
  omega
omit w
theorem weighs_opens : Weighs₃ (κ := κ) (Γ := Γ) opens 0 0 1 := ⟨fun _ => le_rfl, fun _ _ _ => Bool.toNat_le _, fun _ _ _ h => by rw [h]; rfl, fun _ _ => le_rfl⟩
theorem cheap₃ : Cheap₃ := fun κ Γ P δ M' n row q qM => by
  have a : Weighs₃ (κ := κ) (Γ := Γ) Move.isOracle 1 0 0 := ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  have b : Weighs₃ (κ := κ) (Γ := Γ) (!·.isOracle) 0 1 1 := ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  exact ⟨fun x => ⟨((c_forger a (fun _ _ _ _ _ => (c_pools a row _ _ _ _ _ δ).1) M' x).mono (by omega)).law,
      ((c_forger b (fun _ _ _ _ _ => (c_pools b row _ _ _ _ _ δ).1) M' x).mono (by omega)).law⟩,
    fun x => ⟨((c_forger a (fun _ _ _ _ _ => (c_pools a row _ _ _ _ _ δ).2) M' x).mono (by omega)).law,
      ((c_forger b (fun _ _ _ _ _ => (c_pools b row _ _ _ _ _ δ).2) M' x).mono (by omega)).law⟩⟩

end Glaze.Game.Untested.Proof.Lift
