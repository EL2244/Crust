import Ml87.Glaze.Game.Proof.Sessions.CountsToss
-- A copy of `Glaze.Game.Proof.Sessions.CountsStage` at the constants of ML-DSA-87.
/-! # Sessions: each hidden party opens, scores and answers each block at most once -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {J : Finset (B32 × ℕ)} {e m : ℕ} {l : Ledger Γ} {id : B32} {p : Held Γ}

/-- The calls that a block may still cause. -/
def ahead : Stage Γ → ℕ
  | .fresh | .committed _ => 2 * Γ.ρ.K + 1 | .bound .. => Γ.ρ.K + 1 | .scored .. | .proved .. => 1 | .used => 0
def owed (l : Ledger Γ) (id : B32) (b : ℕ) : ℕ := (l.pools id).elim (2 * Γ.ρ.K + 1) fun p => ahead (p.stage b)
def owes (J : Finset (B32 × ℕ)) (l : Ledger Γ) : ℕ := ∑ x ∈ J, ∑ b ∈ range x.2, owed l x.1 b
/-- Each pool of the party is listed in `J`, and only its blocks are in use. -/
def Noted (J : Finset (B32 × ℕ)) (l : Ledger Γ) : Prop :=
  ∀ id p, l.pools id = some p → (id, p.blocks) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.blocks
def Owing (J : Finset (B32 × ℕ)) (e : ℕ) (l : Ledger Γ) (m : ℕ) : Prop := Noted J l ∧ owes J l + e ≤ m
theorem Owing.more (h : Owing J e l m) {m'} (a : m ≤ m') : Owing J e l m' := ⟨h.1, h.2.trans a⟩
theorem owed_le (l : Ledger Γ) (id b) : owed l id b ≤ 2 * Γ.ρ.K + 1 := by
  unfold owed; cases l.pools id
  · exact le_rfl
  · dsimp only [Option.elim]; generalize Held.stage _ b = s; cases s <;> simp only [ahead] <;> omega
theorem noted_update (h : Noted J l) (hp : (id, p.blocks) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.blocks) :
    Noted J { l with pools := update l.pools id (some p) } := fun id' p' e => by
  by_cases c : id' = id
  · subst c; dsimp only at e; rw [update_self] at e; exact Option.some.inj e ▸ hp
  · dsimp only at e; rw [update_of_ne c] at e; exact h _ _ e
theorem owed_update (h : ∀ b, ahead (p.stage b) ≤ owed l id b) (id' b) :
    owed { l with pools := update l.pools id (some p) } id' b ≤ owed l id' b := by
  by_cases c : id' = id
  · subst c; simpa [owed] using h b
  · simp [owed, update_of_ne c]
theorem Owing.keep (h : Owing J e l m) (hp : (id, p.blocks) ∈ J ∧ ∀ b, p.stage b ≠ .fresh → b < p.blocks)
    (t : ∀ b, ahead (p.stage b) ≤ owed l id b) : Owing J e { l with pools := update l.pools id (some p) } m :=
  ⟨noted_update h.1 hp, le_trans (Nat.add_le_add_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => owed_update t ..) e) h.2⟩
/-- A block that moves on frees its calls. -/
theorem Owing.staged (h : Owing J e l m) (hp : l.pools id = some p) {b} (hb : b < p.blocks) {s : Stage Γ} {d : ℕ}
    (a : ahead s + d ≤ ahead (p.stage b)) : d ≤ m ∧ Owing J e (l.staged id p b s) (m - d) := by
  have u := owed_update (l := l) (id := id) (p := { p with stage := update p.stage b s }) fun b' => by
    by_cases c : b' = b
    · subst c; simp only [owed, hp, update_self, Option.elim]; omega
    · simp [owed, hp, update_of_ne c]
  have : owes J (l.staged id p b s) + d ≤ owes J l :=
    sum_drop (fun _ _ => sum_le_sum fun _ _ => u ..) (h.1 id p hp).1 (sum_drop (fun _ _ => u ..) (mem_range.2 hb)
      (by simpa [owed, hp, Ledger.staged] using a))
  refine ⟨by have := h.2; omega, noted_update h.1 ⟨(h.1 id p hp).1, fun b' c => ?_⟩, by have := h.2; omega⟩
  by_cases c' : b' = b
  · exact c' ▸ hb
  · exact (h.1 id p hp).2 b' (by simpa [update_of_ne c'] using c)
theorem pays_control (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (ok : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J)
    (h : Owing J e l m) : Pays (veiled Γ.ρ 0 1).at (control k i run x l) m fun r => Owing J e r.2 := by
  have st {id p b s s'} (hp : l.pools id = some p) (hs : p.stage b = s) (f : s ≠ .fresh) (d : ℕ) (a : ahead s' + d ≤ ahead s) :=
    h.staged hp ((h.1 id p hp).2 b (hs ▸ f)) (s := s') (d := d) (hs ▸ a)
  rcases x with x | x
  · cases x <;> simp only [control] <;> first | exact Pays.pure h | (split_ifs <;> exact Pays.pure h)
  cases x <;> simp only [control]
  · refine Pays.ite (fun a => Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.ite (fun _ => Pays.pure (Owing.more ?_ b))
      fun _ => Pays.pure (h.more b)) fun _ => Pays.pure h
    exact h.keep ⟨ok _ _ _ rfl, fun _ c => absurd rfl c⟩ fun _ => by simp [owed, a.1, ahead]
  · split
    · rename_i p hp
      refine Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.pure (Owing.more ?_ b)
      split_ifs
      · exact h.keep (h.1 _ p hp) fun _ => by simp [owed, hp]
      · exact h
    · exact Pays.pure h
  · split
    · rename_i p hp
      exact Pays.ite (fun a => Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.pure (Owing.more
        (h.staged hp a.2.1 (d := 0) (by rw [a.2.2]; exact le_rfl)).2 b)) fun _ => Pays.pure h
    · exact Pays.pure h
  · split
    · rename_i p M hp _
      refine Pays.ite (fun a => Pays.free_bind (Costs.digest (a := 0) (fun _ => costs_op le_rfl) ..) fun _ _ b =>
        Pays.free_bind (costs_op le_rfl) fun ct _ b' => ?_) fun _ => Pays.pure h
      have f (v) := st (s' := .bound v ct) hp a (by simp) Γ.ρ.K (by simp only [ahead]; omega)
      exact Pays.cost_bind (a := Γ.ρ.K) (costs_op (Nat.mul_one _).le) (b := m - Γ.ρ.K) (by have := (f ⟨[], 0, 0⟩).1; omega)
        fun _ _ b'' => Pays.pure ((f _).2.more b'')
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ v ct a
        refine Pays.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ _ b => Pays.ite (fun _ =>
          Pays.free_bind (Costs.digest (a := 0) (fun _ => costs_op le_rfl) ..) fun _ _ b' => ?_) fun _ => Pays.pure (h.more b)
        have f (u v) := st (s' := .scored ct u v) hp a (by simp) Γ.ρ.K (by simp only [ahead]; omega)
        exact Pays.cost_bind (b := m - Γ.ρ.K) (costs_scores ..) (by have := (f (fun _ => none) 0).1; simp only [veiled]; omega)
          fun _ _ b'' => Pays.pure ((f _ _).2.more b'')
      · exact Pays.pure h
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ ct picks o a
        have u := (st (s' := .used) hp a (by simp) 0 (by simp [ahead])).2
        split
        · exact Pays.ite (fun _ => Pays.free_bind (costs_op le_rfl) fun _ _ b => Pays.ite (fun _ => Pays.pure (Owing.more
            (st hp a (by simp) 0 (by simp [ahead])).2 b)) fun _ => Pays.pure (u.more b)) fun _ => Pays.pure u
        · exact Pays.pure u
      · exact Pays.pure h
    · exact Pays.pure h
  · split
    · split
      · rename_i p hp _ ct n c os a
        have u := st (s' := .used) hp a (by simp) 1 (by simp [ahead])
        exact Pays.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ _ b => Pays.ite (fun _ => Pays.cost_bind
          (a := 1) (costs_op le_rfl) (by have := u.1; omega) fun _ _ b' => Pays.pure (u.2.more b'))
          fun _ => Pays.pure (u.2.more (by omega))
      · exact Pays.pure h
    · exact Pays.pure h

variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
/-- The budget covers the blocks of joined pools and of the pools that the cap still admits, for each hidden party. -/
def StageBudget (Qa : ℕ) (g : Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ) (m : ℕ) : Prop :=
  ∑ p ∈ joins g.1, p.2 * Γ.ρ.K ≤ Qa ∧ (∀ i, Noted (joins g.1) (g.2.1 i)) ∧
    ∑ i ∈ U.1ᶜ, (owes (joins g.1) (g.2.1 i) + 3 * (Qa - ∑ p ∈ joins g.1, p.2 * Γ.ρ.K)) ≤ m
theorem pays_stages (hK : 1 ≤ Γ.ρ.K) (Qa Qs k o K x g m) (h : StageBudget U Qa g m) :
    Pays (coreWeight U Z 0 0 1) (simulating U Z j Qa Qs k o K x g) m fun r => StageBudget U Qa r.2 := by
  have free {α : Type} {q : OnCore U Z α} (hq : Costs (coreWeight U Z 0 0 1) q 0) :
      Pays (coreWeight U Z 0 0 1) q m fun _ => StageBudget U Qa g :=
    (Pays.of_costs (b := m) hq (by omega)).imp fun _ _ a => ⟨h.1, h.2.1, h.2.2.trans a⟩
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine Pays.map (free ?_); exact Costs.call le_rfl
  · exact Pays.map (free (costs_simOra ..))
  · refine Pays.ite (fun a => Pays.map ?_) fun _ => Pays.pure h
    have cap := joinsAfter_cap a.2.1 h.1
    have sub := joins_le_after g.1 x
    have hi : i ∈ U.1ᶜ := mem_compl.2 a.1
    have nt (l) : Noted (joinsAfter g.1 x) (g.2.1 l) := fun id p hp => ⟨sub (h.2.1 l id p hp).1, (h.2.1 l id p hp).2⟩
    have f : ∑ l ∈ U.1ᶜ, (owes (joinsAfter g.1 x) (g.2.1 l) + 3 * (Qa - ∑ p ∈ joinsAfter g.1 x, p.2 * Γ.ρ.K)) ≤ m :=
      le_trans (sum_le_sum fun l _ => sum_room (fun y => (sum_le_card_nsmul _ _ _ fun b _ => owed_le ..).trans (by
        simp only [card_range, smul_eq_mul]; nlinarith)) sub cap) h.2.2
    rw [← add_sum_erase _ _ hi, add_assoc] at f
    refine (Pays.serve_costs (costs_pretend U Z j 0 1 o K i) (pays_control k i run x (fun id S B e => ?_) ⟨nt i, f⟩) le_rfl _).imp ?_
    · rw [e]; exact mem_insert_self ..
    · rintro r m' ⟨m'', b, r1, r2⟩
      unfold StageBudget; dsimp only; rw [joins_after_step]
      refine ⟨cap, fun l => ?_, ?_⟩
      · by_cases c : l = i
        · rw [c, update_self]; exact r1
        · rw [update_of_ne c]; exact nt l
      · rw [← add_sum_erase _ _ hi, add_assoc, update_self, sum_congr (s₁ := U.1ᶜ.erase i) rfl fun l hl => by
          rw [update_of_ne (ne_of_mem_erase hl)]]
        exact r2.trans b
  · exact Pays.pure h
  · exact Pays.ite (fun _ => Pays.map (free (costs_simCheck ..))) fun _ => Pays.pure h
/-- One call asks for the key, and each hidden party causes at most three calls for each attempt. -/
theorem costs_stages (hK : 1 ≤ Γ.ρ.K) (Qa Qs) (B : Adversary (scheme Γ) (Forgery (types Γ))) (o) :
    Costs (coreWeight U Z 0 0 1) (simulate U Z j Qa Qs B o) (1 + #U.1ᶜ * (3 * Qa)) :=
  Costs.bind (Costs.call le_rfl) fun _ => Costs.sample_bind fun _ => Costs.bind_free (Pays.costs (Pays.serve (I := StageBudget U Qa)
    (fun x g m _ => pays_stages U Z j hK Qa Qs _ o _ x g m) (Runs.all _) (by
      unfold StageBudget; dsimp only; rw [joins_first]; exact ⟨by simp, fun _ _ _ e => by simp at e, by simp [owes]⟩)))
    fun _ => Costs.pure
theorem calling : Calling := fun Γ n C U j₀ A fit sub hA j o => by
  obtain ⟨hK, -, hm⟩ := row_hidden fit.row
  have hT (t) : Γ.ρ.T - 1 < (Γ.row t).T' := (row_hidden (fit.sized t)).2.1
  refine ⟨calling_hash Γ n C U j₀ A fit sub hA j o, Costs.calls (Costs.of_le (fun x => ?_)
    (((costs_tosses n.Z j hT n.Qa n.Qs _ o).add (costs_stages U n.Z j hK n.Qa n.Qs _ o)).mono ?_))⟩
  · rcases x with x | x | ⟨a, x⟩
    · exact le_rfl
    · exact le_rfl
    · cases x <;> exact le_rfl
  · have e : #U.1ᶜ ≤ 9 := by rw [card_compl, U.2, Fintype.card_fin]; exact hm
    have := Nat.mul_le_mul_right (3 * n.Qa) e
    unfold Numbers.moves; omega

end Glaze.Game.Sess
