import Glaze.Game.Quantum.Proof.Joined.FrugalSteps
/-! # The join with the engine: the argument and the coins under a step, and the step that joins a pool -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function Sessions.Paid
open Finset hiding image
open Sess (Costs Pays)
variable {Γ : Setting} {big Qa : ℕ}

/-- The oracles of the game with the dealer's seeds. -/
abbrev Every (Γ : Setting) := Prog ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₄ Γ.ρ) (Two (Hashes₃ Γ) Ora₄.Ans)
/-- How the calls of party `i` reach oracles and coins. -/
def reach (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) → Ideal Γ →
    Every Γ (Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) y × Ideal Γ)
  | .inl y, z => .ask (.inl y) fun v => .ret (v, z)
  | .inr x, z => sample (ideal₂ bad (some i) x.1 z)
variable {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening}
theorem pays_proving {α : Type} {p : Code₃ Γ α} {n} (h : Costs (fun _ => 1) p n) (z) :
    Pays (fun _ => 1) ((proving p).serve (reach bad i) z) n fun r _ => r.2 = z := by
  induction p generalizing n with
  | ret a => exact rfl
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- Each pool that the party keeps has at most `Qa` attempts. -/
def Small (Qa : ℕ) (k : B32 → ℕ) : Prop := ∀ id, k id * Γ.ρ.K ≤ Qa
theorem board_pays (hK : 8 ≤ Γ.ρ.K) (hQ : Qa ≤ 2 ^ 72) (y) (u : (Kept × Option Opening) × Ideal Γ) (hy : boardCost big y < big) (hu : Small (Γ := Γ) Qa u.1.1.1) :
    Pays (fun _ => 1) (stacked₂ (argue i os) (reach bad i) y u) (boardCost big y) fun r _ => r.2.1.1.1 = u.1.1.1 ∧ r.2.2 = u.2 := by
  rcases y with (y | y) | y
  · exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  cases y
  case take => exact absurd hy (lt_irrefl _)
  case commit => exact absurd hy (lt_irrefl _)
  case prove r c radius =>
    simp only [stacked₂, argue, serve_map]
    refine Pays.map (Pays.map ?_)
    cases u.1.1.2 r.1
    · exact ⟨rfl, rfl⟩
    · exact (pays_proving (costs_madeProve ..) _).imp fun _ _ e => ⟨rfl, e⟩
  case verify r c =>
    simp only [stacked₂, argue]
    refine Pays.map ?_
    cases os r.2.1
    · exact ⟨rfl, rfl⟩
    · simp only [Option.elim, serve_map]
      refine Pays.map ((pays_proving (costs_openingCheck _ _ (Nat.clog_le_of_le_pow ?_) _) _).imp fun _ _ e => ⟨rfl, e⟩)
      have := hu r.1
      have := Nat.mul_le_mul_left (u.1.1.1 r.1) hK
      omega
  all_goals exact ⟨rfl, rfl⟩

/-- The members that have taken their coins, and the attempts of the listed pools that members may still take. -/
def takers (z : Ideal Γ) (id : B32) : Finset (Party Γ.ρ) := (z.coins id).elim ∅ (·.taken)
def untaken (J : Finset (B32 × ℕ)) (z : Ideal Γ) : ℕ := ∑ p ∈ J, (Γ.ρ.N - #(takers z p.1)) * (p.2 * Γ.ρ.K)
/-- A party takes its coins, or nothing changes. -/
theorem take_cases {J : Finset (B32 × ℕ)} {id S B} (hJ : (id, B) ∈ J) (z : Ideal Γ) : ∀ r ∈ (ideal₂ bad (some i) (.take id S B) z).support,
    r = (none, z) ∨ r.1 ≠ none ∧ untaken J r.2 + B * Γ.ρ.K ≤ untaken J z := by
  intro r hr
  simp only [ideal₂] at hr
  split at hr
  · rename_i j p e hp
    cases e
    split_ifs at hr with c
    · obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      have t (id') : takers { z with coins := update z.coins id (some { p with taken := insert i p.taken, shares := some u }) } id' =
          if id' = id then insert i (takers z id') else takers z id' := by
        split_ifs with e
        · subst e; simp [takers, hp]
        · simp [takers, update_of_ne e]
      refine .inr ⟨nofun, Sess.sum_drop (fun x _ => Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ?_ _)) hJ ?_⟩
      · rw [t]; split_ifs; exacts [card_le_card (subset_insert ..), le_rfl]
      · have n : i ∉ takers z id := by simpa [takers, hp] using c.2.2.2
        have l : #(insert i (takers z id)) ≤ Γ.ρ.N := (card_le_univ _).trans_eq (Fintype.card_fin _)
        rw [t, if_pos rfl]
        rw [card_insert_of_notMem n] at l ⊢
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by dsimp only; omega)
    · exact .inl ((PMF.mem_support_pure_iff _ _).1 hr)
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 hr)
/-- The budget covers the attempts that may be taken, the pools before their fifth step, and `e`. -/
def Covered (Qa : ℕ) (J : Finset (B32 × ℕ)) (e : ℕ) (s : Rounds Γ) (u : (Kept × Option Opening) × Ideal Γ) (m : ℕ) : Prop :=
  Small (Γ := Γ) Qa u.1.1.1 ∧ 4096 * untaken J u.2 + pending s + e ≤ m
theorem pays_pads {α : Type} {p : Calls₂ Γ α} {n} (hK : 8 ≤ Γ.ρ.K) (hQ : Qa ≤ 2 ^ 72) (h : ∀ big, Costs (boardCost big) p n) {u : (Kept × Option Opening) × Ideal Γ}
    (hu : Small (Γ := Γ) Qa u.1.1.1) {e m} (le : n + e ≤ m) :
    Pays (fun _ => 1) (p.serve (stacked₂ (argue i os) (reach bad i)) u) m fun r m => e ≤ m ∧ r.2.1.1.1 = u.1.1.1 ∧ r.2.2 = u.2 :=
  (pays_light (I := fun v => v.1.1.1 = u.1.1.1 ∧ v.2 = u.2) (n₀ := n) (fun x s l j => (board_pays hK hQ x s (Nat.lt_succ_of_le l) (j.1 ▸ hu)).imp
    fun _ _ k => ⟨k.1.trans j.1, k.2.trans j.2⟩) (Pays.of_costs (b := 0) (h (n + 1)) le_rfl) le_rfl ⟨rfl, rfl⟩ le).imp
    fun _ _ ⟨⟨_, _, l⟩, j⟩ => ⟨by omega, j⟩
theorem join_pays (hK : 8 ≤ Γ.ρ.K) (hN : Γ.ρ.N ≤ 20) (hQ : Qa ≤ 2 ^ 72) (D : Draws Γ.ρ Γ.R) {J : Finset (B32 × ℕ)} {id S B} (hJ : (id, B) ∈ J)
    (hB : B * Γ.ρ.K ≤ Qa) (k pair sent v) {s u e m} (h : Covered Qa J (e + 2) s u m) :
    Pays (fun _ => 1) (((D.operate k i (.join id S B) v).serve (adapt i pair sent) s).serve (stacked₂ (argue i os) (reach bad i)) u) m
      fun r => Covered Qa J e r.1.2 r.2 := by
  obtain ⟨v, t⟩ := v
  simp only [Draws.operate, ask, serve_seq, serve_call, adapt, ask₂]
  refine Pays.bind (P := fun r m => (r.1 = (false, s) ∧ r.2 = u ∧ Covered Qa J (e + 2) s u m) ∨ (∃ p, r.1 = (true, update s id (some p)) ∧ p.size = B * Γ.ρ.K) ∧
    Small (Γ := Γ) Qa r.2.1.1.1 ∧ r.2.1.1.1 id = B ∧ 4096 * untaken J r.2.2 + 4001 * (B * Γ.ρ.K) + pending s + e + 2 ≤ m) ?_ ?_
  · refine Pays.bind (P := fun r m' => m' = m ∧ (r = (none, u) ∨ r.1 ≠ none ∧ r.2.1.1.1 = update u.1.1.1 id B ∧ untaken J r.2.2 + B * Γ.ρ.K ≤ untaken J u.2)) ?_ ?_
    · intro r hr
      refine ⟨rfl, (take_cases hJ _ r hr).imp ?_ fun c => ⟨c.1, ?_, c.2⟩⟩
      · rintro rfl; simp
      · exact if_neg c.1
    · rintro ⟨_ | x, w⟩ _ ⟨rfl, c | c⟩
      · cases c; exact .inl ⟨rfl, rfl, h⟩
      · exact absurd rfl c.1
      · cases c
      have sm : Small (Γ := Γ) Qa w.1.1.1 := fun id' => by
        rw [show w.1.1.1 = _ from c.2.1, update_apply]; split_ifs; exacts [hB, h.1 id']
      simp only [serve_seq]
      refine Pays.bind (pays_pads (n := B * Γ.ρ.K * (Γ.ρ.N * 1)) (e := 4096 * untaken J w.2 + 4001 * (B * Γ.ρ.K) + pending s + e + 2) hK hQ
        (fun _ => by exact Costs.each fun _ => Costs.forMembers fun _ => costs_ora₂ _) sm ?_) fun r m' l => ?_
      · have := h.2; have := c.2.2; have := Nat.mul_le_mul_left (B * Γ.ρ.K) hN
        rw [Nat.mul_one]; dsimp only at *; omega
      · refine Or.inr ⟨⟨_, rfl, rfl⟩, l.2.1 ▸ sm, ?_, l.2.2 ▸ l.1⟩
        dsimp only
        rw [l.2.1, show w.1.1.1 = _ from c.2.1, update_self]
  · rintro ⟨r, w⟩ m' (⟨rfl, rfl, c⟩ | ⟨⟨p, rfl, hp⟩, sm, hb, le⟩)
    · exact ⟨c.1, le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) c.2⟩
    simp only [if_true, serve_seq, serve_sample, bind_map_left]
    have grown (p' : Round Γ) (e' : p'.size = B * Γ.ρ.K) {i₀ i₁ : DecidableEq B32} : pending (@update _ _ i₀ s id (some p')) ≤ pending s + B * Γ.ρ.K ∧
        pending (@update _ _ i₁ (@update _ _ i₀ s id (some p)) id (some p')) ≤ pending s + B * Γ.ρ.K := by
      have d : due (some p') ≤ B * Γ.ρ.K := by simp only [due, Option.elim]; split_ifs <;> omega
      have := @pending_update Γ i₀ s id (some p')
      obtain rfl := Subsingleton.elim i₁ i₀
      rw [update_idem]; omega
    dsimp only at sm hb le
    refine Pays.sample_bind fun d => ?_
    split_ifs
    · simp only [serve_seq, serve_call, adapt, Ask.pool, update_self, ask₂, serve_sample, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind]
      refine Pays.bind (P := fun r m => r.2.1.1.1 = w.1.1.1 ∧ r.2.2 = w.2 ∧ 4096 * untaken J w.2 + B * Γ.ρ.K + pending s + e + 2 ≤ m) ?_ ?_
      · simp only [stacked₂, argue, serve_map]
        refine Pays.map (Pays.map ?_)
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 4000 * (B * Γ.ρ.K) ≤ m' by omega)
        refine (pays_add (pays_proving ((costs_commitPool hK id i _ _).mono (by rw [hb])) _) x).imp ?_
        rintro r _ ⟨y, j, rfl⟩
        exact ⟨rfl, j, by omega⟩
      · rintro r m₂ ⟨a, b, l⟩
        refine Pays.sample_bind fun _ => Pays.sample_bind fun _ => ⟨by show 1 ≤ m₂; omega, fun _ => ⟨by show 1 ≤ m₂ - 1; omega, fun _ => ⟨a ▸ sm, ?_⟩⟩⟩
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (grown _ (by exact hp)).2 _) _) ?_
        dsimp only
        rw [b]; omega
    · exact ⟨sm, le_trans (Nat.add_le_add_right (Nat.add_le_add_left (grown _ hp (i₁ := inferInstance)).1 _) _) (by dsimp only; omega)⟩
theorem Covered.more {J : Finset (B32 × ℕ)} {e e' m m'} {s : Rounds Γ} {u} (h : Covered Qa J e s u m) (l : e' + m ≤ e + m') : Covered Qa J e' s u m' :=
  ⟨h.1, by have := h.2; omega⟩
/-- Each step pays from its weight `b` and keeps the budget. -/
theorem served_pays (row : Γ.ρ ∈ rows) (hQ : Qa ≤ 2 ^ 72) (D : Draws Γ.ρ Γ.R) {J : Finset (B32 × ℕ)} (run x)
    (hx : ∀ id S B, x = .inr (.pool1 id S B) → (id, B) ∈ J ∧ B * Γ.ρ.K ≤ Qa) {s : State₂ Γ} (t) {u e m b} (hb : 2 ^ 22 ≤ b) (h : Covered Qa J e s.2 u m) :
    Pays (fun _ => 1) ((D.step₂ i run x s t).serve (stacked₂ (argue i os) (reach bad i)) u) (b + m) fun r => Covered Qa J e r.1.1.2.2 r.2 := by
  obtain ⟨hK, hN⟩ := Sess.row_sizes row
  have K8 : 8 ≤ Γ.ρ.K := (by decide : ∀ ρ ∈ rows, 8 ≤ ρ.K) _ row
  by_cases c : ∃ id S B, x = .inr (.pool1 id S B)
  · obtain ⟨id, S, B, rfl⟩ := c
    simp only [Draws.step₂, outer, serve_map, serve_call, Draws.inner, control]
    refine Pays.map (Pays.map ?_)
    split_ifs
    · simp only [op, serve_seq, serve_call]
      refine (join_pays K8 hN hQ D (hx _ _ _ rfl).1 (hx _ _ _ rfl).2 _ _ _ _ (h.more (e' := e + 2) (by omega))).bind fun r m' l => ?_
      split_ifs <;> exact l
    · exact h.more (by omega)
  · obtain ⟨n, hn⟩ : ∃ n, n = 3 * 2 ^ 20 + 51 + pending s.2 := ⟨_, rfl⟩
    refine (pays_light (I := fun v => v.1.1.1 = u.1.1.1 ∧ v.2 = u.2) (n₀ := n) (e := 4096 * untaken J u.2 + e)
      (fun x s l j => (board_pays K8 hQ x s (Nat.lt_succ_of_le l) (j.1 ▸ h.1)).imp fun _ _ k => ⟨k.1.trans j.1, k.2.trans j.2⟩)
      (step_pays hK hN (big := n + 1) (by omega) D i run x (fun id S B e => c ⟨id, S, B, e⟩) s t hn.ge) le_rfl ⟨rfl, rfl⟩
      (by have := h.2; omega)).imp ?_
    rintro r m' ⟨⟨k, l, l'⟩, j⟩
    exact ⟨j.1 ▸ h.1, by rw [j.2]; omega⟩
end Glaze.Game.Quantum.Joining
