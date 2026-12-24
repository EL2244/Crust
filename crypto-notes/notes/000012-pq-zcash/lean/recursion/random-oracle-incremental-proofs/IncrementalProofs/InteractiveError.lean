import IncrementalProofs.CompletenessSoundness
/-! Interactive error of a tight protocol, a verifier that reads the tile lists only, record counts, an instance. -/
open Classical MeasureTheory
set_option linter.deprecated false
namespace IncrementalProofs
namespace Frag
variable {α : Type}
/-- deterministic provers -/
def Strat : Frag α → Type
  | ret _ => Unit
  | rej => Unit
  | msg M k => Σ m : M, Strat (k m)
  | @coin _ C _ _ k => ∀ c : C, Strat (k c)
/-- probability over V's coins that the transcript lies in E -/
noncomputable def pr : (f : Frag α) → Strat f → (Tr f → Prop) → ℝ
  | ret _, _, E => if E () then 1 else 0
  | rej, _, E => if E () then 1 else 0
  | msg _ k, ⟨m, s⟩, E => pr (k m) s (fun τ => E ⟨m, τ⟩)
  | @coin _ C i _ k, s, E => (@Finset.sum _ _ _ (@Finset.univ C i) fun c =>
      pr (k c) (s c) (fun τ => E ⟨c, τ⟩)) / @Fintype.card C i
def Coins : Frag α → ℕ → Prop
  | ret _, _ => True
  | rej, _ => True
  | msg _ k, κ => ∀ m, Coins (k m) κ
  | @coin _ _ _ _ _, 0 => False
  | @coin _ _ _ _ k, κ+1 => ∀ c, Coins (k c) κ
theorem avg_le {C : Type} [Fintype C] [Nonempty C] {g : C → ℝ} {b ε : ℝ} (B : C → Prop)
    (hB : dens B ≤ ε) (h : ∀ c, g c ≤ (if B c then 1 else 0) + b) :
    (∑ c, g c) / Fintype.card C ≤ ε + b := by
  have hC : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [dens_eq_sum, div_le_iff₀ hC] at hB
  rw [div_le_iff₀ hC]
  refine (Finset.sum_le_sum fun c _ => h c).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith
theorem pr_le_one : ∀ (f : Frag α) s E, pr f s E ≤ 1
  | ret _, _, _ => by unfold pr; split <;> norm_num
  | rej, _, _ => by unfold pr; split <;> norm_num
  | msg _ k, ⟨m, s⟩, _ => pr_le_one (k m) s _
  | @coin _ _ _ _ k, s, E => by
      have := avg_le (g := fun c => pr (k c) (s c) fun τ => E ⟨c, τ⟩) (ε := 0) (b := 1)
        (fun _ => False) (dens_false fun _ => id).le (fun c => by simpa using pr_le_one (k c) (s c) _)
      rwa [zero_add] at this
variable {ε : ℝ} {P Q : α → Prop}
theorem pr_dm (hε : 0 ≤ ε) : ∀ (f : Frag α) s (E : Tr f → Prop) (κ : ℕ), Coins f κ → Dm ε Q f →
    (∀ τ, E τ → ∃ a, res f τ = some a ∧ ¬ Q a) → pr f s E ≤ κ * ε
  | ret _, _, E, κ, _, h, hE => by
      rw [pr, if_neg]; positivity
      intro e; obtain ⟨a, h1, h2⟩ := hE _ e; cases h1; exact h2 h
  | rej, _, E, κ, _, _, hE => by
      rw [pr, if_neg]; positivity
      intro e; obtain ⟨a, h1, _⟩ := hE _ e; cases h1
  | msg _ k, ⟨m, s⟩, _, κ, hc, h, hE => pr_dm hε (k m) s _ κ (hc m) (h m) fun τ e => hE ⟨m, τ⟩ e
  | @coin _ _ _ _ _, _, _, 0, hc, _, _ => hc.elim
  | @coin _ _ _ _ k, s, E, κ+1, hc, h, hE => by
      refine (avg_le (b := κ * ε) _ h fun c => ?_).trans (le_of_eq (by push_cast; ring))
      split
      · exact (pr_le_one _ _ _).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hd
        rw [zero_add]; exact pr_dm hε (k c) _ _ κ (hc c) (not_not.1 hd) fun τ e => hE ⟨c, τ⟩ e
theorem pr_ok (hε : 0 ≤ ε) : ∀ (f : Frag α) s (E : Tr f → Prop) (κ : ℕ), Coins f κ → Ok ε P Q f →
    (∀ τ, E τ → ¬ Pres ε P Q f τ ∧ ∃ a, res f τ = some a ∧ ¬ Q a) → pr f s E ≤ κ * ε
  | ret _, _, E, κ, _, _, hE => by
      rw [pr, if_neg]; positivity
      intro e; exact (hE _ e).1 trivial
  | rej, _, _, _, _, h, _ => h.elim
  | msg _ k, ⟨m, s⟩, _, κ, hc, ⟨m0, h, h'⟩, hE => by
      by_cases e : m = m0
      · subst e
        exact pr_ok hε (k m) s _ κ (hc m) h fun τ e =>
          ⟨fun x => (hE ⟨m, τ⟩ e).1 ⟨h, x⟩, (hE ⟨m, τ⟩ e).2⟩
      · exact pr_dm hε (k m) s _ κ (hc m) (h' m e) fun τ e => (hE ⟨m, τ⟩ e).2
  | @coin _ _ _ _ _, _, _, 0, hc, _, _ => hc.elim
  | @coin _ _ _ _ k, s, E, κ+1, hc, h, hE => by
      refine (avg_le (ε := ε) (b := κ * ε) (fun _ => False)
        ((dens_false fun _ => id).trans_le hε) fun c => ?_).trans (le_of_eq (by push_cast; ring))
      simpa using pr_ok hε (k c) (s c) _ κ (hc c) (h c) fun τ e => hE ⟨c, τ⟩ e
/-- sound and unambiguous, total error (number of coins) x ε, for ANY prover -/
theorem tight_interactive (hε : 0 ≤ ε) {f : Frag Unit} {G : Prop} (h : f.TightAt ε G fun _ => True)
    {κ : ℕ} (hc : Coins f κ) (s : Strat f) :
    pr f s (fun τ => res f τ = some () ∧ (¬ G ∨ ¬ Pres ε (fun _ => True) (fun _ => ¬ True) f τ))
      ≤ κ * ε := by
  by_cases hG : G
  · exact pr_ok hε f s _ κ hc (h.1 hG) fun τ e => ⟨e.2.resolve_left (· hG), (), e.1, by simp⟩
  · exact pr_dm hε f s _ κ hc (h.2 hG) fun τ e => ⟨(), e.1, by simp⟩
end Frag

namespace Sch
variable {Cf Z In Rec : Type} (S : Sch Cf Z In Rec)
/-- a verifier that reads the tile lists only -/
def VA (z0 z : Z) (t : ℕ) (tl : ℕ → List Rec) : Prop :=
  (∀ j, (tl j).length = S.hi t 0 j - S.lo t j) ∧
  (∀ J y r, Reads (fun l => S.top J (S.lastc (S.cfg z0 t tl (J+1)) l)) (tl J) y r →
    (S.job J).acc J y r) ∧ z = S.out (S.cfg z0 t tl 0)
/-- one U makes sum_(active j) om_j micro-steps -/
theorem mid_length (t : ℕ) :
    (S.mid t).length = ∑ j ∈ Finset.range (t+1), if S.act t j then S.om j else 0 := by
  simp only [mid, List.length_flatMap, List.length_replicate]; rfl
def jsize : Job.St Rec → ℕ
  | .inl st => (st.map List.length).sum
  | .inr _ => 1
end Sch

namespace Stk
variable {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ}
  (S : Stk Fi Cf Z Qy A D Ω ε) {l κ R : ℕ}
theorem tiled_complete (O φ z0 t) : ∃ σ, (S.sch O φ).Pi z0 t = .st σ ∧
    (S.sch O φ).VA z0 ((S.f φ)^[t] z0) t σ.tiles := by
  have h := (S.sch O φ).V_Pi z0 t
  rw [Sch.Pi_eq (S.hon O φ)] at h ⊢
  exact ⟨_, rfl, fun j => (h.1.1 j).1, fun J y r hr => h.1.2 J J y r (Or.inl ⟨rfl, hr⟩), h.2⟩
theorem tiled_sound [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
    [∀ y, DiscreteMeasurableSpace (Ω y)] (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ)
    (q : ℕ) (Adv : Alg D Ω (Fi × Z × Z × ℕ × (ℕ → List (Rec Cf A)))) (hA : Adv.Depth q) :
    (rom D Ω).real {O | ∃ φ z0 z t tl, Adv.run O = (φ, z0, z, t, tl) ∧ t < S.L ^ l ∧
      (S.sch O φ).VA z0 z t tl ∧ z ≠ (S.f φ)^[t] z0} ≤ (q + l * (2 * S.L * κ) : ℕ) * ε := by
  let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
  have hc : ∀ o : Fi × Z × Z × ℕ × (ℕ → List (Rec Cf A)), Cov (l * (2 * S.L * (0 + κ))) (fun O y =>
      ∃ J < l, (o.2.2.2.2 J).length ≤ 2 * S.L ∧ ∃ x r, Reads (fun rs => ((S.sch O0 o.1).lastc
        ((S.sch O0 o.1).cfg o.2.1 o.2.2.2.1 o.2.2.2.2 (J+1)) rs, S.emp)) (o.2.2.2.2 J) x r ∧
        S.Pt o.1 J J x r O y) := fun o => Cov.ex l fun J hJ => Cov.cond fun h =>
      Cov.reads h (fun _ => ⟨.ret _, trivial, fun _ => rfl⟩) (pt_cov hκ le_rfl hJ)
  obtain ⟨B, hB, hB'⟩ := Cov.dep ⟨Adv, hA, fun _ => rfl⟩ hc
  rw [zero_add] at hB
  refine (measureReal_mono ?_).trans (hit_rom h0 S.fs.BadPt (S.fs.badPt_le h0) B _ hB)
  rintro O ⟨φ, z0, z, t, tl, e, ht, ⟨v1, v2, v3⟩, hn⟩
  by_contra hno
  apply hn
  have := Sch.tiles_diff (z0 := z0) (S.hon O φ) v1 fun J c r hr => by
    by_contra hne
    obtain ⟨j, rfl, τ, g5, g6⟩ := S.break_of h1 (S.wf_emp φ J) (v2 _ _ _ hr) hne
    obtain ⟨y, g7, g8⟩ := S.fs.break_hit g5
    refine hno ⟨y, hB' O y ?_, g8⟩
    simp only [e]
    have h2 := v1 (j+1)
    refine ⟨j+1, ?_, h2 ▸ (S.sch O φ).count_le t 0 _, _, r, ?_, j, rfl, τ, g5.1, g6, g7⟩
    · obtain ⟨n, hn, _⟩ := hr
      by_contra hc
      have : t < (S.sch O φ).L ^ (j+1) :=
        ht.trans_le (Nat.pow_le_pow_right (by have := S.hL; omega) (not_lt.1 hc))
      rw [Sch.hi, if_neg (by omega), Nat.div_eq_of_lt this] at h2
      omega
    · rw [Sch.cfg, above_O O O0] at hr; exact hr
  rw [v3, Sch.cfg_of (S.hon O φ) z0 t 0 _ _ (fun k _ => congrFun this k), Sch.out_ct]
  simp [Sch.hi]; rfl

/-- a micro-state of the right shape, t < L^l, l > 0, has nothing at levels ≥ l and at most
2Ll + l^2 L(R+1) records -/
theorem records_le (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) {O φ t i σ} (hl : 0 < l)
    (ht : t < S.L ^ l) (hs : (S.sch O φ).Shape t i σ) :
    (∀ J, l ≤ J → σ.tiles J = [] ∧ σ.jobs J = .inl []) ∧
    ∑ J ∈ Finset.range l, ((σ.tiles J).length + Sch.jsize (σ.jobs J))
      ≤ 2 * S.L * l + l ^ 2 * S.L * (R+1) := by
  have hL := S.hL
  constructor
  · intro J hJ
    have : t < (S.sch O φ).L ^ J := ht.trans_le (Nat.pow_le_pow_right (by omega) hJ)
    have h2 := (hs J).1
    rw [Sch.hi, if_neg (by omega), Nat.div_eq_of_lt this] at h2
    exact ⟨by simpa using h2, (hs J).2.2 fun h => absurd h.2 (not_le.2 this)⟩
  · refine (Finset.sum_le_card_nsmul _ _ (2 * S.L + l * ((R+1) * S.L)) fun J hJ => ?_).trans
      (le_of_eq (by simp; ring))
    have hJ := Finset.mem_range.1 hJ
    refine add_le_add ((hs J).1 ▸ (S.sch O φ).count_le t i J) ?_
    by_cases ha : (S.sch O φ).act t J
    · have := (hs J).2.1 ha
      cases e : σ.jobs J with
      | inr r => exact Nat.mul_pos hl (Nat.mul_pos (by omega) (by omega))
      | inl st =>
        rw [e] at this
        have h3 := shape_len hR hJ J _ st le_rfl this.1 this.2
        have h4 : ∀ j N st, (S.job O φ J).Shape j N st → st.length = j := by
          intro j; induction j with
          | zero => intro _ _ h; cases h; rfl
          | succ j ih => rintro _ (_ | ⟨a, st⟩) h; exact h.elim; simp [ih _ _ h.2]
        have := List.sum_le_card_nsmul (st.map List.length) ((R+1) * S.L) (by simpa using h3)
        rw [List.length_map, h4 _ _ _ ‹_ ∧ _›.2] at this
        exact this.trans (Nat.mul_le_mul_right _ hJ.le)
    · rw [(hs J).2.2 ha]; simp [Sch.jsize]
end Stk

/-! non-vacuity: a counter, L = 2, one message and one coin a proof, ε = 1/2 -/
noncomputable def exP (X : Stm Unit ℕ Unit ℕ) : Prot ℕ Unit := .msg () fun m => .coin Bool fun b =>
  if (X.c' = X.c + 2 ^ (X.j+1) ∧ X.y = X.c' ∧ m = X.c') ∨ b then .acc else .rej
noncomputable instance (y : Σ X, (exP X).fr.Node) : Fintype ((exP y.1).fr.Coin y.2) := Frag.coinFin _ _
theorem exDm {p : Prop} [Decidable p] (h : ¬ p) : Frag.Dm (1/2) (fun _ => ¬ True)
    (Prot.fr (.coin Bool fun b => if p ∨ b then .acc else .rej : Prot ℕ Unit)) := by
  refine Frag.dm_coin_of_bad (· = true) ?_ (by simp [h, Prot.fr])
  simpa using dens_le_card (p := fun c : Bool => c = true) {true} (by simp)
noncomputable def exS : Stk Unit ℕ ℕ Unit ℕ (Σ X, (exP X).fr.Node)
    (fun y => (exP y.1).fr.Coin y.2) (1/2) where
  L := 2
  hL := le_rfl
  F _ := Nat.succ
  f _ := Nat.succ
  out _ := id
  ini _ := id
  out_F _ _ := rfl
  out_ini _ _ := rfl
  R _ _ := 1
  emp := ()
  wf _ _ _ _ := True
  ans _ _ j c _ := c + 2 ^ j
  split _ _ _ _ := ()
  comb _ _ _ ys := ys.getLastD 0
  wf_emp _ _ := trivial
  wf_split _ _ _ _ _ _ _ := trivial
  combAns _ _ j c _ _ := by simp [List.range_succ, Nat.succ_iterate]; ring
  prot := exP
  True_ X := X.c' = X.c + 2 ^ (X.j+1) ∧ X.y = X.c + 2 ^ (X.j+1)
  true_iff X _ := by simp [Nat.succ_iterate]
  tight X := ⟨fun h => ⟨X.c', fun b => by simp [h.1, h.2, Prot.fr],
      fun m hm => exDm (fun x => hm x.2.2)⟩,
    fun h m => exDm (fun x => h ⟨x.1, Eq.trans x.2.1 x.1⟩)⟩
  protFollows X _ h := ⟨trivial, fun b => by simp [h.1, h.2, Prot.fr], fun b => by
    simp [h.1, h.2, Prot.Follows]⟩
  enc := id
  inj := Function.injective_id
  dec _ _ := id
  unif _ _ _ := rfl
example (X) : (exS.prot X).CoinLe 1 := fun m b => by
  show Prot.CoinLe (ite _ _ _) 0
  split <;> trivial
#print axioms Frag.tight_interactive
#print axioms Stk.tiled_complete
#print axioms Stk.tiled_sound
#print axioms Stk.records_le
#print axioms exS
end IncrementalProofs
