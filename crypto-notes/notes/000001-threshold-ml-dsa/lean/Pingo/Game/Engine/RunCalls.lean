import Pingo.Game.Engine.RunAt
/-! The calls of an honest run on the chain and under the label pool. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)} {L : Layout Γ}

section General
variable {Q α Z : Type} {R : Q → Type} {o : Q → Bool} {V : Z → Type}
theorem calls_each {n a : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls o (f i) a) : Law.Calls o (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [add_mul, one_mul, add_comm (n * a)]
    exact calls_bind (h 0) fun _ => calls_then (ih fun i => h i.succ) fun _ => only_pure _
/-- A value that a new marked point gets with chance at most `ε`, and no other point, shows up with chance at most `n ε`. -/
theorem rare_marked (ν : (z : Z) → PMF (V z)) {o : Z → Bool} {W : (z : Z) → V z → Prop} {ε : ℝ≥0∞}
    (hw : ∀ z, mean (ν z) (fun v => ind (W z v)) ≤ (o z).toNat * ε) {p : Prog Z V α} {n : ℕ} (hp : Law.Calls o p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind (∃ z v, r.2 z = some v ∧ W z v)) ≤ n * ε := by
  refine (mean_lawWith_le_calls (h := ro ν) (δ := ε) (Ψ := fun T => ind (∃ z v, T z = some v ∧ W z v)) (Inv := fun _ _ => True)
    (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) hp (Prog.Calls.none p 0).law trivial).trans_eq (by simp)
  rcases h : T x with _ | w
  · rw [ro_none ν h, mean_map]
    refine (mean_mono _ (g' := fun v => ind (∃ z u, T z = some u ∧ W z u) + ind (W x v)) fun v _ => ?_).trans ?_
    · refine (ind_mono fun ⟨z, u, e1, e2⟩ => ?_).trans (ind_or_le _ _)
      dsimp only at e1
      by_cases hz : z = x
      · subst hz; rw [update_self] at e1; cases e1; exact .inr e2
      · rw [update_of_ne hz] at e1; exact .inl ⟨z, u, e1, e2⟩
    · rw [mean_add, mean_const]; gcongr; exact hw x
  · rw [ro_some ν h, mean_pure]; exact le_self_add
theorem ro_holds {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V} (h : r ∈ (lawWith (ro ν) (call z) T).support) :
    r.2 z = some r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  rw [lawWith_call] at h
  obtain ⟨a, b⟩ := mem_ro ν h
  rw [a]
  refine ⟨update_self .., fun y v k => ?_⟩
  by_cases q : y = z
  · subst q; rw [update_self, b v k]
  · rw [update_of_ne q, k]
end General

/-- A mark on calls of oracles, as a mark on the calls of a signer's code, and a mark on messages as one on moves. -/
abbrev inCode (o : κ.Ora → Bool) : κ.Ora ⊕ Read κ → Bool := Sum.elim o fun _ => false
def inMoves (m : Command (types Γ) ⊕ Inbound κ → Bool) : Move (whole κ) → Bool
  | .step _ _ x => m x | .oracle _ => true | _ => false
variable {o : κ.Ora → Bool} {m : Command (types Γ) ⊕ Inbound κ → Bool}
theorem answer_calls (h : ∀ i n x (s : Signer κ), Law.Calls (inCode o) (s.step i n x) (m x).toNat) (x : Move (whole κ)) (c) :
    Law.Calls o ((model (whole κ)).answer x c) (inMoves m x).toNat := by
  cases x with
  | oracle z => exact calls_map (calls_one z) _
  | corrupt i => trivial
  | ideal w x => rw [Model.answer]; split_ifs <;> trivial
  | step i n x =>
    rw [Model.answer]
    split_ifs
    · refine calls_after (Within.sample _) fun _ =>
        calls_then (calls_serve (o := inCode o) (fun y z => ?_) (calls_map (h i n x _) _) _) fun _ => only_pure _
      rcases y with y | y
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · trivial
theorem round_calls (x : Place Γ → Command (types Γ) ⊕ Inbound κ) {a : ℕ} (h : ∀ j, (m (x j)).toNat ≤ a) :
    Law.Calls (inMoves m) (κ.round L x) (Γ.row.T * a) := calls_each fun j => ⟨h j, fun _ => trivial⟩
theorem rounds_calls {a : ℕ} (h : ∀ e, (m (.inr (.reply e))).toNat ≤ a) (n v) :
    Law.Calls (inMoves m) (κ.rounds L n v) (Γ.row.T * a * n) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih => rw [mul_add, mul_one, add_comm _ (_ * a)]; exact calls_bind (round_calls _ fun _ => h _) fun _ => ih _
theorem after_calls (h : ∀ i n x (s : Signer κ), Law.Calls (inCode o) (s.step i n x) (m x).toNat) {a b : ℕ} (h₁ : ∀ t, m (.inl t) = false)
    (h₂ : ∀ l, (m (.inr (.old (.coins l)))).toNat ≤ a) (h₃ : ∀ e, (m (.inr (.reply e))).toNat ≤ b) (h₄ : ∀ y, m (.inr (.verdict y)) = false)
    (y) : Law.Calls o (after C L y) (Γ.row.T * a + Γ.row.T * b * last (G := κ.own) (κ.lay L)) := by
  refine calls_serve (answer_calls h) (calls_mono (calls_bind (round_calls (a := 0) _ fun _ => by rw [h₁]; rfl) fun _ =>
    calls_bind (round_calls _ fun _ => h₂ _) fun _ => calls_bind (rounds_calls h₃ _ _) fun _ =>
      calls_then (round_calls (a := 0) _ fun _ => by rw [h₄]; rfl) fun _ => only_pure _) (by simp)) _

/-! ## The steps of a signer -/
theorem only_streams (j v) : Only (inCode o · = false) (streams (κ := κ) L j v) := by
  have pg (g : Dig) : Only (inCode o · = false) (gather (Sum.elim L.group fun l => {L.S j, L.S l}) fun A =>
      (call (R := Two κ.Ans Read.Ans) (.inr (.page A g)) : κ.Code _)) := only_map (only_every fun _ => ⟨rfl, fun _ => trivial⟩)
  exact only_bind (pg _) fun _ => only_bind (pg _) fun _ => only_bind (only_map (only_every fun _ => only_map
    (only_below fun _ => only_below fun _ => only_every fun _ => only_every fun _ => ⟨rfl, fun _ => trivial⟩))) fun _ => only_pure _
theorem only_sends (s : Signer κ) (n w j v) : Only (inCode o · = false) (s.sends n w L j v) := only_map (only_streams ..)
theorem step_calls (old : ∀ i n x out (s : Signer κ), Law.Calls (inCode o) (s.old i n x out) (m (x.map id .old)).toNat)
    (roots : m (.inr (.old .roots)) = false) (chain : ∀ z e, (o (.inr z)).toNat ≤ (m (.inr (.reply e))).toNat)
    (i n x) (s : Signer κ) : Law.Calls (inCode o) (s.step i n x) (m x).toNat := by
  have r (out k) : Law.Calls (inCode o) (s.old i n (.inr .roots) out) k :=
    calls_mono (old i n (.inr .roots) out s) ((congrArg Bool.toNat roots).le.trans (Nat.zero_le _))
  rcases x with t | x | e | y
  · exact old i n (.inl t) none s
  · cases x
    case coins l => exact calls_then (old i n (.inr (.coins l)) none s) fun a => only_elim (only_pure _) fun _ => only_sends ..
    all_goals exact old i n (.inr _) none s
  · rw [Signer.step]
    rcases s.running n with _ | ⟨L, j, _⟩
    · exact r ..
    · rw [Option.elim_some]
      dsimp only
      split_ifs
      · refine calls_bind (m := 0) ?_ fun a => ?_
        · rw [advance_eq]
          split_ifs
          · exact ⟨chain _ _, fun _ => trivial⟩
          · trivial
        · cases a
          exacts [r .., calls_only (only_sends ..) _]
      · exact r ..
  · rw [Signer.step]
    rcases s.running n with _ | ⟨L, j, _⟩
    · exact r ..
    · exact calls_after (only_streams ..) fun _ => r ..

/-- Marks for the chain and for replies. -/
def isChain : κ.Ora → Bool := Sum.isRight
def isReply : Command (types Γ) ⊕ Inbound κ → Bool | .inr (.reply _) => true | _ => false
theorem chain_calls (y) : Law.Calls isChain (after (κ := κ) C L y) (Γ.row.T * last (G := κ.own) (κ.lay L)) := by
  have := after_calls (C := C) (L := L) (o := isChain) (m := isReply) (a := 0) (b := 1) (step_calls (fun i n x out s =>
    calls_only (only_map ((Within.any _).via fun y _ => ?_)) _) rfl fun _ _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) y
  · simpa using this
  · rcases y with y | y
    · exact ⟨rfl, fun _ => trivial⟩
    · cases y <;> first | exact ⟨rfl, fun _ => trivial⟩ | trivial
/-- Marks for the label pool and for the message of step 2. -/
def isPool (z : κ.Ora) : Bool := decide (∃ x, z = .inl (poolAt x))
def isCoins : Command (types Γ) ⊕ Inbound κ → Bool | .inr (.old (.coins _)) => true | _ => false
theorem quiet_inward {pid out} {y : Ora Γ ⊕ Ask Γ} (h : Quiet pid y) : Only (inCode isPool · = false) (inward (κ := κ) out y) := by
  rcases y with y | y
  · exact ⟨decide_eq_false fun ⟨x, e⟩ => h x (Sum.inl.inj e), fun _ => trivial⟩
  · cases y <;> first | exact ⟨rfl, fun _ => trivial⟩ | trivial
theorem old_pool (i n x out) (s : Signer κ) : Law.Calls (inCode isPool) (s.old i n x out) (isCoins (κ := κ) (x.map id .old)).toNat := by
  refine calls_map ?_ _
  by_cases h : Special s.state i n x
  swap; · exact calls_only (((step_within h).via fun _ => quiet_inward).mono (fun _ => id) fun _ _ => trivial) _
  unfold Special at h
  split at h
  · rw [step_name h]; exact fun _ _ => trivial
  · obtain ⟨L, j, ν, h⟩ := h
    rw [step_coins h]
    split_ifs
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · trivial
  · obtain ⟨L, j, pid, h⟩ := h
    rw [step_roots h]
    cases out with
    | none => trivial
    | some r => exact calls_only (((rooting_within ..).via fun _ => quiet_inward).mono (fun _ => id) fun _ _ => trivial) _
  · exact h.elim
theorem pool_calls (y) : Law.Calls isPool (after (κ := κ) C L y) Γ.row.T := by
  simpa using after_calls (C := C) (L := L) (o := isPool) (m := isCoins) (a := 1) (b := 0) (step_calls old_pool rfl fun _ _ => by
    simp [isPool]) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) y
end Pingo.Game.Engine
