import Common.Channels.Quantum.Witness.NeedsWire
import Common.Channels.Quantum.Statement
import Common.Channels.Proof.Open
/-! # Controls: the terms on fingerprints and on openings are needed

Over the board the check on a secret bit passes with chance `1/2` at most (`BoardHolds`). On real messages a corrupt party
does better if a fingerprint has one value, or if an opening has one value. So no simulator meets the classical case of
the claim once either term is dropped. -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Classical Finset Function Common.Threshold Common.Channels.Witness Common.Prog Suite
open scoped ENNReal
variable {m k : ℕ} {O' σ : Type} {RO' : O' → Type} {ora : (x : Empty) → Prog O' RO' Unit} {src : (bitSuite m k).Source O' RO'}

/-! ## The two attacks -/
abbrev Moving (m k : ℕ) := Prog (Move (Real (secret at01) (bitSuite m k))) Move.Reply Unit
/-- One call of `G`. -/
def askG (j : ℕ) (r : Fin (m + 1)) (f : Fin (k + 1) × ZMod 2 → Moving m k) : Moving m k :=
  .ask (.ideal none (.inr (.G () j r))) fun y => f (y.getD (0, 0))
/-- The three steps of party 0: the start, the list of commitments, and the list of openings. -/
def begin (f : Fin (k + 1) × ZMod 2 → Moving m k) : Moving m k := .ask (.step 0 0 (.inl (.other ()))) fun y => f (comIn y)
def list (c₀ c₁ : Fin (k + 1) × ZMod 2) (f : Fin (m + 1) → Moving m k) : Moving m k :=
  .ask (.step 0 0 (.inr (false, .commitments at01 (fun j => if j = 0 then c₀ else c₁) fun _ => default))) fun y => f (rndIn y)
def close (r₀ r₁ : Fin (m + 1)) : Moving m k :=
  .ask (.step 0 0 (.inr (true, .openings at01 (fun j => if j = 0 then r₀ else r₁) fun _ => default))) fun _ => .ret ()
variable (m k) in
/-- Party 1 commits to 0, sees the honest opening, and opens with one of three pads to the bit that cancels it. -/
def twist : Adversary (Real (secret at01) (bitSuite (m + 2) k)) Unit := fun _ =>
  askG 1 0 fun g₀ => askG 1 1 fun g₁ => askG 1 2 fun _ => begin fun c₀ => list c₀ (0, 0) fun r₀ => askG 0 r₀ fun y₀ =>
  close r₀ (if g₀.2 = c₀.2 - y₀.2 then 0 else if g₁.2 = c₀.2 - y₀.2 then 1 else 2)
variable (m k) in
/-- Party 1 guesses the honest opening, reads the honest bit from its commitment, and commits to the bit that cancels it. -/
def peek : Adversary (Real (secret at01) (bitSuite m k)) Unit := fun _ =>
  begin fun c₀ => askG 0 0 fun y₀ => askG 1 0 fun y₁ => list c₀ (y₁.1, y₁.2 - (c₀.2 - y₀.2)) fun _ => close 0 0

/-! ## The claims -/
/-- **Binding is needed.** If a fingerprint has one value, the check passes on real messages with chance `3/4` at least. -/
def NeedsBinding : Prop := ∀ (m : ℕ) (E : Env Empty fun _ => Unit),
  3 / 4 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (twist m 0)
/-- **Hiding is needed.** If an opening has one value, the check passes on real messages with chance 1. -/
def NeedsHiding : Prop := ∀ (k : ℕ) (E : Env Empty fun _ => Unit),
  1 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (peek 0 k)
/-- The claim `Counted` for some simulator `S`, with the weight `x` on the term on fingerprints and `y` on the term on openings. -/
def Weighted (x y : ℝ) : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (A : Adversary (Real P Γ) α) (n q b : ℕ) (v₀ : Γ.View), (∀ w, Law.Calls quantumMove (A w) q) →
  (∀ w, (A w).Calls (· matches .step ..) n) → (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) →
  let E := Env.random ν; let D := openGame M C win A; let t : ℝ := q + gameCalls ρ n b
  ∃ S, (wired M).adv E C win.onWire A ≤ M.adv E C win.onBoard S + prfMany E Γ.F (toPrf D) +
    collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) +
    (n * ρ.N / Fintype.card Γ.Tag + x * (t * (t - 1) / 2 / Fintype.card Γ.Fp) + y * (t / Fintype.card Γ.Rnd))
/-- **Neither term can be dropped.** `Counted` gives the claim with both terms, and it is false without either one. -/
def BothNeeded : Prop := (Counted → Weighted 1 1) ∧ ¬ Weighted 0 1 ∧ ¬ Weighted 1 0

/-! ## The runs -/
abbrev Won (u : Unit × Config (Wire ora src)) : Prop := Passed at01 (plain u.2.log)
def plays (p : Moving m k) (g : Config (Wire ora src)) : Prog O' RO' (Unit × Config (Wire ora src)) :=
  (p.via (carry (τ := plainTypes) (ora := ora) (src := src))).serve (wired (τ := plainTypes) (solo at01)).answer g
theorem At.stays {g g' : Config (Wire ora src)} {c r L} (h : At g c r L) (l : g'.log = g.log) (s : g'.state = g.state)
    (t : Stays g.shared.2.1.G g'.shared.2.1.G) : At g' c r L :=
  ⟨l ▸ h.bad, s ▸ h.own, s ▸ h.got, s ▸ h.live, h.fits.imp fun _ e => ⟨t _ _ e.1, e.2⟩⟩
theorem plays_askG {j r f} {g : Config (Wire ora src)} (H : ∀ y (g' : Config (Wire ora src)), g'.shared.2.1.G ((), j, r) = some y →
    g'.log = g.log → g'.state = g.state → Stays g.shared.2.1.G g'.shared.2.1.G → Leaves Won (plays (f y) g')) :
    Leaves Won (plays (askG j r f) g) := by
  refine leaves_bind (p := (wired (solo at01)).answer (.ideal none (.inr (.G () j r))) g)
    (P := fun u => Leaves Won (plays (f (u.1.getD (0, 0))) u.2)) ?_ fun _ => id
  erw [Model.answer, if_pos (by simp)]
  exact leaves_bind (P := fun u => u.2.2.1.G ((), j, r) = some u.1 ∧ Stays g.shared.2.1.G u.2.2.1.G)
    (leaves_bind (P := fun u => u.2.1.G ((), j, r) = some u.1 ∧ Stays g.shared.2.1.G u.2.1.G)
      (leaves_bind (leaves_lookup g.shared.2.1.G ((), j, r)) fun _ => id) fun _ => id) fun u e => H u.1 _ e.1 rfl rfl e.2
/-- The state at the start, with the share `δ` and the table `T` of `G`. -/
def first (δ : ZMod 2) (T : GTab m k) : Config (Wire ora src) :=
  ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun i => (share (ρ := bitRounds) δ i, .init _), (), ⟨T, fun _ _ _ => default⟩, src.init⟩
theorem plays_begin {f δ T} (H : ∀ c r (g : Config (Wire ora src)), At g c r none → Stays T g.shared.2.1.G → Leaves Won (plays (f c) g)) :
    Leaves Won (plays (begin f) (first (ora := ora) (src := src) δ T)) :=
  leaves_bind (start (first δ T) (by funext j; simp [first, Log.Corrupt, isOne]) (by simp [first, Log.Started]) rfl)
    fun u ⟨c, r, e, h, s⟩ => by
      show Leaves Won (plays (f (comIn u.1)) u.2)
      rw [e]; exact H c r _ h s
theorem plays_list {g : Config (Wire ora src)} {c r c₁ f} (h : At g c r none) (H : ∀ g' : Config (Wire ora src),
    At g' c r (some fun j => if j = 0 then c else c₁) → g'.shared = g.shared → Leaves Won (plays (f r) g')) :
    Leaves Won (plays (list c c₁ f) g) :=
  leaves_bind (release h (fun j => if j = 0 then c else c₁) rfl) fun u ⟨e, h, s⟩ => by
    show Leaves Won (plays (f (rndIn u.1)) u.2)
    rw [e]; exact H _ h s
theorem plays_close {g : Config (Wire ora src)} {c r c₁ y₀ y₁ r₁} (h : At g c r (some fun j => if j = 0 then c else c₁))
    (h₀ : g.shared.2.1.G ((), 0, r) = some y₀) (h₁ : g.shared.2.1.G ((), 1, r₁) = some y₁) (f₁ : y₁.1 = c₁.1)
    (sum : (c.2 - y₀.2) + (c₁.2 - y₁.2) = 0) : Leaves Won (plays (close r r₁) g) :=
  leaves_bind (passes h rfl h₀ h₁ f₁ sum) fun _ => id
theorem peek_wins {src : (bitSuite 0 k).Source O' RO'} (δ w) : Leaves Won (plays (peek 0 k w) (first (ora := ora) (src := src) δ fun _ => none)) :=
  plays_begin fun c r g h _ => plays_askG fun y₀ g₀ e₀ l₀ s₀ t₀ => plays_askG fun y₁ g₁ e₁ l₁ s₁ t₁ =>
    plays_list ((h.stays l₀ s₀ t₀).stays l₁ s₁ t₁) fun g' h' s => by
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) ..
      exact plays_close h' (y₀ := y₀) (y₁ := y₁) (s ▸ t₁ _ _ e₀) (s ▸ e₁) rfl (by simp)
theorem twist_wins {src : (bitSuite (m + 2) 0).Source O' RO'} (δ) {T : GTab (m + 2) 0} {g₀ g₁ g₂} (e₀ : T ((), 1, 0) = some g₀)
    (e₁ : T ((), 1, 1) = some g₁) (e₂ : T ((), 1, 2) = some g₂) (ne : ¬ (g₀.2 = g₁.2 ∧ g₁.2 = g₂.2)) : Leaves Won (plays
    (begin fun c₀ => list c₀ (0, 0) fun r₀ => askG 0 r₀ fun y₀ => close r₀ (if g₀.2 = c₀.2 - y₀.2 then 0 else if g₁.2 = c₀.2 - y₀.2 then 1 else 2))
    (first (ora := ora) (src := src) δ T)) :=
  plays_begin fun c r g h t => plays_list h fun g' h' s => plays_askG fun y g'' e l s' t' => by
    have keep {x v} (e : T x = some v) : g''.shared.2.1.G x = some v := t' _ _ (s ▸ t _ _ e)
    have one (v : Fin (0 + 1)) : v = 0 := Subsingleton.elim (α := Fin 1) ..
    split_ifs with a b
    · exact plays_close (h'.stays l s' t') e (keep e₀) (one _) (by rw [a]; simp)
    · exact plays_close (h'.stays l s' t') e (keep e₁) (one _) (by rw [b]; simp)
    · have bits : ∀ x u v w : ZMod 2, ¬ (u = v ∧ v = w) → u ≠ x → v ≠ x → w = x := by decide
      exact plays_close (h'.stays l s' t') e (keep e₂) (one _) (by rw [bits _ _ _ _ ne a b]; simp)

/-! ## The chances -/
/-- The game on real messages, for any way to answer the streams of honest pairs. -/
def gameOf (A : Adversary (Real (secret at01) (bitSuite m k)) Unit) : Prog O' RO' Prop :=
  (wired (ora := ora) (src := src) (solo at01)).game {1} (passed at01).onWire fun w => (A w).via carry
variable (h : (x : O') → σ → PMF (RO' x × σ)) (s : σ)
def won (p : Moving m k) (g : Config (Wire ora src)) : ℝ≥0∞ := mean (lawWith h (plays p g) s) fun r => ind (Won r.1)
theorem won_one {p} {g : Config (Wire ora src)} (H : Leaves Won (plays p g)) : won h s p g = 1 :=
  (mean_congr _ fun r m => ind_pos (lawWith_leaves H s r m)).trans (mean_const ..)
theorem le_game {c} (A : Adversary (Real (secret at01) (bitSuite m k)) Unit)
    (H : ∀ δ w, c ≤ won h s (A w) (first (ora := ora) (src := src) δ fun _ => none)) :
    c ≤ mean (lawWith h (gameOf (ora := ora) (src := src) A) s) fun r => ind r.1 := by
  erw [mean_lawWith_sample_seq]
  refine (mean_const _ c).ge.trans (mean_mono _ fun δ _ => ?_)
  erw [mean_lawWith_seq]
  exact (H δ _).trans_eq (mean_congr _ fun (r : (Unit × Config (Wire ora src)) × σ) _ => (mean_pure (Won r.1, r.2) fun r => ind r.1).symm)
theorem won_new {j r f δ} {T : GTab m k} (e : T ((), j, r) = none) : won h s (askG j r f) (first (ora := ora) (src := src) δ T) =
    mean (unif _) fun y => won h s (f y) (first (ora := ora) (src := src) δ (update T ((), j, r) (some y))) := by
  have : (wired (solo at01)).answer (.ideal none (.inr (.G () j r))) (first (ora := ora) (src := src) δ T) =
      sample (unif _) >>= fun y => pure (some y, first δ (update T ((), j, r) (some y))) := by
    erw [Model.answer, if_pos (by simp)]
    show _ <$> _ <$> _ <$> (lookup T ((), j, r) : Prog O' RO' _) = _
    simp only [lookup, e]
    refine congrArg (Prog.draw _) (funext fun y => ?_)
    show Prog.ret (_, first δ _) = Prog.ret _
    congr!
  show mean (lawWith h ((wired (solo at01)).answer (.ideal none (.inr (.G () j r))) (first δ T) >>= _) s) _ = _
  rw [this]
  exact mean_bind ..
theorem mean_bit (f : Fin (0 + 1) × ZMod 2 → ℝ≥0∞) : mean (unif _) f = 2⁻¹ * (f (0, 0) + f (0, 1)) := by
  rw [mean, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_one, mul_add]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, ZMod.card, zero_add, one_mul, Nat.cast_ofNat]
  exact Fin.sum_univ_two _
theorem twist_won {src : (bitSuite (m + 2) 0).Source O' RO'} (δ w) :
    2⁻¹ ^ 3 * 6 ≤ won h s (twist m 0 w) (first (ora := ora) (src := src) δ fun _ => none) := by
  have n1 : (1 : Fin (m + 2 + 1)) ≠ 0 := nofun
  have n2 : (2 : Fin (m + 2 + 1)) ≠ 0 := nofun
  have n3 : (2 : Fin (m + 2 + 1)) ≠ 1 := nofun
  refine le_of_eq_of_le (b := mean (unif (Fin (0 + 1) × ZMod 2)) fun g₀ => mean (unif (Fin (0 + 1) × ZMod 2)) fun g₁ =>
    mean (unif (Fin (0 + 1) × ZMod 2)) fun g₂ => ind (¬ (g₀.2 = g₁.2 ∧ g₁.2 = g₂.2))) ?_ ?_
  · simp (config := { decide := true }) only [mean_bit, ind, if_true, if_false]
    ring
  rw [twist, won_new h s rfl]
  refine mean_mono _ fun g₀ _ => ?_
  rw [won_new h s (by simp [n1])]
  refine mean_mono _ fun g₁ _ => ?_
  rw [won_new h s (by simp [n2, n3])]
  refine mean_mono _ fun g₂ _ => ?_
  by_cases ne : ¬ (g₀.2 = g₁.2 ∧ g₁.2 = g₂.2)
  · rw [won_one h s (twist_wins δ (by simp [n1.symm, n2.symm]) (by simp [n3.symm]) (by simp) ne)]
    exact ind_le_one _
  · rw [ind_neg ne]; exact zero_le
/-- A bound under each host holds in the real game, and in the game on random streams. -/
theorem both_games {c : ℝ≥0∞} (A : Adversary (Real (secret at01) (bitSuite m k)) Unit) (E : Env Empty fun _ => Unit)
    (H : ∀ (σ : Type) h (s : σ), c ≤ mean (lawWith h (openGame (solo at01) {1} (passed at01) A) s) fun r => ind r.1) :
    c.toReal ≤ (wired (solo at01)).adv E {1} (passed at01).onWire A ∧ c.toReal ≤ (wired (solo at01)).adv E {1} (passed at01).onWire A -
      prfMany E (bitSuite m k).F (toPrf (openGame (solo at01) {1} (passed at01) A)) := by
  have any {υ : Type} (g) (u : υ) : c.toReal ≤ E.Pr (Prod.fst <$> (toPrf (openGame (solo at01) {1} (passed at01) A)).serve g u) := by
    rw [Env.pr_eq_mean]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _))
      ((mean_const _ c).ge.trans (mean_mono _ fun e _ => ?_))
    rw [mean_lawWith_map, mean_lawWith_serve, toPrf, lawWith_via]
    exact H _ _ _
  rw [show (wired (solo at01)).adv E {1} (passed at01).onWire A = _ from glueKeys (solo at01) E {1} (passed at01) A, prfMany, sub_sub_cancel]
  exact ⟨any _ _, any _ _⟩
theorem twist_both (m E) : 3 / 4 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (twist m 0) ∧
    3 / 4 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (twist m 0) -
      prfMany E (bitSuite (m + 2) 0).F (toPrf (openGame (solo at01) {1} (passed at01) (twist m 0))) := by
  have := both_games (twist m 0) E fun _ h s => le_game h s _ (twist_won h s)
  have e : ((2 : ℝ≥0∞)⁻¹ ^ 3 * 6).toReal = 3 / 4 := by simp; norm_num
  rwa [e] at this
theorem peek_both (k E) : 1 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (peek 0 k) ∧
    1 ≤ (wired (solo at01)).adv E {1} (passed at01).onWire (peek 0 k) -
      prfMany E (bitSuite 0 k).F (toPrf (openGame (solo at01) {1} (passed at01) (peek 0 k))) :=
  both_games (c := 1) (peek 0 k) E fun _ h s => le_game h s _ fun δ w => (won_one h s (peek_wins δ w)).ge
theorem no_collision {X : Type} (E : Env Empty fun _ => Unit) (B : Prog Empty (fun _ => Unit) (X × X)) :
    collision E (fun v => pure (id v)) B = 0 := by
  have : Leaves (¬ ·) (B >>= fun x => (pure (x.1 ≠ x.2 ∧ x.1 = x.2) : Prog Empty (fun _ => Unit) Prop)) :=
    leaves_bind (P := fun _ => True) (by induction B <;> simp_all [Leaves]) fun _ _ e => e.1 e.2
  rw [collision, Env.pr_eq_mean]
  exact congrArg ENNReal.toReal ((mean_congr _ fun e _ => (mean_ind_eq_zero ..).2 fun r m => lawWith_leaves this e r m).trans (mean_const _ 0))
theorem needsBinding : NeedsBinding := fun m E => (twist_both m E).1
theorem needsHiding : NeedsHiding := fun k E => (peek_both k E).1
theorem bothNeeded : BothNeeded := by
  have acts : ∀ i k x c s, ((secret at01).step i k x c s).Calls Sum.isRight 1 := fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  refine ⟨fun c τ _ O α RO ρ P Γ M ν C win A n q b v₀ h1 h2 h3 => ⟨simulator b A, ?_⟩, fun w => ?_, fun w => ?_⟩
  · simpa only [one_mul] using c τ O α RO ρ P Γ M ν C win A n q b v₀ h1 h2 h3
  · obtain ⟨S, le⟩ := w plainTypes Empty Unit _ bitRounds (secret at01) (bitSuite (125 + 2) 0) (solo at01) (·.elim) {1} (passed at01)
      (twist 125 0) 3 4 1 (at01, []) (fun _ => Prog.Calls.law (by repeat first | trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_))
      (fun _ => by repeat first | trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_) acts
    have a := (twist_both 125 (Env.random (·.elim))).2
    have b := boardHolds bitRounds at01 rfl (Env.random (·.elim)) S
    rw [no_collision] at le
    generalize prfMany (Env.random (·.elim)) (bitSuite (125 + 2) 0).F (toPrf (openGame (solo at01) {1} (passed at01) (twist 125 0))) = p at a le
    simp only [gameCalls, Fintype.card_fin, ZMod.card] at le b
    norm_num at le b
    linarith
  · obtain ⟨S, le⟩ := w plainTypes Empty Unit _ bitRounds (secret at01) (bitSuite 0 255) (solo at01) (·.elim) {1} (passed at01)
      (peek 0 255) 3 2 1 (at01, []) (fun _ => Prog.Calls.law (by repeat first | trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_))
      (fun _ => by repeat first | trivial | refine And.intro (Nat.le_of_ble_eq_true rfl) fun _ => ?_) acts
    have a := (peek_both 255 (Env.random (·.elim))).2
    have b := boardHolds bitRounds at01 rfl (Env.random (·.elim)) S
    rw [no_collision] at le
    generalize prfMany (Env.random (·.elim)) (bitSuite 0 255).F (toPrf (openGame (solo at01) {1} (passed at01) (peek 0 255))) = p at a le
    simp only [gameCalls, Fintype.card_fin, ZMod.card] at le b
    norm_num at le b
    linarith
end Common.Channels.Quantum.Witness
