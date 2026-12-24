import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.PlanSessions
import Common.Hops.Proof.On
/-! # The bounds under gains, from the steps -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ}

theorem root_le {x x' b : ℝ} (h0 : 0 ≤ √x + b) (l : x ≤ x') : (√x + b) ^ 2 ≤ (√x' + b) ^ 2 :=
  pow_le_pow_left₀ h0 (add_le_add (Real.sqrt_le_sqrt l) le_rfl) 2
theorem of_near {p p' y x e : ℝ} (h0 : 0 ≤ p) (h : Near p p' x e) (l : p' ≤ y) : p ≤ (√(y + e) + x) ^ 2 :=
  calc p = √p ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)) 2
namespace Sessions.Plan
theorem lattice_ge (hidden : Nonces.Hidden) (ends : Ends) (asks : Asks) {eS η a1 a2} (h : G.Meets eS η a1 a2) {n} (B : Caller G w)
    (s : Sends Call.isAsk B n) : Nonces.chance G.row G.π1 G.π2 (player won B) ≤ lattice η a1 a2 n B := by
  refine (hidden _ _ _ _ _ _ _ h.2.1 h.2.2 _ n (asks G w n B s _ _)).trans ?_
  have := ends G w B
  unfold lattice Nonces.terms toKey Flurry.rounding Flurry.splitting
  gcongr
/-- The bound for the sessions, given any bound on the game on vectors. -/
def Core : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (w n : ℕ) (B : Caller G w) (v : Gains), Sends Call.isAsk B n → v.Bounds Call.isAsk B →
  ∀ x, Nonces.chance G.row G.π1 G.π2 (player won B) ≤ x → (game G w).chance B ≤ terms G eS n w v x
theorem core_of (veils : Veils) (masks : Masks) (totals : Totals) (laws : Laws) (stores : Stores) (sets : Sets) (pools : Pools) : Core := by
  intro G eS h w n B v s g x hx
  obtain ⟨⟨c1, c2, c3⟩, ⟨b1, b2, b3⟩, -, -⟩ := id h
  have few : #G.C < G.T := c1.trans_lt c2
  obtain ⟨v1, v0⟩ := veils G (by omega) w n B v s g
  obtain ⟨s1, s0⟩ := sets G few b1 b2 w n B v s g
  have last := (pools G c1 c2 w B).trans hx
  have mid := (masks G few w B).trans ((totals G few c3 w B).trans ((laws G eS h w n B s).trans (mul_le_mul_of_nonneg_left
    ((stores G few w B).trans (s1.trans (add_le_add le_rfl (root_le s0 (add_le_add last le_rfl))))) (by positivity))))
  exact v1.trans (add_le_add le_rfl (root_le v0 (by gcongr)))
theorem bound_of (core : Core) (hidden : Nonces.Hidden) (ends : Ends) (asks : Asks) : Bound :=
  fun G eS _ _ _ h w n B v s g => core G eS h.1 w n B v s g _ (lattice_ge hidden ends asks h B s)
end Sessions.Plan
namespace Plan
/-- The bound for the game, given any bound on the game on vectors. -/
def Core : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (w qS : ℕ) (𝒜 : Adversary G w) (v : Gains), Sends Move.isAsk 𝒜 qS →
  v.Bounds Move.isAsk 𝒜 → ∀ x, Nonces.chance G.row G.π1 G.π2 (Sessions.player Sessions.won (front 𝒜)) ≤ x →
  odds 𝒜 Wins ≤ twinTerm 𝒜 + terms G qS w v (Sessions.terms G eS (requests G qS) w (v.under (max · 1) (qS + 1)) x)
variable (clashes : Clashes) (stales : Stales) (keys : Keys) (tags : Tags) (passing : Passing)
include clashes stales keys tags passing
/-- From the game to hidden keys and strict tags. -/
theorem to_sharp {qS} {𝒜 : Adversary G w} {v : Gains} (s : Sends Move.isAsk 𝒜 qS) (g : v.Bounds Move.isAsk 𝒜) (E : Event G w) {x : ℝ}
    (h : sharp (fun f ok y m => (E f ok y m ∧ Apart m ∧ OneMessage f y m) ∧ Fresh m) 𝒜 ≤ x) : odds 𝒜 E ≤ terms G qS w v x := by
  obtain ⟨p1, -, p2⟩ := passing G w qS 𝒜 s
  have k := keys G _ _ ((p2 v g).1 fun f ok y m => (E f ok y m ∧ Apart m ∧ OneMessage f y m) ∧ Fresh m)
  have t := (tags G _ _ (p1 _)).trans (add_le_add h le_rfl)
  have := of_near (chance_nonneg ..) k t
  simp only [Gains.under, id, one_mul, zero_add, Nat.cast_mul] at this
  have a := clashes G w qS 𝒜 v E s g
  have b := stales G w qS 𝒜 (fun f ok y m => E f ok y m ∧ Apart m ∧ OneMessage f y m) s
  unfold terms odds at *
  linarith
theorem core_of (splits : Splits) (reaches : Reaches) (bridges : Bridges) (counts : Book.Counts Book.all)
    (shares : Book.Shares Book.all) (bound : Sessions.Plan.Core) : Core := by
  intro G eS h w qS 𝒜 v s g x hx
  obtain ⟨c1, c2, -⟩ := h.few
  have sound : G.board.Sound := ⟨c1, c2, by simp [Setting.board]⟩
  obtain ⟨-, p1, p2⟩ := passing G w qS 𝒜 s
  refine (splits G w 𝒜).trans (add_le_add le_rfl (to_sharp clashes stales keys tags passing s g _ ?_))
  refine (reaches G w 𝒜 _ _ ?_).trans ((bridges G c1 c2 w 𝒜).trans (bound G eS h w _ _ _ p1 (p2 v g).2 x hx))
  rintro f ok r m ⟨⟨⟨⟨a, -, c, k⟩, d⟩, e, o⟩, u⟩
  refine ⟨e, u, fun t => ⟨⟨a, d, lt_of_le_of_lt (Set.encard_le_encard ?_) c, counts _ _ _ _ _ _ sound m t
    (k.elim id (shares _ _ _ _ _ _ sound m t))⟩, e, u⟩⟩
  rintro rq ⟨⟨b, b1, b2, b3⟩, i, hi⟩
  exact ⟨b, b1, b2, fun j hj => let ⟨msg, y⟩ := b3 j hj; o j b msg rq y i hi ▸ y⟩
theorem follows_of (reaches : Reaches) (zero : ∀ (G : Setting) (w : ℕ) (𝒜 : Adversary G w), sharp (fun _ _ _ _ => False) 𝒜 ≤ 0) :
    Follows := fun G w _ 𝒜 _ s g => to_sharp clashes stales keys tags passing s g _
  ((reaches G w 𝒜 _ _ fun _ _ _ _ ⟨⟨a, e, _⟩, u⟩ => ⟨e, u, a⟩).trans (zero G w 𝒜))
end Plan
end HelpedWhiteout
