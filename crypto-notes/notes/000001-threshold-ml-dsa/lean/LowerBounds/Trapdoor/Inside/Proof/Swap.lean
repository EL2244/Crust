import LowerBounds.Trapdoor.Inside.Proof.Tables
import LowerBounds.Trapdoor.Proof.Parts
/-! # The attacker's run is accepted as the honest run is

Up to the verifier's calls at points that the attacker answered from its table, and up to the cap on such calls of the
outer prover. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ} {X B : Type} [Fintype B] [Nonempty B]
namespace Asking
variable (S : Asking Γ u X B) (K : S.PP → Record X B → X → Prop)

/-- The honest run from the inner prover on. -/
def rest (pp : S.PP) (pks : Fin u → Γ.PK) (s : Fin u → Γ.Sig) : Calls X B Seen :=
  (noting (S.inner pp pks s) (S.listed pp)).bind fun a => (counting (K pp a.2) (S.outer pp pks a.1)).bind fun b =>
    (counting (K pp a.2) (S.verify pp pks (some b.1))).bind fun c => .ret ⟨c.1, b.2, c.2⟩
/-- The honest run once the signatures stand. -/
def tail (pp : S.PP) (pks : Fin u → Γ.PK) (σ : Fin u → Option Γ.Sig) : Calls X B Seen :=
  match allSome σ with
  | none => (S.verify pp pks none).bind fun v => .ret ⟨v, 0, 0⟩
  | some s => S.rest K pp pks s
/-- The mean of `F` over the outer prover's and the verifier's runs, from the table `T`. -/
def after (pp : S.PP) (pks : Fin u → Γ.PK) (a : S.Y × Record X B) (T : Record X B) (F : Seen → ℝ≥0∞) : ℝ≥0∞ :=
  ex (lawWith (H X B) (counting (K pp a.2) (S.outer pp pks a.1)) T) fun b =>
    ex (lawWith (H X B) (counting (K pp a.2) (S.verify pp pks (some b.1.1))) b.2) fun c => F ⟨c.1.1, b.1.2, c.1.2⟩
theorem ex_rest (pp pks s) (T : Record X B) (F : Seen → ℝ≥0∞) :
    (ex (lawWith (H X B) (S.rest K pp pks s) T) fun r => F r.1) =
      ex (lawWith (H X B) (noting (S.inner pp pks s) (S.listed pp)) T) fun a => S.after K pp pks a.1 a.2 F := by
  simp only [rest, ex_seq, ex_ret, after]
/-- The view and the oracle's table after the set-up. -/
def begun : PMF (S.games.View × Record X B) := S.games.begun
theorem ex_begun (G : S.games.View × Record X B → ℝ≥0∞) : ex S.begun G =
    ex (keys Γ u) fun k => ex (lawWith (H X B) (S.setup (pub k)) fun _ => none) fun r => G ((k, r.1), r.2) :=
  (ex_bind _ _ _).trans ((ex_pure (show Record X B from fun _ => none) _).trans ((ex_bind _ _ _).trans
    (congrArg (ex _) (funext fun _ => ex_map _ _ _))))
def honestE (event : Seen → Prop) : ℝ≥0∞ := ex S.begun fun x => ex (each u (S.games.signs x.1)) fun σ =>
  ex (lawWith (H X B) (S.tail K x.1.2 (pub x.1.1) σ) x.2) fun r => ind (event r.1)
theorem honestE_le_one (event : Seen → Prop) : S.honestE K event ≤ 1 :=
  ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _
theorem honest_eq (event : Seen → Prop) : S.honest K event = (S.honestE K event).toReal := by
  have : S.honest K event = (((PMF.pure fun _ => none).bind fun T : Record X B => (lawWith (H X B)
      (.draw (keys Γ u) fun k => (S.setup (pub k)).bind fun pp =>
        (Prog.draw (each u (S.games.signs (k, pp))) (S.tail K pp (pub k))).bind fun r => .ret (event r)) T).map Prod.fst)
      True).toReal := rfl
  rw [this, PMF.pure_bind, true_eq_ex, ex_map, honestE, ex_begun, ex_draw]
  simp only [ex_seq, ex_draw, ex_ret]

/-- The chance that the verifier accepts what `p` gives, from the table `T`. -/
def accE (pp : S.PP) (pks : Fin u → Γ.PK) (p : Calls X B (Option S.Out)) (T : Record X B) : ℝ≥0∞ :=
  ex (lawWith (H X B) p T) fun r => ex (lawWith (H X B) (S.verify pp pks r.1) r.2) fun v => ind v.1
variable {S}
/-- The attacker draws its table, signs, and runs its provers. -/
theorem attacker_eq (F : Phase S.games) {μ : PMF F.T} (h : ∀ pp pks, F.run pp pks = sample μ) (w : S.games.View) :
    attacker F w = .draw μ fun g => .draw (F.fold.trial (w.1, w.2, g)) (F.fold.give (w.2, g) (pub w.1)) := by
  show (F.run w.2 (pub w.1)).bind _ = _
  rw [h]
  refine congrArg (Prog.draw μ) (funext fun g => congrArg (Prog.draw _) (funext fun t => ?_))
  rcases t with _ | ⟨σ, y⟩ <;> rfl
theorem acceptE_attacker (F : Phase S.games) {μ : PMF F.T} (h : ∀ pp pks, F.run pp pks = sample μ) :
    S.games.acceptE (attacker F) = ex S.begun fun x => ex (each u (S.games.signs x.1)) fun σ => ex μ fun g =>
      ex (F.fold.step (x.1.2, g) (pub x.1.1) σ) fun t =>
        S.accE x.1.2 (pub x.1.1) (F.fold.give (x.1.2, g) (pub x.1.1) t) x.2 := by
  refine congrArg (ex S.begun) (funext fun x : S.games.View × Record X B => ?_)
  refine ((true_eq_ex _).trans (ex_map _ _ _)).trans ?_
  rw [attacker_eq F h, ex_comm]
  refine (ex_seq _ _ x.2 _).trans ((ex_draw _ _ x.2 _).trans (congrArg (ex μ) (funext fun g => ?_)))
  exact (ex_draw _ _ x.2 _).trans (F.fold.ex_trial (x.1.1, x.1.2, g) _)
theorem accE_some (pp pks) (p : Calls X B S.Out) (T : Record X B) : S.accE pp pks (some <$> p) T =
    ex (lawWith (H X B) p T) fun r => ex (lawWith (H X B) (S.verify pp pks (some r.1)) r.2) fun v => ind v.1 := by
  rw [accE, lawWith_map, ex_map]
theorem tail_none {pp pks} {σ : Fin u → Option Γ.Sig} (h : allSome σ = none) (T : Record X B) :
    (ex (lawWith (H X B) (S.tail K pp pks σ) T) fun r => ind (r.1.accepted ∧ ¬ 0 < r.1.byVerifier)) ≤
      S.accE pp pks (pure none) T := by
  rw [tail, h]
  refine (ex_seq _ _ _ _).trans_le (le_of_le_of_eq (ex_mono _ fun r => ?_) (ex_ret none T fun r =>
    ex (lawWith (H X B) (S.verify pp pks r.1) r.2) fun v => ind v.1).symm)
  exact (ex_ret _ _ _).trans_le (ind_mono And.left)
/-- An accepted run either has a verifier that asks no point of `K`, or one that does. -/
theorem split : S.honestE K (fun r => r.accepted) ≤
    S.honestE K (fun r => r.accepted ∧ ¬ 0 < r.byVerifier) + S.honestE K fun r => 0 < r.byVerifier := by
  simp only [honestE, ← ex_add]
  refine ex_mono _ fun x => ex_mono _ fun σ => ex_mono _ fun r => ?_
  by_cases h : 0 < r.1.byVerifier
  · exact (ind_le_one _).trans (le_add_left (ind_pos h).ge)
  · exact le_add_right (ind_mono fun a => ⟨a, h⟩)
theorem listed_eq (hL : S.Lists) : ∀ x ∈ S.begun.support, S.listed x.1.2 = x.2 := by
  intro x hx
  obtain ⟨T, hT, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  obtain ⟨k, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact hL _ r hr

variable [Fintype X]
/-- The first attacker. -/
theorem shielding_le (hL : S.Lists) (Q' : ℕ) : S.honestE S.hidden (fun r => r.accepted ∧ ¬ 0 < r.byVerifier) ≤
    S.games.acceptE (attacker (S.shielding Q')) + S.honestE S.hidden fun r => Q' < r.byOuter := by
  rw [acceptE_attacker (S.shielding Q') (μ := unif (X → B)) fun _ _ => rfl, honestE, honestE, ← ex_add]
  refine ex_on _ fun x hx => ?_
  obtain ⟨⟨k, pp⟩, T⟩ := x
  obtain rfl : S.listed pp = T := listed_eq hL _ hx
  rw [← ex_add]
  refine ex_mono _ fun σ => ?_
  rcases h : allSome σ with _ | s
  · refine le_add_right ((tail_none _ h _).trans (le_of_eq ?_))
    simp only [Merge.step, h, ex_pure, Merge.give, ex_const]
  · simp only [Merge.step, tail, h, ex_map]
    rw [S.ex_rest S.hidden pp (pub k) s _ fun r => ind (r.accepted ∧ ¬ 0 < r.byVerifier),
      S.ex_rest S.hidden pp (pub k) s _ fun r => ind (Q' < r.byOuter), ex_noting, ex_noting, ex_eager, ex_eager (F := fun r =>
        S.after S.hidden pp (pub k) r r.2 fun r => ind (Q' < r.byOuter)), ← ex_add]
    refine ex_mono _ fun g => le_of_le_of_eq (ex_on _ fun a ha => ?_) (ex_add _ _ _)
    have e : a.2 = join (S.hidden pp a.2) g (S.listed pp) :=
      eq_join (noting_fixed (S.listed pp) g _ _ (fun _ => .inl rfl) a ha)
    have c := capped_le (S.hidden pp a.2) g S.idle (fun o T => ex (lawWith (H X B) (counting (S.hidden pp a.2)
      (S.verify pp (pub k) (some o))) T) fun c => ind (c.1.1 ∧ ¬ 0 < c.1.2)) (fun _ _ => ex_le_one _ fun _ => ind_le_one _)
      (S.outer pp (pub k) a.1) 0 Q' (S.listed pp)
    rw [← e] at c
    refine c.trans (add_le_add ?_ (le_of_eq ?_))
    · exact (ex_mono _ fun r : S.Out × Record X B => blind_le _ g _ 0 r.2).trans (accE_some pp (pub k) _ _).ge
    · simp only [after, ex_const, zero_add]; rfl
/-- The second attacker. -/
theorem tagging_le (hL : S.Lists) (tag : X → Prop) (ht : ∀ pp pks s, (S.inner pp pks s).Calls (fun x => decide (¬ tag x)) 0) :
    S.honestE (S.tagged tag) (fun r => r.accepted ∧ ¬ 0 < r.byVerifier) ≤ S.games.acceptE (attacker (S.tagging tag)) := by
  rw [acceptE_attacker (S.tagging tag) (μ := unif (X → B)) fun _ _ => rfl, honestE]
  refine ex_on _ fun x hx => ?_
  obtain ⟨⟨k, pp⟩, T⟩ := x
  obtain rfl : S.listed pp = T := listed_eq hL _ hx
  refine ex_mono _ fun σ => ?_
  rcases h : allSome σ with _ | s
  · refine (tail_none _ h _).trans (le_of_eq ?_)
    simp only [Merge.step, h, ex_pure, Merge.give, ex_const]
  · simp only [Merge.step, tail, h, ex_map]
    rw [ex_early tag _ _ fun r : Seen => ind (r.accepted ∧ ¬ 0 < r.byVerifier)]
    refine ex_mono _ fun g => ?_
    rw [S.ex_rest (S.tagged tag) pp (pub k) s _ fun r => ind (r.accepted ∧ ¬ 0 < r.byVerifier)]
    refine (ex_known (f := fill (S.listed pp) g) (fun x hx => ?_) _ (ht pp _ s) _ fun y T => S.after (S.tagged tag) pp (pub k)
      (y, fun _ => none) T fun r => ind (r.accepted ∧ ¬ 0 < r.byVerifier)).trans_le (ex_mono _ fun y => ?_)
    · rcases e : S.listed pp x with _ | v <;> simp [join, fill, e, hx]
    · refine (shielded_eq (S.tagged tag pp fun _ => none) g (fun o T => ex (lawWith (H X B) (counting
        (S.tagged tag pp fun _ => none) (S.verify pp (pub k) (some o))) T) fun c => ind (c.1.1 ∧ ¬ 0 < c.1.2))
        (S.outer pp (pub k) y) 0 (S.listed pp)).trans_le ?_
      exact (ex_mono _ fun r : S.Out × Record X B => blind_le _ g _ 0 r.2).trans (accE_some pp (pub k) _ _).ge
end Asking

end LowerBounds.Trapdoor.Inside
