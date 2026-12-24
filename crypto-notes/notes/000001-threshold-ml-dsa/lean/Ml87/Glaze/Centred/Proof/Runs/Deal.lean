import Ml87.Glaze.Centred.Proof.Runs.First
-- A copy of `Glaze.Centred.Proof.Runs.Deal` at the constants of ML-DSA-87.
/-! # Honest key generation: the draws under the salt are those of one deal -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
variable {g : Fn Γ π} {T : Whole Γ π} {k : ℕ} {b : Base Γ π}

def look (z : Ora₅ π Γ.ρ) : OnHash Γ π z.Ans := call (R := Hashes₅ Γ π) (.inr z)
theorem gives_look (z : Ora₅ π Γ.ρ) : Gives (fix g) (look z) () (val g z) := gives_fix g (.inr z)
theorem mean_look {z : Ora₅ π Γ.ρ} (h : T (.inr z) = none) (φ) : mean (lawWith (ro laws₅) (look z) T) (fun r => φ r.1) = mean z.law φ := mean_call (ν := laws₅) (z := Sum.inr z) h φ
theorem only_look {z : Ora₅ π Γ.ρ} {P : Hash₅ Γ π → Prop} (h : P (.inr z)) : Only P (look z) := only_call h
theorem fresh_run {p : OnHash Γ π α} (h : Only (rank · < k) p) (f : Fresh k T) : Sat (ro laws₅) p T fun _ T' => Fresh k T' :=
  sat_off (k ≤ rank ·) (only_mono h fun _ => not_le.2) f
theorem Fresh.mono {l} (f : Fresh k T) (le : k ≤ l) : Fresh l T := fun z e => f z (le.trans e)
theorem mean_next {p : OnHash Γ π α} {f : α → OnHash Γ π β} {φ} {L : PMF α} {G : α → ℝ≥0∞}
    (law : ∀ ψ, mean (lawWith (ro laws₅) p T) (fun r => ψ r.1) = mean L ψ) (only : Only (rank · < k + 1) p) (h : Fresh k T)
    (e : ∀ a T, Fresh (k + 1) T → mean (lawWith (ro laws₅) (f a) T) φ = G a) : mean (lawWith (ro laws₅) (p >>= f) T) φ = mean L G := by
  rw [mean_lawWith_seq, ← law]
  exact mean_congr _ fun r hr => e _ _ (fresh_run only (h.mono k.le_succ) r hr)

/-! ## Matrix and deal -/
/-- Salt, roots, matrix and deal. -/
structure Made (ρ : Row) where (salt : Dig) (root : Finset (Party ρ) → Dig) (a : Rho × Mat) (d : Deal ρ)
/-- The estimate of the group `G`, whose pieces sum to `t`. -/
def group (salt root : Dig) (t : Pair) (G : Finset (Party Γ.ρ)) : OnHash Γ π Pair :=
  if Γ.ρ.noise G = none then pure 0 else (t + ·) <$> look (.noise salt G root)
/-- Reads all that the coins and seeds fix. -/
def Base.ahead (b : Base Γ π) : OnHash Γ π (Made Γ.ρ) := do
  let sid ← look (.view b.cms); let rt ← across fun G => look (.root sid G (common b.x G))
  let s ← look (.toss sid b.coins); let A ← look (.matrix s.1)
  let p ← across fun U : PieceSet Γ.ρ => look (.piece s.2 U (rt U.1ᶜ))
  let e ← across fun G => group s.2 (rt G) (∑ U with Disjoint U.1 G, p U) G
  pure ⟨s.2, rt, (s.1, A), ⟨p, e⟩⟩
def Base.made (b : Base Γ π) (g : Fn Γ π) : Made Γ.ρ :=
  let s := val g (.toss (b.sid g) b.coins); let p (U : PieceSet Γ.ρ) : Pair := val g (.piece s.2 U (b.root g U.1ᶜ))
  ⟨s.2, b.root g, (s.1, val g (.matrix s.1)), p, fun G => if Γ.ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + val g (.noise s.2 G (b.root g G))⟩
theorem gives_ahead : Gives (fix g) b.ahead () (b.made g) := by
  refine sat_bind.2 ((gives_look _).sat (sat_bind.2 ((gives_across (v := b.root g) fun _ => gives_look _).sat (sat_bind.2 ((gives_look _).sat
    (sat_bind.2 ((gives_look _).sat (sat_bind.2 ((gives_across (v := (b.made g).d.piece) fun _ => gives_look _).sat
      (sat_bind.2 ((gives_across (v := (b.made g).d.estimate) fun G => ?_).sat (sat_pure.2 ⟨rfl, rfl⟩))))))))))))
  simp only [group, Base.made]; split
  exacts [sat_pure.2 ⟨rfl, rfl⟩, sat_map.2 ((gives_look _).sat ⟨rfl, rfl⟩)]
theorem only_group {P : Hash₅ Γ π → Prop} {salt root t G} (h : P (.inr (.noise salt G root))) : Only P (group salt root t G) :=
  only_ite only_pure (only_map (only_look h))
theorem only_ahead : Only (rank · < 5) b.ahead :=
  only_bind (only_look (by simp [rank])) fun _ => only_bind (only_across fun _ => only_look (by simp [rank])) fun _ => only_bind (only_look (by simp [rank])) fun _ =>
    only_bind (only_look (by simp [rank])) fun _ => only_bind (only_across fun _ => only_look (by simp [rank])) fun _ =>
      only_bind (only_across fun _ => only_group (by simp [rank])) fun _ => only_pure
theorem law_pieces (salt) (rt : PieceSet Γ.ρ → Dig) (h : Fresh 3 T) (φ) :
    mean (lawWith (ro laws₅) (across fun U => look (.piece salt U (rt U))) T) (fun r => φ r.1) = mean (indep fun _ => wide Γ.ρ Γ.ρ.piece) φ :=
  law_across (f := fun U => look (.piece salt U (rt U))) (fun U T => ∀ z, z = .inr (.piece salt U (rt U)) → T z = none)
    (fun _ _ φ n => mean_look (n _ rfl) φ) (fun j k _ ne n => sat_off _ (only_look (z := .piece salt j (rt j)) fun e => ne (by injection e with e; injection e)) n)
    (fun _ _ e => e ▸ h _ le_rfl) φ
theorem law_groups (salt) (rt : Finset (Party Γ.ρ) → Dig) (t : Finset (Party Γ.ρ) → Pair) (h : Fresh 4 T) (φ) :
    mean (lawWith (ro laws₅) (across fun G => group salt (rt G) (t G) G) T) (fun r => φ r.1) =
      mean (indep fun G => (Γ.ρ.noise G).elim (pure 0) fun _ => (t G + ·) <$> wide Γ.ρ (Γ.ρ.var G)) φ := by
  refine law_across (fun G T => ∀ z, z = .inr (.noise salt G (rt G)) → T z = none) (fun G T φ n => ?_)
    (fun j k _ ne n => sat_off _ (only_group fun e => ne (by injection e with e; injection e)) n) (fun _ _ e => e ▸ h _ le_rfl) φ
  unfold group
  rcases e : Γ.ρ.noise G with _ | a
  · simp only [if_true, mean_lawWith_pure, Option.elim_none, mean_pure']
  · rw [if_neg nofun, mean_lawWith_map, Option.elim_some, mean_map']
    exact mean_look (n _ rfl) fun y => φ (t G + y)
/-- **The draws are those of a deal**, with a uniform matrix. -/
theorem law_ahead (h : Fresh 1 T) (φ : Rho × Mat → Deal Γ.ρ → ℝ≥0∞) :
    mean (lawWith (ro laws₅) b.ahead T) (fun r => φ r.1.a r.1.d) = mean (Common.unif _) fun a => mean (deal Γ.ρ) (φ a) := by
  have e : (mean (Common.unif _) fun a => mean (deal Γ.ρ) (φ a)) =
      mean (Common.unif (Rho × Dig)) fun s => mean (Common.unif Mat) fun A => mean (deal Γ.ρ) (φ (s.1, A)) := by simp only [mean_unif_prod, mean_const]
  unfold Base.ahead
  rw [e]
  refine mean_sat (fresh_run (only_look (by simp [rank])) h) fun sid T h => mean_sat (fresh_run (only_across fun _ => only_look (by simp [rank])) h) fun rt T h => ?_
  refine mean_next (mean_look (z := .toss sid b.coins) (h _ le_rfl)) (only_look (by simp [rank])) h fun s T h => ?_
  refine mean_next (mean_look (z := .matrix s.1) (h _ le_rfl)) (only_look (by simp [rank])) h fun A T h => ?_
  simp only [deal, mean_bind', mean_pure']
  refine mean_next (law_pieces s.2 (fun U => rt U.1ᶜ) h) (only_across fun U => only_look (by simp [rank])) h fun p T h => ?_
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  have := law_groups s.2 rt (fun G : Finset (Party Γ.ρ) => ∑ U with Disjoint U.1 G, p U) h fun e => φ (s.1, A) ⟨p, e⟩
  exact this

/-! ## Pair keys -/
/-- Reads the key of each pair once, and draws the places that no party reads. -/
def pairs (kid : Dig) (rt : Finset (Party Γ.ρ) → Dig) : OnHash Γ π (Party Γ.ρ × Party Γ.ρ → B32) :=
  across fun p => if p.1 ≤ p.2 then look (.pair kid {p.1, p.2} (rt {p.1, p.2})) else sample (Common.unif B32)
theorem sat_pairs (kid rt) : Sat (fix g) (pairs kid rt) () fun K _ => ∀ p q, p ≤ q → K (p, q) = val g (.pair kid {p, q} (rt {p, q})) :=
  (sat_across (fun _ => True) (fun p y _ => p.1 ≤ p.2 → y = val g (.pair kid {p.1, p.2} (rt {p.1, p.2}))) (fun p _ _ => by
    split
    exacts [(gives_look _).sat ⟨trivial, fun _ => rfl, fun _ _ _ => id⟩, sat_sample fun _ => ⟨trivial, fun c => (‹¬ _› c).elim, fun _ _ _ => id⟩]) trivial).mono
    fun _ _ c p q => c.2 (p, q)
theorem law_pairs (kid rt) (h : Fresh 5 T) (φ : PairKeys Γ.ρ → ℝ≥0∞) :
    mean (lawWith (ro laws₅) (pairs kid rt) T) (fun r => φ fun p q => r.1 (p, q)) = mean (Common.unif _) φ := by
  have e : indep (fun _ : Party Γ.ρ × Party Γ.ρ => Common.unif B32) = Common.unif _ := by
    ext y; simp [indep_apply, ENNReal.inv_pow]
  rw [← mean_unif_congr (Equiv.curry ..), ← e]
  refine law_across (fun p T => ∀ z, p.1 ≤ p.2 ∧ z = .inr (.pair kid {p.1, p.2} (rt {p.1, p.2})) → T z = none) (fun p T φ n => ?_)
    (fun j k _ ne n => sat_off _ ?_ n) (fun _ _ e => e.2 ▸ h _ le_rfl) fun K => φ fun p q => K (p, q)
  · split
    exacts [mean_look (n _ ⟨‹_›, rfl⟩) φ, mean_lawWith_sample ..]
  · split
    · next a =>
      refine only_look (z := .pair kid {j.1, j.2} _) fun ⟨c, e⟩ => ne ?_
      injection e with e; injection e with _ e
      rcases Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun s : Finset _ => (s : Set (Party Γ.ρ))) e) with e | e
      exacts [Prod.ext e.1 e.2, Prod.ext (le_antisymm (e.2 ▸ a) (e.1 ▸ c)) (le_antisymm (e.2 ▸ c) (e.1 ▸ a))]
    · exact only_sample

end Glaze.Game.Generated.Runs
