import Freshet.Dealing.Statement.Showing
import Freshet.Dealing.Proof.ShowingTools
/-! # The showing of leaves: the game's oracle table, read from the reduction's notes

Fix the share `sh p` that is hashed at each place. The reduction's notes and a family of salts give a table of the game's
oracles (`lift`): at a link between honest parties, the point of the hash of leaves with the true salt and share holds the
leaf that the reduction gave, and every other point holds what the reduction's own table holds. The salts that the
reduction has not drawn are averaged (`Phi`). Each small step of the game's host is then matched by a step of the
reduction (`Sim`), with no loss but at a call of the hash, which meets a hidden salt with chance `2^-256`. -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β α' β' υ : Type}

/-- Both ends of the link are honest. -/
def Hon (p : Place G) : Prop := p.2.1 ∉ G.C ∧ p.2.2.1 ∉ G.C
/-- Tables of the first game's oracles, and of this game's. -/
abbrev BTab (G : Setting) := Tab (Dealing.Point.Ans (G := G))
abbrev RTab (G : Setting) := Tab (Point.Ans (G := G))
/-- An input of the hash of leaves. -/
abbrev Key (G : Setting) := Place G × Salt × Share G
/-- A table of this game's oracles, by its three parts. -/
def tab (T : BTab G) (k : Place G → Option Salt) (lf : Key G → Option Dig) : RTab G
  | .base z => T z | .salt p => k p | .leaf p r x => lf (p, r, x)
theorem tab_base (T : BTab G) (k) (lf : Key G → Option Dig) (z : Dealing.Point G) (w : Option z.Ans) :
    update (tab T k lf) (.base z) w = tab (update T z w) k lf := by
  funext y
  by_cases e : y = .base z
  · subst e; simp [tab]
  · rw [update_of_ne e]
    cases y with
    | base z' => exact (update_of_ne (fun h : z' = z => e (h ▸ rfl)) _ _).symm
    | salt p => rfl
    | leaf p r x => rfl
theorem tab_salt (T : BTab G) (k) (lf : Key G → Option Dig) (p : Place G) (w : Option Salt) :
    update (tab T k lf) (.salt p) w = tab T (update k p w) lf := by
  funext y
  by_cases e : y = .salt p
  · subst e; simp [tab]
  · rw [update_of_ne e]
    cases y with
    | base z' => rfl
    | salt p' => exact (update_of_ne (fun h : p' = p => e (h ▸ rfl)) _ k).symm
    | leaf p r x => rfl
theorem tab_leaf (T : BTab G) (k) (lf : Key G → Option Dig) (p : Place G) (r : Salt) (x : Share G) (w : Option Dig) :
    update (tab T k lf) (.leaf p r x) w = tab T k (update lf (p, r, x) w) := by
  funext y
  by_cases e : y = .leaf p r x
  · subst e; simp [tab]
  · rw [update_of_ne e]
    cases y with
    | base z' => rfl
    | salt p' => rfl
    | leaf p' r' x' =>
      refine (update_of_ne (fun h : (p', r', x') = (p, r, x) => e ?_) _ lf).symm
      obtain ⟨rfl, rfl, rfl⟩ : p' = p ∧ r' = r ∧ x' = x := by simpa only [Prod.mk.injEq] using h
      rfl
/-- Code of the first game runs on its own part of the table. -/
theorem law_up (P : O G α) (T : BTab G) (k) (lf : Key G → Option Dig) : lawWith (ro Point.law) (up P) (tab T k lf) =
    (lawWith (ro Dealing.Point.law) P T).map fun r => (r.1, tab r.2 k lf) := by
  rw [up, lawWith_via]
  refine (lawWith_abs (fun T => tab T k lf) (fun z T => ?_) P T).symm
  rw [read, lawWith_call]
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none Point.law (z := .base z) (T := tab T k lf) h, PMF.map_comp]
    refine congrArg₂ _ (funext fun v => ?_) rfl
    rw [tab_base]; rfl
  · rw [ro_some _ h, ro_some Point.law (z := .base z) (T := tab T k lf) h, PMF.pure_map]
theorem val_up (P : O G α) (q : α → Code G Prop) (T : BTab G) (k) (lf : Key G → Option Dig) :
    val Point.law (up P >>= q) (tab T k lf) =
      mean (lawWith (ro Dealing.Point.law) P T) fun r => val Point.law (q r.1) (tab r.2 k lf) := by
  rw [val_seq, law_up, mean_map]
/-- All salts may be drawn before the run. -/
theorem val_salts (q : Code G Prop) (T : BTab G) (lf : Key G → Option Dig) (F : Finset (Place G)) :
    ∀ k : Place G → Option Salt, (∀ p, k p = none → p ∈ F) →
      val Point.law q (tab T k lf) = across k fun σ => val Point.law q (tab T (fun p => some (σ p)) lf) := by
  induction F using Finset.induction_on with
  | empty =>
    intro k hk
    rw [← across_const k (val Point.law q (tab T k lf))]
    refine across_congr fun σ t => congrArg (fun k => val Point.law q (tab T k lf)) (funext fun p => ?_)
    rcases h : k p with _ | r
    · simpa using hk p h
    · rw [t p r h]
  | insert p F _ ih =>
    intro k hk
    by_cases h : k p = none
    · rw [val_early Point.law (z := .salt p) (T := tab T k lf) h, across_none h]
      refine congrArg _ (funext fun r => ?_)
      rw [tab_salt, ih]
      intro p' h'
      by_cases e : p' = p
      · subst e; simp at h'
      · rw [update_of_ne e] at h'; exact (Finset.mem_insert.1 (hk p' h')).resolve_left e
    · exact ih k fun p' h' => (Finset.mem_insert.1 (hk p' h')).resolve_left fun e => h (e ▸ h')

variable (sh : Place G → Share G)
/-- The point of a link between honest parties with the true salt and share. -/
def Genuine (σ : Place G → Salt) (z : Key G) : Prop := Hon z.1 ∧ z.2.1 = σ z.1 ∧ z.2.2 = sh z.1
/-- The hash of leaves, with the given leaves set at the true points. -/
def planted (σ : Place G → Salt) (gv : Place G → Option Dig) (lf : Key G → Option Dig) (z : Key G) : Option Dig :=
  if Genuine sh σ z then gv z.1 else lf z
/-- The game's table, from the first game's table, the salts, the given leaves and the reduction's table. -/
def lift (T : BTab G) (σ : Place G → Salt) (gv : Place G → Option Dig) (lf : Key G → Option Dig) : RTab G :=
  tab T (fun p => some (σ p)) (planted sh σ gv lf)
variable {sh} {σ : Place G → Salt} {gv : Place G → Option Dig} {lf : Key G → Option Dig} {T : BTab G}
theorem planted_other {z : Key G} (h : ¬ Genuine sh σ z) (w : Option Dig) :
    update (planted sh σ gv lf) z w = planted sh σ gv (update lf z w) := by
  funext y
  by_cases e : y = z
  · subst e; simp [planted, h]
  · simp [planted, update_of_ne e]
theorem planted_true {p : Place G} (h : Hon p) (w : Option Dig) :
    update (planted sh σ gv lf) (p, σ p, sh p) w = planted sh σ (update gv p w) lf := by
  funext y
  by_cases e : y = (p, σ p, sh p)
  · subst e; simp [planted, Genuine, h]
  · rw [update_of_ne e, planted, planted]
    split
    · rename_i t
      rw [update_of_ne]
      rintro rfl
      exact e (Prod.ext rfl (Prod.ext t.2.1 t.2.2))
    · rfl
theorem planted_over {p : Place G} (h : Hon p) (w : Option Dig) :
    planted sh σ gv (update lf (p, σ p, sh p) w) = planted sh σ gv lf := by
  funext y
  rw [planted, planted]
  split
  · rfl
  · rename_i t
    rw [update_of_ne]
    rintro rfl
    exact t ⟨h, rfl, rfl⟩
theorem planted_at {p : Place G} (h : Hon p) : planted sh σ gv lf (p, σ p, sh p) = gv p := if_pos ⟨h, rfl, rfl⟩

variable (sh T)
/-- The game's chance from the table that the notes give, averaged over the salts that the reduction has not drawn. -/
def Phi (n : Notes G) (q : Code G Prop) : ℝ≥0∞ := across n.salt fun σ => val Point.law q (lift sh T σ n.given n.leaf)
variable (hb : (x : Dealing.Move G) → υ → PMF (x.Reply × υ)) (u : υ)
/-- A step `P` of the game's host from the notes `n` is matched by a step `P'` of the reduction, up to `e`: results and new
notes meet `Post`, and the state `u` below the reduction stays. -/
def Sim (e : ℝ≥0∞) (n : Notes G) (P : Code G α) (P' : Prog (Dealing.Move G) Dealing.Move.Reply (α' × Notes G))
    (Post : α → α' × Notes G → Prop) : Prop :=
  ∀ (k : α → Code G Prop) (B : (α' × Notes G) × υ → ℝ≥0∞), (∀ a r, Post a r → Phi sh T r.2 (k a) ≤ B (r, u)) →
    Phi sh T n (P >>= k) ≤ mean (lawWith hb P' u) B + e
variable {sh T hb u} {e : ℝ≥0∞} {n : Notes G}
theorem Sim.bind {P : Code G α} {P' : Prog (Dealing.Move G) Dealing.Move.Reply (α' × Notes G)} {Post}
    {K : α → Code G β} {K' : α' × Notes G → Prog (Dealing.Move G) Dealing.Move.Reply (β' × Notes G)} {Post'}
    (h : Sim sh T hb u e n P P' Post) (h' : ∀ a r, Post a r → Sim sh T hb u 0 r.2 (K a) (K' r) Post') :
    Sim sh T hb u e n (P >>= K) (P' >>= K') Post' := fun k B hB => by
  rw [LawfulMonad.bind_assoc, mean_lawWith_seq]
  exact h _ (fun r => mean (lawWith hb (K' r.1) r.2) B) fun a r hp => by simpa using h' a r hp k B hB
theorem Sim.pure {a : α} {a' : α'} {n' : Notes G} {Post : α → α' × Notes G → Prop}
    (h : ∀ q, Phi sh T n q ≤ Phi sh T n' q) (hp : Post a (a', n')) :
    Sim sh T hb u 0 n (Pure.pure a) (Pure.pure (a', n')) Post := fun k B hB => by
  rw [pure_bind, mean_lawWith_pure, add_zero]; exact (h _).trans (hB a _ hp)
theorem Sim.mono {P : Code G α} {P' : Prog (Dealing.Move G) Dealing.Move.Reply (α' × Notes G)} {Post Post'}
    (h : Sim sh T hb u e n P P' Post) (hp : ∀ a r, Post a r → Post' a r) : Sim sh T hb u e n P P' Post' :=
  fun k B hB => h k B fun a r x => hB a r (hp a r x)

/-- A salt is read in the game, and drawn once by the reduction. -/
theorem sim_salt (p : Place G) : Sim sh T hb u 0 n (read (.salt p)) (saltAt p n) fun r r' =>
    r'.1 = r ∧ r'.2 = { n with salt := update n.salt p (some r) } ∧ ∀ r₀, n.salt p = some r₀ → r₀ = r := fun k B hB => by
  have e : Phi sh T n (read (.salt p) >>= k) =
      across n.salt fun σ => val Point.law (k (σ p)) (lift sh T σ n.given n.leaf) :=
    across_congr fun σ _ => val_some Point.law (z := .salt p) rfl k
  rw [e, add_zero, saltAt]
  rcases h : n.salt p with _ | r
  · simp only []
    rw [across_none h, mean_lawWith_sample_seq]
    refine mean_mono _ fun r _ => ?_
    rw [mean_lawWith_pure]
    refine le_trans (le_of_eq ?_) (hB r _ ⟨rfl, rfl, fun r₀ h₀ => by simp [h] at h₀⟩)
    exact across_congr fun σ t => by rw [t p r (by simp)]
  · simp only []
    rw [mean_lawWith_pure]
    refine le_trans (le_of_eq ?_) (hB r _ ⟨rfl, by rw [← h, update_eq_self], fun r₀ h₀ => by simpa [h] using h₀.symm⟩)
    exact across_congr fun σ t => by rw [t p r h]
/-- The leaf of a link between honest parties may be drawn before the game reads it. -/
theorem sim_early {p : Place G} (hp : Hon p) : Sim sh T hb u 0 n (pure ()) (givenAt p n) fun _ r' =>
    r'.2 = { n with given := update n.given p (some r'.1) } ∧ ∀ v₀, n.given p = some v₀ → v₀ = r'.1 := fun k B hB => by
  rw [pure_bind, add_zero, givenAt]
  rcases h : n.given p with _ | v
  · simp only []
    rw [mean_lawWith_sample_seq]
    have e : Phi sh T n (k ()) = mean (unif Dig) fun v => Phi sh T { n with given := update n.given p (some v) } (k ()) := by
      unfold Phi
      rw [← across_mean]
      refine across_congr fun σ _ => ?_
      rw [val_early Point.law (z := .leaf p (σ p) (sh p)) ((planted_at hp).trans h)]
      refine congrArg _ (funext fun v => ?_)
      rw [lift, tab_leaf, planted_true hp]; rfl
    rw [e]
    refine mean_mono _ fun v _ => ?_
    rw [mean_lawWith_pure]
    exact le_of_eq_of_le (by rfl) (hB () _ ⟨rfl, fun v₀ h₀ => by simp [h] at h₀⟩)
  · simp only []
    rw [mean_lawWith_pure]
    exact hB () (v, n) ⟨by rw [← h, update_eq_self], fun v₀ h₀ => by simpa [h] using h₀.symm⟩
end Freshet.Dealing.Showing
