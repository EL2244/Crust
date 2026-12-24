import Rime.BoundSessions.Proof.Agreement.KeyShellSpec
import Rime.BoundSessions.Proof.KeyGeneration.ShellEufSeed
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law W answer₁ base cell found priv partyOf serve)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (Forged lazy_le' leaves_fixed leaves_via plain_noDraw val_le_top)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Now Same answer_steady begin countable_below fixed_brought fixed_found found noDraw_base opening pl_check refused_fixed serve work_law)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}

variable (g : (z : Ora T ⊕ Cell G) → Below T z)
theorem fixed_ending (c : Agreement.Event) (f : Forgery G) (s : Now T) : ∃ (y : Option (Forged G)) (k : Option Dig), (s.2.forged.isSome → y.isSome) ∧
    fixed g (found f s) = .pure y ∧
    fixed g (ending c f s) = (fixed g ((raise ((game T c).last f s.1)).via base)).map fun b => ⟨b, k, y.isSome⟩ := by
  obtain ⟨y, e, h⟩ := fixed_found g f s
  have nd : NoDraw ((s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base) := by
    refine noDraw_via ?_ noDraw_base
    cases s.1.description
    · trivial
    · exact plain_noDraw (pl_check ..)
  refine ⟨y, (Hop.eval g ((s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base)).map (·.gid), h, e, ?_⟩
  simp only [ending, fixed_bind, e, PMF.pure_bind, fixed_eval g nd, fixed_pure]
  rfl
theorem seeded_le (hc : ∀ x, Countable (T.A x)) (c : Agreement.Event) (A : Attacker T) :
    (seeded T c).chance A ≤ (noted T c fun e _ => e.win ∨ e.forged).chance A := by
  have := countable_below hc
  rw [seeded, noted, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le' _ _ _ fun g => ?_)
  rw [(fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g, (fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g]
  have nd (i : Party G) {γ} (f : Key → γ) (d : γ) : NoDraw (if Honest i then f <$> cell (T := T) (.seed i .host) else pure d) := by
    split_ifs
    · exact fun _ => trivial
    · trivial
  rw [fixed_eval g (noDraw_bind (noDraw_each fun i => nd i _ _) fun _ => ?_), opening,
    fixed_eval g (noDraw_map _ (noDraw_each fun i => by simpa using nd i id 0)), avg_pure, avg_pure]
  swap
  · trivial
  have e : (fun i => (Hop.eval g (if Honest i then some <$> cell (T := T) (.seed i .host) else pure none)).map fun x => (G.W.identity.gen x).1) =
      fun i => if h : Honest i then some (G.W.identity.gen (Hop.eval g (if Honest i then cell (T := T) (.seed i .host) else pure 0))).1 else none := by
    funext i; split_ifs <;> rfl
  simp only [eval_bind, eval_map, eval_each, eval_pure, begin, e]
  refine val_le_top (Same g) (·.2.forged.isSome) (fun _ _ => PMF.coe_le_one ..) (fun a t h => ?_) (fun x t h r hr => ?_)
    (fun a s t h => ?_) (fun x s t F F' h one top rel => ?_) _ _ _ ⟨rfl, rfl, rfl, by simp, fun i h => by simp only [h, dif_pos, if_pos]; rfl⟩
  · obtain ⟨y, k, hy, -, e⟩ := fixed_ending g c a t
    rw [fixed_map, e, PMF.map_comp, map_true, ← avg_const (fixed g _) 1]
    exact congrArg _ (funext fun b => by simp [hy h, indB])
  · obtain ⟨y, e, -⟩ := refused_fixed g x
    rw [serve, if_pos (.inr h), Hop.via_map, fixed_map, e, PMF.pure_map] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  · obtain ⟨y, k, -, -, e⟩ := fixed_ending g c a t
    rw [fixed_map, e, PMF.map_comp, map_true, ← h.1, ← avg_true]
    exact avg_le_avg fun b _ => by cases b <;> simp [indB]
  · obtain rfl := h.1
    obtain ⟨y, e, e'⟩ := refused_fixed g x
    by_cases o : x.isOra
    · rw [serve, if_pos (.inl o), Hop.via_map, fixed_map, e, e' _ o, PMF.pure_map, avg_pure, avg_pure]; exact rel _ _ _ h
    obtain ⟨l, el⟩ := fixed_brought g t.1 x
    rw [serve, if_neg (by simp [o, h.2.1]), Hop.via_bind, fixed_bind, el, PMF.pure_bind]
    split
    · rw [Hop.via_map, fixed_map, e, PMF.pure_map, avg_pure, top _ _ rfl, ← avg_const (fixed g _) 1]; exact avg_le_avg fun _ _ => one _
    · obtain ⟨q, e₁, e₂, nf⟩ := work_law g x t h o
      have st := leaves_fixed g (leaves_via (if x.isOra then base else priv (partyOf t.1 x)) (answer_steady x t.1))
      rw [e₁, e₂, avg_map]
      refine avg_le_avg fun r hr => rel _ _ _ ?_
      have := st (r.1, r.2.1) (by rw [← answer₁, e₂]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
      exact ⟨rfl, nf r hr, this.1.trans h.2.2.1, this.2.2 h.2.2.2.1, fun i hi => (congrFun this.2.1 i).trans (h.2.2.2.2 i hi)⟩
end Rime.BoundSessions.Agreement.Keygen.Shell
