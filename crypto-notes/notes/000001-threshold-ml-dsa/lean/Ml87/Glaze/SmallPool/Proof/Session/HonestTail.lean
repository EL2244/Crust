import Ml87.Glaze.SmallPool.Proof.Places
import Ml87.Glaze.Joined.Proof.Engine.HonestMain
-- At the constants of ML-DSA-87.
/-! # A path that passes List passes on each list, toss and view, if the toss of the final check weighs nothing

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Setup PartyProg Steps Got Sent Quiet Heard Results Task Var Cell run_lift_bind)
open Moulin.Engine.Hiding (ends_bind ends_true ends_pure ends_iff)
open MoulinUnaided.Engine.Witness.Enter (Stop)
variable {G : Setup} {α β : Type}

variable {D : Moulin.Engine.Scene G} {j : Moulin.Engine.Party G} {σ : Var → Fp} {given : Moulin.Engine.Dealt} {K : Closing G}
theorem trace_rounds (hD : D.t.to = none) {A} (q : Pool A) (cells) {m k} : ∀ (l : List (Sent G × Got G)) t h seen,
    Trace (D.shows j σ given (q.rounds cells l.length t) h seen >>= K).run l (.inr (m, k)) → ∃ t h seen, (D.shows j σ given (q.rounds cells 0 t) h seen >>= K).run = .ask (.send m) k
  | [], t, h, seen, tr => by
    obtain ⟨_, _, e, -⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD [] _ h seen
    cases tr with | stop s => exact ⟨t, h, seen, by erw [e] at s ⊢; cases hop_send s; rfl⟩
  | x :: l, t, h, seen, tr => by
    obtain ⟨_, _, e, -, -, n⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD _ _ h seen
    cases tr with
    | fly s tr =>
      erw [e] at s; cases hop_send s
      rw [n] at tr; split at tr
      · exact trace_rounds hD q cells l _ _ _ tr
      · cases tr.dead
/-- **From List on.** A member's path passes on other replies at List, Toss and Link, with the same shares and formulas. -/
theorem tail_free [Cap] {Γ : Setting} {C} {D : Moulin.Engine.Scene (setup Γ C)} (ht : D.t.to = none) (hL : D.L = layout D.t) {j x pre m₀ r₀ y₁ y₂ post κ}
    (len : pre.length = 3 + (pool D.t).R) (tr : Trace (D.party j x).run (pre ++ (m₀, r₀) :: y₁ :: y₂ :: post) (.inl (some κ))) (zero : ∀ y ∈ post, y.2.coin = (0, 0, 1, 0)) :
    (∀ y ∈ post.head?, y.1.body = {}) ∧ ∃ k₀, Trace (D.party j x).run pre (.inr (m₀, k₀)) ∧ ∀ r₀ r₁ r₂ : Got _, 4 * (order D.t).quartets ≤ r₂.body.vals.length →
      ∃ m₁ k₁ m₂ k₂ κ', k₀ r₀ = .ask (.send m₁) k₁ ∧ k₁ r₁ = .ask (.send m₂) k₂ ∧ (Calm m₁ ∧ m₁.echo = none) ∧ (Calm m₂ ∧ m₂.echo = none) ∧
        Trace (k₂ r₂) post (.inl (some κ')) ∧ κ'.σ = κ.σ ∧ κ'.out.map (·.held) = κ.out.map (·.held) := by
  obtain ⟨k₀, t₀, t₁⟩ := tr.split
  rcases pre with _ | ⟨⟨m1, r1⟩, _ | ⟨⟨m2, r2⟩, _ | ⟨⟨m3, r3⟩, pre⟩⟩⟩ <;> try (simp at len; omega)
  have whole := t₀
  cases t₀ with | fly s1 t₀ => ?_
  cases t₀ with | fly s2 t₀ => ?_
  cases t₀ with | fly s3 t₀ => ?_
  obtain e | ⟨D', σ, given, K, hD, cl, e⟩ := (((ahead_party D ht x).hop s1 r1).hop s2 r2).hop s3 r3 <;> rw [e] at t₀
  · cases t₀.dead
  have hD' : D'.t.to = none := hD ▸ ht
  set q := pool D.t
  have run : D.L.run r3.body.cells r3.g = q.rounds r3.body.cells pre.length [] := by
    rcases run_cases D.t r3.body.cells r3.g with e | e <;> rw [← hL] at e
    · rw [e, Moulin.Engine.Scene.shows, LawfulMonad.pure_bind, cl.none] at t₀
      cases t₀.dead
    · rw [e, show pre.length = q.R by simp only [List.length_cons] at len; omega]
  rw [run] at t₀
  obtain ⟨t, h, seen, e₀⟩ := trace_rounds hD' q _ _ _ _ _ t₀
  have walk (r₀ r₁ r₂ : Got _) : ∃ m₁ k₁ m₂ k₂, k₀ r₀ = .ask (.send m₁) k₁ ∧ k₁ r₁ = .ask (.send m₂) k₂ ∧ (Calm m₁ ∧ m₁.echo = none) ∧ (Calm m₂ ∧ m₂.echo = none) ∧
      ∃ h' seen', k₂ r₂ = if (4 * (order D.t).quartets) ≤ r₂.body.vals.length then (K (some ⟨r₂.body.vals.drop (4 * (order D.t).quartets), q.held r3.body.cells t⟩, h', seen')).run else .ret none := by
    obtain ⟨_, _, a₀, -, -, n₀⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' [] _ h seen
    erw [e₀] at a₀; cases a₀
    obtain ⟨m₁, k₁, a₁, c₁, c₁', n₁⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' [] _ ⟨h.g, h.y, r₀.body.vals⟩ (seen ++ ([] : List Form).zip r₀.body.vals)
    obtain ⟨m₂, k₂, a₂, c₂, c₂', n₂⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' (q.links r3.body.cells t r₁.body.vals)
      (fun h' => .done (some ⟨h'.v.drop (4 * (order D.t).quartets), q.held r3.body.cells t⟩)) ⟨h.g, h.y, r₁.body.vals⟩ (seen ++ ([] : List Form).zip r₀.body.vals ++ ([] : List Form).zip r₁.body.vals)
    refine ⟨m₁, k₁, m₂, k₂, ((n₀ r₀).trans (if_pos (Nat.zero_le _))).trans a₁, ((n₁ r₁).trans (if_pos (Nat.zero_le _))).trans a₂, ⟨c₁, c₁'⟩, ⟨c₂, c₂'⟩, ⟨h.g, h.y, r₂.body.vals⟩,
      seen ++ ([] : List Form).zip r₀.body.vals ++ ([] : List Form).zip r₁.body.vals ++ (q.links r3.body.cells t r₁.body.vals).zip r₂.body.vals, (n₂ r₂).trans ?_⟩
    rw [q.length_links, Moulin.Engine.Scene.shows, LawfulMonad.pure_bind]
  obtain ⟨_, _, _, _, a₁, a₂, -, -, h', seen', a₃⟩ := walk r₀ y₁.2 y₂.2
  rw [a₁] at t₁
  cases t₁ with | fly s t₁ => ?_
  cases hop_send s
  rw [a₂] at t₁
  cases t₁ with | fly s t₁ => ?_
  cases hop_send s
  rw [a₃] at t₁
  split at t₁
  swap; · cases t₁.dead
  obtain ⟨body, free⟩ := cl.loose _ _ _ _ _ t₁ zero
  refine ⟨body, k₀, whole, fun r₀ r₁ r₂ long => ?_⟩
  obtain ⟨m₁, k₁, m₂, k₂, b₁, b₂, c₁, c₂, h'', seen'', b₃⟩ := walk r₀ r₁ r₂
  obtain ⟨κ', t'⟩ := free ⟨r₂.body.vals.drop (4 * (order D.t).quartets), q.held r3.body.cells t⟩ h'' seen''
  exact ⟨m₁, k₁, m₂, k₂, κ', b₁, b₂, c₁, c₂, by rw [b₃, if_pos long]; exact t', (cl.ends _ _ _ _ _ t').1.trans (cl.ends _ _ _ _ _ t₁).1.symm,
    by rw [(cl.ends _ _ _ _ _ t').2, (cl.ends _ _ _ _ _ t₁).2]; rfl⟩

end Glaze.Game.Joined.OnEngine.Squares
