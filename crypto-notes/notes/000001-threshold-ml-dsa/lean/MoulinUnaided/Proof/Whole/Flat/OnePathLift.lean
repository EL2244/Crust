import MoulinUnaided.Proof.Whole.Flat.OneHost
import MoulinUnaided.Proof.Whole.Flat.OnePathStep
open Common MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Layout MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (atopHost atop_host)
open MoulinUnaided.Whole.Pairwise.OnHosts.Carry (Level Both go_both store_runs both_svc)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even (Equal Quiet carries_same reads_same free_same)
open MoulinUnaided.Whole.Committees.Wit (idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut under walk_right eval_walk comp_call comp_pure Fixed matrix Kinds turn_up listed_on listed_cut)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {α : Type} {s : Places} {k : Kit G} {last : α → State G → Moulin.Proof.Box.X Bool} {t : Pairwise.KemCode.Table}
  {Ω : Fixed (old s k last t)} {ρ : ℕ}
open _root_.Common (Tab lazyT Agrees)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem old_pass {x u z r z₁} (e : (taking (β := α) (settled k t) (Plan.Φ s k last t)).host (.act x) u = (·, u) <$> call (Sum.inl x))
    (w : Walk Ω ((old s k last t).host (.act x) (u, z)) (r, z₁)) : ∃ z₂, Walk (Parts.Sizes.Path.under Ω) (host₀ s k last t x z) (r, z₂) ∧ z₁ = (u, z₂) := by
  obtain ⟨⟨r, z₂⟩, w', e₂⟩ := (comp_call e).1 w
  cases e₂
  exact ⟨z₂, of_linked w', rfl⟩
theorem new_pass {x u z r z₂} (e : (registering (β := α) s k last).host (.inl (.act x)) u = (·, u) <$> call (Sum.inl (Sum.inl x)))
    (p : Walk (high Ω) ((linked s k last).host (.inl x) z) (r, z₂)) :
    Walk (raised Ω) ((game s k last).host (.inl (.act x)) (u, z)) (r, u, z₂) := (comp_call e).2 ⟨_, p, rfl⟩
variable (hΩ : Tabled Ω) (ok : k.Ok) (few : #(G.on ρ) ≤ 255)
include hΩ ok
theorem ora_step {c r z z₁ z'} (w : Walk (Parts.Sizes.Path.under Ω) (host₀ s k last t (.ora c) z) (r, z₁))
    (b : Level (B := Committees.OneWorld.net (settled k t) (Plan.Φ s k last t)) (B' := net s k last) (Λ := Committees.OneWorld.digests (settled k t) (Plan.Φ s k last t))
      (Λ' := closed (code s k last)) id (Equal (Unwritten s k last)) z z') :
    ∃ z₁', Level (B := Committees.OneWorld.net (settled k t) (Plan.Φ s k last t)) (B' := net s k last) (Λ := Committees.OneWorld.digests (settled k t) (Plan.Φ s k last t))
      (Λ' := closed (code s k last)) id (Equal (Unwritten s k last)) z₁ z₁' ∧
      (z₁' = z' ∨ ∃ x r', Walk (high Ω) ((linked s k last).host (.inl (.ora x)) z') (r', z₁')) := by
  obtain ⟨d, n, m, y, v⟩ := z
  obtain ⟨y', rfl, l⟩ := b
  replace w := walk_map.1 w
  obtain ⟨⟨a, u⟩, w, e⟩ := w
  cases e
  simp only [Pairwise.OnHosts.layer] at w
  split at w
  swap
  · cases w; exact ⟨_, ⟨y', rfl, l⟩, .inl rfl⟩
  rename_i fr
  obtain ⟨o, w₁, rfl⟩ := under_cmap.1 (show Walk.Under _ _ _ _ a u from w)
  clear w
  obtain ⟨⟨o', y₁⟩, w', e⟩ := walk_map.1 (under_ccall.1 w₁)
  clear w₁
  cases e
  replace w' := Carry.walk_inside.1 w'
  rcases c with _ | _ | q <;> try cases fr
  by_cases pl : Plain s k last (.free q)
  · obtain ⟨y₁', p, l'⟩ := free_same (Y := telling G) (keep := false) kept l w'
    refine ⟨_, ⟨y₁', rfl, l'⟩, .inr ⟨.free q, some o', linked_new hΩ ok trivial (Walk.map (a := ((some o', n), m, y₁', v)) _ ?_)⟩⟩
    simp only [Pairwise.OnHosts.layer]
    rw [if_pos (show (net s k last).free (.free q) from fr)]
    exact Walk.Under.cmap _ (Walk.Under.call ((Carry.walk_inside.2 (walk_code hΩ pl p)).map _))
  · obtain ⟨rho, e⟩ := not_forall.1 pl
    cases not_not.1 e
    obtain ⟨y₁', p, l'⟩ := free_same (Y := telling G) (keep := false) kept l w'
    rw [Answers.digests_free s k last rfl y' (host_ora _)] at p
    obtain ⟨_, -, e⟩ := walk_map.1 p
    cases e
    exact ⟨_, ⟨y', rfl, l'⟩, .inl rfl⟩
include few
theorem any_step {x r} {z z₁ : (old s k last t).σ} {z'} (w : Walk Ω ((old s k last t).host x z) (r, z₁)) (f : Fine ρ z₁) (b : Beside z z') :
    ∃ z₁', Beside z₁ z₁' ∧ (z₁' = z' ∨ ∃ x' r', Walk (raised Ω) ((game s k last).host x' z') (r', z₁')) := by
  have f₀ := fine_back w f
  rcases x with c | ⟨⟨l, y⟩, e⟩ | ⟨a, j, i⟩ | ⟨a, c, y⟩ | c | _ | ⟨j, i, o, a, c⟩
  · exact (take_step hΩ ok w b).imp fun _ h => ⟨h.2, .inr ⟨_, _, h.1⟩⟩
  · obtain ⟨_, z₁', p, -, b'⟩ := go_step hΩ ok few w f₀ b
    exact ⟨z₁', b', .inr ⟨_, _, p⟩⟩
  all_goals
    obtain ⟨u, d, n, m, y, v⟩ := z
    obtain ⟨u', z'⟩ := z'
    obtain ⟨rfl, b⟩ : u' = u ∧ _ := b
  rotate_left 2
  · obtain ⟨z₂, w', rfl⟩ := old_pass rfl w
    obtain ⟨z₂', l, rfl | ⟨x, r', p⟩⟩ := ora_step hΩ ok w' b
    · exact ⟨(u', z₂'), ⟨rfl, l⟩, .inl rfl⟩
    · exact ⟨(u', z₂'), ⟨rfl, l⟩, .inr ⟨.inl (.act (.ora x)), r', new_pass rfl p⟩⟩
  · cases (comp_pure (L := taking (β := α) (settled k t) (Plan.Φ s k last t)) (b := ((), u')) rfl).1 w
    exact ⟨_, ⟨rfl, b⟩, .inl rfl⟩
  all_goals
    obtain ⟨y', rfl, l⟩ := b
    obtain ⟨z₂, w', rfl⟩ := old_pass rfl w
    obtain ⟨⟨_, m₁, y₁, v₁⟩, w₁, e₂⟩ := walk_map.1 w'
    clear w w' f
    cases e₂
  · obtain ⟨p, rfl, rfl⟩ := store_step hΩ ok (p' := Pairwise.OnHosts.layer (k.K.at t) k.nb true d.pk
      (d.table · |>.1) (.aside j i o a c) n) (Carry.Both.ite (.svc _ fun _ => .svc _ fun _ => .ret _) (.ret _)) w₁ l
    exact ⟨_, ⟨rfl, y', rfl, l⟩, .inr ⟨.inl (.act (.aside j i o a c)), _,
      new_pass rfl (linked_new hΩ ok trivial (Walk.map _ p))⟩⟩
  · obtain ⟨p, rfl, rfl⟩ := store_step hΩ ok (p' := Pairwise.OnHosts.layer (k.K.at t) k.nb true d.pk
      (d.table · |>.1) (.key a j i) n) (.svc _ fun _ => .ret _) w₁ l
    exact ⟨_, ⟨rfl, y', rfl, l⟩, .inr ⟨.inl (.act (.key a j i)), _,
      new_pass rfl (linked_new hΩ ok trivial (Walk.map _ p))⟩⟩
  · obtain ⟨p, rfl, rfl⟩ := store_step hΩ ok (p' := Pairwise.OnHosts.layer (k.K.at t) k.nb true d.pk
      (d.table · |>.1) (.outside a c _) n) (Carry.Both.ite (.svc _ fun _ => .ret _) (.ret _)) w₁ l
    exact ⟨_, ⟨rfl, y', rfl, l⟩, .inr ⟨.inl (.act (.outside a c _)), _,
      new_pass rfl (linked_new hΩ ok trivial (Walk.map _ p))⟩⟩
end MoulinUnaided.Whole.Real.Path
