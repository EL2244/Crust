import Rime.Estimates.Repair.Proof.KeyGeneration.EndWorth
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Still.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g₁ : (z : _) → Below T z} {g : (z : _) → Both T z}
  {b : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem discard_bind {α β : Type} (p : Act T α) (f : Unit → Act T β) : discard p >>= f = p >>= fun _ => f () := by
  simp [discard, map_const]
theorem starOf_noDraw (s : Box' T) (a) : NoDraw (starOf s a).run := by
  unfold starOf must
  simp only [discard_bind]
  exact noDraw_optionBind (by split_ifs <;> trivial) fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => trivial
theorem guessSi_sim (I : Inv C' ld g b vs d) (x) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.guessSi x)) (finish C' ld (.guessSi x) (b, vs)) :=
  sim_of I _ fun _ _ _ => worthO_got_le fun _ _ => worthO_must_le fun h => absurd h.2 (lt_irrefl _)
theorem quit_sim (I : Inv C' ld g b vs d) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.quit)) (finish C' ld (.quit) (b, vs)) :=
  sim_of I _ fun _ _ _ => (avg_pure ..).le.trans zero_le
theorem tries_sim (I : Inv C' ld g b vs d) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.tries)) (finish C' ld (.tries) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_must_le fun (h : d.star = none) => worthO_sure (starOf_noDraw _ _) fun _ _ => worthO_got_le fun _ _ => by
    have i : b.image = none := by
      rcases e : b.image with _ | x
      · rfl
      · obtain ⟨⟨E, hE⟩, -⟩ := I.image x e; simp [h] at hE
    have s : ¬ b.si.isSome := fun s => by obtain ⟨x, _, _, e, -⟩ := I.shown s; simp [i] at e
    simp only [Nat.reduceLeDiff, if_true, finish, worthO_bind, worthO_up, worthO_pure, ran_map, avg_map]
    erw [ran_down]; simp only [Dealt.answer, h, if_true, fixed_map, avg_map]
    refine avg_le_avg fun r _ => ?_
    have := le (some (r.map (·.1))) { b with piece := some ((r.map (·.1)).map (·, 0)) } { d with star := some r }
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, by cases r <;> rfl, I.seen, by simp [i], I.hid, fun x => absurd x s, I.img, I.clean⟩
    simpa [merge, i, fixed, sample] using this
theorem load_sim (I : Inv C' ld g b vs d) (i E k seed) :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.load i E k seed)) (finish C' ld (.load i E k seed) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_got_le fun y (h : d.star = some y) => worthO_got_le fun x hx => worthO_got_le fun img hi =>
    worthO_got_le fun v hv => worthO_must_le fun (m : Honest i ∧ d.shares i = none) => worthO_must_le fun m' => worthO_must_le fun _ => by
    subst hx
    rw [(I.seen v hv).2, ← I.A] at m'
    simp only [finish, worthO_pure, ran_map, avg_map]
    erw [ran_down]; simp only [Dealt.answer, h, I.img img hi, m, and_self, if_true, if_pos m', fixed_pure, avg_map, avg_pure]
    have := le (some true) { b with seeds := b.seeds ++ ((held i).filter (· ∉ cover C')).map fun C => (C, seed C) }
      { d with shares := update d.shares i (some (if i ∈ C'.1 then E else update E C' x.2, k)) }
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.piece, I.seen, I.image, I.hid, I.shown, I.img,
        fun a n => (update_of_ne (f := d.shares) (by rintro rfl; exact n m.1) _).trans (I.clean a n)⟩
    simpa [merge, starImage, h, I.img img hi] using this
end Rime.Estimates.Repair.Still.Keygen.Ending
