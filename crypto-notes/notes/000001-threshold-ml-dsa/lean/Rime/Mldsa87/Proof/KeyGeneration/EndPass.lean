import Rime.Mldsa87.Proof.KeyGeneration.EndWorth
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g₁ : (z : _) → Below T z} {g : (z : _) → Both T z}
  {b : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem discard_bind {α β : Type} (p : Act T α) (f : Unit → Act T β) : discard p >>= f = p >>= fun _ => f () := by
  simp [discard, map_const]
theorem mapM_get {ι α : Type} {f : ι → Option α} : ∀ {l : List ι} {r : List α}, l.mapM f = some r → ∀ (n : ℕ) a, l[n]? = some a →
    ∃ y, f a = some y ∧ r[n]? = some y
  | [], r, h, n, a, e => by simp at e
  | a :: l, r, h, n, a', e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    cases n with
    | zero => obtain rfl : a = a' := by simpa using e
              exact ⟨x, hx, rfl⟩
    | succ n => simpa using mapM_get hy n a' (by simpa using e)
theorem starOf_noDraw (s : Box' T) (a) : NoDraw (starOf s a).run := by
  unfold starOf must
  simp only [discard_bind]
  exact noDraw_optionBind (by split_ifs <;> trivial) fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => trivial
theorem starOf_honest {s : Box' T} {a m} (h : Hop.eval g₁ (starOf s a).run = some m) : Honest a := by
  by_contra e; simp [starOf, must, e] at h
theorem keyOf_eq (s : Box' T) (a) : keyOf 13 s a = starOf s a >>= fun _ => up (cell (.rootKey a)) := by simp [keyOf, discard_bind]
theorem keyOf_noDraw (s : Box' T) (a) : NoDraw (keyOf 13 s a).run := by
  rw [keyOf_eq]; exact noDraw_optionBind (starOf_noDraw s a) fun _ _ => trivial
theorem keyOf_eval {s : Box' T} {a k} (h : Hop.eval g₁ (keyOf 13 s a).run = some k) :
    k = g₁ (.inr (.rootKey a)) ∧ ∃ m, Hop.eval g₁ (starOf s a).run = some m := by
  rw [keyOf_eq, eval_optionBind] at h
  obtain ⟨m, e, e'⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨(Option.some.inj e').symm, m, e⟩
theorem guessKid_sim (I : Inv C' ld g₁ g b vs d) (a k) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.guessKid a k)) (finish C' ld (.guessKid a k) (b, vs)) :=
  sim_of I _ fun _ _ _ => worthO_must_le fun h => absurd h.2 (lt_irrefl _)
theorem guessSi_sim (I : Inv C' ld g₁ g b vs d) (x) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.guessSi x)) (finish C' ld (.guessSi x) (b, vs)) :=
  sim_of I _ fun _ _ _ => worthO_got_le fun _ _ => worthO_must_le fun h => absurd h.2 (lt_irrefl _)
theorem quit_sim (I : Inv C' ld g₁ g b vs d) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.quit)) (finish C' ld (.quit) (b, vs)) :=
  sim_of I _ fun _ _ _ => (avg_pure ..).le.trans zero_le
theorem vs_sim (I : Inv C' ld g₁ g b vs d) (a) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.vs a)) (finish C' ld (.vs a) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_sure (keyOf_noDraw _ a) fun k e => by
    rw [worthO_pure, (keyOf_eval e).1, ← I.ks, ← I.vs]
    exact (le _ _ _ I).trans (avg_pure _ F').ge
theorem tries_sim (I : Inv C' ld g₁ g b vs d) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.tries)) (finish C' ld (.tries) (b, vs)) :=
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
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, by cases r <;> rfl, I.seen, by simp [i], I.hid, fun x => absurd x s, I.img, I.sent⟩
    simpa [merge, i, fixed, sample] using this
theorem load_sim (I : Inv C' ld g₁ g b vs d) (i E k) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.load i E k)) (finish C' ld (.load i E k) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_got_le fun y (h : d.star = some y) => worthO_got_le fun x hx => worthO_got_le fun img hi =>
    worthO_got_le fun v hv => worthO_must_le fun (m : Honest i ∧ d.shares i = none) => worthO_must_le fun m' => by
    subst hx
    rw [(I.seen v hv).2, ← I.A] at m'
    simp only [finish, worthO_pure, ran_map, avg_map]
    erw [ran_down]; simp only [Dealt.answer, h, I.img img hi, m, and_self, if_true, if_pos m', fixed_pure, avg_map, avg_pure]
    have := le (some true) b { d with shares := update d.shares i (some (if i ∈ C'.1 then E else update E C' x.2, k)) }
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, I.seen, I.image, I.hid, I.shown, I.img, I.sent⟩
    simpa [merge, starImage, h, I.img img hi] using this
theorem name_sim (I : Inv C' ld g₁ g b vs d) (gid v) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.name gid v)) (finish C' ld (.name gid v) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_got_le fun img hi => worthO_got_le fun y hy => worthO_must_le fun m => worthO_sure
    (noDraw_optionMapM fun j => by
      split_ifs
      · exact noDraw_bind (keyOf_noDraw _ j) fun | none => trivial | some _ => trivial
      · trivial) fun l hl => by
    have m₁ : d.group = none ∧ ∀ i, Honest i → (d.shares i).isSome := ⟨m.1, m.2.1⟩
    have e : (fun j : Party G => l.getD j none) = fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen (d.ks j)).1 else v j := by
      funext j
      obtain ⟨y, k, k'⟩ := mapM_get ((eval_optionMapM ..).symm.trans hl) j j (by simp [parties])
      rw [List.getD_eq_getElem?_getD, k', Option.getD_some]
      split_ifs at k ⊢
      · rw [eval_optionMap] at k
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
        rw [(keyOf_eval hu).1, I.ks]
      · exact (Option.some.inj k).symm
    simp only [finish, worthO_pure, ran_map, avg_map]
    erw [ran_down]; simp only [Dealt.answer, I.img img hi, if_pos m₁, fixed_pure, avg_map, avg_pure]
    have := le (some ()) b { d with group := some ⟨gid, d.rho, d.A, img, fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen (d.ks j)).1 else v j⟩ }
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, I.seen, I.image, I.hid, I.shown, I.img, fun _ => m.2.2⟩
    rw [e, (I.seen y hy).1, (I.seen y hy).2, ← I.A, ← I.rho]
    simpa [merge, starImage, I.img img hi] using this
end Rime.Mldsa87.Keygen.Ending
