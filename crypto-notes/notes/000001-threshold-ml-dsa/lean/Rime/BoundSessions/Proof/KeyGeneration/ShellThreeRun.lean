import Rime.BoundSessions.Proof.KeyGeneration.ShellFourCase
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunList
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (serve_bind')
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.Four
export Rime.Keygen.Shell.Four (map_at)
end Rime.BoundSessions.Keygen.Shell.Four
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open Placed)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.Three
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One Rime.BoundSessions.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {b : Box' T} {F : Kept T}
  {p : Description G} {D : Data G} {α : Type}
theorem real_parcel {q q' : Past G} {s₂ e₂ E z y x w s₂' e₂' E' z' y' x' w'} (a : Apart mark F.2) (u : Member g F p D q s₂ e₂ E z y x w)
    (u' : Member g F p D q' s₂' e₂' E' z' y' x' w') (l : q.i < q'.i) :
    z' q.i = (outOf (plainly g) q.i q.sigma q.rs D.V₂ q'.i (D.e₂ q'.i).ek).1 ∧ (encOf (plainly g) q.sigma D.V₂ q'.i (D.e₂ q'.i).ek).2 =
      G.W.kem.dec (G.W.kem.gen (at' g (.draw q'.sigma D.V₁ .kem))).2 (encOf (plainly g) q.sigma D.V₂ q'.i (D.e₂ q'.i).ek).1 := by
  have t := u'.at₄.three.test.2.1 q.i (by simp [below, l])
  have m : q'.i ∈ above q.i := by simp [above, l]
  rw [← u.third] at t; dsimp only [Shell.third, thirdOf] at t
  rw [map_at _ m, u.view.1, u.view.2.1, u'.view.2.1, u.two] at t
  have h1 := u.at₄.three.two.noted.has (u.ran.1.2 ((ran_two u.ran.1).2.2.1 _ m).2) rfl
  have h2 := u'.at₄.three.noted.has (u'.ran.2.2 ((ran_three u'.ran.2).1 q.i (by simp [below, l])).2) rfl
  have k1 := u.at₄.three.two.noted.has (u.ran.1.2 ((ran_two u.ran.1).2.2.1 _ m).1) rfl
  have k2 := u'.at₄.three.noted.has (u'.ran.2.2 ((ran_three u'.ran.2).1 q.i (by simp [below, l])).1) rfl
  have v : view₂ (reads g q.i) (view₁ (plainly g) p D.e₁) (fun j => (e₂ j).1) = D.V₂ := u.view.2.1
  rw [v, u.two] at h1 k1
  rw [u.view.1, u'.view.2.1] at h2 k2
  have := h1.same a h2 (congrArg some (Option.some.inj t))
  simp only [Point.tag.injEq] at this
  have e := k1.same a k2 (congrArg some this.1)
  simp only [Point.pair.injEq] at e
  obtain ⟨e1, -, -, -, e2⟩ := e
  exact ⟨Prod.ext e2.symm this.2.symm, e1.trans (congrArg _ e2.symm)⟩
theorem forM_won {ι : Type} {l : List ι} {f : ι → W T Unit} {k : Unit → W T α}
    (h : ∀ a ∈ l, wr g C' ld (f a) b = some ((), b) ∨ ∀ y ∈ (fixed g ((f a).run.serve (answer C' ld 0) b)).support, y.2.won)
    (e : ∃ a ∈ l, ∀ y ∈ (fixed g ((f a).run.serve (answer C' ld 0) b)).support, y.2.won) :
    ∀ y ∈ (fixed g ((l.forM f >>= k).run.serve (answer C' ld 0) b)).support, y.2.won := by
  induction l with
  | nil => obtain ⟨_, n, -⟩ := e; cases n
  | cons a l ih =>
    rw [show (a :: l).forM f = f a >>= fun _ => l.forM f from rfl, LawfulMonad.bind_assoc]
    by_cases n : ∀ y ∈ (fixed g ((f a).run.serve (answer C' ld 0) b)).support, y.2.won
    · intro y hy
      obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1
        (((congrArg (fixed g) (serve_bind' (answer C' ld 0) (f a).run _ b)).trans (fixed_bind ..)) ▸ hy)
      exact won_stays _ _ (n x hx) y hy
    · rw [Shell.Four.fixed_then ((h a (.head _)).resolve_right n)]
      obtain ⟨c, hc, w⟩ := e
      rcases hc with _ | ⟨_, hc⟩
      · exact absurd w n
      · exact ih (fun c hc => h c (.tail _ hc)) ⟨c, hc, w⟩
theorem run_three {R : Run G} {σ rs V₁ V₂ rho sid e₁ k' mine e z} (o : Open b) (t : Placed b R.ms i (R.ms i)) (a : On.Has g b (R.ms i) σ rs)
    (hk : b.kem (R.ms i) = some V₁) (ts : Test₃ (plainly g) p i σ V₁ V₂ e₁ mine e z) (all : ∀ j, Honest j → (R.three j).isSome)
    (kp : (∀ a, Honest a → ∀ x ∈ R.three a, x.1 = e a ∧ (a < i → x.2[(above a).idxOf i]? = some (z a))) ∧ ∀ e' ∈ R.e₃, e' = e)
    (same : ∀ a y, Honest a → b.sent a i = some y → y.2.1 = G.W.kem.dec (G.W.kem.gen (at' g (.draw σ V₁ .kem))).2 y.1)
    (l : i = ld → dealtBy i ≠ [] ∧ b.si = none ∧ ∃ ims y, b.image = some (V₂, ims, y) ∧ (e i).images = some y) (pv : Party G → Dig × Dig) :
    let got := (below i).map fun j => if Honest j then (R.rest j i, (0 : Dig × Dig)) else gotOf (plainly g) i σ V₁ V₂ j (z j)
    let x := fourOf (plainly g) i rs V₂ (view₃ (plainly g) V₂ e) pv
    (∀ j, j ≠ i → if Honest j then ∃ y, b.sent (min i j) (max i j) = some y ∧ pOf g y (min i j) (max i j) = (pv j).2
      else ((got[j.val]?.map (·.2)).getD (k' j)).2 = (pv j).2) →
    ∃ tk ps, (∀ j ∈ tk, j = i ∨ j ∈ b.taken) ∧ (∀ n ∈ ps, n = R.ms i ∨ n ∈ b.past) ∧
    wr g C' ld (onRun C' ld p i (R.ms i) R (.three 0 0 V₁ V₂ e₁ rho sid k' mine) (.three e z)) b =
      some ((.four x, some (.four 0 0 V₂ (view₃ (plainly g) V₂ e) rho sid e
        (fun j => ((got[j.val]?.map (·.2)).getD (k' j)).1) (fun j => (got[j.val]?.map (·.1)).getD []) x),
        { R with e₃ := e, shown := R.shown || i = ld }),
        { b with taken := tk, past := ps, si := if i = ld then siAt (plainly g) i rs V₂ else b.si
                 listed := if i = ld then some fun j => (e j).images else b.listed }) := by
  intro got x hv
  have locks {l : List (Party G)} (hl : ∀ j ∈ l, j ≠ i) (b₁ : Box' T) (o₁ : Open b₁) (s₁ : b₁.sent = b.sent) :
      wr g C' ld (l.mapM fun j => (if Honest j then OptionT.mk (call (Op.lock (min i j) (max i j) (view₃ (plainly g) V₂ e)))
        else text i (R.ms i) (H (.lock ((got[j.val]?.map (·.2)).getD (k' j)).2 (view₃ (plainly g) V₂ e))) : W T Seed)) b₁ =
      some (l.map fun j => at' g (.lock (pv j).2 (view₃ (plainly g) V₂ e)), b₁) := wr_mapM fun j hj => by
    have := hv j (hl j hj)
    split_ifs at this ⊢ with h
    · obtain ⟨y, y1, y2⟩ := this
      have hi := t.2.2.1
      rw [op_lock o₁ ⟨by rcases min_choice i j with c | c <;> rwa [c], by rcases max_choice i j with c | c <;> rwa [c],
        min_lt_max.2 (hl j hj).symm⟩ (s₁ ▸ y1), y2]
    · rw [text_H (x := .lock ..) trivial, this]
  have up : ∀ j ∈ above i, j ≠ i := fun j hj => ne_of_gt (by simpa [above] using hj)
  have top (b₁ : Box' T) (o₁ : Open b₁) (s₁ : b₁.sent = b.sent) (si : Seed) : wr g C' ld (do
      pure [unlock si (← (above i).mapM fun j => (if Honest j then OptionT.mk (call (Op.lock (min i j) (max i j) (view₃ (plainly g) V₂ e)))
        else text i (R.ms i) (H (.lock ((got[j.val]?.map (·.2)).getD (k' j)).2 (view₃ (plainly g) V₂ e))) : W T Seed))] : W T (List Seed)) b₁ =
      some ([unlock si ((above i).map fun j => at' g (.lock (pv j).2 (view₃ (plainly g) V₂ e)))], b₁) := wr_then (locks up b₁ o₁ s₁)
  have down : ∀ j ∈ dealers i, j ≠ i := fun j hj => ne_of_lt (by simpa [below] using (List.mem_filter.1 hj).1)
  let st (pre : List (Party G)) : Box' T := { b with taken := ((pre.filter fun j => ¬ Honest j).reverse.map fun _ => i) ++ b.taken }
  have loop := wr_loop (g := g) (C' := C') (ld := ld) (f := fun j => if Honest j then pure (R.rest j i, (0 : Dig × Dig)) else do
      let s ← OptionT.mk (call (Op.take i j V₂ (z j).1))
      text i (R.ms i) do
        test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (z j).2)))
        let x := hide (z j).2 (← H (.pad s)); test ((e₁ j).deal j i = some (← H (.dealDigest (at' g (.description p)) j i x))); pure (x, ← H (.give s), s))
    (v := fun j => if Honest j then (R.rest j i, (0 : Dig × Dig)) else gotOf (plainly g) i σ V₁ V₂ j (z j)) st (below i) [] fun pre j post e' => by
    have m : j ∈ below i := by rw [show below i = _ from e']; simp
    by_cases h : Honest j
    · have : st (pre ++ [j]) = st pre := by simp [st, List.filter_append, h]
      rw [if_pos h, if_pos h, this]; rfl
    · have : st (pre ++ [j]) = { st pre with taken := i :: (st pre).taken } := by simp [st, List.filter_append, h, List.replicate_succ]
      rw [if_neg h, if_neg h, this, wr_then (op_take (s := st pre) (by exact o) (by exact a) (by exact t.1) t.2.2.1 (by exact hk) h fun c y hc e n => n ▸ same c y hc e),
        text_bind, wr_then (text_H (x := .tag ..) trivial), text_bind,
        wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos (by exact ts.2.1 j m)]; rfl)), text_bind,
        wr_then (text_H (x := .pad _) trivial), text_bind, wr_then (text_H (x := .dealDigest ..) trivial), text_bind,
        wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos (by exact ts.2.2.2 j m)]; rfl)), text_bind,
        wr_then (text_H (x := .give _) trivial)]
      rfl
  have tk : ∀ j ∈ (st (below i)).taken, j = i ∨ j ∈ b.taken := fun j hj => by
    rcases List.mem_append.1 hj with n | n
    · obtain ⟨_, -, n⟩ := List.mem_map.1 n; exact .inl n.symm
    · exact .inr n
  simp only [onRun]
  rw [wr_then (text_H (x := .description p) trivial), wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos ts.1]; rfl)),
    wr_then (wr_forM fun c _ => by rw [if_neg fun n => by simpa [n.2] using all c n.1]; rfl), wr_then (wr_keep kp _)]
  have loop' := loop
  rw [show st [] = b from rfl, List.nil_append] at loop'
  rw [wr_then loop', text_bind, LawfulMonad.bind_assoc,
    wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos ts.2.2.1]; rfl)),
    wr_then ((text_pub (pub_view ..) i).trans (by rw [eval_view]; rfl))]
  by_cases n : i = ld
  · subst n
    obtain ⟨l1, l2, ims, y, l3, l4⟩ := l rfl
    refine ⟨_, b.past, tk, fun _ => .inr, ?_⟩
    rw [if_pos rfl, wr_then ((wr_map _ _ _).trans (congrArg (Option.map _)
      (op_showSi (s := st (below i)) (σ := σ) (rs := rs) (by exact o) (by exact a) (by exact t.1) t.2.2.1 (by exact l3) (by exact ⟨l2, l4⟩))))]
    refine (wr_then (top _ (by exact o) (by rfl) _)).trans ((wr_then (locks down _ (by exact o) (by rfl))).trans ?_)
    simp only [x, fourOf, siAt, if_neg l1, if_true]; rfl
  · rw [if_neg n]
    by_cases c : dealtBy i = []
    · refine ⟨_, b.past, tk, fun _ => .inr, ?_⟩
      rw [if_pos c]
      refine (wr_then (wr_pure _ _)).trans ((wr_then (wr_pure _ _)).trans ((wr_then (locks down _ (by exact o) (by rfl))).trans ?_))
      simp only [x, fourOf, siAt, if_pos c, if_neg n]; rfl
    · refine ⟨_, R.ms i :: b.past, tk, by simp, ?_⟩
      rw [if_neg c, text_map, wr_then ((wr_map _ _ _).trans (congrArg (Option.map _)
        (text_si (s := st (below i)) (σ := σ) (rs := rs) (by exact o) (by exact a) (by exact t) n 0 V₂)))]
      refine (wr_then (top _ (by exact o) (by rfl) _)).trans ((wr_then (locks down _ (by exact o) (by rfl))).trans ?_)
      simp only [x, fourOf, siAt, if_neg c, if_neg n]; rfl
end Rime.BoundSessions.Keygen.Shell.Three
