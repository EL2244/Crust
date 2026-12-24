import Gyre.Async.Proof.Strong.IdealKeep
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {α β : Type}

def Outer.start (o : Outer) : World := ⟨[], .init, ⟨fun _ => prepare o.k.A, [], [], false⟩⟩
theorem may_unif {o : Outer} [Fintype β] [Nonempty β] {f : β → Game.Sim α} {w r} (h : o.May (o.run (Coin.unif β >>= f) w) r) :
    ∃ b, o.May (o.run (f b) w) r := by
  rw [run_bind] at h
  obtain ⟨a, k1, k2⟩ := may_bind.1 h
  unfold Coin.unif at k1
  obtain ⟨j, k1⟩ := may_coin k1
  rw [may_ret.1 k1] at k2
  exact ⟨_, k2⟩
theorem mark_cases (p : Game.Setup L) (u : Public) (H) (m : Rec L) (l : Log) (f : Forgery) : (mark p u H m l f).ct = [] ∨
    ∃ j < p.NG, Fresh u H m l f j ∧ (mark p u H m l f).ct.length = j + 1 := by
  unfold mark
  dsimp only
  split
  · rename_i h
    exact .inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2, List.length_replicate⟩
  · exact .inl rfl
attribute [local irreducible] Circuit.verify Shows in
theorem fresh_wins {o : Outer} (hk : o.u.key o.ω o.k.t = o.k) {m : Rec L} {w : World} (h : Tracks o m w) {f : Forgery}
    (hf : Fresh o.u o.H m w.l f o.i) : probH o.H (winsStrongly o.k.rho o.k.A o.k.t (f, w.s)) = 1 := by
  obtain ⟨κ, h1, h2, h3⟩ := hf
  rw [← h.order] at h1
  rw [(h.key κ h1).1, (h.key κ h1).2, hk] at h2 h3
  have out : f ∉ w.s.made := fun hm => by
    obtain ⟨κ', j, msg, k1, k2, -, -, k3⟩ := h.made f hm
    obtain rfl : κ' = κ := Option.some.inj (k2.symm.trans h1)
    exact h3 j msg k1 k3
  simp only [winsStrongly, out, not_false_eq_true, decide_true, Bool.and_true, bind_pure]
  exact (ENNReal.toReal_eq_one_iff _).1 h2

variable [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
attribute [local irreducible] prepare Setup.answer in
theorem tracks_core {o : Outer} (u : Public) {r} (h : o.May (o.run (core H p S 𝒜 u) o.start) r) : Tracks o r.1.2 r.2 := by
  unfold core at h
  obtain ⟨a, h1⟩ := may_unif h
  obtain ⟨b, h2⟩ := may_unif h1
  obtain ⟨c, h3⟩ := may_unif h2
  obtain ⟨d, h4⟩ := may_unif h3
  obtain ⟨e, h5⟩ := may_unif h4
  refine tracks_serve p u H _ _ _ _ _ (𝒜 u) _ _ ⟨rfl, fun κ k => ?_, fun _ _ _ => rfl, fun j rd _ k => ?_, fun f k => ?_⟩ h5
  · exact nomatch k
  · exact (dAt_ne (dAt_prepare o.k.A) rd k).elim
  · exact nomatch k
attribute [local irreducible] core mark winsStrongly prepare many Circuit.respond noted in
theorem place_le (o : Outer) (hk : o.u.key o.ω o.k.t = o.k) :
    probH o.H ((Prod.fst <$> (marker p o.H S 𝒜 o.u).serve o.mid .init).serve o.top o.start.s >>= fun r =>
        pure (decide (r.1.ct.length = o.i + 1))) ≤
      probH o.H ((Prod.fst <$> (p.sim o.H S 𝒜 o.u).serve o.mid .init).serve o.top o.start.s >>=
        winsStrongly o.k.rho o.k.A o.k.t) := by
  have e1 : ((Prod.fst <$> (marker p o.H S 𝒜 o.u).serve o.mid .init).serve o.top o.start.s >>= fun r =>
      (pure (decide (r.1.ct.length = o.i + 1)) : Coin.P Bool)) = o.run (core o.H p S 𝒜 o.u) o.start >>= fun r =>
        pure (decide ((mark p o.u o.H r.1.2 r.2.l r.1.1).ct.length = o.i + 1)) := by
    simp only [marker_core, serve_map, Functor.map_map, bind_map_left, Outer.run, Outer.start]
  have e2 : ((Prod.fst <$> (p.sim o.H S 𝒜 o.u).serve o.mid .init).serve o.top o.start.s >>=
      winsStrongly o.k.rho o.k.A o.k.t) = o.run (core o.H p S 𝒜 o.u) o.start >>= fun r =>
        winsStrongly o.k.rho o.k.A o.k.t (r.1.1, r.2.s) := by
    have e : p.sim o.H S 𝒜 o.u = Prod.fst <$> Prod.fst <$> (core o.H p S 𝒜 o.u).serve noted [] := by
      rw [noted_fst, sim_core]
    rw [e]
    simp only [serve_map, Functor.map_map, bind_map_left, Outer.run, Outer.start]
  rw [e1, e2]
  refine probH_bind_le fun r hr => ?_
  by_cases hm : (mark p o.u o.H r.1.2 r.2.l r.1.1).ct.length = o.i + 1
  · rcases mark_cases p o.u o.H r.1.2 r.2.l r.1.1 with e | ⟨j, -, hj, e⟩
    · rw [e] at hm
      cases hm
    · obtain rfl : j = o.i := Nat.succ_injective (e.symm.trans hm)
      rw [fresh_wins hk (tracks_core p o.H S 𝒜 o.u hr) hj]
      exact probH_le_one _
  · rw [decide_eq_false hm, probH_pure]
    exact zero_le
attribute [local irreducible] Coin.unif Arith.box prepare finish Circuit.setup many marker Setup.sim Circuit.respond winsStrongly in
theorem mark_le (i : ℕ) :
    PrH H (keyed (fun _ _ _ r => pure (decide (r.1.ct.length = i + 1))) Ex (routed Ex (marker p H S 𝒜) i)) ≤
      PrH H (keyed winsStrongly Ex (routed Ex (p.sim H S 𝒜) i)) := by
  rw [PrH_eq, PrH_eq]
  refine ENNReal.toReal_mono (probH_ne_top _) ?_
  unfold keyed
  refine probH_bind_le fun rho _ => probH_bind_le fun s1 _ => probH_bind_le fun s2 _ => ?_
  generalize (Ex rho).app s1 + s2 = t
  simp only [play, bind_assoc, id, routed, serve_unif]
  rw [probH, probH, distH_call_bind, distH_call_bind, ← probH, ← probH]
  refine probH_bind_le fun B _ => probH_bind_le fun h _ => probH_bind_le fun ω _ => ?_
  exact place_le p S 𝒜 ⟨H, (B, Function.update h ω rho, Ex), i, ω, ⟨rho, Ex rho, t⟩, s1⟩
    (by simp only [Public.key, Function.update_self])
theorem leaf_of_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)}
    {z : Coin.Prog Q R α} : ∀ {s : σ} {r : α × σ}, Arith.Leaf (z.serve h s) r → Arith.Leaf z r.1 := by
  induction z with
  | ret a => intro s r k; rw [leaf_pure.1 k]; exact .ret a
  | coin n f ih => intro s r k; obtain ⟨j, k⟩ := Base.leaf_coin.1 k; exact .coin j (ih j k)
  | ask x f ih => intro s r k; obtain ⟨a, -, k⟩ := leaf_bind.1 k; exact .ask a.1 (ih _ k)
attribute [local irreducible] Coin.unif many marker mark core in
theorem marked_le : PrH H (do world (fun _ => none) Ex (marker p H S 𝒜) marked (← Coin.unif Com)) ≤
    ∑ i ∈ Finset.range p.NG, PrH H (do
      world (fun _ => none) Ex (marker p H S 𝒜) (fun _ _ g => pure (decide (g.ct.length = i + 1))) (← Coin.unif Com)) := by
  simp only [PrH_eq]
  rw [← ENNReal.toReal_sum fun _ _ => probH_ne_top _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => probH_ne_top _) ?_
  unfold world
  refine Level.prob_sum _ (fun B _ T => Level.prob_sum _ (fun h _ T => Level.prob_sum _ (fun r hr T => ?_) T) T) _
  have hl := leaf_of_served hr
  rw [marker_core] at hl
  obtain ⟨a, -, e⟩ := leaf_map.1 hl
  obtain ⟨g, z⟩ := r
  dsimp only at e ⊢
  rcases mark_cases p (B, h, Ex) H a.1.2 a.2 a.1.1 with e0 | ⟨j, hj, -, e0⟩
  · rw [← e] at e0
    simp [marked, e0, prob, Coin.law]
  · rw [← e] at e0
    refine (prob_le_one _ _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hj)))
    simp [e0, prob, Coin.law]
end Gyre.Async.Strong
