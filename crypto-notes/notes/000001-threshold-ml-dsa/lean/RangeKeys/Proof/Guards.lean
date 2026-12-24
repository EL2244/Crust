import RangeKeys.Proof.GuardsCount
import RangeKeys.Proof.GuardsStep
import Common.Tools.Encoding
/-! # The hop `Guards` -/
noncomputable section
namespace RangeKeys.Guard
open Common Common.Hop ShortLived Classical Finset Function Clash
open scoped ENNReal
variable {G : Setting} {α : Type} (E : Fin G.f ↪ Party G) (g : (z : Cell G) → Cell.Ans G z)

abbrev Held (G : Setting) := ((Rho × Mat) × Pairs G) × State G × Shown G
def Good (u : Held G) : Prop := Inv u.1.1 u.2.1 ∧ AllTied g u.1.1 u.2.1
/-- The host of a game with the given way to meet needs. -/
def hostBy (M : Ideal G) (x : Move G) (u : Held G) : Prog (Cell G) (Cell.Ans G) (x.Reply × Held G) :=
  (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> raise ((host u.1.1 x u.2.1).serve (meetAll cellH M u.1.1.2 u.1.2) u.2.2)
theorem raise_host {I' α' : Type} (src start) (M : Ideal G) (last : Rho × Mat → Keys G → Forgery G → State G → Under _ _ α') (x) (u : Held G) :
    raise ((around (I' := I') (Cell.law G) src cellH start M last).host x u) = hostBy M x u :=
  (congrArg raise (around_host ..)).trans (raise_map ..)
theorem true_meet (A k) (y : Need G ⊕ Party G × Bytes) (u) :
    ∀ r ∈ (fixed g (raise (meetAll cellH (meetI E false) A k y u))).support, trueA g y r.1 := by
  rcases y with y | y
  · cases y with
    | hash x => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
    | sealed e => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
    | _ => exact fun _ _ => trivial
  · exact fun _ _ => trivial
theorem good_step (x : Move G) (u : Held G) (h : Good g u) : ∀ r ∈ (fixed g (hostBy (meetI E false) x u)).support, Good g r.2 := by
  intro r hr
  rw [hostBy, fixed_map, raise_serve] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (host_tied h.1 h.2 x).fixed (true_meet E g _ _) _ y hy
theorem same_step (x : Move G) (u : Held G) : fixed g (hostBy (meetS E) x u) = fixed g (hostBy (meetI E false) x u) := by
  rw [hostBy, hostBy, fixed_map, fixed_map, raise_serve, raise_serve]
  refine congrArg _ (fixed_serve_congr (fun y v => ?_) _ _)
  rcases y with y | y
  · cases h : isTest (.inl y)
    · simp only [meetAll, meetS_plain E _ h, meetI_plain E _ _ h]
    · cases y <;> first | exact absurd h Bool.false_ne_true | skip
      simp only [meetAll, meetS_test, meetI_test, raise_map, fixed_map]; rfl
  · rfl
theorem split_step (x : Move G) (u : Held G) (h : Good g u) :
    fixed g (hostBy (meetI E false) x u) = fixed g (hostBy (meetI E true) x u) ∨
      ¬ x.isHash ∧ Hits g watched marked (hostBy (meetS E) x u) := by
  have plain (c : (host u.1.1 x u.2.1).Calls isTest 0) :
      fixed g (hostBy (meetI E false) x u) = fixed g (hostBy (meetI E true) x u) := by
    rw [hostBy, hostBy, serve_unmarked (fun _ => meetAll_plain E _ _) c]
  cases x with
  | hash y => exact .inl (plain (Prog.Calls.call_zero rfl 0).map)
  | commit e op => exact .inl (plain (Prog.Calls.call_zero rfl 0).map)
  | sign i m => exact .inl (plain (Prog.Calls.ite (Prog.Calls.call_zero rfl 0).map trivial))
  | ask κ l x =>
    by_cases c : l ∈ G.C
    · exact .inl (plain (by simp only [host, c, if_true]; trivial))
    · simp only [hostBy, host, c, if_false, fixed_map]
      exact (act_split E _ _ _ h.1 h.2 x).imp (congrArg _) fun y => ⟨by simp [Move.isHash], y.map _⟩

/-! ## The last step -/
theorem fixed_hashes (p : P α) : fixed g (raise (p.via (cellH (G := G) (R' := Nothing)))) = fixed (hashOf g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
theorem facts_mu (H : Bytes → Out) (a pub) (f : Forgery G) : ∀ x ∈ (fixed (V := fun _ => Out) H (facts a pub f)).support,
    x.mu = take 64 (H (take 64 (H f.pk.encode) ++ f.msg)) := by
  intro x hx
  simp only [facts, fixed_bind] at hx
  obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨m, hm, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  rw [(PMF.mem_support_pure_iff _ _).1 hx, (PMF.mem_support_pure_iff _ _).1 hm]
def verdict (b : Bool) (f : Forgery G) (u : Held G) : Prog (Cell G) (Cell.Ans G) Bool :=
  raise ((fun x => decide (Core b u.1.1 f x u.2.1)) <$> (facts u.1.1 (fun j => (u.1.2 j).1) f).via cellH)
theorem last_step (f : Forgery G) (u : Held G) (h : Good g u) :
    fixed g (verdict false f u) true ≤ fixed g (verdict true f u) true ∨ Hits g watched marked (raise (lastS u.1.1 f u.2.1)) := by
  by_cases c : ∃ m, m ≠ f.msg ∧ ∃ κ l v r t, (u.2.1.proc κ l).req v = some r ∧ r.msg = m ∧ r.mu = muOf g f.pk.encode f.msg ∧
      (u.2.1.proc κ l).t = some t ∧ (PK.of u.1.1 t).encode = f.pk.encode
  · obtain ⟨ne, κ, l, v, r, t, h1, h2, h3, h4, h5⟩ := epsilon_spec c
    have e := (h.2 κ l).req v r t h1 h4
    rw [h3, h5, h2] at e
    refine .inr (Hits.of_asked (z := .inl (take 64 (hashOf g f.pk.encode) ++ f.msg))
      (z' := .inl (take 64 (hashOf g f.pk.encode) ++ twin u.1.1 f u.2.1 (muOf g f.pk.encode f.msg)))
      (fun _ _ _ => trivial) (by simp [lastS, raise, cellH, hashOf]) (by simp [lastS, raise, cellH, hashOf, muOf]) rfl rfl
      (fun x => ne (List.append_cancel_left (Sum.inl.inj x)).symm) e)
  · refine .inl ?_
    simp only [verdict, raise_map, fixed_map, fixed_hashes, map_true]
    refine avg_le_avg fun x hx => ?_
    by_cases k : Core false u.1.1 f x u.2.1
    · obtain ⟨κ, l₀, t₀, k1, k2, k3⟩ := k.2.2
      have : Core true u.1.1 f x u.2.1 := ⟨k.1, k.2.1, κ, l₀, t₀, k1, k2, lt_of_le_of_lt (card_le_card fun y hy => by
        simp only [if_true, Bool.false_eq_true, if_false, State.heldAt, State.heldOn, mem_filter] at hy ⊢
        obtain ⟨⟨h0, l, π, r, t, h1, h2, h3, h4⟩, h5⟩ := hy
        refine ⟨⟨h0, l, π, r, t, h1, by_contra fun ne => c ⟨r.msg, ne, _, l, _, r, t, h1.2.1, rfl, ?_, h3, h4⟩, h3, h4⟩, h5⟩
        exact h2.trans (facts_mu _ _ _ f x hx)) k3⟩
      simp [k, this]
    · simp [k, indB]
instance (z : Cell G) : Countable (Cell.Ans G z) := by
  rcases z with _ | (_ | _ | _ | _ | _) <;> infer_instance
theorem first_good : ∀ y ∈ (fixed g (raise ((spyGame E).first ()))).support, Good g y.2 := by
  intro y hy
  simp only [spyGame, around, raise_bind, fixed_bind] at hy
  obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  exact ⟨inv_empty, fun _ _ => ⟨fun _ _ _ h => by simp [State.empty] at h, fun _ _ _ h => by simp [State.empty] at h⟩⟩
theorem ideal_chance (b : Bool) (𝒜 : Adversary G) : (idealGame E b).chance 𝒜 =
    (lazy (Cell.law G) (Hop.play (raise ((spyGame E).first ())) (hostBy (meetI E b)) (verdict b) 𝒜) (fun _ => none) true).toReal := by
  rw [chance_eq, Game.play]
  congr 4
  funext x u; exact raise_host ..
theorem _root_.RangeKeys.guards : Guards := by
  intro G E w hG 𝒜 n m v hA hv
  rw [ideal_chance, ideal_chance]
  have : ∀ z, Countable ((spyGame E).V z) := fun z : Cell G => inferInstanceAs (Countable (Cell.Ans G z))
  refine (until_clash (spyGame E) Move.isHash watched marked (hostBy (meetI E false)) (hostBy (meetI E true)) (verdict false)
    (verdict true) Good (first_good E) (fun g x u => ?_) (good_step E) (fun g x u h => ?_) (fun g f u => last_step g f u) 𝒜).trans
    (add_le_add le_rfl ((((collides _ _ _ _ (spyGame E) Move.isHash watched 𝒜).2 v 2 _ (spy_profile E) hv).1 _ marked _
      (by positivity) (spread E)).1 (spy_own hG 𝒜 m hA.1)))
  · exact (congrArg (fixed g) (raise_host ..)).trans (same_step E g x u)
  · exact (split_step E g x u h).imp_right fun y => ⟨y.1, (raise_host ..).symm ▸ y.2⟩
end RangeKeys.Guard
