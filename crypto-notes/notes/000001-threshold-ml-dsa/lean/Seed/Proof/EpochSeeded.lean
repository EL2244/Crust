import Seed.Proof.EpochSeededSim
import Seed.Proof.EpochSeededGuess
import Seed.Proof.EpochRealTermsTools
/-! # An epoch with the phase's secrets hashed from the process's seed -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open scoped ENNReal
variable {w : World} {Φ : Type} [Fintype Φ] [Nonempty Φ] {seeds : Bool}

theorem only_drawn {P : w.Call → Prop} (h1 : ∀ π, P (.phaseSeed π) ∧ P (.seed (.processSeed π)))
    (h2 : ∀ n i, P (.look (.peek (.seed n i)))) (T : w.Oracles Φ) (φ X) (x : w.Seeded Φ) (hx : ∀ y, x = .play y → P y)
    (s) : Only P (drawnHost T φ X x s) := by
  have k : ∀ a i v, Only P (known φ a i v) := fun a i v => (only_mapM (fun π => (only_call (h1 π).1).map _) _).map _
  cases x with
  | play y => cases y <;> exact (only_call (hx _ rfl)).map _
  | phase => exact (only_mapM (fun π => (only_call (h1 π).2).map _) _).map _
  | key => exact (k ..).map _
  | batch =>
    cases s with
    | none => trivial
    | some r =>
      refine (k ..).bind fun o => ?_
      cases o
      exacts [trivial, only_ite _ ((only_call (h2 ..)).map _) trivial]
  | seedOf π => exact (only_call (h1 π).1).map _
variable (seeds) in
def simRep (ω : All w Φ) (xs : List (w.Seeded Φ)) (x : w.Seeded Φ) : x.Reply := (simC seeds ω x (simSt seeds ω xs)).1
theorem play_eq (𝒜 : w.SAdversary Φ) (E : Bool → w.KeysDraws → KeysOpen.State w.Lb w.keys w.Dg → Prop) :
    play seeds (toDrawn 𝒜) (fun b e σ => E b e σ.2) = (Tree.prob (simRep seeds) 𝒜
      fun a ω xs => E a ω.1.2 (simSt seeds ω xs).2.2.2).toReal := by
  have h := chance_joined (D := Own w Φ) (σ := fun _ => Option w.Run) inferInstance
    (fun y : w.Seeds × w.KeysDraws => outer (lax seeds y)) ((none, false), ([], {}))
    (fun _ t => drawnHost t.2.2 t.1 t.2.1) (fun _ => none) (fun _ r => r.1) (simC seeds) (fun z x s t =>
      law_exec (only_drawn (P := fun _ => True) (fun _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) _ _ _ x
        (fun _ _ => trivial) s) t) 𝒜 (toDrawn 𝒜) (fun _ => rfl) fun a y u => E a y.2 u.2.2
  rw [Tree.chance_any] at h
  exact (chance_inner (lax seeds) _ _).trans h

variable (hl : w.keys.keys.limit = w.f)
include hl
theorem sim_path {ω : All w Φ} {r : Option w.Run} {xs} (h : ∀ ys, ys <:+ xs → (simSt seeds ω ys).1 = none ∨
    (simSt seeds ω ys).1 = r) : let u := simSt seeds ω xs; let v := midSt seeds (swapR r ω) xs
    u.1 = u.2.1.1 ∧ Inv (phaseKeys ω.1.1.1) ω.1.1.2 u.2.1.1 u.2.2 ∧ v.1 = u.2.1 ∧
      Near (phaseKeys ω.1.1.1) ω.1.1.2 v.2 u.2.2 := by
  induction xs with
  | nil => exact ⟨rfl, ⟨fun _ => ⟨rfl, fun _ _ _ => List.not_mem_nil⟩, nofun⟩, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, b, c, d⟩ := ih fun ys e => h ys (e.trans (List.suffix_cons _ _))
    obtain ⟨-, g1, g2, g3, g4, -⟩ := sim_step (seeds := seeds) hl (h xs (List.suffix_cons _ _)) a b c d x
    exact ⟨g1, g2, g3, g4⟩
/-- The named run stays, and the game's invariant holds. -/
theorem sim_keeps (ω : All w Φ) (xs) : let u := simSt seeds ω xs
    (u.1 = u.2.1.1 ∧ Inv (phaseKeys ω.1.1.1) ω.1.1.2 u.2.1.1 u.2.2) ∧
      ∀ ys, ys <:+ xs → (simSt seeds ω ys).1 = none ∨ (simSt seeds ω ys).1 = u.1 := by
  induction xs with
  | nil => exact ⟨⟨rfl, fun _ => ⟨rfl, fun _ _ _ => List.not_mem_nil⟩, nofun⟩, fun _ e => .inl (by
      rw [List.suffix_nil.1 e]; rfl)⟩
  | cons x xs ih =>
    obtain ⟨-, g1, g2, -, -, g5⟩ := sim_step (seeds := seeds) hl (.inr rfl) ih.1.1 ih.1.2 rfl ⟨rfl, rfl, rfl⟩ x
    refine ⟨⟨g1, g2⟩, fun ys e => ?_⟩
    rcases List.suffix_cons_iff.1 e with rfl | e
    · exact .inr rfl
    refine (ih.2 ys e).elim .inl fun c => ?_
    cases k : (simSt seeds ω xs).1 with
    | none => exact .inl (c.trans k)
    | some s => exact .inr ((c.trans k).trans (g5 s k).symm)
/-- ω with other batch seeds. -/
def other (ω : All w Φ) (sd : w.Name → Zp → w.Bs) (X : w.Pr → w.Name → w.Bs) : All w Φ :=
  ((ω.1.1, reseed ω.1.2 sd), ω.2.1, X, ω.2.2.2)
theorem early_same (ω : All w Φ) (sd X x) {u : St w} (i1 : u.1.1 = none)
    (i2 : Inv (phaseKeys ω.1.1.1) ω.1.1.2 u.1.1 u.2) :
    simC seeds (other ω sd X) x (none, u) = simC seeds ω x (none, u) := by
  have one : ∀ y (v : St w), v.1.1 = none → Inv (phaseKeys ω.1.1.1) ω.1.1.2 v.1.1 v.2 →
      outer (lax seeds (ω.1.1, reseed ω.1.2 sd)) y v = outer (lax seeds ω.1) y v := fun y ⟨⟨_, n⟩, σ⟩ a b => by
    cases a
    exact congrArg (fun o => (o.1.1, o.1.2, o.2)) (blind (b.unset rfl).1 y sd)
  have same : drawnHost ω.2.2.2 ω.2.1 X x none = drawnHost ω.2.2.2 ω.2.1 ω.2.2.1 x none := by
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> rfl
  suffices exec (outer (lax seeds (ω.1.1, reseed ω.1.2 sd))) (drawnHost ω.2.2.2 ω.2.1 ω.2.2.1 x none) u =
      exec (outer (lax seeds ω.1)) (drawnHost ω.2.2.2 ω.2.1 ω.2.2.1 x none) u by
    simp only [simC, other, same, this]
  by_cases c : ∀ r v, x ≠ .play (.start r v)
  · obtain ⟨a, b, -⟩ := exec_rel (h := outer (lax seeds (ω.1.1, reseed ω.1.2 sd))) (h' := outer (lax seeds ω.1))
      (P := fun y => ∀ r v, y ≠ .start r v)
      (Rel := fun v v' => v = v' ∧ v.1.1 = none ∧ Inv (phaseKeys ω.1.1.1) ω.1.1.2 v.1.1 v.2)
      (fun y hy v _ ⟨a, b, d⟩ => by
        subst a
        rw [one y v b d]
        exact ⟨rfl, rfl, (front_other hy _ _).trans b, inv_front hl d y⟩)
      (only_drawn (fun _ => ⟨nofun, nofun⟩) (fun _ _ => nofun) ω.2.2.2 ω.2.1 ω.2.2.1 x
        (fun y e r v (g : y = _) => c r v (e.trans (congrArg _ g))) none) ⟨rfl, i1, i2⟩
    exact Prod.ext a b
  · obtain ⟨r, v, rfl⟩ : ∃ r v, x = .play (.start r v) := by simpa using c
    exact congrArg (fun o : Bool × St w => ((o.1, if o.1 then some r else none), o.2)) (one (.start r v) u i1 i2)
/-- The named run does not depend on batch seeds. -/
theorem named_same (ω : All w Φ) (sd X xs) : (simSt seeds (other ω sd X) xs).1 = (simSt seeds ω xs).1 ∧
    ((simSt seeds ω xs).1 = none → simSt seeds (other ω sd X) xs = simSt seeds ω xs) := by
  induction xs with
  | nil => simp only [simSt, run, List.foldr_nil, implies_true, and_self]
  | cons x xs ih =>
    rcases Option.eq_none_or_eq_some (simSt seeds ω xs).1 with k | ⟨s, k⟩
    · obtain ⟨i1, i2⟩ := (sim_keeps (seeds := seeds) hl ω xs).1
      have e : simSt seeds (other ω sd X) (x :: xs) = simSt seeds ω (x :: xs) := by
        change (simC seeds (other ω sd X) x (simSt seeds (other ω sd X) xs)).2 = (simC seeds ω x (simSt seeds ω xs)).2
        rw [ih.2 k]
        generalize simSt seeds ω xs = u at k i1 i2
        obtain ⟨_, u⟩ := u
        cases k
        rw [early_same hl ω sd X x i1.symm i2]
      exact ⟨congrArg Prod.fst e, fun _ => e⟩
    · have a := ((sim_keeps (seeds := seeds) hl ω (x :: xs)).2 xs (List.suffix_cons _ _)).resolve_left
        fun c => nomatch k.symm.trans c
      have b := ((sim_keeps (seeds := seeds) hl (other ω sd X) (x :: xs)).2 xs (List.suffix_cons _ _)).resolve_left
        fun c => nomatch (ih.1.trans k).symm.trans c
      exact ⟨b.symm.trans (ih.1.trans a), fun c => nomatch (k.symm.trans a).trans c⟩
theorem sim_eq (𝒜 : w.SAdversary Φ) (E : Bool → w.KeysDraws → KeysOpen.State w.Lb w.keys w.Dg → Prop)
    (hE : ∀ b e sd σ, E b (reseed e sd) σ ↔ E b e σ) :
    (Tree.prob (simRep seeds) 𝒜 fun a ω xs => E a ω.1.2 (simSt seeds ω xs).2.2.2).toReal =
      (Tree.prob (midRep seeds) 𝒜 fun a ω xs => E a ω.1.2 (midSt seeds ω xs).2.2).toReal := by
  have le : ∀ E : Bool → w.KeysDraws → KeysOpen.State w.Lb w.keys w.Dg → Prop,
      (∀ b e sd σ, E b (reseed e sd) σ ↔ E b e σ) →
      (Tree.prob (simRep seeds) 𝒜 fun a ω xs => E a ω.1.2 (simSt seeds ω xs).2.2.2).toReal ≤
        (Tree.prob (midRep seeds) 𝒜 fun a ω xs => E a ω.1.2 (midSt seeds ω xs).2.2).toReal := fun E hE => by
    have := Tree.good_le (rep := midRep seeds) (ideal := simRep seeds) (good := fun _ _ => True)
      (fun xs ω => swapR (simSt seeds ω xs).1 ω) (fun xs ω _ ω' _ e => ?_) (fun xs ω _ x ys e => ?_)
      (E₂ := fun a ω xs => E a ω.1.2 (simSt seeds ω xs).2.2.2)
      (E₁ := fun a ω xs => E a ω.1.2 (midSt seeds ω xs).2.2) (fun a xs ω _ g => ?_) 𝒜
    · simp only [and_true] at this
      exact ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) this
    · have n : ∀ ω : All w Φ, (simSt seeds (swapR (simSt seeds ω xs).1 ω) xs).1 = (simSt seeds ω xs).1 :=
        fun ω => (named_same hl ω _ _ xs).1
      dsimp only at e
      have r : (simSt seeds ω xs).1 = (simSt seeds ω' xs).1 := by rw [← n ω, e, n ω']
      rw [r] at e
      exact (swapR_invol _).injective e
    · have e' := (List.suffix_cons x ys).trans e
      have k := (sim_keeps (seeds := seeds) hl ω xs).2
      obtain ⟨a, b, c, d⟩ := sim_path hl fun zs z => k zs (z.trans e')
      exact (sim_step hl (k ys e') a b c d x).1
    · obtain ⟨-, -, -, d⟩ := sim_path hl (sim_keeps (seeds := seeds) hl ω xs).2
      rw [← d.2.2]
      exact (hE ..).2 g
  have a := le E hE
  have b := le (fun a e σ => ¬ E a e σ) fun _ _ _ _ => not_congr (hE ..)
  rw [Tree.toReal_not, Tree.toReal_not] at b
  linarith
omit hl

theorem drawn_costs {L : ℕ} (hL : Session.Real.Restarts w.seed L) {v : w.Call → ℕ} {c : ℕ}
    (h1 : ∀ π, v (.phaseSeed π) ≤ c ∧ v (.seed (.processSeed π)) ≤ c) (h2 : ∀ n i, v (.look (.peek (.seed n i))) ≤ c)
    (T : w.Oracles Φ) (φ X) (x : w.Seeded Φ) (s) {m} (h3 : (L + 1) * c ≤ m) (hx : ∀ y, x = .play y → v y ≤ m) :
    Costs v (drawnHost T φ X x s) m := by
  have len : ∀ a i, (atPoint a i).length ≤ L := fun a i => (length_toList _).trans_le (few_at hL a i)
  have k : ∀ a i u, Costs v (known φ a i u) (L * c) := fun a i u => ((costs_mapM _ fun π =>
    (costs_call (h1 π).1).map).mono (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (len a i)))).map
  have m1 : L * c + c ≤ m := by rwa [add_mul, one_mul] at h3
  cases x with
  | play y => cases y <;> exact (costs_call (hx _ rfl)).map
  | phase a i u =>
    exact ((costs_mapM _ fun π => (costs_call (h1 π).2).map).mono
      ((Nat.mul_le_mul_right _ (len a i)).trans (by omega))).map
  | key => exact ((k ..).mono (by omega)).map
  | batch =>
    cases s with
    | none => exact costs_pure _
    | some r =>
      refine ((k ..).bind (b := c) fun o => ?_).mono m1
      cases o
      exacts [costs_pure _, costs_ite (costs_call (h2 ..)).map (costs_pure _)]
  | seedOf π => exact (costs_call ((h1 π).1.trans (by omega))).map
variable (w Φ) in
theorem _root_.Seed.EpochReal.World.seededClaim : w.SeededClaim Φ := by
  refine ⟨fun _ _ _ => Iff.rfl, fun L hL hl 𝒜 => ⟨fun q hq => ⟨.sample_bind fun t => .map (Costs.calls
    (costs_serve (fun x s => drawn_costs (c := 1) hL (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ => le_rfl) _ _ _ x s le_rfl
      fun _ _ => by simp) hq _)), fun seeds E hE => ?_⟩, fun o n h1 h2 hn => .sample_bind fun t => .map (one_mul n ▸
    Costs.calls (costs_serve (k := 1) (fun x s => drawn_costs (c := 0) hL (fun π => by simp [h1 π])
      (fun n i => by simp [h2 n i]) _ _ _ x s (Nat.zero_le _) fun y e => by subst e; simp) hn _))⟩⟩
  rw [play_eq, sim_eq hl 𝒜 E hE]
  have g0 : (Fintype.card Φ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := ENNReal.toReal_mono (by finiteness) (badP_le seeds hL 𝒜 hq)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_inv] at this
  refine (real_close seeds 𝒜 E).trans ((Tree.toReal_or' ..).trans (add_le_add (badG_le seeds hL 𝒜 hq)
    (this.trans_eq ?_)))
  ring
end Seed.EpochReal.World.Grow
