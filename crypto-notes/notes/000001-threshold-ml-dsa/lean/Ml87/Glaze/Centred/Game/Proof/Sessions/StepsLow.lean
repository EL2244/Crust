import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoops
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsLow` at the constants of ML-DSA-87.
/-! # Sessions: how the low layer acts on cells that are drawn at once -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The host of the middle layer. -/
abbrev lowHost := under now (celled U Z g N d a)
variable {U Z} in
/-- Started attempts stay, with their nonces and scores. -/
def Grown (c c' : Core U Z) : Prop := ∀ m z, c.1.1 m = some z → ∃ z', c'.1.1 m = some z' ∧
  (∀ l y, z.drawn l = some y → z'.drawn l = some y) ∧ ∀ l y, z.scores l = some y → z'.scores l = some y
variable {U Z} in
theorem Grown.refl (c : Core U Z) : Grown c c := fun _ z h => ⟨z, h, fun _ _ h => h, fun _ _ h => h⟩
variable {U Z} in
theorem Grown.trans {c c' c'' : Core U Z} (h : Grown c c') (h' : Grown c' c'') : Grown c c'' := fun m z e =>
  let ⟨z', e', h1, h2⟩ := h m z e; let ⟨z'', e'', h3, h4⟩ := h' m z' e'
  ⟨z'', e'', fun l y h => h3 l y (h1 l y h), fun l y h => h4 l y (h2 l y h)⟩
variable {U Z} in
theorem Grown.update {c : Core U Z} {m : ℕ} {z' : (Γ.test U Z).Slot} (k l) (h : ∀ z, c.1.1 m = some z →
    (∀ l y, z.drawn l = some y → z'.drawn l = some y) ∧ ∀ l y, z.scores l = some y → z'.scores l = some y) :
    Grown c ((update c.1.1 m (some z'), k), l) := fun m' z e => by
  by_cases c : m' = m
  · subst c; exact ⟨z', update_on, h z e⟩
  · exact ⟨z, (update_off c).trans e, fun _ _ h => h, fun _ _ h => h⟩
variable (c : Core U Z) (t : Track Γ) (st : Stock Γ)
theorem low_hash (x) : lowHost U Z g N d a (.hash x) ((c, t), st) = PMF.pure (g x, (c, t), st) := by
  simp only [under, celled, lawWith_pure, PMF.pure_map]
theorem low_arm (x) : lowHost U Z g N d a (.arm x) ((c, t), st) = (Common.unif B32).map fun sd =>
    ((), (c, { t with law := update t.law (.seed x) (some ((Common.unif B32).map .seed)) }), update st (.seed x) (some (.seed sd))) := by
  simp only [under, celled, cellOp, lawWith_map, lawWith_call, now, PMF.map_comp]; rfl
theorem low_grow (id n S B i w) {v} (h : st (.draw id n i) = some v) : lowHost U Z g N d a (.grow id n S B i w) ((c, t), st) =
    (growth d a S B i w v).map fun v' => ((), (c, { t with
      law := update t.law (.draw id n i) ((t.law (.draw id n i)).map (·.bind (growth d a S B i w))) }), update st (.draw id n i) (some v')) := by
  simp only [under, celled, cellOp, lawWith_map, lawWith_call, now, h, Option.elim, PMF.map_comp]; rfl
theorem now_whole {x p v} (h : t.law x = some p) (h' : st x = some v) :
    lawWith now (take (.whole x p) t) st = PMF.pure ((v, { t with law := update t.law x none }), st) := by
  simp only [take, if_pos h, cellOp, lawWith_map, lawWith_call, now, h', Option.elim]
  rw [show (pure (v, v) : PMF _) = PMF.pure (v, v) from rfl]
  simp only [PMF.pure_map, Option.getD_some]
  rw [← h', update_eq_self]
theorem low_seed (x) {sd} (h : t.law (.seed x) = some ((Common.unif B32).map .seed)) (h' : st (.seed x) = some (.seed sd)) :
    lowHost U Z g N d a (.seed x) ((c, t), st) = PMF.pure (sd, (c, { t with law := update t.law (.seed x) none }), st) := by
  simp only [under, celled, lawWith_map, now_whole t st h h', PMF.pure_map]; rfl
theorem low_start (id n m A) : ∃ c', Grown c c' ∧ lowHost U Z g N d a (.core id n m (.start A)) ((c, t), st) = PMF.pure ((), (c', t), st) := by
  rcases e : c.1.1 m with _ | z
  · refine ⟨((if m < N.a then update c.1.1 m (some { team := A }) else c.1.1, c.1.2), c.2), ?_, ?_⟩
    · split_ifs; exacts [Grown.update _ _ fun z h => (by rw [e] at h; cases h), Grown.refl c]
    · simp only [under, celled, coreBy, route_start e, map_pure, serve_pure, lawWith_pure, PMF.pure_map]; rfl
  · refine ⟨c, Grown.refl c, ?_⟩
    simp only [under, celled, coreBy, route_some e, Test.Seen.Allows, false_and, if_false, map_pure, serve_pure, lawWith_pure,
      PMF.pure_map]; rfl
theorem low_toss (id n m e) : lowHost U Z g N d a (.core id n m (.toss e)) ((c, t), st) = PMF.pure (none, (c, t), st) ∨
    ∃ F : _ → Core U Z, (∀ ω, Grown c (F ω)) ∧
      lowHost U Z g N d a (.core id n m (.toss e)) ((c, t), st) = (tossed Γ.ρ Γ.R).map fun ω => (some ω, (F ω, t), st) := by
  rcases h : c.1.1 m with _ | z
  · left
    simp only [under, celled, coreBy, route_none h (x := .toss e) nofun, map_pure, serve_pure, lawWith_pure, PMF.pure_map]; rfl
  simp only [under, celled, coreBy, route_some h]
  split_ifs with ok
  · refine .inr ⟨fun ω => ((update c.1.1 m (some { z with tossed := some (e, ω) }), c.1.2), c.2),
      fun ω => Grown.update _ _ fun z' h' => ?_, ?_⟩
    · obtain rfl : z = z' := Option.some.inj (h.symm.trans h'); exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · simp only [actBy, bind_pure_comp, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · left; simp only [map_pure, serve_pure, lawWith_pure, PMF.pure_map]; rfl
theorem nonce_cell {id n A i w y} (h : t.law (.draw id n i) = some (drawLaw d a A.set A.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    lawWith now ((nonceFrom U Z d a id n A i w).serve take t) st = PMF.pure ((y, { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [nonceFrom, serve_seq, serve_call, lawWith_seq, now_whole t st h h', PMF.pure_bind, serve_pure, lawWith_pure]
theorem low_draw {id n m i w y z} (e : c.1.1 m = some z) (ok : z.toSeen.Allows (.draw i w))
    (h : t.law (.draw id n i) = some (drawLaw d a z.team.set z.team.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    lowHost U Z g N d a (.core id n m (.draw i w)) ((c, t), st) = PMF.pure (some (image a.2 y.2),
      (((update c.1.1 m (some (z.opened a.2 i w y)), c.1.2), c.2), { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨ok, nofun⟩]
  simp only [actBy, bind_pure_comp, serve_map, lawWith_map, nonce_cell U Z d a t st h h', PMF.pure_map]; rfl
theorem low_last {id n m i w y z msg shift} (e : c.1.1 m = some z) (ok : z.toSeen.Allows (.last i w msg shift)) (room : c.2.length < N.a)
    (h : t.law (.draw id n i) = some (drawLaw d a z.team.set z.team.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    ∃ x, lowHost U Z g N d a (.core id n m (.last i w msg shift)) ((c, t), st) = PMF.pure (some (image a.2 y.2),
      (((update c.1.1 m (some { z.opened a.2 i w y with closed := some x }), c.1.2), msg :: c.2),
        { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨ok, nofun⟩]
  simp only [actBy, if_pos room, bind_pure_comp, serve_map, lawWith_map, nonce_cell U Z d a t st h h', PMF.pure_map]
  exact ⟨_, rfl⟩

/-- The read of a toss, in the real check and in the simulator. -/
theorem twist_tie (caller : Option (Party Γ.ρ)) {id n} {z : Pools Γ} {s : Sim Γ} {p q : Pool Γ} (T : Table Γ) (hp : z id = some p)
    (hq : s.pools id = some q) (e : p.twists = q.twists) (hp' : p.tag ≠ none ∧ n < p.order.size)
    (hq' : q.tag ≠ none ∧ n < q.order.size) :
    Coupled (fun r r' => ∃ ω tw c', tw n = some ω ∧ (∀ m w, p.twists m = some w → tw m = some w) ∧ Grown c c' ∧
        r = ((some ω, update z id (some { p with twists := tw })), T) ∧
        r' = ((some ω, { s with pools := update s.pools id (some { q with twists := tw }) }), (c', t), st)) 1 0
      (lawWith (tabled g) (check caller (.twist id n) z) T)
      (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.twist id n)) ((c, t), st)) := by
  have toss : ∃ F : _ → Core U Z, (∀ ω, Grown c (F ω)) ∧ lawWith (lowHost U Z g N d a) (do
      if h : #q.set = (Γ.row q.order.row).T' ∧ Γ.Δ.listed q.set q.order.row then low (.core id n (s.place id n) (.start ⟨q.set, q.order, h, j⟩))
      let ω ← low (.core id n (s.place id n) (.toss fun l => if l ∈ U.1 then (q.entries l).bind (· n) else none))
      ω.elim (sample (tossed Γ.ρ Γ.R)) pure) ((c, t), st) = (tossed Γ.ρ Γ.R).map fun ω => (ω, (F ω, t), st) := by
    have rest (c' : Core U Z) (hc : Grown c c') (e) : ∃ F : _ → Core U Z, (∀ ω, Grown c (F ω)) ∧ lawWith (lowHost U Z g N d a) (do
        let ω ← low (.core id n (s.place id n) (.toss e))
        ω.elim (sample (tossed Γ.ρ Γ.R)) pure) ((c', t), st) = (tossed Γ.ρ Γ.R).map fun ω => (ω, (F ω, t), st) := by
      rw [low, lawWith_call_seq]
      rcases low_toss U Z g N d a c' t st id n (s.place id n) e with h | ⟨F, hF, h⟩ <;> rw [h]
      · exact ⟨fun _ => c', fun _ => hc, by rw [PMF.pure_bind]; rfl⟩
      · exact ⟨F, fun ω => hc.trans (hF ω), by rw [PMF.bind_map]; rfl⟩
    by_cases h : #q.set = (Γ.row q.order.row).T' ∧ Γ.Δ.listed q.set q.order.row
    · obtain ⟨c', hc, e⟩ := low_start U Z g N d a c t st id n (s.place id n) ⟨q.set, q.order, h, j⟩
      simp only [dif_pos h]
      rw [low, lawWith_call_seq, e, PMF.pure_bind]
      exact rest c' hc _
    · simp only [dif_neg h]; exact rest c (Grown.refl c) _
  obtain ⟨F, hF, toss⟩ := toss
  have l : ∀ {M : Type → Type 1} [Monad M] fresh tossing dealing (p : Pool Γ), p.tag ≠ none ∧ n < p.order.size →
      Pool.serve (M := M) fresh tossing dealing p caller (.twist id n) =
        (fun r => (some r.1, { p with twists := r.2 })) <$> cell p.twists n (tossing p n) := fun _ _ _ p h => by
    cases caller <;> exact if_pos h
  simp only [check, midCheck, poolFor, Ask.pool, hp, hq, Option.elim_some, l _ _ _ p hp', l _ _ _ q hq', lawWith_map, cell, ← e]
  rcases h : p.twists n with _ | ω
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, toss, PMF.map_comp]
    refine Coupled.map ((Coupled.refl (tossed Γ.ρ Γ.R)).mono (fun ω ω' e' => ⟨ω, _, F ω, ?_, ?_, hF ω, rfl, by subst e'; rfl⟩) le_rfl le_rfl)
    · dsimp only [comp_apply]; exact update_on
    · dsimp only [comp_apply]; exact fun m w hm => (update_off fun c => by rw [c, h] at hm; cases hm).trans hm
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨ω, p.twists, c, h, fun _ _ h => h, Grown.refl c, rfl, rfl⟩

end Glaze.Game.Sess
