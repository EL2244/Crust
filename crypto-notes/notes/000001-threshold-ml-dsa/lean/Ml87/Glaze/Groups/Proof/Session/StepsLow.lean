import Ml87.Glaze.Groups.Proof.Session.StepsLoops
-- A copy of `Ml87.Glaze.Joined.Proof.Session.StepsLow` for keys on small groups.
/-! # Sessions: how the low layer acts on cells that are drawn at once -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The host of the middle layer. -/
abbrev lowHost := under now (celled U Z g N d a)
variable {U Z} in
/-- Started blocks stay, with the nonces and scores of their attempts. -/
def Grown (c c' : Core U Z) : Prop := ∀ m y, c.1.blocks m = some y → ∃ y', c'.1.blocks m = some y' ∧ ∀ n,
  (∀ l x, (y.2 n).drawn l = some x → (y'.2 n).drawn l = some x) ∧ ∀ l x, (y.2 n).scores l = some x → (y'.2 n).scores l = some x
variable {U Z} in
theorem Grown.refl (c : Core U Z) : Grown c c := fun _ y h => ⟨y, h, fun _ => ⟨fun _ _ h => h, fun _ _ h => h⟩⟩
variable {U Z} in
theorem Grown.trans {c c' c'' : Core U Z} (h : Grown c c') (h' : Grown c' c'') : Grown c c'' := fun m y e =>
  let ⟨y', e', h1⟩ := h m y e; let ⟨y'', e'', h2⟩ := h' m y' e'
  ⟨y'', e'', fun n => ⟨fun l x h => (h2 n).1 l x ((h1 n).1 l x h), fun l x h => (h2 n).2 l x ((h1 n).2 l x h)⟩⟩
variable {U Z} in
theorem Grown.acted {c : Core U Z} {b n p z x} {z' : (Γ.test U Z).Slot} (l) (e : c.1.blocks b = some (p, z))
    (h : (∀ l y, (z n).drawn l = some y → z'.drawn l = some y) ∧ ∀ l y, (z n).scores l = some y → z'.scores l = some y) :
    Grown c (acted c.1 b n p z x z', l) := fun m y e' => by
  by_cases c : m = b
  · subst c; obtain rfl : (p, z) = y := Option.some.inj (e.symm.trans e')
    refine ⟨_, update_on, fun n' => ?_⟩
    by_cases c : n' = n
    · subst c; simpa only [update_self] using h
    · simp only [update_of_ne c]; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · exact ⟨y, (update_off c).trans e', fun _ => ⟨fun _ _ h => h, fun _ _ h => h⟩⟩
variable {U Z} in
theorem Grown.started {c : Core U Z} {b A e r} (l) (h : c.1.blocks b = none) : Grown c (started c.1 b A e r, l) := fun m y e' =>
  ⟨y, (update_off fun c => by rw [c, h] at e'; cases e').trans e', fun _ => ⟨fun _ _ h => h, fun _ _ h => h⟩⟩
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
theorem low_start (id n m A e) : lowHost U Z g N d a (.core id n (.start m A e)) ((c, t), st) =
    if c.1.blocks m = none ∧ c.1.attempts + A.order.K ≤ N.a then
      (spun _ Γ.R A.order.K).map fun ω => (some ω, ((started c.1 m A e (ω, fun _ => {}), c.2), t), st) else PMF.pure (none, (c, t), st) := by
  simp only [under, celled, coreBy, route_start]
  split_ifs
  · simp only [serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [map_pure, serve_pure, lawWith_pure, PMF.pure_map]; rfl
theorem nonce_cell {id n A i w y} (h : t.law (.draw id n i) = some (drawLaw d a A.set A.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    lawWith now ((nonceFrom U Z d a id n A i w).serve take t) st = PMF.pure ((y, { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [nonceFrom, serve_seq, serve_call, lawWith_seq, now_whole t st h h', PMF.pure_bind, serve_pure, lawWith_pure]
theorem low_draw {id n m k i w y p z} (e : c.1.blocks m = some (p, z)) (hk : k < p.team.order.K) (ok : p.Allows k (z k).toShot (.draw i w))
    (h : t.law (.draw id n i) = some (drawLaw d a p.team.set p.team.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    lowHost U Z g N d a (.core id n (.act m k (.draw i w))) ((c, t), st) = PMF.pure (some (image a.2 y.2),
      ((acted c.1 m k p z (.draw i w) ((z k).opened a.2 i w y), c.2), { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨hk, ok, nofun⟩]
  simp only [actBy, bind_pure_comp, serve_map, lawWith_map, nonce_cell U Z d a t st h h', PMF.pure_map]; rfl
theorem low_last {id n m k i w y p z msg shift} (e : c.1.blocks m = some (p, z)) (hk : k < p.team.order.K)
    (ok : p.Allows k (z k).toShot (.last i w msg shift)) (room : c.2.length < N.a)
    (h : t.law (.draw id n i) = some (drawLaw d a p.team.set p.team.order i w)) (h' : st (.draw id n i) = some (.drawn y)) :
    ∃ x, lowHost U Z g N d a (.core id n (.act m k (.last i w msg shift))) ((c, t), st) = PMF.pure (some (image a.2 y.2),
      ((acted c.1 m k p z (.last i w msg shift) { (z k).opened a.2 i w y with closed := some x }, msg :: c.2),
        { t with law := update t.law (.draw id n i) none }), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨hk, ok, nofun⟩]
  simp only [actBy, if_pos room, bind_pure_comp, serve_map, lawWith_map, nonce_cell U Z d a t st h h', PMF.pure_map]
  exact ⟨_, rfl⟩
/-- The toss of a block in the simulator. -/
def tossing (id : Sid) (q : Pool Γ) (b : ℕ) : OnLow U Z (Party Γ.ρ → Spin Γ.R) := do
  let ω ← if h : #q.set = q.order.line.T' ∧ Γ.Δ.listed q.set q.order.row then low (.core id 0 (.start (place id b) ⟨q.set, q.order, h, j⟩ (q.cheating U b))) else pure none
  ω.elim (sample (spun _ Γ.R q.order.K)) pure
theorem low_tossing (id : Sid) (q : Pool Γ) (b : ℕ) : ∃ F : _ → Core U Z, (∀ ω, Grown c (F ω)) ∧
    lawWith (lowHost U Z g N d a) (tossing U Z j id q b) ((c, t), st) = (spun _ Γ.R q.order.K).map fun ω => (ω, (F ω, t), st) := by
  unfold tossing
  by_cases h : #q.set = q.order.line.T' ∧ Γ.Δ.listed q.set q.order.row
  · simp only [dif_pos h]
    rw [low, lawWith_call_seq, low_start]
    split_ifs with e
    · exact ⟨_, fun ω => Grown.started _ e.1, by rw [PMF.bind_map]; rfl⟩
    · exact ⟨fun _ => c, fun _ => Grown.refl c, by rw [PMF.pure_bind]; rfl⟩
  · simp only [dif_neg h]; exact ⟨fun _ => c, fun _ => Grown.refl c, rfl⟩

/-- The read of a toss, in the real check and in the simulator. -/
theorem spin_tie (caller : Option (Party Γ.ρ)) {id b} {z : Pools Γ} {s : Sim Γ} {p q : Pool Γ} (T : Table Γ) (hp : z id = some p)
    (hq : s.pools id = some q) (e : p.spins = q.spins) (eo : p.order = q.order) (hp' : p.tossed ≠ none ∧ b < p.order.blocks)
    (hq' : q.tossed ≠ none ∧ b < q.order.blocks) :
    Coupled (fun r r' => ∃ ω tw c', tw b = some ω ∧ (∀ m w, p.spins m = some w → tw m = some w) ∧ Grown c c' ∧
        r = ((some ω, update z id (some { p with spins := tw })), T) ∧
        r' = ((some ω, { s with pools := update s.pools id (some { q with spins := tw }) }), (c', t), st)) 1 0
      (lawWith (tabled g) (check caller (.spin id b) z) T)
      (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.spin id b)) ((c, t), st)) := by
  obtain ⟨F, hF, toss⟩ := low_tossing U Z j g N d a c t st id q b
  unfold tossing at toss
  have l : ∀ {M : Type → Type 1} [Monad M] draw tossing dealing (p : Pool Γ), p.tossed ≠ none ∧ b < p.order.blocks →
      Pool.serve (M := M) draw tossing dealing p caller (.spin id b) =
        (fun r => (some r.1, { p with spins := r.2 })) <$> cell p.spins b (tossing p b) := fun _ _ _ p h => by
    cases caller <;> exact if_pos h
  simp only [check, midCheck, poolFor, Ask.pool, hp, hq, Option.elim_some, l _ _ _ p hp', l _ _ _ q hq', lawWith_map, cell, ← e]
  rcases h : p.spins b with _ | ω
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, toss, PMF.map_comp, eo]
    refine Coupled.map ((Coupled.refl (spun _ Γ.R q.order.K)).mono (fun ω ω' e' => ⟨ω, _, F ω, ?_, ?_, hF ω, rfl, by subst e'; rfl⟩) le_rfl le_rfl)
    · dsimp only [comp_apply]; exact update_on
    · dsimp only [comp_apply]; exact fun m w hm => (update_off fun c => by rw [c, h] at hm; cases hm).trans hm
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨ω, p.spins, c, h, fun _ _ h => h, Grown.refl c, rfl, rfl⟩

end Glaze.Game.Joined.Sess
