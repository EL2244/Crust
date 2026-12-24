import Ml87.Glaze.Groups.Proof.Session.StepsLoop
import Ml87.Glaze.Groups.Proof.Session.StepsTie
-- A copy of `Ml87.Glaze.Joined.Proof.Session.ScoreHosts` for keys on small groups.
/-! # Sessions: how the operation Score acts under the two hosts -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- What the simulator does at a score once the shares are dealt. -/
def scoreRest (i : Party Γ.ρ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal) (s : Sim Γ) : OnLow U Z (Score × Sim Γ) := do
  let x ← (← low (.core id n (.act (place id (n / B.K)) (n % B.K) (.score i c)))).elim (low (.hide id n B i)) fun v =>
    pure (v - (s.pools id).elim 0 (knownPart U · n) - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
  pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
/-- A score is the read of the shares, and then the rest. -/
theorem now_score {i id S n c q τ} {R : NowSt U Z} (hq : R.1.1.pools id = some q) (ht : q.tossed = some τ) (hi : i ∈ q.joined ∧ n < q.order.size) :
    nowOp U Z j g N d a K i (.score id S B n c) R =
      (lawWith (lowHost U Z g N d a) (cell q.shares n (dealNow U Z id q τ n)) R.2).bind fun r =>
        (lawWith (lowHost U Z g N d a) (scoreRest U Z i id S B n c (R.1.1.put id { q with shares := r.1.2 })) r.2).map
          fun x => (x.1.1, (x.1.2, R.1.2), x.2) := by
  rw [now_op]
  simp only [midOp, midCheck_eq, poolFor, Ask.pool, hq, Option.elim_some, serve_share ht, if_pos hi, bind_map_left]
  rw [lawWith_seq, PMF.map_bind]
  rfl
theorem mem_cell {Q ι β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {t : ι → Option β} {n p s r}
    (hr : r ∈ (lawWith h (cell t n p) s).support) : r.1.2 n = some r.1.1 := by
  unfold cell at hr
  rcases e : t n with _ | v <;> rw [e] at hr
  · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; exact update_self n (some x.1) t
  · rw [mem_lawWith_pure.1 hr]; exact e
/-- The real score on the share `E`. -/
def realScore (i : Party Γ.ρ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal) (E : Score) (V : Vault Γ) : PMF Score :=
  match V.listed (id, n), V.drawn (id, n) with
  | some p, some r => (scored B.line (Γ.Δ.rest V.key S i) p.1.κ r.1.2 c).map fun x : ℤ => E + x
  | _, _ => .pure 0
theorem left_score {i id S n c p τ} {L : LeftSt Γ} (hp : L.1.1.1.pools id = some p) (ht : p.tossed = some τ) (hi : i ∈ p.joined ∧ n < p.order.size) :
    leftOp U j g d a i (.score id S B n c) L = (lawWith (tabled g) (cell p.shares n (sample (p.sharing τ n))) L.2).bind fun r =>
      (realScore i id S B n c (r.1.1 i) (L.1.1.1.vault i)).map (·, (L.put id { p with shares := r.1.2 }).1, r.2) := by
  rw [left_op U j g d a i (.score id S B n c) nofun]
  simp only [operate]
  rw [lawWith_seq, link_ask]
  simp only [check, poolFor, Ask.pool, hp, Option.elim_some, serve_share ht, if_pos hi, lawWith_map, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [comp_apply, realScore]
  cases (L.1.1.1.vault i).listed (id, n) <;> cases (L.1.1.1.vault i).drawn (id, n) <;>
    simp only [lawWith_pure, lawWith_map, lawWith_sample, PMF.pure_map, PMF.map_comp, comp_def, update_eq_self] <;> rfl

variable {U Z} in
/-- The attempt after the score `x` of `i` at `c`. -/
abbrev marked (z : (Γ.test U Z).Slot) (i : Party Γ.ρ) (c : Chal) (x : ℤ × Bool) : (Γ.test U Z).Slot :=
  { z with scored := update z.scored i (some c), scores := update z.scores i (some x) }
variable {U Z} in
/-- The sum that opens with the coin `E`. -/
def opens (A : Team Γ) (z : (Γ.test U Z).Slot) (E : ℤ) : ℤ := E + ∑ l ∈ A.set \ U.1, (z.scores l).elim 0 (·.1)
variable (c : Core U Z) (t : Track Γ) (st : Stock Γ)
theorem low_score {id n b m i ch y p z} (e : c.1.blocks b = some (p, z)) (hm : m < p.team.order.K) (ok : p.Allows m (z m).toShot (.score i ch))
    (hy : (z m).drawn i = some y) :
    lowHost U Z g N d a (.core id n (.act b m (.score i ch))) ((c, t), st) = ((Γ.test U Z).score d (keyOf d a) p.team i y.2.1 ch).bind fun x =>
      if (Γ.test U Z).Others p.team i ((z m).scored · ≠ none) then (lawWith now (take (.coin id n p.team.order) t) st).map fun r =>
        (some (opens p.team (marked (z m) i ch x) r.1.1.toCoin.1), ((acted c.1 b m p z (.score i ch) { marked (z m) i ch x with
          shown := some (opens p.team (marked (z m) i ch x) r.1.1.toCoin.1), plain := r.1.1.toCoin.2 }, c.2), r.1.2), r.2)
      else .pure (none, ((acted c.1 b m p z (.score i ch) (marked (z m) i ch x), c.2), t), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨hm, ok, nofun⟩]
  simp only [actBy, hy, serve_map, serve_seq, serve_sample, bind_map_left, lawWith_map, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  split_ifs
  · simp only [bind_map_left, bind_pure_comp, serve_map, serve_call, lawWith_map, PMF.map_comp]; rfl
  · simp only [serve_pure, lawWith_pure, PMF.pure_map]; rfl
theorem scoreRest_number {i id S b m ch s} (hm : m < B.K) : scoreRest U Z i id S B (B.number b m) ch s =
    low (.core id (B.number b m) (.act (place id b) m (.score i ch))) >>= fun w => w.elim (low (.hide id (B.number b m) B i)) (fun v =>
      pure (v - (s.pools id).elim 0 (knownPart U · (B.number b m)) - ∑ l ∈ S \ U.1, (s.sent (id, B.number b m) l).getD 0)) >>= fun x =>
      pure (x, { s with sent := update s.sent (id, B.number b m) (update (s.sent (id, B.number b m)) i (some x)) }) := by
  have e {x y x' y' : ℕ} (e1 : x = x') (e2 : y = y') {α : Type} (f : Option ℤ → OnLow U Z α) :
    low (.core id (B.number b m) (.act (place id x) y (.score i ch))) >>= f = low (.core id (B.number b m) (.act (place id x') y' (.score i ch))) >>= f := by
    subst e1 e2; rfl
  exact e (B.number_div hm) (B.number_mod hm) _
/-- The ends of a score in the simulator. -/
theorem mem_scoreRest {i id S b m ch y p z} {s : Sim Γ} (e : c.1.blocks (place id b) = some (p, z)) (hB : m < B.K) (hm : m < p.team.order.K)
    (ok : p.Allows m (z m).toShot (.score i ch)) (hy : (z m).drawn i = some y) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (scoreRest U Z i id S B (B.number b m) ch s) ((c, t), st)).support,
      ∃ x z', x.2 = decide (¬ y.2.1.1.Proves p.team.order.line y.2.1.2.1 ch y.2.1.2.2.1 x.1) ∧
        r.1.2 = { s with sent := update s.sent (id, B.number b m) (update (s.sent (id, B.number b m)) i (some r.1.1)) } ∧
        r.2.1.1 = (acted c.1 (place id b) m p z (.score i ch) z', c.2) ∧
        (¬ (Γ.test U Z).Others p.team i ((z m).scored · ≠ none) ∧ z' = marked (z m) i ch x ∨
          (Γ.test U Z).Others p.team i ((z m).scored · ≠ none) ∧ ∃ v : ℤ, ∃ β, z' = { marked (z m) i ch x with shown := some v, plain := β } ∧
            r.1.1 = v - (s.pools id).elim 0 (knownPart U · (B.number b m)) - ∑ l ∈ S \ U.1, (s.sent (id, B.number b m) l).getD 0) := by
  intro r hr
  rw [scoreRest_number U Z hB, low, lawWith_call_seq, low_score U Z g N d a c t st e hm ok hy] at hr
  obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨x', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  split_ifs at hw with o
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    obtain rfl := mem_lawWith_pure.1 hv
    exact ⟨_, _, rfl, rfl, rfl, .inr ⟨o, _, _, rfl, rfl⟩⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hw
    rw [Option.elim_none, low, lawWith_call] at hv
    exact ⟨_, _, rfl, rfl, low_still (x := .hide ..) nofun v hv, .inl ⟨o, rfl⟩⟩

end Glaze.Game.Joined.Sess
