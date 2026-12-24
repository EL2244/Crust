import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoop
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLow
-- A copy of `Glaze.Centred.Game.Proof.Sessions.ScoreHosts` at the constants of ML-DSA-87.
/-! # Sessions: how the operation Score acts under the two hosts -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- What the simulator does at a score once the shares are dealt. -/
def scoreRest (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal) (s : Sim Γ) : OnLow U Z (Score × Sim Γ) := do
  let E := ((s.pools id).bind (·.shares n)).getD 0
  let x ← (← low (.core id n (s.place id n) (.score i c))).elim (low (.hide id n (s.place id n) S B i)) fun v =>
    pure (v - ∑ l ∈ S ∩ U.1, E l - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
  pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
theorem serve_share {M : Type → Type 1} [Monad M] {fresh tossing dealing} {p : Pool Γ} {i id n} (h : i ∈ p.joined ∧ n < p.order.size) :
    Pool.serve (M := M) fresh tossing dealing p (some i) (.share id n) =
      (fun r => (some (r.1 i), { p with shares := r.2 })) <$> cell p.shares n (dealing p) := if_pos h
/-- A score is a read of a share, by any member, and then the rest. -/
theorem now_score {i l id S n c q} {R : NowSt U Z} (hq : R.1.1.pools id = some q) (hi : i ∈ q.joined) (hl : l ∈ q.joined)
    (hn : n < q.order.size) : nowHost U Z g N d a j K (.act i (.score id S B n c)) R =
      (nowHost U Z g N d a j K (.ask (some l) (.share id n)) R).bind fun r =>
        (lawWith (lowHost U Z g N d a) (scoreRest U Z i id S B n c r.2.1.1) r.2.2).map fun x => (x.1.1, (x.1.2, r.2.1.2), x.2) := by
  simp only [nowHost, under, mid, midBare, midOp, midCheck, poolFor, Ask.pool, hq, Option.elim_some, serve_share ⟨hi, hn⟩,
    serve_share ⟨hl, hn⟩, lawWith_map, bind_map_left, PMF.map_comp, PMF.bind_map]
  rw [lawWith_seq, PMF.map_bind]
  rfl
theorem mem_cell {Q ι β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {t : ι → Option β} {n p s r}
    (hr : r ∈ (lawWith h (cell t n p) s).support) : r.1.2 n = some r.1.1 := by
  unfold cell at hr
  rcases e : t n with _ | v <;> rw [e] at hr
  · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hr; exact update_self n (some x.1) t
  · rw [mem_lawWith_pure.1 hr]; exact e
theorem mem_now_share {l id n q} {R : NowSt U Z} (hq : R.1.1.pools id = some q) (hl : l ∈ q.joined) (hn : n < q.order.size) :
    ∀ r ∈ (nowHost U Z g N d a j K (.ask (some l) (.share id n)) R).support, ∃ sh, sh n ≠ none ∧
      r.2.1 = ({ R.1.1 with pools := update R.1.1.pools id (some { q with shares := sh }) }, R.1.2) := by
  simp only [nowHost, under, mid, midBare, midCheck, poolFor, Ask.pool, hq, Option.elim_some, serve_share ⟨hl, hn⟩, lawWith_map,
    PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.1.2, by rw [mem_cell hx]; simp, rfl⟩
/-- The real score once the shares are dealt. -/
def realScore (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal) (s : Real Γ) : PMF Score :=
  match (s.pools id).bind (·.shares n), (s.vault i).listed (id, n), (s.vault i).drawn (id, n) with
  | some u, some p, some r => (scored (Γ.row B.row) (Γ.Δ.rest (s.vault i).key S i) p.1.κ r.1.2 c).map fun x : ℤ => u i + x
  | _, _, _ => .pure 0
theorem left_score {i l id S n c p} {L : LeftSt Γ} (hp : L.1.1.1.pools id = some p) (hi : i ∈ p.joined) (hl : l ∈ p.joined)
    (hn : n < p.order.size) : leftHost U g d a j (.act i (.score id S B n c)) L =
      (leftHost U g d a j (.ask (some l) (.share id n)) L).bind fun r => (realScore i id S B n c r.2.1.1.1).map (·, r.2) := by
  simp only [leftHost, under, reading, watched, real, operate, ask, serve_seq, serve_call, link, check, poolFor, Ask.pool, hp,
    Option.elim_some, serve_share ⟨hi, hn⟩, serve_share ⟨hl, hn⟩, bind_map_left, map_bind, bind_pure_comp, lawWith_map, PMF.map_comp,
    PMF.bind_map]
  rw [lawWith_seq, PMF.map_bind]
  refine bind_congr_support _ fun x hx => ?_
  simp only [comp_apply, realScore, update_self, Option.bind_some, mem_cell hx]
  cases (L.1.1.1.vault i).listed (id, n) <;> cases (L.1.1.1.vault i).drawn (id, n) <;>
    simp only [serve_pure, serve_map, serve_sample, map_pure, lawWith_pure, lawWith_map, lawWith_sample, PMF.pure_map, PMF.map_comp,
      comp_def, update_eq_self] <;> rfl

variable {U Z} in
/-- The attempt after the score `x` of `i` at `c`. -/
abbrev marked (z : (Γ.test U Z).Slot) (i : Party Γ.ρ) (c : Chal) (x : ℤ × Bool) : (Γ.test U Z).Slot :=
  { z with scored := update z.scored i (some c), scores := update z.scores i (some x) }
variable {U Z} in
/-- The sum that opens with the coin `E`. -/
def opens (z : (Γ.test U Z).Slot) (E : ℤ) : ℤ := E + ∑ l ∈ z.team.set \ U.1, (z.scores l).elim 0 (·.1)
variable (c : Core U Z) (t : Track Γ) (st : Stock Γ)
theorem low_score {id n m i ch y z} (e : c.1.1 m = some z) (ok : z.toSeen.Allows (.score i ch)) (hy : z.drawn i = some y) :
    lowHost U Z g N d a (.core id n m (.score i ch)) ((c, t), st) = ((Γ.test U Z).score d (keyOf d a) z.team i y.2.1 ch).bind fun x =>
      if z.Others i (z.scored · ≠ none) then (lawWith now (take (.coin id n z.team.set z.team.order) t) st).map fun r =>
        (some (opens (marked z i ch x) r.1.1.toCoin.1), (((update c.1.1 m (some { marked z i ch x with
          shown := some (opens (marked z i ch x) r.1.1.toCoin.1), plain := r.1.1.toCoin.2 }), c.1.2), c.2), r.1.2), r.2)
      else .pure (none, (((update c.1.1 m (some (marked z i ch x)), c.1.2), c.2), t), st) := by
  simp only [under, celled, coreBy, route_some e]
  rw [if_pos ⟨ok, nofun⟩]
  simp only [actBy, hy, serve_map, serve_seq, serve_sample, bind_map_left, lawWith_map, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  split_ifs
  · simp only [bind_map_left, bind_pure_comp, serve_map, serve_call, lawWith_map, PMF.map_comp]; rfl
  · simp only [serve_pure, lawWith_pure, PMF.pure_map]; rfl
theorem mem_low_hide {id n m S i} : ∀ r ∈ (lowHost U Z g N d a (.hide id n m S B i) ((c, t), st)).support, r.2.1.1 = c := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_under.1 hr
  have : Runs (fun _ => True) (fun r => r.2.1 = c) (celled U Z g N d a (.hide id n m S B i) (c, t)) :=
    Runs.ite (fun _ => (Runs.all _).bind fun _ _ => rfl) fun _ => Runs.map ((Runs.all _).mono (fun _ h => h) fun _ _ => rfl)
  exact (this.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial x hx).1
/-- The ends of a score in the simulator. -/
theorem mem_scoreRest {i id S n ch y z} {s : Sim Γ} (e : slotAt s c id n = some z) (ok : z.toSeen.Allows (.score i ch))
    (hy : z.drawn i = some y) : ∀ r ∈ (lawWith (lowHost U Z g N d a) (scoreRest U Z i id S B n ch s) ((c, t), st)).support,
      ∃ x z', x.2 = decide (¬ y.2.1.1.Proves (Γ.row z.team.order.row) y.2.1.2.1 ch y.2.1.2.2.1 x.1) ∧
        r.1.2 = { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some r.1.1)) } ∧
        r.2.1.1 = ((update c.1.1 (s.place id n) (some z'), c.1.2), c.2) ∧
        (¬ z.Others i (z.scored · ≠ none) ∧ z' = marked z i ch x ∨ z.Others i (z.scored · ≠ none) ∧ ∃ v : ℤ, ∃ b,
          z' = { marked z i ch x with shown := some v, plain := b } ∧ r.1.1 = v - ∑ l ∈ S ∩ U.1, ((s.pools id).bind (·.shares n)).getD 0 l -
            ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0) := by
  intro r hr
  rw [scoreRest, low, lawWith_call_seq, low_score U Z g N d a c t st e ok hy] at hr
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
    exact ⟨_, _, rfl, rfl, mem_low_hide U Z g N d a _ _ _ v hv, .inl ⟨o, rfl⟩⟩

end Glaze.Game.Sess
