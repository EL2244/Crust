import Gyre.Async.Statement
/-! # What the game of Gyre on a log allows, answers, shows and counts

A bound survives each change that makes a premise harder, lowers a cap, hides a reply or excuses more messages. These theorems fix the reach of the premises
and of the caps, the replies of the game with digests, what its view keeps for corrupt parties, what a backed message has behind it, and the last test. -/
noncomputable section
namespace Gyre.Async.Pins
open Common Common.Coin Gyre.Async.Game Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Gyre.Async.Digests Gyre.Async.Approval Classical
set_option exponentiation.threshold 300
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)

/-- The premises hold for up to 32 attempts in a batch and four at once, at the full bound on soundness errors, whoever is corrupt, and for an adversary
with one action and two calls of hashes at these counts. -/
theorem premises_reach [Fintype L] (hB : 1 ≤ p.B ∧ p.B ≤ 32) (hw : 1 ≤ p.w ∧ p.w ≤ 4) (hX : (p.X 12).dim = 12 ∧ (p.X 16).dim = 16) (hb : Blind p)
    (e : ℕ) (he : p.eps = 2 ^ e * q ^ 4) (a x ω out) :
    Claim.Premises p (fun _ => .ask (.inl (.old (.fips x))) fun _ => .ask (.inl (.old (.act a))) fun _ => .ask (.inr ω) fun _ => .ret out) e 2 1 :=
  ⟨⟨hB.1, hB.2, hw.1, hw.2, hX⟩, hb, he.le, fun _ => ⟨⟨Nat.le_succ _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
/-- At the bound that serves each committee, luck is at most `(n + a) / 2^230`. -/
theorem luck_size (n a : ℕ) : Claim.luck 38 n a ≤ (n + a) / 2 ^ 230 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  unfold Claim.luck
  linarith
omit [Algebra Fq L] in
/-- The adversary reads the seed of each value of `ω`. -/
theorem seed_shows [Fintype L] (ω) (k : Game.Rho → Forgery) (u : Public) :
    Claim.seeded (L := L) (fun _ => .ask (.inr ω) fun r => .ret (k r)) u = .ret (k (u.2.1 ω)) := by
  simp only [Claim.seeded, Coin.Prog.serve]
  rfl
/-- The caps bar no state in which the steps that honest points have left, and the chunks that these steps keep, are within them. -/
theorem caps_reach (σ : State ℕ (V L)) (hN : (used σ).length ≤ p.N) (hG : (used σ).length ≤ p.NG)
    (hC : ((used σ).map fun x => (p.kept x.1 x.2.2).length).sum ≤ p.NC) : p.Capped σ := by
  refine ⟨le_trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le ..)) hN,
    le_trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le ..)) hG, le_trans ((List.dedup_sublist _).length_le.trans ?_) hC⟩
  rw [List.length_flatMap]
  refine List.sum_le_sum fun ⟨s, st, pub⟩ _ => ?_
  cases st <;> simp
variable (H : Bytes → Common.Out) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
  (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) (σ : State ℕ (V L))
/-- A committee of any size may be approved if its soundness error is within the bound, and an injected message is passed on. -/
theorem actions_pass (pid r) (h : Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ p.eps) (xs j m) :
    p.resolve τ ς σ (.approve pid (.committee r)) = some (.approve pid (.committee r)) ∧ (named p xs (.inject pid j m)).isSome := by
  simp [Game.Setup.resolve, named, h]
/-- The adversary reads the hash of FIPS 204 at each input, the protocol's hash at each input but the draws of keys, and the chains of the second run. It learns of a right guess, and opens a vector by its salt. -/
theorem calls_show (x s b i l h v y z m) :
    (reply p H τ υ ς step (.old (.fips x)) σ).1 = H x ∧
    (¬ (z matches .key .. | .offset ..) → (reply p H τ υ ς step (.old (.hash z)) σ).1 = τ (onPlace (behind p σ.procs) z)) ∧
    (reply p H τ υ ς step (.mul m) σ).1 = υ (onMul (behind p σ.procs) m) ∧
    (Few p s → p.Right τ s b i l h v → (reply p H τ υ ς step (.old (.guess s b i l h v)) σ).1 = true) ∧
    (p.pair y.1 y.2.2.1 y.2.2.2 → (reply p H τ υ ς step (.salt y (ς y)) σ).1 = some (vectorAt σ y)) := by
  cases z <;> simp +contextual [reply, Game.Setup.reply, onPlace]
/-- An action that the game takes shows the view of the state after it. -/
theorem action_shows (a σ') (h : (named p (p.hide σ).procs a).bind (p.move τ ς step · σ) = some σ') :
    reply p H τ υ ς step (.old (.act a)) σ = (some (cover p (p.hide σ')), σ') := by
  simp [reply, h]
/-- The view keeps each signature, each frame and each share given to a corrupt party, and each leaf whose dealer, position or place is corrupt. -/
theorem view_keeps :
    (∀ y ∈ σ.sigs, ∃ z ∈ (cover p σ).1.sigs, z.p = y.p ∧ z.x = Rename.onSigned (digest p) y.x) ∧
    (∀ y ∈ σ.net, p.cor y.x.1 → ∃ z ∈ (cover p σ).1.net, z.x = (y.x.1, Rename.onMsg (digest p) y.x.2)) ∧
    (∀ y ∈ σ.net, ∀ s j xs, y.x.2 = .give s j xs → p.cor y.x.1 → y ∈ (p.hide σ).net) ∧
    ∀ lf : Leaf ℕ (V L), ∀ j ∈ [lf.i, lf.l, lf.h], j ≠ 0 → (lf.sid.party j).any p.cor → digest p lf = lf := by
  refine ⟨fun y hy => ⟨_, List.mem_map_of_mem hy, rfl, rfl⟩, fun y hy hc => ⟨_, List.mem_map_of_mem hy, ?_⟩, fun y hy s j xs e hc => ?_,
    fun lf j hj h0 hc => if_neg fun h => ?_⟩
  · cases e : y.x.2 <;> simp [hc]
  · refine List.mem_map.2 ⟨y, List.mem_map.2 ⟨y, hy, by simp [e]⟩, by simp [e, hc]⟩
  · have no : ¬ (lf.sid.party j).any (!p.cor ·) = true := by revert hc; cases lf.sid.party j <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact no (h.1 _ (by simp))
    · exact no (h.1 _ (by simp))
    · exact h.2.elim h0 fun g => no (g _ (by simp))
/-- A backed message has a signing session on this key with at least `t` listed members, more than `f` of them honest, and each honest one approved a number
that encodes this message. -/
theorem backed_reads (u c) (k : Key) (msg) (h : Backed p u c σ k msg) : ∃ (s : Sd L) (m : ℕ) (js : List ℕ),
    (p.keyAt u s).rho = k.rho ∧ (p.keyAt u s).t = k.t ∧ p.enc m = msg ∧ s.t ≤ js.length ∧ s.f + 1 ≤ (js.filter (c.honest s)).length ∧
    ∀ j ∈ js, c.honest s j → ∃ x ∈ σ.procs, s.party j = some x.party ∧ ∃ key, .ok (.msg key m) ∈ x.mem := by
  obtain ⟨s, i, m, js, hn, -, -, ht, hf, h⟩ := h
  refine ⟨s, m, js, hn.1, hn.2.1, hn.2.2, ht, hf, fun j hj hc => ?_⟩
  obtain ⟨x, hx, e, -, key, -, o⟩ := h j hj hc
  exact ⟨x, hx, e, key, o⟩
/-- Where nothing excuses a message, the last test counts each output that verifies under a key of the run with at most 55 hints. -/
theorem test_reads [Fintype L] (Ex S) (𝒜 : Adv L) : fails p H Ex S 𝒜 (fun _ _ _ _ _ => False) =
    real p H Ex S 𝒜 fun hash keys f => pure (decide (∃ y ∈ keys, Arith.verify hash y.1.rho y.1.A y.1.t f = pure true ∧ Circuit.hints f.h ≤ 55)) := by
  simp only [fails, real, not_false_eq_true, and_true]
end Gyre.Async.Pins
