import Nunatak.Engine.Proof.Slips.CoinKeep
import Nunatak.Engine.Proof.Bound.Game
/-! # The chance that the first slip is a false coin

Shift the keys of the tags on coins in every hidden seed by one uniform element of the field. A run from the first state is
unchanged, since no seed is held there. A step from a shifted state is the shifted step unless it tests a false coin whose tag
holds, and for a body from the corrupt signer one shift at most makes the tag of a false coin hold. So each such body has one
chance in the size of the field. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

theorem shift_add (d e : F.E) (u : RState F M × RandState F M) :
    shift c Fpr keys e (shift c Fpr keys d u) = shift c Fpr keys (d + e) u := by
  unfold shift
  rw [shiftRand_add]
theorem seedAt_shift (X : Dirs F) (d : F.E) (st : RandState F M) (p : Party) (sd : Sid) :
    seedAt c Fpr keys (shiftRand c X d st) p sd = (seedAt c Fpr keys st p sd).map (shiftSeed c X d p sd) := by
  unfold seedAt
  split
  · rfl
  · rw [Option.map_some, shiftSeed_miss c X d fun h => ‹¬ hiddenKey c p› fun _ => h.2]
theorem Keeps.shift {Bad : Prop} {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) (X : Dirs F)
    (d : F.E) : Keeps c Fpr keys Bad z (shiftRand c X d st) := by
  refine ⟨fun r m rq sd hq hs => ?_, fun ps m => h.held ps (by simpa only [shiftRand, Option.isSome_map] using m), h.coin⟩
  obtain ⟨h₁, h₂⟩ := h.runs r m rq sd hq hs
  refine ⟨fun K => by rw [seedAt_shift, Option.isSome_map]; exact h₁ K, fun v hv => ?_⟩
  rw [seedAt_shift] at hv
  obtain ⟨v₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact h₂ v₀ h₀
/-- One shift at most makes the tag of a false coin hold. -/
theorem pass_rare (W : World) (x : FAsk F M W) {z : RState F M} {st : RandState F M} (h : Named c Fpr keys z st) :
    mean (unif F.E) (fun d => ind (Pass c Fpr keys W x (shift c Fpr keys d (z, st)))) ≤
      (x.isBody).toNat * (Fintype.card F.E : ℝ≥0∞)⁻¹ := by
  have none : (∀ u, ¬ Pass c Fpr keys W x u) → mean (unif F.E) (fun d => ind (Pass c Fpr keys W x (shift c Fpr keys d (z, st)))) ≤
      (x.isBody).toNat * (Fintype.card F.E : ℝ≥0∞)⁻¹ := fun hn =>
    (mean_le _ fun d _ => (ind_neg (hn _)).le).trans zero_le
  rcases x with y | x
  · exact none fun _ => id
  cases x with
  | body i b =>
    refine (mean_unif_set {d | Pass c Fpr keys W (.inr (.body i b)) (shift c Fpr keys d (z, st))} 1 ?_).trans
      (by simp [FAsk.isBody])
    refine Set.encard_le_one_iff.2 ?_
    rintro d d' ⟨r, rq, sd, v, y, hr, hq, hs, ha, hv, hy, hx, ht⟩ ⟨r', rq', sd', v', y', hr', hq', hs', -, hv', hy', -, ht'⟩
    cases (show some r = some r' from hr.symm.trans hr')
    cases hq.symm.trans hq'
    cases hs.symm.trans hs'
    cases hy.symm.trans hy'
    obtain ⟨v₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨v₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hv'
    cases h₀.symm.trans h₁
    have hit : Hit c c.party := ⟨ha.1, rfl⟩
    have hX := h.fits c Fpr keys (List.mem_of_getElem? hr) hq hs
    simp only [TagHolds, shiftSeed, rekey, shiftKeys, if_pos hit, hX] at ht ht'
    have : (d - d') * (y.1 - coinsOf c Fpr keys rq sd r.me (nextPlace r.st)) = 0 := by linear_combination ht' - ht
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx))
  | _ => exact none fun _ => id

section Run
variable [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
theorem mem_engHost {P : {α : Type} → α × RState F M × RandState F M → Prop} {x : FAsk F M (Wp H expandA)} {u : RunSt F M}
    (l : Leaves P (engine (hk c (Wp H expandA) a s piece Fpr keys) a.2 c piece x u.1)) :
    ∀ r ∈ (engHost H expandA c Fpr a s piece keys x u).support, P (r.1, r.2.1) := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves l _ w hw
/-- **One run.** Let `G` be a property of the engine's state that holds at the start, is kept on live results, and gives what
the steps need; and let slips only grow. Then a run of a program with at most `n` bodies from a corrupt signer ends with a
false coin as its first slip with chance at most `n` over the size of the field. -/
theorem run_le (G : RState F M → Prop) (init : G (RState.init F M)) (facts : ∀ z, G z → Facts c z)
    (kept : ∀ x z st, G z → z.slips = [] → Leaves (fun r => r.2.1.slips = [] → G r.2.1)
      (engine (hk c (Wp H expandA) a s piece Fpr keys) a.2 c piece x (z, st)))
    (grow : ∀ x z st, Leaves (fun r => z.slips <+: r.2.1.slips)
      (engine (hk c (Wp H expandA) a s piece Fpr keys) a.2 c piece x (z, st)))
    {α : Type} (p : Prog (FAsk F M (Wp H expandA)) (Two (Two (Wp H expandA).R (Call.Reply F M)) (RAsk.Reply F M)) α) {n : ℕ}
    (hp : p.Calls FAsk.isBody n) :
    mean (lawWith (engHost H expandA c Fpr a s piece keys) p runStart) (fun r => ind (r.2.1.1.slips.head? = some .coin)) ≤
      n * (Fintype.card F.E : ℝ≥0∞)⁻¹ := by
  have start : Keeps c Fpr keys False (RState.init F M) RandState.init :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  refine le_trans ?_ (mean_shift_le (engHost H expandA c Fpr a s piece keys) (fun (d : F.E) u => (shift c Fpr keys d u.1, u.2))
    (fun u => u.1.1.slips = []) (fun u => u.1.1.slips.head? = some .coin)
    (fun u => G u.1.1 ∧ Keeps c Fpr keys False u.1.1 u.1.2) (fun x u => Pass c Fpr keys _ x u.1) FAsk.isBody
    (Fintype.card F.E : ℝ≥0∞)⁻¹ (fun d e u => by simp only [shift_add]) (fun d u h => ⟨h.1, h.2.shift c Fpr keys _ d⟩)
    (fun d u => Iff.rfl) (fun u h => by simp [h]) ?dead ?keep ?free ?track
    (fun x u h _ => pass_rare c Fpr keys _ x (h.2.toNamed c Fpr keys (facts _ h.1))) p hp.law (u := runStart)
    ⟨init, start⟩ rfl)
  · exact (mean_const _ _).ge
  case dead =>
    intro x u h r hr
    obtain ⟨l, e⟩ := mem_engHost c Fpr keys H expandA a s piece (P := fun r => u.1.1.slips <+: r.2.1.slips)
      (grow x u.1.1 u.1.2) r hr
    dsimp only at e
    rw [← e]
    cases hu : u.1.1.slips with
    | nil => exact absurd hu h.1
    | cons k t => exact ⟨by simp, by simpa [hu] using h.2⟩
  case keep =>
    intro x u h hl r hr hl'
    have k := mem_engHost c Fpr keys H expandA a s piece (P := fun r => Keeps c Fpr keys True r.2.1 r.2.2)
      (engine_keeps c Fpr keys _ a s piece ⟨h.2.runs, h.2.held, fun _ => trivial⟩ (facts _ h.1) x fun _ => trivial) r hr
    exact ⟨mem_engHost c Fpr keys H expandA a s piece (P := fun r => r.2.1.slips = [] → G r.2.1)
      (kept x u.1.1 u.1.2 h.1 hl) r hr hl', k.runs, k.held, fun m => by rw [show r.2.1.1.slips = [] from hl'] at m; cases m⟩
  case free =>
    intro x u h _ hn r hr hc
    exact (mem_engHost c Fpr keys H expandA a s piece (P := fun r => Keeps c Fpr keys False r.2.1 r.2.2)
      (engine_keeps c Fpr keys _ a s piece h.2 (facts _ h.1) x hn) r hr).coin (List.mem_of_head? hc)
  case track =>
    intro x u d h _ h₀ h₁ Φ hΦ
    unfold engHost under
    rw [mean_map, mean_map]
    refine engine_follows c Fpr keys _ a s piece d x u.1.1 u.1.2 (h.2.toNamed c Fpr keys (facts _ h.1)) h₀ h₁ _ _ u.2
      (fun r => Φ (r.1.1, r.1.2, r.2)) (fun r => Φ (r.1.1, shift c Fpr keys d r.1.2, r.2)) (fun r t e => hΦ _ e) ?_
    intro r' r t e
    dsimp only
    rw [e.1, e.2]
end Run

/-- What the bound needs of the engine with random seeds: slips only grow, and some property of the engine's state holds at
the start, is kept on live results, and gives `Facts`. -/
def Structure : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M) (c : Corruption)
    (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey),
  (∀ x z st, Leaves (fun r => z.slips <+: r.2.1.slips) (engine (Hook.random W c a s piece Fpr keys) a.2 c piece x (z, st))) ∧
  ∃ G : RState F M → Prop, G (RState.init F M) ∧ (∀ z, G z → Facts c z) ∧
    ∀ x z st, G z → z.slips = [] → Leaves (fun r => r.2.1.slips = [] → G r.2.1)
      (engine (Hook.random W c a s piece Fpr keys) a.2 c piece x (z, st))

/-- The first slip is a false coin with chance at most the count of bodies from a corrupt signer over the size of the field. -/
theorem firstSlip_of (h : Structure) : FirstSlip .coin := by
  intro _ H expandA F M Fpr c B b hb
  dsimp only
  rw [pr_slipGame]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold kindBound; positivity) ?_
  have e : ENNReal.ofReal (kindBound F b .coin) = b.bodies * (Fintype.card F.E : ℝ≥0∞)⁻¹ := by
    unfold kindBound
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv]
  rw [e]
  refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
  obtain ⟨grow, G, init, facts, kept⟩ := h (Wp H expandA) F M Fpr c a s (pieceOfNamed c s y.1) y.2.1
  exact run_le c Fpr y.2.1 H expandA a s _ G init facts kept grow _ (hb y.2.2).2.2.2.2.2.2.1
end Nunatak.Engine.Coin
