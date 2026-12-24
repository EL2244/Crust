import Nunatak.Engine.Proof.Delivers.Session
import Nunatak.Engine.Proof.Delivers.Refused
import Nunatak.Proof.Rate.Top
/-! # A first attempt signs often

The batch's name is drawn before any seed is read, so the three seeds at that name are uniform under a uniform function
and distinct keys. On each path the attempt signs if their values meet the premises of `Completes`. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open Finset hiding image
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac}
/-- A part of a uniform value that can be read and set is uniform. -/
theorem mean_part {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (get : α → β) (set : α → β → α)
    (h1 : ∀ a b, get (set a b) = b) (h2 : ∀ a b, set (set a b) (get a) = a) (φ : α → ℝ≥0∞) :
    mean (unif α) φ = mean (unif α) fun a => mean (unif β) fun b => φ (set a b) := by
  let f : α × β → α × β := fun x => (set x.1 x.2, get x.1)
  have inv : Involutive f := fun x => Prod.ext (h2 _ _) (h1 _ _)
  rw [← mean_unif_prod (fun x : α × β => φ (set x.1 x.2)),
    show (fun x : α × β => φ (set x.1 x.2)) = fun x => φ (inv.toPerm f x).1 from rfl,
    mean_unif_equiv (inv.toPerm f) fun x => φ x.1, mean_unif_prod]
  simp only [mean_const]
theorem mean_pieces (g : (Piece → NoncePiece) → (Piece → AttemptPiece) → ℝ≥0∞) :
    mean (unif (Piece → Seed F M)) (fun v => g (fun K => (v K).nonce 0) fun K => (v K).attempt 0) =
      mean (unif (Piece → NoncePiece)) fun X => mean (unif (Piece → AttemptPiece)) (g X) := by
  rw [mean_part (β := (Piece → NoncePiece) × (Piece → AttemptPiece)) (fun v => (fun K => (v K).nonce 0, fun K => (v K).attempt 0))
    (fun v b K => { v K with nonce := update (v K).nonce 0 (b.1 K), attempt := update (v K).attempt 0 (b.2 K) })
    (fun _ _ => by simp) (fun _ _ => by simp)]
  simp only [update_self, mean_const]
  exact mean_unif_prod fun b : (Piece → NoncePiece) × (Piece → AttemptPiece) => g b.1 b.2
theorem mean_seeds {key : Party → PairKey} (hk : Injective key) (roles : Roles) (sd : Sid) (g : (Piece → Seed F M) → ℝ≥0∞) :
    mean (unif (PairKey → Sid → Seed F M)) (fun f => g fun K => seedOf F M f key roles K sd) = mean (unif (Piece → Seed F M)) g := by
  have inj : Injective fun K : Piece => (key (roles (lacking K)), sd) := fun _ _ e =>
    Fin.rev_injective (roles.injective (hk (congrArg Prod.fst e)))
  rw [← Slips.Dealer.mean_unif_comp inj, ← unif_map_equiv (Equiv.curry PairKey Sid (Seed F M)), mean_map]
  rfl

section Run
variable [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (f : PairKey → Sid → Seed F M) (key : Party → PairKey) (p : Party)
  (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3)
/-- Both tests pass on the pieces, and the challenge is whole. -/
def Pass (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Prop :=
  (∃ J σ, PassesBoth E H a s piece roles J X P msg σ) ∧ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))
/-- For each function, the run signs at least as often as the seeds at a uniform name pass. -/
theorem run_ge (K : Known) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (h3 : ∑ p, piece p = (modq s.1, modq s.2)) :
    mean (unif Sid) (fun sd => ind (Pass H a s piece roles msg (fun K => (seedOf F M f key roles K sd).nonce 0)
      fun K => (seedOf F M f key roles K sd).attempt 0)) ≤
    mean ((Bound.Wp H expandA).env.law (play (Bound.Wp H expandA) ⟨p, false⟩ a s piece f key
      (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver (Bound.Wp H expandA) msg m₁ m₂ m₃)))
      (RState.init F M) ⟨[], [], [], []⟩)) fun r =>
      ind (∃ σ, r.1.2 = some σ ∧ accepts (Bound.Wp H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True) := by
  have all := deliversAndSigns K H expandA F M f key p a s piece roles msg m₁ m₂ m₃ h1 h2 h3
  refine le_trans ?_ (mean_mono (g := fun r => ind (∀ rq sd ok, r.1.1 = some (rq, sd, ok) → Pass H a s piece roles msg
    (fun K => (seedOf F M f key roles K sd).nonce 0) fun K => (seedOf F M f key roles K sd).attempt 0)) _ fun r hr => ind_mono ?_)
  swap
  · intro h
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    obtain ⟨rq, sd, e, signs⟩ := lawWith_leaves all u r' hr'
    obtain ⟨⟨J, σ, x⟩, y⟩ := h rq sd true e
    exact ⟨σ, signs J σ x y⟩
  refine le_trans ?_ (Bound.mean_plain_aside H expandA _ _).ge
  let G : Ctx F M := ⟨⟨p, false⟩, a, s, piece, f, key⟩
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  rw [serve_seq, show (schedule askDealer ⟨roles, 1, [], [0]⟩ 0).serve _ _ = _ from G.serve_head (Bound.Wp H expandA) askDealer
    (z := RState.init F M) _ (not_at _ _ _).1 (not_at _ _ _).1 ⟨ok, by simp⟩ ⟨ok, by simp⟩, bind_assoc, mean_lawWith_sample_seq]
  refine le_mean _ fun n₁ _ => ?_
  rw [bind_assoc, mean_lawWith_sample_seq]
  refine le_mean _ fun n₂ _ => ?_
  rw [bind_assoc]
  refine le_trans ?_ (mean_lawWith_call_seq (Bound.rhW H expandA) _ (Sum.inr (.sid ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩)) _ _).ge
  refine le_trans ?_ (congrArg (mean · _) (ro_none (ν F M) (z := .sid ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩) (T := fun _ => none) rfl)).ge
  rw [mean_map]
  refine mean_mono _ fun sd _ => le_mean _ fun r hr => ind_mono fun h rq sd' ok' e => ?_
  obtain ⟨grow, path⟩ := on_of_mem (ν F M) hr
  let o : (x : Call F M) → Call.Reply F M x := fun x => (r.2 x).getD (ν F M x).support_nonempty.choose
  have ho : ∀ x v, r.2 x = some v → o x = v := fun x v e => by simp [o, e]
  have hs : o (.sid ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩) = sd := ho _ _ (grow _ _ (by simp))
  suffices key : ∀ rq sd' ok', r.1.1.1 = some (rq, sd', ok') → sd' = sd by rw [key rq sd' ok' e]; exact h
  refine path o (fun r => ∀ rq sd' ok', r.1.1 = some (rq, sd', ok') → sd' = sd) ho ?_
  refine (on_bind o).2 ((on_bind o).2 ((on_call o).2 ((on_bind o).2 ((on_call o).2 ?_))))
  rw [hs]
  have tail (x : Option (Request × Sid × Bool)) (hx : ∀ rq sd' ok', x = some (rq, sd', ok') → sd' = sd) (u) :
      On o (fun r => ∀ rq sd' ok', r.1.1 = some (rq, sd', ok') → sd' = sd)
        ((do pure (x, ← Net.signing (deliver (Bound.Wp H expandA) msg m₁ m₂ m₃)) : Net (Bound.Wp H expandA) F M _).serve
          (G.eng _) u) := by
    rw [serve_seq]
    exact on_seq o (on_true o _) fun _ _ => hx
  unfold afterName
  rw [serve_seq]
  refine on_seq o (on_true o _) ?_
  rintro ⟨_ | m, u⟩ -
  · exact tail none (fun _ _ _ e => nomatch e) u
  · exact on_mono o (Ctx.on_afterDeal_some o _ _ _ _ _ _) fun r ⟨ok, e⟩ => tail _ (fun _ _ _ e' =>
      (Prod.mk.inj (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).2).1.symm) _
end Run

theorem signsOften (K : Known) : SignsOften := by
  intro E H expandA F M key p a s piece roles msg m₁ m₂ m₃ hk h1 h2 h3
  have main : (mean (unif (Piece → NoncePiece)) fun X => mean (unif (Piece → AttemptPiece)) fun P =>
      ind (Pass H a s piece roles msg X P)).toReal ≤ firstSigns H expandA F M key p a s piece roles msg m₁ m₂ m₃ := by
    unfold firstSigns
    dsimp only
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (mean_ind_true (fixedLaw H expandA _)).le)
    rw [fixedLaw_bind, show fixedLaw H expandA (sample (unif (PairKey → Sid → Seed F M))) = unif _ from Gyre.Online.law_sample _, mean_bind,
      ← mean_pieces (F := F) (M := M), ← mean_const (unif Sid) (mean _ _),
      ← funext fun sd => mean_seeds hk roles sd fun v => ind (Pass H a s piece roles msg (fun K => (v K).nonce 0)
        fun K => (v K).attempt 0), mean_comm]
    refine mean_mono _ fun f _ => (run_ge H expandA f key p a s piece roles msg m₁ m₂ m₃ K h1 h2 h3).trans ?_
    rw [fixedLaw_bind, mean_bind]
    refine mean_mono _ fun r _ => ?_
    by_cases h : ∃ σ, r.1.2 = some σ ∧ accepts (Bound.Wp H expandA).hash 55 (.of a (image a.2 s)) msg σ = pure True
    · obtain ⟨σ, e1, e2⟩ := h
      rw [e1, Option.elim_some, e2, fixedLaw_pure, mean_pure]
      exact ind_mono fun _ => trivial
    · rw [ind_neg h]; exact zero_le
  refine ⟨le_trans (le_of_eq ?_) main, fun hE => le_trans ?_ main⟩
  · unfold Env.Pr
    rw [← mean_ind_true]
    simp only [Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
    rfl
  · let J : Piece := lackedBy ((⟨p, false⟩ : Corruption).role roles)
    rw [mean_part (fun X => X J) (fun X x => update X J x) (fun _ _ => by simp) fun _ _ => by simp]
    refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
      ind_le_one _)).1 (le_mean _ fun X _ => ?_)
    simp only [mean_part (α := Piece → AttemptPiece) (fun P => P J) (fun P y => update P J y) (fun _ _ => by simp)
      (fun _ _ => by simp) fun P => ind (Pass H a s piece roles msg _ P)]
    rw [mean_comm]
    refine le_mean _ fun P _ => ?_
    have := honestRate E H expandA M p a s piece ⟨[], [], [], []⟩ ⟨roles, 0, X, P, 0, 0⟩ msg hE h1 h2 h3
    rw [signsFrom_eq E H expandA p a s piece _ _ msg h1 h2 h3] at this
    refine ((ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)).2 this).trans ?_
    exact mean_mono _ fun x _ => mean_mono _ fun y _ => ind_mono fun h => ⟨⟨J, h.1⟩, h.2⟩
end Nunatak.Engine.Delivery
