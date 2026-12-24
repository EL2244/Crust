import Nunatak.Engine.Proof.Honest.Pair
import Nunatak.Engine.Proof.Facts.Coins
import Nunatak.Engine.Proof.Facts.Dealer
import Nunatak.Engine.Proof.Facts.Tags
import Nunatak.Engine.Proof.Check.Complete
/-! # What a signer computes from the honest dealer's message, as replays of the dealer's calls -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac} {T : Tab (Call.Reply F M)}

theorem replay_ask {α : Type} {x : Call F M} {f : x.Reply F M → Ask F M α} {b : α} :
    replay T (ask' x >>= f) = some b ↔ ∃ v, T x = some v ∧ replay T (f v) = some b := by
  rw [replay_bind_some, ask', replay_call]
theorem answer_of_replay {α : Type} {p : Ask F M α} {a : α} (h : replay T p = some a) :
    Facts.answerOf (fun x => (T x).getD (ν F M x).support_nonempty.some) p = some a := by
  induction p with
  | ret b => exact h
  | draw l k _ => cases h
  | ask x k ih =>
    obtain ⟨v, e, h⟩ := replay_ask.1 (show replay T (ask' x >>= k) = some a from h)
    show Facts.answerOf _ (k ((T x).getD _)) = _
    rw [e]; exact ih v h
theorem replay_proveFS {pr : List ℕ} {u v l₁ l₂ : ℕ → Adder.Bit} {st₁ : Stream F} {pv : F.E} {salt : B32} {s : Sid} {g0 : B64}
    {lv : Fin 5 → LevelVals F} {gs : Fin 6 → B64} {pts : Fin 5 → F.E} {wt : ℕ → F.E}
    (h : replay T (proveFS pr u v l₁ l₂ st₁ pv salt s g0) = some (lv, gs, pts, wt)) :
    gs 0 = g0 ∧ (∀ i : Fin 5, replay T (ask' (.digest salt s (.level i (lv i)))) = some (gs i.succ)) ∧
    (∀ i, lv i = Check.Field.level F pr u v l₁ l₂ wt st₁ pv pts i) ∧
    ∀ I : Inputs F M, I.sid = s → replay T (I.dealerCoins gs) = some (wt, pts) := by
  have hlv := (Facts.proveFS_digests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (answer_of_replay h)).2.2
  unfold proveFS at h
  obtain ⟨x0, c0, h⟩ := replay_ask.1 h
  obtain ⟨g1, d1, h⟩ := replay_ask.1 h
  obtain ⟨x1, c1, h⟩ := replay_ask.1 h
  obtain ⟨g2, d2, h⟩ := replay_ask.1 h
  obtain ⟨x2, c2, h⟩ := replay_ask.1 h
  obtain ⟨g3, d3, h⟩ := replay_ask.1 h
  obtain ⟨x3, c3, h⟩ := replay_ask.1 h
  obtain ⟨g4, d4, h⟩ := replay_ask.1 h
  obtain ⟨x4, c4, h⟩ := replay_ask.1 h
  obtain ⟨g5, d5, h⟩ := replay_ask.1 h
  obtain ⟨x5, c5, h⟩ := replay_ask.1 h
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₃
  subst e₁ e₂ e₃ e₄
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun I hs => ?_⟩
  · rw [ask', replay_call]
    fin_cases i
    exacts [d1, d2, d3, d4, d5]
  · exact hlv i
  · subst hs
    have e : List.ofFn ![g0, g1, g2, g3, g4, g5] = [g0, g1, g2, g3, g4, g5] := by simp [List.ofFn_succ]
    simp only [dealerCoins, bind_assoc, pure_bind, e]
    refine replay_ask.2 ⟨x0, c0, replay_ask.2 ⟨x1, c1, replay_ask.2 ⟨x2, c2, replay_ask.2 ⟨x3, c3, replay_ask.2 ⟨x4, c4,
      replay_ask.2 ⟨x5, c5, congrArg (fun p => some (_, p)) (funext fun i => ?_)⟩⟩⟩⟩⟩⟩
    fin_cases i <;> rfl

theorem digests_congr (I : Inputs F M) {p p' : PartTwo F M} (h₁ : p.1 = p'.1) (h₂ : p.2.1 = p'.2.1) :
    I.digests (.inr p) = I.digests (.inr p') := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨a', b', c'⟩ := p'
  obtain rfl : a = a' := h₁
  obtain rfl : b = b' := h₂
  rfl
theorem unpad_inl (I : Inputs F M) {p q : PartOne F M} (h : (p - (I.seedD I.sid).padOne).restrict I.rq = q)
    (ht : (Part.tags F M (.inl q)).isSome) : I.unpad (.inl p) = some (.inl q) := by
  subst h; unfold unpad; dsimp only; rw [if_pos ht]
theorem unpad_inr (I : Inputs F M) {p q : PartTwo F M}
    (h : (p - (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq = q)
    (ht : (Part.tags F M (.inr q)).isSome) : I.unpad (.inr p) = some (.inr q) := by
  subst h; unfold unpad; dsimp only; rw [if_pos ht]
/-- The padded part of the dealer's message for signer `j`. -/
def sideOf (j : Signer) (out : (PartOne F M × B32) × (PartTwo F M × B32)) : Part F M :=
  if j = 0 then .inl out.1.1 else .inr out.2.1
variable (T) in
/-- What the signers compute from the honest dealer's message `out` on seeds `sA` and `sB`: each reads its plain part; its
digests and first part are replays; the first parts pass the test; the weights of the other's proof are a replay, on which
the gap of the dealer's pair is zero; and the tags on the coins are the true tags. -/
structure Clean (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (out : (PartOne F M × B32) × (PartTwo F M × B32))
    (gs : Fin 6 → B64) (plain : Signer → Part F M) (first : Signer → F.E × FinalPair F) (w : Signer → ℕ → F.E) : Prop where
  test : (first 0).1 = (first 1).1 ∧ Check.Field.test F (first 0).2 (first 1).2
  run : ∀ I : Inputs F M, I.A = A → I.rq = rq → I.sid = sd → I.seedD = (if I.me = 0 then sA else sB) →
    I.unpad (sideOf I.me out) = some (plain I.me) ∧ replay T (I.digests (plain I.me)) = some gs ∧
    (∀ st, replay T (I.firstPart (plain I.me) st) = some (first I.me)) ∧
    replay T (weightsOf ((I.seedD sd).coins I.other).1) = some (w I.other) ∧
    (otherFromPart (plain I.me)).2 = coinTags (((if I.me = 0 then sB else sA) sd).coinKeys I.other) ((I.seedD sd).coins I.other) ∧
    ∀ J : Inputs F M, J.A = A → J.rq = rq → J.sid = sd → J.me = I.other → J.seedD = (if J.me = 0 then sA else sB) →
      ∀ st, I.gap (plain I.me) st J (plain J.me) (w I.other) = 0

theorem clean_core {A : Mat} {rq : Request} {sd : Sid} {sA sB : Sid → Seed F M} (hok : rq.plan.Ok)
    {out : (PartOne F M × B32) × (PartTwo F M × B32)} {one : PartOne F M} {two : PartTwo F M} {t₁ t₂ : List ℕ × (ℕ → Adder.Bit) × (ℕ → Adder.Bit)}
    {own : Signer → List ℕ × (ℕ → Adder.Bit) × (ℕ → Adder.Bit)} {pts : Fin 5 → F.E} {wt w₁ w₂ : ℕ → F.E}
    (ht₁ : t₁ = batchTables rq fun side k i => Adder.dealerRel₁ side.shape (localAtDealer A rq sd sA sB 0 side k i))
    (ht₂ : t₂ = batchTables rq fun side k i => Adder.dealerRel₂ side.shape (localAtDealer A rq sd sA sB 1 side k i))
    (hown : ∀ j, own j = batchTables rq fun side k i => Adder.signerRel₁ side.shape j (localAtDealer A rq sd sA sB j side k i))
    (o₁ : out.1.1 = (one + (sA sd).padOne).restrict rq)
    (o₂ : out.2.1 = (two + (sB sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
    (tg₁ : (Part.tags F M (.inl (one.restrict rq))).isSome) (tg₂ : (Part.tags F M (.inr (two.restrict rq))).isSome)
    (a₁ : one.2.1 = Check.Field.pair₁ F (own 1).1 (own 1).2.1 (own 1).2.2 w₂ ((sB sd).proof 1) (points ((sA sd).coins 1)))
    (a₂ : one.2.2.1 = coinTags ((sB sd).coinKeys 1) ((sA sd).coins 1))
    (b₀ : two.1 = (dealtHalves A rq sd sA sB .nonce, dealtHalves A rq sd sA sB .commit))
    (b₁ : two.2.2.1 = Check.Field.pair₁ F (own 0).1 (own 0).2.1 (own 0).2.2 w₁ ((sA sd).proof 0) (points ((sB sd).coins 0)))
    (b₂ : two.2.2.2.1 = coinTags ((sA sd).coinKeys 0) ((sB sd).coins 0))
    (d0 : replay T (ask' (.digest (sB sd).salt sd (.dealt two.1))) = some (one.1 0))
    (p₂ : ∀ i : Fin 5, replay T (ask' (.digest (sB sd).salt sd (.level i (two.2.1 i)))) = some (one.1 i.succ))
    (p₃ : ∀ i, two.2.1 i = Check.Field.level F t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 wt (sA sd).proofDealer ((sB sd).proofDealer 0) pts i)
    (p₄ : ∀ I : Inputs F M, I.sid = sd → replay T (I.dealerCoins one.1) = some (wt, pts))
    (hw₁ : replay T (weightsOf ((sB sd).coins 0).1) = some w₁) (hw₂ : replay T (weightsOf ((sA sd).coins 1).1) = some w₂) :
    ∃ gs plain first w, Clean T A rq sd sA sB out gs plain first w := by
  obtain ⟨r₁, r₂, -, -, -, -, r₇, r₈, r₉, r₁₀⟩ := Facts.restrict
  have hsh : t₁.1 = planShape rq := ht₁ ▸ (r₁₀ rq _).1
  have hsh₂ : t₂.1 = t₁.1 := (ht₂ ▸ (r₁₀ rq _).2 : t₂.1 = planShape rq).trans hsh.symm
  have hdl : dealtIn (Sum.inr (two.restrict rq) : Part F M) = dealtHalves A rq sd sA sB := r₇ F M A rq sd sA sB two b₀
  have hd₁ : (two.restrict rq).1 = two.1 := (Prod.ext (congrFun hdl .nonce) (congrFun hdl .commit)).trans b₀.symm
  have hlv : (two.restrict rq).2.1 = two.2.1 := r₈ F M rq two fun i p hi => by
    rw [p₃ i]; exact r₉ F _ _ _ _ _ _ _ _ _ i p (hsh ▸ hi)
  have tab (I : Inputs F M) (P : Part F M) (c₁ : I.A = A) (c₂ : I.rq = rq) (c₃ : I.sid = sd)
      (c₄ : I.seedD = if I.me = 0 then sA else sB) (hP : I.me = 1 → P = .inr (two.restrict rq)) (st) :
      I.dealerTables P st = (if I.me = 0 then t₁ else t₂) ∧ I.firstTables P st = own I.me := by
    subst c₁ c₂ c₃
    obtain ⟨e₁, e₂⟩ := Facts.sameTables.2.2 F M I P st sA sB c₄ fun hm side k _ => by rw [hP hm, hdl]
    refine ⟨e₁.trans ?_, e₂.trans (hown _).symm⟩
    by_cases hm : I.me = 0
    · simp only [hm, if_true, ht₁]
    · simp only [hm, if_false, ht₂]
  have hsum : t₁.1.sum ≤ Facts.maxSlots := by
    rw [ht₁, Facts.lanes.1 _ _ _ (Facts.sizes.1 _ 0 0 0 0).1]
    exact (Facts.sizes.2.1 _ _ hok.1 hok.2.2.1).1
  have hh : Facts.HoldsOn t₁ t₂ := ht₁ ▸ ht₂ ▸ Facts.dealerHolds F M A rq sd sA sB
  clear ht₁ ht₂ hown
  refine ⟨one.1, ![.inl (one.restrict rq), .inr (two.restrict rq)],
    ![(pts 4, Check.Field.pair₁ F t₁.1 t₁.2.1 t₁.2.2 wt (sA sd).proofDealer pts),
    (pts 4, Check.Field.pair₂ F t₂.1 t₂.2.1 t₂.2.2 wt two.2.1 ((sB sd).proofDealer 0) pts)], ![w₁, w₂], ⟨rfl, ?_⟩,
    fun I c₁ c₂ c₃ c₄ => ?_⟩
  · obtain ⟨s₁, s₂⟩ := Facts.sizes.2.2.2.1 F _ t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 wt (sA sd).proofDealer ((sB sd).proofDealer 0) pts hsum
    have key := Check.complete (Check.Field.ofBit F) (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F) _
      (Facts.sizes.2.2.1 _ hsum).2.1 _ _ _ _ hh wt
      (Check.streamOf (Facts.firstDraws F (Check.draws t₁.1.sum) (sA sd).proofDealer)) ((sB sd).proofDealer 0) pts
    rw [← s₂, ← funext s₁] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsh₂, funext p₃]
    exact key
  have tb (P hP st) := (tab I P c₁ c₂ c₃ c₄ hP st).1
  have dc := p₄ I c₃
  obtain hm | hm : I.me = 0 ∨ I.me = 1 := by rcases I.me with ⟨_ | _ | _, h⟩ <;> first | exact .inl rfl | exact .inr rfl | omega
  · have ho : I.other = 1 := by rw [other, hm]; rfl
    simp only [hm, if_true] at c₄ tb
    simp only [hm, ho, c₄, sideOf, if_true, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨unpad_inl _ ?_ tg₁, rfl, fun st => ?_, hw₂, a₂, fun J e₁ e₂ e₃ e₄ e₅ st => ?_⟩
    · rw [o₁, c₂, c₃, c₄, (r₁ F M rq _ _).2.1, (r₁ F M rq _ 0).2.2, (r₁ F M rq _ _).1, add_sub_cancel_right]
    · unfold firstPart
      refine replay_bind_some.2 ⟨one.1, rfl, replay_bind_some.2 ⟨_, dc, ?_⟩⟩
      simp only [tb _ (fun h => absurd h zero_ne_one) st, c₃, c₄, replay_pure]
    · unfold Inputs.gap
      rw [e₄]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [(tab J _ e₁ e₂ e₃ e₅ (fun _ => rfl) st).2, e₅, e₃, e₄, ho, c₃, c₄, if_neg one_ne_zero, ← a₁]
      exact sub_self _
  · have ho : I.other = 0 := by rw [other, hm]; rfl
    simp only [hm, one_ne_zero, if_false] at c₄ tb
    simp only [hm, ho, c₄, sideOf, one_ne_zero, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdg : replay T (I.digests (.inr (two.restrict rq))) = some one.1 := by
      rw [digests_congr _ hd₁ hlv]
      unfold Inputs.digests
      rw [c₃, c₄]
      refine replay_bind_some.2 ⟨_, d0, replay_bind_some.2 ⟨_, p₂ 0, replay_bind_some.2 ⟨_, p₂ 1, replay_bind_some.2 ⟨_, p₂ 2,
        replay_bind_some.2 ⟨_, p₂ 3, replay_bind_some.2 ⟨_, p₂ 4, congrArg some (funext fun i => ?_)⟩⟩⟩⟩⟩⟩
      fin_cases i <;> rfl
    refine ⟨unpad_inr _ ?_ tg₂, hdg, fun st => ?_, hw₁, b₂, fun J e₁ e₂ e₃ e₄ e₅ st => ?_⟩
    · rw [o₂, c₂, c₃, c₄, (r₂ F M rq _ _).2.1, (r₂ F M rq _ 0).2.2, (r₂ F M rq _ _).1, add_sub_cancel_right]
    · unfold firstPart
      refine replay_bind_some.2 ⟨one.1, hdg, replay_bind_some.2 ⟨_, dc, ?_⟩⟩
      simp only [tb _ (fun _ => rfl) st, c₃, c₄, hlv, replay_pure]
    · unfold Inputs.gap
      rw [e₄]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [(tab J _ e₁ e₂ e₃ e₅ (fun h => absurd (e₄.symm.trans h) zero_ne_one) st).2, e₅, e₃, e₄, ho, c₃, c₄, if_pos rfl, ← b₁]
      exact sub_self _
theorem clean_of_replay {A : Mat} {rq : Request} {sd : Sid} {sA sB : Sid → Seed F M} {kA kB : ModPair} (hok : rq.plan.Ok)
    {out : (PartOne F M × B32) × (PartTwo F M × B32)} (h : replay T (dealer A rq sd sA sB kA kB) = some out) :
    ∃ gs plain first w, Clean T A rq sd sA sB out gs plain first w := by
  unfold dealer at h
  obtain ⟨g0, d0, h⟩ := replay_ask.1 h
  obtain ⟨⟨lv, gs, pts, wt⟩, hp, h⟩ := replay_bind_some.1 h
  obtain ⟨w₁, hw₁, h⟩ := replay_bind_some.1 h
  obtain ⟨w₂, hw₂, h⟩ := replay_bind_some.1 h
  obtain ⟨m₁, -, h⟩ := replay_ask.1 h
  obtain ⟨m₂, -, h⟩ := replay_ask.1 h
  have e := (Option.some.inj h).symm
  obtain ⟨p₁, p₂, p₃, p₄⟩ := replay_proveFS hp
  subst p₁
  exact clean_core hok rfl rfl (fun _ => rfl) (congrArg (·.1.1) e) (congrArg (·.2.1) e)
    (Option.isSome_iff_exists.2 ⟨_, Facts.sameTags.2.2.2.2.2.1 F M rq (_, _, _) (signingTags A rq sd sA sB 0 kA).1
      (signingTags A rq sd sA sB 0 kA).2⟩)
    (Option.isSome_iff_exists.2 ⟨_, Facts.sameTags.2.2.2.2.2.2 F M rq (_, _, _, _) (signingTags A rq sd sB sA 1 kB).1
      (signingTags A rq sd sB sA 1 kB).2⟩) rfl rfl rfl rfl rfl (by rw [ask', replay_call]; exact d0) p₂ p₃ p₄ hw₁ hw₂
end Nunatak.Engine.Honest
