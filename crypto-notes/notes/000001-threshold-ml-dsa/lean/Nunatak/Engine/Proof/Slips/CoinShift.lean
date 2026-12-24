import Nunatak.Engine.Statement.Sim
import Nunatak.Engine.Proof.Slips.CoinTools
/-! # Shifting the keys of the tags on coins

The keys `(Δ, β)` of the tags on an honest signer's coins lie in the seed that the corrupt signer lacks. The corrupt signer
sees the tags `Δ x_k + β_k` on the true coins `x_k`. The shift by `d` sets the keys to `(Δ + d, β_k - d x_k)`, which keeps those
tags. This file defines the shift on seeds and on the state of the hook with random seeds, and shows that a read of seeds
from a shifted state gives the shifted seeds. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The shift -/
/-- A seed with the keys of the tags on coins replaced. -/
def rekey (v : Seed F M) (κ : Signer → CoinKeys F) : Seed F M := { v with coinKeys := κ }
/-- The seeds of each piece with the keys of the tags on coins replaced. -/
def rekeyAll (seed : Piece → Sid → Seed F M) (κ : Piece → Sid → Signer → CoinKeys F) : Piece → Sid → Seed F M :=
  fun K s => rekey (seed K s) (κ K s)
/-- Party `p` is the corrupt party. -/
def Hit (c : Corruption) (p : Party) : Prop := c.active = true ∧ p = c.party
/-- The coins of each signer's proof, by the name of the batch, along which the shift moves the keys. -/
abbrev Dirs (F : Field₂) := Sid → Signer → Fin 5 → F.E
variable (c : Corruption) (X : Dirs F) (d : F.E)
/-- The shift of the keys in the seed that party `p` lacks, at the name `sd`: by `d` if `p` is corrupt, and none otherwise. -/
def shiftKeys (p : Party) (sd : Sid) (κ : Signer → CoinKeys F) : Signer → CoinKeys F :=
  if Hit c p then fun i => ((κ i).1 + d, fun k => (κ i).2 k - d * X sd i k) else κ
/-- The shift of a seed. -/
def shiftSeed (p : Party) (sd : Sid) (v : Seed F M) : Seed F M := rekey v (shiftKeys c X d p sd v.coinKeys)
/-- The shift of the seeds that the hook holds. -/
def shiftRand (st : RandState F M) : RandState F M :=
  { st with seeds := fun ps => (st.seeds ps).map (shiftSeed c X d ps.1 ps.2) }

theorem shiftKeys_add (e : F.E) (p : Party) (sd : Sid) (κ : Signer → CoinKeys F) :
    shiftKeys c X e p sd (shiftKeys c X d p sd κ) = shiftKeys c X (d + e) p sd κ := by
  unfold shiftKeys
  split
  · funext i
    refine Prod.ext (by simp only; ring) (funext fun k => by simp only; ring)
  · rfl
theorem shiftKeys_zero (p : Party) (sd : Sid) (κ : Signer → CoinKeys F) : shiftKeys c X 0 p sd κ = κ := by
  unfold shiftKeys
  split
  · funext i; simp
  · rfl
theorem shiftKeys_miss {p : Party} (h : ¬ Hit c p) (sd : Sid) (κ : Signer → CoinKeys F) : shiftKeys c X d p sd κ = κ :=
  if_neg h
theorem shiftSeed_add (e : F.E) (p : Party) (sd : Sid) (v : Seed F M) :
    shiftSeed c X e p sd (shiftSeed c X d p sd v) = shiftSeed c X (d + e) p sd v := by
  unfold shiftSeed
  show rekey v (shiftKeys c X e p sd (shiftKeys c X d p sd v.coinKeys)) = _
  rw [shiftKeys_add]
theorem shiftSeed_zero (p : Party) (sd : Sid) (v : Seed F M) : shiftSeed c X 0 p sd v = v := by
  unfold shiftSeed; rw [shiftKeys_zero]; rfl
theorem shiftSeed_miss {p : Party} (h : ¬ Hit c p) (sd : Sid) (v : Seed F M) : shiftSeed c X d p sd v = v := by
  unfold shiftSeed; rw [shiftKeys_miss c X d h]; rfl
/-- The shift of a seed is a bijection. -/
def shiftEquiv (p : Party) (sd : Sid) : Seed F M ≃ Seed F M where
  toFun := shiftSeed c X d p sd
  invFun := shiftSeed c X (-d) p sd
  left_inv v := by rw [shiftSeed_add, add_neg_cancel, shiftSeed_zero]
  right_inv v := by rw [shiftSeed_add, neg_add_cancel, shiftSeed_zero]
theorem shiftRand_add (e : F.E) (st : RandState F M) :
    shiftRand c X e (shiftRand c X d st) = shiftRand c X (d + e) st := by
  unfold shiftRand
  simp only [Option.map_map, Function.comp_def, shiftSeed_add]
/-- Two choices of coins that agree at the names of the seeds held give one shift. -/
theorem shiftRand_congr {X X' : Dirs F} {st : RandState F M} (h : ∀ p sd, (st.seeds (p, sd)).isSome → X sd = X' sd) :
    shiftRand c X d st = shiftRand c X' d st := by
  unfold shiftRand
  congr 1
  funext ⟨p, sd⟩
  cases e : st.seeds (p, sd) with
  | none => rfl
  | some v =>
    have := h p sd (by simp [e])
    simp only [Option.map_some, shiftSeed, shiftKeys, this]

/-! ## Reading seeds -/
section Read
variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
  (keys : Party → PairKey)
/-- The hook with random seeds. -/
abbrev hk : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) := Hook.random W c a s piece Fpr keys

/-- The draw of a hidden seed at its first read. -/
def drawAt (p : Party) (sd : Sid) (st : RandState F M) :
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (Seed F M × RandState F M) :=
  match st.seeds (p, sd) with
  | some v => pure (v, st)
  | none => (fun v => (v, { st with seeds := update st.seeds (p, sd) (some v) })) <$> sample (unif (Seed F M))
/-- The note of a hidden seed's keys at its first read at its own name. -/
def noteAt (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (st : RandState F M) : RandState F M :=
  match o with
  | some rq => if (p, sd) ∈ st.readSeeds then st else
      { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v }
  | none => st
theorem src_eq (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    (hk c W a s piece Fpr keys).src p o sd st = if hiddenKey c p then
      (fun r => (r.1, noteAt p o sd r.1 r.2)) <$> drawAt W p sd st else pure (Fpr (keys p) sd, st) := by
  unfold hk Hook.random drawAt
  dsimp only
  split
  · cases st.seeds (p, sd) <;> cases o <;> rfl
  · rfl
omit [EarlyRule] in
theorem noteAt_seeds (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (st : RandState F M) :
    (noteAt p o sd v st).seeds = st.seeds := by
  unfold noteAt; split
  · split <;> rfl
  · rfl
omit [EarlyRule] in
theorem noteAt_shift (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (st : RandState F M) :
    noteAt p o sd (shiftSeed c X d p sd v) (shiftRand c X d st) = shiftRand c X d (noteAt p o sd v st) := by
  unfold noteAt; split
  · by_cases h : (p, sd) ∈ st.readSeeds
    · rw [if_pos h, if_pos (show (p, sd) ∈ (shiftRand c X d st).readSeeds from h)]
    · rw [if_neg h, if_neg (show (p, sd) ∉ (shiftRand c X d st).readSeeds from h)]; rfl
  · rfl
omit [EarlyRule] in
theorem drawAt_follows (p : Party) (sd : Sid) (st : RandState F M) :
    Follows Never (fun r' r => r'.1 = shiftSeed c X d p sd r.1 ∧ r'.2 = shiftRand c X d r.2)
      (drawAt W p sd (shiftRand c X d st)) (drawAt W p sd st) := by
  unfold drawAt
  cases e : st.seeds (p, sd) with
  | some v =>
    have e' : (shiftRand c X d st).seeds (p, sd) = some (shiftSeed c X d p sd v) := by simp only [shiftRand, e, Option.map_some]
    simp only [e']
    exact Follows.pure ⟨rfl, rfl⟩
  | none =>
    have e' : (shiftRand c X d st).seeds (p, sd) = none := by simp only [shiftRand, e, Option.map_none]
    simp only [e']
    refine Follows.map (Follows.sample_equiv (shiftEquiv c X d p sd)) ?_
    rintro _ v rfl
    refine ⟨rfl, ?_⟩
    unfold shiftRand
    dsimp only
    congr 1
    funext ps
    by_cases h : ps = (p, sd)
    · subst h; simp [shiftEquiv]
    · simp [update_of_ne h]
theorem src_follows (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    Follows Never (fun r' r => r'.1 = shiftSeed c X d p sd r.1 ∧ r'.2 = shiftRand c X d r.2)
      ((hk c W a s piece Fpr keys).src p o sd (shiftRand c X d st)) ((hk c W a s piece Fpr keys).src p o sd st) := by
  rw [src_eq, src_eq]
  refine Follows.ite (fun _ => ?_) fun h => Follows.pure ⟨?_, rfl⟩
  · refine Follows.map (drawAt_follows c X d W p sd st) ?_
    rintro ⟨_, _⟩ ⟨v, t⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, noteAt_shift c X d p o sd v t⟩
  · exact (shiftSeed_miss c X d (fun h' => h fun _ => h'.2) _ _).symm

theorem olds_follows (p : Party) (l : List (Sid × Fin cap)) (acc' acc : List (Sid × Seed F M) × RandState F M)
    (h : acc'.1 = acc.1.map (fun y => (y.1, shiftSeed c X d p y.1 y.2)) ∧ acc'.2 = shiftRand c X d acc.2) :
    Follows Never (fun acc' acc => acc'.1 = acc.1.map (fun y => (y.1, shiftSeed c X d p y.1 y.2)) ∧
        acc'.2 = shiftRand c X d acc.2)
      (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc')
      (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc) := by
  induction l generalizing acc' acc with
  | nil => exact Follows.pure h
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    refine Follows.bind ?_ fun b' b hb => ih b' b hb
    rw [h.2]
    refine Follows.bind (src_follows c X d W a s piece Fpr keys p none x.1 acc.2) ?_
    rintro ⟨v', s'⟩ ⟨v, t⟩ ⟨e₁, e₂⟩
    exact Follows.pure ⟨by simp only [h.1, List.map_append, List.map_cons, List.map_nil]; rw [show v' = _ from e₁], e₂⟩

/-- The seeds that a read from the shifted state gives are those of the read from the state itself with other keys of the tags
on coins, which at the request's own name are the shifted keys. -/
def Rekeyed (p : Party) (sd : Sid) (f' f : Sid → Seed F M) : Prop :=
  ∃ κ : Sid → Signer → CoinKeys F, f' = (fun s' => rekey (f s') (κ s')) ∧ κ sd = shiftKeys c X d p sd (f sd).coinKeys

theorem fetch_follows (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Follows Never (fun r' r => Rekeyed c X d p sd r'.1 r.1 ∧ r'.2 = shiftRand c X d r.2)
      ((hk c W a s piece Fpr keys).fetch p rq sd (shiftRand c X d st)) ((hk c W a s piece Fpr keys).fetch p rq sd st) := by
  unfold Hook.fetch
  refine Follows.bind (src_follows c X d W a s piece Fpr keys p _ sd st) ?_
  rintro ⟨v', s'⟩ ⟨v, t⟩ ⟨e₁, e₂⟩
  refine Follows.bind (olds_follows c X d W a s piece Fpr keys p _ ([], s') ([], t) ⟨rfl, e₂⟩) ?_
  rintro ⟨l', u'⟩ ⟨l, u⟩ ⟨e₃, e₄⟩
  dsimp only at e₁ e₃ e₄
  subst e₁ e₃
  refine Follows.pure ⟨⟨fun s' => (if s' = sd then shiftSeed c X d p sd v else
    (((l.map fun y => (y.1, shiftSeed c X d p y.1 y.2)).find? (·.1 = s')).map (·.2)).getD
      (shiftSeed c X d p sd v)).coinKeys, ?_, ?_⟩, e₄⟩
  · funext s'
    by_cases h : s' = sd
    · simp only [if_pos h]; rfl
    · simp only [if_neg h, List.find?_map, Function.comp_def]
      cases l.find? (fun x => decide (x.1 = s')) <;> rfl
  · simp only [if_true]; rfl

/-- The seeds of each piece from the shifted state. -/
def RekeyedAll (rq : Request) (sd : Sid) (seed' seed : Piece → Sid → Seed F M) : Prop :=
  ∃ κ : Piece → Sid → Signer → CoinKeys F, seed' = rekeyAll seed κ ∧
    ∀ K, κ K sd = shiftKeys c X d (rq.plan.roles (lacking K)) sd (seed K sd).coinKeys

theorem seeds_follows (rq : Request) (sd : Sid) (st : RandState F M) :
    Follows Never (fun r' r => RekeyedAll c X d rq sd r'.1 r.1 ∧ r'.2 = shiftRand c X d r.2)
      ((hk c W a s piece Fpr keys).seeds rq sd (shiftRand c X d st)) ((hk c W a s piece Fpr keys).seeds rq sd st) := by
  unfold Hook.seeds
  refine Follows.bind (fetch_follows c X d W a s piece Fpr keys _ rq sd st) ?_
  rintro ⟨f₀', s₀'⟩ ⟨f₀, s₀⟩ ⟨⟨κ₀, e₀, k₀⟩, rfl⟩
  refine Follows.bind (fetch_follows c X d W a s piece Fpr keys _ rq sd s₀) ?_
  rintro ⟨f₁', s₁'⟩ ⟨f₁, s₁⟩ ⟨⟨κ₁, e₁, k₁⟩, rfl⟩
  refine Follows.bind (fetch_follows c X d W a s piece Fpr keys _ rq sd s₁) ?_
  rintro ⟨f₂', s₂'⟩ ⟨f₂, s₂⟩ ⟨⟨κ₂, e₂, k₂⟩, rfl⟩
  dsimp only at e₀ e₁ e₂ k₀ k₁ k₂
  subst e₀ e₁ e₂
  refine Follows.pure ⟨⟨![κ₀, κ₁, κ₂], ?_, ?_⟩, rfl⟩
  · funext K; fin_cases K <;> rfl
  · intro K; fin_cases K
    exacts [k₀, k₁, k₂]

theorem seedsZ_follows (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Follows Never (fun r' r => RekeyedAll c X d rq sd r'.1 r.1 ∧ r'.2.1 = r.2.1 ∧ r'.2.2 = shiftRand c X d r.2.2)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z (shiftRand c X d st))
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  unfold Hook.seedsZ
  refine Follows.bind (seeds_follows c X d W a s piece Fpr keys rq sd st) ?_
  rintro ⟨f', s'⟩ ⟨f, t⟩ ⟨⟨κ, e, k⟩, rfl⟩
  dsimp only at e
  subst e
  exact Follows.pure ⟨⟨κ, rfl, k⟩, rfl, rfl⟩

/-! ## What a read holds -/
/-- The seed of the key that party `p` lacks at the name `sd`, if the hook holds it or it is the PRF under a named key. -/
def seedAt (st : RandState F M) (p : Party) (sd : Sid) : Option (Seed F M) :=
  if hiddenKey c p then st.seeds (p, sd) else some (Fpr (keys p) sd)
/-- The hook keeps every seed that it held. -/
def Grow (st st' : RandState F M) : Prop := ∀ ps v, st.seeds ps = some v → st'.seeds ps = some v
omit [EarlyRule] in
theorem Grow.refl (st : RandState F M) : Grow st st := fun _ _ h => h
omit [EarlyRule] in
theorem Grow.trans {st st' st'' : RandState F M} (h : Grow st st') (h' : Grow st' st'') : Grow st st'' :=
  fun ps v e => h' ps v (h ps v e)
omit [EarlyRule] in
theorem Grow.seedAt {st st' : RandState F M} (h : Grow st st') {p : Party} {sd : Sid} {v : Seed F M}
    (e : seedAt c Fpr keys st p sd = some v) : seedAt c Fpr keys st' p sd = some v := by
  unfold Coin.seedAt at e ⊢
  split
  · rw [if_pos ‹_›] at e; exact h _ _ e
  · rwa [if_neg ‹_›] at e

theorem src_leaves (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => Grow st r.2 ∧ seedAt c Fpr keys r.2 p sd = some r.1) ((hk c W a s piece Fpr keys).src p o sd st) := by
  rw [src_eq]
  refine lv_ite (fun h => ?_) fun h => lv_pure ⟨Grow.refl _, if_neg h⟩
  refine lv_map (P := fun r => Grow st r.2 ∧ r.2.seeds (p, sd) = some r.1) ?_ fun r hr =>
    ⟨fun ps v e => by rw [noteAt_seeds]; exact hr.1 ps v e, (if_pos h).trans (by rw [noteAt_seeds]; exact hr.2)⟩
  unfold drawAt
  cases e : st.seeds (p, sd) with
  | some v => exact lv_pure ⟨Grow.refl _, e⟩
  | none =>
    refine lv_map (lv_true _) fun v _ => ⟨fun ps w hw => ?_, update_self ..⟩
    have : ps ≠ (p, sd) := fun h => by rw [h, e] at hw; cases hw
    simp only [update_of_ne this, hw]
theorem fetch_leaves (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => Grow st r.2 ∧ seedAt c Fpr keys r.2 p sd = some (r.1 sd))
      ((hk c W a s piece Fpr keys).fetch p rq sd st) := by
  unfold Hook.fetch
  refine lv_bind (src_leaves c W a s piece Fpr keys p _ sd st) ?_
  rintro ⟨v, t⟩ ⟨g, e⟩
  have key : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M) × RandState F M),
      Leaves (fun r => Grow acc.2 r.2) (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => exact fun acc => Grow.refl _
    | cons x l ih =>
      intro acc
      rw [List.foldlM_cons]
      refine lv_bind (P := fun r => Grow acc.2 r.2) ?_ fun b hb => lv_mono (ih b) fun _ h => hb.trans h
      exact lv_bind (src_leaves c W a s piece Fpr keys p none x.1 acc.2) fun _ h => h.1
  refine lv_bind (key _ ([], t)) ?_
  rintro ⟨l, u⟩ g'
  exact lv_pure ⟨g.trans g', by simpa only [if_true] using g'.seedAt c Fpr keys e⟩
theorem seedsZ_leaves (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun r => Grow st r.2.2 ∧ (∀ K, seedAt c Fpr keys r.2.2 (rq.plan.roles (lacking K)) sd = some (r.1 K sd)) ∧
      r.2.1 = (z.known c rq sd r.1).keyCheck r.2.2.hiddenKeys) ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc]
  refine lv_bind (fetch_leaves c W a s piece Fpr keys _ rq sd st) ?_
  rintro ⟨f₀, s₀⟩ ⟨g₀, e₀⟩
  simp only [bind_assoc]
  refine lv_bind (fetch_leaves c W a s piece Fpr keys _ rq sd s₀) ?_
  rintro ⟨f₁, s₁⟩ ⟨g₁, e₁⟩
  simp only [bind_assoc]
  refine lv_bind (fetch_leaves c W a s piece Fpr keys _ rq sd s₁) ?_
  rintro ⟨f₂, s₂⟩ ⟨g₂, e₂⟩
  refine lv_pure ⟨g₀.trans (g₁.trans g₂), fun K => ?_, rfl⟩
  fin_cases K
  exacts [(g₁.trans g₂).seedAt c Fpr keys e₀, g₂.seedAt c Fpr keys e₁, e₂]
end Read
end Nunatak.Engine.Coin
