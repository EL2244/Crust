import Nunatak.Engine.Proof.Hosts.KeepSeedJ
import Nunatak.Engine.Proof.Slips.CoinShift
import Nunatak.Engine.Proof.Facts.Tags
import Nunatak.Engine.Proof.Facts.Restrict
/-! # The records where a batch joins, and three facts that the real engine keeps

The real engine with random seeds joins a batch to signing with the values that the signers computed (`records`). This file
shows that these are the records from the seeds' own values (`ideal`) at a state where the delivered run's openings are true,
the parts of the honest dealer are true and signing holds the true records of the old nonces (`records_eq_ideal`,
`records_eq_ideal_join`).

It also shows that each step of the real engine keeps, on live results, that the honest dealer's answers have its form
(`RState.DealtTrue`), that a run's part under an honest dealer is the plain part of an answer (`RState.Parts`), and, once the
done runs' openings are true, that signing holds the true record of each nonce that joined (`RState.ProtoTrue`)
(`records_step`). Last, under an honest dealer the second signer's part holds the dealer's halves (`dealtIn_of`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

namespace Records
section Agree
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Two choices of one key's seeds agree at a request's name and at the names of its old nonces. -/
def Agree (rq : Request) (sd : Sid) (f g : Sid → Seed F M) : Prop := f sd = g sd ∧ ∀ o ∈ rq.plan.old, f o.1 = g o.1

theorem Agree.symm {rq : Request} {sd : Sid} {f g : Sid → Seed F M} (h : Agree rq sd f g) : Agree rq sd g f :=
  ⟨h.1.symm, fun o ho => (h.2 o ho).symm⟩

theorem Agree.trans {rq : Request} {sd : Sid} {f g k : Sid → Seed F M} (h : Agree rq sd f g) (h' : Agree rq sd g k) :
    Agree rq sd f k := ⟨h.1.trans h'.1, fun o ho => (h.2 o ho).trans (h'.2 o ho)⟩

/-- The seeds of a request as the engine reads them agree with the view at the request's name and old names. -/
theorem agree_at (v : SeedView F M) (rq : Request) (sd : Sid) (K : Piece) :
    Agree rq sd (v.at rq sd K) (v.of rq.plan.roles K) := by
  refine ⟨?_, fun o ho => ?_⟩
  · unfold SeedView.at SeedView.of
    rw [if_neg fun h => h.2 rfl]
  · unfold SeedView.at SeedView.of
    by_cases e : o.1 = sd
    · rw [if_neg fun h => h.2 e, e]
    · rw [if_pos ⟨List.mem_map_of_mem ho, e⟩]

theorem oldAt_mem {p : Plan} {j : ℕ} {x : Sid × Fin cap} (h : p.oldAt j = some x) : x ∈ p.old := by
  unfold Plan.oldAt at h
  split_ifs at h
  exact List.mem_of_getElem? h

theorem noncePiece_congr {rq : Request} {sd : Sid} {f g : Sid → Seed F M} (h : Agree rq sd f g) (j : ℕ) :
    noncePiece f sd rq.plan j = noncePiece g sd rq.plan j := by
  unfold noncePiece
  cases e : rq.plan.oldAt j with
  | none => simp only [h.1]
  | some x => obtain ⟨s', n⟩ := x; simp only [h.2 _ (oldAt_mem e)]

theorem signingTags_congr {A : Mat} {rq : Request} {sd : Sid} {f f' g g' : Sid → Seed F M} (hf : Agree rq sd f f')
    (hg : Agree rq sd g g') (K : Piece) (key : ModPair) : signingTags A rq sd f g K key = signingTags A rq sd f' g' K key := by
  unfold signingTags
  simp only [hf.1, hg.1, noncePiece_congr hf]

theorem dealtHalves_congr {A : Mat} {rq : Request} {sd : Sid} {f f' g g' : Sid → Seed F M} (hf : Agree rq sd f f')
    (hg : Agree rq sd g g') : dealtHalves A rq sd f g = dealtHalves A rq sd f' g' := by
  have e : dealerCoord A rq sd f g = dealerCoord A rq sd f' g' := by
    funext side k i
    cases side <;> simp only [dealerCoord, hf.1, hg.1, noncePiece_congr hf, noncePiece_congr hg]
  unfold dealtHalves
  rw [e]

theorem dealerForm_congr {A : Mat} {rq : Request} {sd : Sid} {f f' g g' : Sid → Seed F M} (hf : Agree rq sd f f')
    (hg : Agree rq sd g g') {keyA keyB : ModPair} {out : (PartOne F M × B32) × (PartTwo F M × B32)}
    (h : DealerForm A rq sd f g keyA keyB out) : DealerForm A rq sd f' g' keyA keyB out := by
  unfold DealerForm at h ⊢
  rw [← signingTags_congr hf hg, ← signingTags_congr hg hf, ← dealtHalves_congr hf hg, ← hf.1, ← hg.1]
  exact h

/-- The honest dealer's answer has its form, whatever the oracles answer. -/
theorem dealer_leaves (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (keyA keyB : ModPair) :
    Leaves (DealerForm A rq sd sA sB keyA keyB) (dealer A rq sd sA sB keyA keyB) := by
  unfold dealer
  refine leaves_bind_all _ fun g0 => leaves_bind_all _ fun q => ?_
  obtain ⟨levels, gs, pts, wt⟩ := q
  refine leaves_bind_all _ fun w₁ => leaves_bind_all _ fun w₂ => leaves_bind_all _ fun m₁ => leaves_bind_all _ fun m₂ => ?_
  exact leaves_pure ⟨⟨(_, _, _), rfl⟩, ⟨(_, _, _), rfl⟩⟩

/-- The pad comes off a restricted part for `E₁`. -/
theorem one_unpad (rq : Request) (x pad : PartOne F M) :
    PartOne.restrict rq (PartOne.restrict rq (x + pad) - pad) = PartOne.restrict rq x := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨p1, p2, p3, p4, p5⟩ := pad
  simp only [PartOne.restrict, Prod.mk_add_mk, Prod.mk_sub_mk, add_sub_cancel_right, Prod.mk.injEq, true_and]
  funext a
  split_ifs with h <;> simp [h]

/-- The pad comes off a restricted part for `E₂`. -/
theorem two_unpad (rq : Request) (x pad : PartTwo F M) :
    PartTwo.restrict rq (PartTwo.restrict rq (x + pad) - pad) = PartTwo.restrict rq x := by
  obtain ⟨⟨x0, x1⟩, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨⟨p0, p1⟩, p2, p3, p4, p5, p6⟩ := pad
  simp only [PartTwo.restrict, Prod.mk_add_mk, Prod.mk_sub_mk, add_sub_cancel_right, Prod.mk.injEq, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · funext k c l; split_ifs with h <;> simp [h]
  · funext k c l; split_ifs with h <;> simp [h]
  · funext i v; split_ifs with h <;> simp [h]
  · funext a; split_ifs with h <;> simp [h]
end Agree

/-! ## Reading the seeds of the hook with random seeds -/
section Read
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

theorem view_of_seedAt {st : RandState F M} {p : Party} {sd : Sid} {v : Seed F M}
    (h : Coin.seedAt c Fpr keys st p sd = some v) :
    st.view c Fpr keys p sd = v ∧ (hiddenKey c p → (st.seeds (p, sd)).isSome) := by
  unfold Coin.seedAt at h
  unfold RandState.view
  split_ifs at h ⊢ with hk
  · simp [h]
  · exact ⟨Option.some.inj h, fun h' => absurd h' hk⟩

/-- A seed that is held keeps its value in the view as the hook draws more. -/
theorem view_grow {st st' : RandState F M} (hg : Coin.Grow st st') {p : Party} {sd : Sid}
    (h : hiddenKey c p → (st.seeds (p, sd)).isSome) : st'.view c Fpr keys p sd = st.view c Fpr keys p sd := by
  unfold RandState.view
  split_ifs with hk
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h hk)
    rw [hg _ _ hv, hv]
  · rfl

theorem held_grow {st st' : RandState F M} (hg : Coin.Grow st st') {roles : Roles} {sd : Sid} (h : st.Held c roles sd) :
    st'.Held c roles sd := fun K hk => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h K hk)
  rw [hg _ _ hv]; rfl

theorem of_grow {st st' : RandState F M} (hg : Coin.Grow st st') {roles : Roles} {sd : Sid} (h : st.Held c roles sd)
    (K : Piece) : (st'.view c Fpr keys).of roles K sd = (st.view c Fpr keys).of roles K sd :=
  view_grow c Fpr keys hg (h K)

theorem agree_grow {st st' : RandState F M} (hg : Coin.Grow st st') {rq : Request} {sd : Sid}
    (h : st.Held c rq.plan.roles sd) (ho : ∀ o ∈ rq.plan.old, st.Held c rq.plan.roles o.1) (K : Piece) :
    Agree rq sd ((st.view c Fpr keys).of rq.plan.roles K) ((st'.view c Fpr keys).of rq.plan.roles K) :=
  ⟨(of_grow c Fpr keys hg h K).symm, fun o hm => (of_grow c Fpr keys hg (ho o hm) K).symm⟩

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem src_leaves (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => r.2.proto = st.proto ∧ Coin.Grow st r.2 ∧ Coin.seedAt c Fpr keys r.2 p sd = some r.1)
      ((Hook.random W c a s piece Fpr keys).src p o sd st) := by
  refine leaves_and ?_ (Coin.src_leaves c W a s piece Fpr keys p o sd st)
  show Leaves _ ((Coin.hk c W a s piece Fpr keys).src p o sd st)
  rw [Coin.src_eq]
  split_ifs
  · refine leaves_map _ ?_
    have hn : ∀ (v : Seed F M) (t : RandState F M), (Coin.noteAt p o sd v t).proto = t.proto := by
      intro v t; unfold Coin.noteAt; split
      · split <;> rfl
      · rfl
    unfold Coin.drawAt
    cases st.seeds (p, sd) with
    | some v => exact leaves_pure (hn _ _)
    | none => exact leaves_map _ (leaves_true (fun v => hn _ _) _)
  · exact leaves_pure rfl

theorem fetch_leaves (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => r.2.proto = st.proto ∧ Coin.Grow st r.2 ∧ Coin.seedAt c Fpr keys r.2 p sd = some (r.1 sd) ∧
        ∀ o ∈ rq.plan.old, Coin.seedAt c Fpr keys r.2 p o.1 = some (r.1 o.1))
      ((Hook.random W c a s piece Fpr keys).fetch p rq sd st) := by
  unfold Hook.fetch
  refine leaves_bind_of (src_leaves c Fpr keys W a s piece p _ sd st) ?_
  rintro ⟨v, t⟩ ⟨hp, g, e⟩
  have key : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M) × RandState F M),
      (∀ y ∈ acc.1, Coin.seedAt c Fpr keys acc.2 p y.1 = some y.2) →
      Leaves (fun r => r.2.proto = acc.2.proto ∧ Coin.Grow acc.2 r.2 ∧
          (∀ y ∈ r.1, Coin.seedAt c Fpr keys r.2 p y.1 = some y.2) ∧ (∀ y ∈ acc.1, y ∈ r.1) ∧
          ∀ x ∈ l, ∃ y ∈ r.1, y.1 = x.1)
        (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
          let (v, s) ← (Hook.random W c a s piece Fpr keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => exact fun acc h => ⟨rfl, Coin.Grow.refl _, h, fun _ hy => hy, fun _ hx => by simp at hx⟩
    | cons x l ih =>
      intro acc h
      rw [List.foldlM_cons]
      refine leaves_bind_of (G := fun b => b.2.proto = acc.2.proto ∧ Coin.Grow acc.2 b.2 ∧
        (∀ y ∈ b.1, Coin.seedAt c Fpr keys b.2 p y.1 = some y.2) ∧ (∀ y ∈ acc.1, y ∈ b.1) ∧ ∃ y ∈ b.1, y.1 = x.1) ?_ ?_
      · refine leaves_bind_of (src_leaves c Fpr keys W a s piece p none x.1 acc.2) ?_
        rintro ⟨w, u⟩ ⟨h1, h2, h3⟩
        refine leaves_pure ⟨h1, h2, fun y hy => ?_, fun y hy => List.mem_append_left _ hy, (x.1, w), by simp, rfl⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact h2.seedAt c Fpr keys (h y hy)
        · rw [List.mem_singleton.1 hy]; exact h3
      · rintro b ⟨h1, h2, h3, h4, y, hy, h5⟩
        refine leaves_mono (ih b h3) fun r hr => ⟨hr.1.trans h1, h2.trans hr.2.1, hr.2.2.1,
          fun z hz => hr.2.2.2.1 z (h4 z hz), fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨y, hr.2.2.2.1 y hy, h5⟩
        · exact hr.2.2.2.2 z hz
  refine leaves_bind_of (key _ ([], t) (by simp)) ?_
  rintro ⟨l, u⟩ ⟨h1, h2, h3, -, h5⟩
  refine leaves_pure ⟨h1.trans hp, g.trans h2, by simpa only [if_true] using h2.seedAt c Fpr keys e, fun o ho => ?_⟩
  dsimp only
  split_ifs with hs
  · rw [hs]; exact h2.seedAt c Fpr keys e
  · obtain ⟨y, hy, hy1⟩ := h5 o ho
    cases hf : l.find? (fun x => decide (x.1 = o.1)) with
    | none => exact absurd (by simpa using hy1) (List.find?_eq_none.1 hf y hy)
    | some w =>
      have hw := List.find?_some hf
      simp only [decide_eq_true_eq] at hw
      simp only [Option.map_some, Option.getD_some]
      rw [← hw]; exact h3 w (List.mem_of_find?_eq_some hf)

/-- What a read of a request's seeds gives: the hook keeps its seeds and its state of signing, the seeds at the request's name
and at its old names are held and are the view's, and the engine's state changes only in its keys and slips. -/
def ReadFacts (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M)
    (q : (Piece → Sid → Seed F M) × RState F M × RandState F M) : Prop :=
  q.2.2.proto = st.proto ∧ Coin.Grow st q.2.2 ∧ q.2.2.Held c rq.plan.roles sd ∧
    (∀ o ∈ rq.plan.old, q.2.2.Held c rq.plan.roles o.1) ∧
    (∀ K, Agree rq sd (q.1 K) ((q.2.2.view c Fpr keys).of rq.plan.roles K)) ∧ z.Frame q.2.1 ∧ q.2.1.dealt = z.dealt

theorem seedsZ_leaves (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (ReadFacts c Fpr keys rq sd z st) ((Hook.random W c a s piece Fpr keys).seedsZ c rq sd z st) := by
  have hfr := seedsZ_frame (Hook.random W c a s piece Fpr keys) c rq sd z st
  refine leaves_mono (leaves_and hfr (P' := fun q => q.2.2.proto = st.proto ∧ Coin.Grow st q.2.2 ∧
    (∀ K, Coin.seedAt c Fpr keys q.2.2 (rq.plan.roles (lacking K)) sd = some (q.1 K sd) ∧
      ∀ o ∈ rq.plan.old, Coin.seedAt c Fpr keys q.2.2 (rq.plan.roles (lacking K)) o.1 = some (q.1 K o.1)) ∧
    q.2.1.dealt = z.dealt) ?_) ?_
  · unfold Hook.seedsZ Hook.seeds
    simp only [bind_assoc]
    refine leaves_bind_of (fetch_leaves c Fpr keys W a s piece _ rq sd st) ?_
    rintro ⟨f₀, s₀⟩ ⟨p₀, g₀, e₀, o₀⟩
    simp only [bind_assoc]
    refine leaves_bind_of (fetch_leaves c Fpr keys W a s piece _ rq sd s₀) ?_
    rintro ⟨f₁, s₁⟩ ⟨p₁, g₁, e₁, o₁⟩
    simp only [bind_assoc]
    refine leaves_bind_of (fetch_leaves c Fpr keys W a s piece _ rq sd s₁) ?_
    rintro ⟨f₂, s₂⟩ ⟨p₂, g₂, e₂, o₂⟩
    refine leaves_pure ⟨p₂.trans (p₁.trans p₀), g₀.trans (g₁.trans g₂), fun K => ?_, by
      simp [RState.keyCheck, RState.known]⟩
    fin_cases K
    · exact ⟨(g₁.trans g₂).seedAt c Fpr keys e₀, fun o ho => (g₁.trans g₂).seedAt c Fpr keys (o₀ o ho)⟩
    · exact ⟨g₂.seedAt c Fpr keys e₁, fun o ho => g₂.seedAt c Fpr keys (o₁ o ho)⟩
    · exact ⟨e₂, o₂⟩
  · rintro q ⟨hf, h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun K => (view_of_seedAt c Fpr keys (h3 K).1).2,
      fun o ho K => (view_of_seedAt c Fpr keys ((h3 K).2 o ho)).2, fun K => ⟨?_, fun o ho => ?_⟩, hf, h4⟩
    · exact (view_of_seedAt c Fpr keys (h3 K).1).1.symm
    · exact (view_of_seedAt c Fpr keys ((h3 K).2 o ho)).1.symm

/-- A program of the engine's oracles, served by the hook with random seeds, leaves the hook's state as it was. -/
theorem run_leaves {α : Type} {P : α → Prop} {p : Ask F M α} (hp : Leaves P p) (st : RandState F M) :
    Leaves (fun r => P r.1 ∧ r.2 = st) ((Hook.random W c a s piece Fpr keys).run p st) := by
  unfold Hook.run
  induction p with
  | ret x => exact ⟨hp, rfl⟩
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
end Read
end Records

namespace Records
/-! ## Signing keeps the roles, pieces and rounding of each nonce -/
section Sign
variable {M : EtaMac}

/-- Each nonce record of `st` is in `st'` at its index, with the same roles, pieces and rounding. -/
def NoncesKept (st st' : Protocol.State M) : Prop :=
  ∀ (i : ℕ) (n : Protocol.NonceRec), st.nonces[i]? = some n →
    ∃ n', st'.nonces[i]? = some n' ∧ n'.roles = n.roles ∧ n'.X = n.X ∧ n'.g = n.g

theorem NoncesKept.refl (st : Protocol.State M) : NoncesKept st st := fun _ n h => ⟨n, h, rfl, rfl, rfl⟩

theorem noncesKept_put {st : Protocol.State M} {j : ℕ} {t : Protocol.AttemptRec M} {n : Protocol.NonceRec}
    (h : st.find j = some (t, n)) {t' : Protocol.AttemptRec M} {n' : Protocol.NonceRec} (more : Log)
    (ht : t'.nonce = t.nonce) (h1 : n'.roles = n.roles) (h2 : n'.X = n.X) (h3 : n'.g = n.g) :
    NoncesKept st (st.put j t' n' more) := by
  have hn : st.nonces[t.nonce]? = some n := by
    unfold Protocol.State.find at h
    cases e : st.attempts[j]? with
    | none => simp [e] at h
    | some t0 =>
      simp only [e, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨n0, h0, h⟩ := h
      cases h; exact h0
  intro i u e
  have hlt : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 hn).1
  simp only [Protocol.State.put, ht]
  by_cases hij : i = t.nonce
  · subst hij
    rw [hn] at e; cases e
    exact ⟨n', List.getElem?_set_self hlt, h1, h2, h3⟩
  · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm hij)]; exact e, rfl, rfl, rfl⟩

theorem noncesKept_more (st : Protocol.State M) (b : List BatchRec) (more : List Protocol.NonceRec)
    (at' : List (Protocol.AttemptRec M)) (g : Log) : NoncesKept st ⟨b, st.nonces ++ more, at', g⟩ := by
  intro i u e
  exact ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, rfl, rfl, rfl⟩

theorem NoncesKept.endSession {st st' : Protocol.State M} (h : NoncesKept st st') (p : Party) :
    NoncesKept st (st'.endSession p) := by
  intro i u e
  obtain ⟨n', e', h1, h2, h3⟩ := h i u e
  exact ⟨n'.endBy p, by simp [Protocol.State.endSession, e'], h1, h2, h3⟩

theorem NoncesKept.abort {st st' : Protocol.State M} (h : NoncesKept st st') (c : Corruption) (roles : Roles) (i : Signer) :
    NoncesKept st (st'.abort c roles i) := by
  unfold Protocol.State.abort; split
  · exact h
  · exact h.endSession _

variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] Protocol.State.abort Protocol.State.endSession in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- **Each step of signing keeps the roles, pieces and rounding of each nonce.** -/
theorem parties_noncesKept (x : Protocol.Ask M) (st : Protocol.State M) :
    Leaves (fun r => NoncesKept st r.2) (Protocol.parties W c a s piece (.inr x) st) := by
  cases x <;> simp only [Protocol.parties] <;>
  repeat' (first
      | split
      | refine leaves_bind_all _ fun _ => ?_
      | exact leaves_pure (NoncesKept.refl _)
      | exact leaves_pure (noncesKept_put (by assumption) _ (by rfl) (by rfl) (by rfl) (by rfl))
      | exact leaves_pure (noncesKept_more _ _ _ _ _)
      | exact leaves_pure (NoncesKept.abort (NoncesKept.refl _) _ _ _)
      | exact leaves_pure (NoncesKept.abort (noncesKept_put (by assumption) _ (by rfl) (by rfl) (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (NoncesKept.endSession (NoncesKept.refl _) _))
end Sign
end Records

namespace Records
/-! ## The records where a batch joins -/
section Join
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The run of signer `i` of the batch with name `sd` under the roles, as the records find it. -/
abbrev runOf (z : RState F M) (roles : Roles) (sd : Sid) (i : Signer) : Option (Run F M) :=
  z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i)
/-- The tags of the part of that run, if it holds a part that decodes. -/
abbrev partOf (z : RState F M) (roles : Roles) (sd : Sid) (i : Signer) :
    Option ((Fin 256 → Tag) × (Fin cap → AttemptTags M)) :=
  ((runOf z roles sd i).bind (·.st.part)).bind (Part.tags F M)

theorem runOf_some {z : RState F M} {roles : Roles} {sd : Sid} {i : Signer} {r : Run F M} (h : runOf z roles sd i = some r) :
    r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i) := by
  have hp := List.find?_some h
  simpa only [decide_eq_true_eq] using hp

theorem request_of {z : RState F M} (hN : z.Names) {rq : Request} {sd : Sid} (hmem : (rq, sd) ∈ z.names) {r : Run F M}
    (hr : r ∈ z.runs) (hs : r.sid = some sd) : r.request = some rq := by
  obtain ⟨rq0, e0, n0⟩ := hN.runs r hr sd hs
  have := hN.one _ n0 _ hmem rfl
  simp only at this
  rw [e0, this]

theorem not_at_signer {c : Corruption} {roles : Roles} (h : c.At roles 0) (i : Signer) : ¬ c.At roles (roleOf i) :=
  fun h' => Fin.succ_ne_zero i (h'.2.symm.trans h.2)

/-- At a ready batch, an honest signer's run holds a part that decodes. -/
theorem partOf_isSome {c : Corruption} {z : RState F M} (hR : z.Runs c) {rq : Request} {sd : Sid} (hrd : z.ready c rq sd)
    (hdec : ∀ r ∈ z.runs, ∀ P, r.st.part = some P → (Part.tags F M P).isSome) (i : Signer)
    (hi : ¬ c.At rq.plan.roles (roleOf i)) : ∃ tg, partOf z rq.plan.roles sd i = some tg := by
  obtain ⟨r, hr, h1, h2, h3, h4, -⟩ := hrd.2.2 i hi
  obtain hf | ⟨r1, hf⟩ : runOf z rq.plan.roles sd i = none ∨ ∃ r1, runOf z rq.plan.roles sd i = some r1 := by
    cases runOf z rq.plan.roles sd i
    exacts [.inl rfl, .inr ⟨_, rfl⟩]
  · exact absurd (decide_eq_true ⟨h1, h2, h3⟩) (List.find?_eq_none.1 hf r hr)
  · have hp := runOf_some hf
    have e : r1 = r := hR.eq_of (List.mem_of_find?_eq_some hf) hr (hp.1.trans h1.symm) hp.2.1 h2
    subst e
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h4
    obtain ⟨tg, htg⟩ := Option.isSome_iff_exists.1 (hdec r1 hr P hP)
    exact ⟨tg, Option.bind_eq_some_iff.2 ⟨P, Option.bind_eq_some_iff.2 ⟨r1, hf, hP⟩, htg⟩⟩

/-- Under an honest dealer, the tags that a run decodes from its part are the dealer's tags on the seeds: the key tags, and
the tags of each attempt of the plan. -/
theorem partOf_true {c : Corruption} {A : Mat} {piece : Party → ModPair} {v : SeedView F M}
    {seed : Piece → Sid → Seed F M} {z : RState F M} {rq : Request} {sd : Sid} (hN : z.Names) (hmem : (rq, sd) ∈ z.names)
    (hseed : ∀ K, Agree rq sd (seed K) (v.of rq.plan.roles K)) (hparts : z.Parts c v)
    (hdealt : ∀ d ∈ z.dealt, DealerForm A d.1 d.2.1 (v.of d.1.plan.roles 0) (v.of d.1.plan.roles 1)
      (keyPieceAt piece d.1.plan.roles 0) (keyPieceAt piece d.1.plan.roles 1) d.2.2)
    (h0 : ¬ c.At rq.plan.roles 0) (i : Signer) {tg : (Fin 256 → Tag) × (Fin cap → AttemptTags M)}
    (h : partOf z rq.plan.roles sd i = some tg) :
    tg = ((signingTags A rq sd (seed (pieceOf i)) (seed (verifierPiece i)) (pieceOf i)
        (keyPieceAt piece rq.plan.roles (pieceOf i))).1,
      fun t => if t.val < rq.plan.attempts.length then (signingTags A rq sd (seed (pieceOf i)) (seed (verifierPiece i))
        (pieceOf i) (keyPieceAt piece rq.plan.roles (pieceOf i))).2 t else 0) := by
  obtain ⟨P, hP, htg⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, hf, hrP⟩ := Option.bind_eq_some_iff.1 hP
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  have hr := List.mem_of_find?_eq_some hf
  obtain ⟨d, hd, e1, e2, e3⟩ := hparts r hr rq sd P (request_of hN hmem hr hp.2.1) hp.2.1 hrP h0
  obtain ⟨rq', sd', out⟩ := d
  simp only at e1 e2 e3
  subst e1 e2
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hdealt _ hd
  simp only at hx hy
  rw [signingTags_congr (hseed _) (hseed _)]
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rw [hp.1] at e3
  rcases h01 i with rfl | rfl
  · rw [plainPart, if_pos rfl, hx, one_unpad] at e3
    rw [e3, Facts.sameTags.2.2.2.2.2.1 F M rq' x] at htg
    exact (Option.some.inj htg).symm
  · rw [plainPart, if_neg (by decide), hy, two_unpad] at e3
    rw [e3, Facts.sameTags.2.2.2.2.2.2 F M rq' (_, y)] at htg
    exact (Option.some.inj htg).symm

/-- The fresh nonce records from the seeds' own values. -/
abbrev freshOf (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) : List Protocol.NonceRec :=
  (List.range rq.plan.fresh).map fun k => (⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap k),
    Nunatak.gOf fun K => (seed K sd).nonce (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec)

/-- The record that an attempt of the plan names has the batch's roles and the seeds' pieces of its nonce. -/
theorem nonce_at {v : SeedView F M} {seed : Piece → Sid → Seed F M} {z : RState F M} {rq : Request} {sd : Sid}
    {proto : Protocol.State M} (hN : z.Names) (hseed : ∀ K, Agree rq sd (seed K) (v.of rq.plan.roles K))
    (hold : z.OldJoined rq) (hproto : z.ProtoTrue v proto) {j : ℕ} (hj : j < rq.plan.nonces) (d : Protocol.NonceRec) :
    let n := (proto.nonces ++ freshOf seed rq sd).getD (if j < rq.plan.fresh then proto.nonces.length + j
      else ((rq.plan.oldAt j).bind fun x => z.indexOf (x.1, x.2.val)).getD 0) d
    n.roles = rq.plan.roles ∧ n.X = fun K => noncePiece (seed K) sd rq.plan j := by
  intro n
  by_cases hf : j < rq.plan.fresh
  · have e : n = ⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap j),
        Nunatak.gOf fun K => (seed K sd).nonce (toCap j), fun _ => none, fun _ => false⟩ := by
      simp only [n, if_pos hf, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hf, Option.map_some, Option.getD_some]
    rw [e]
    refine ⟨rfl, ?_⟩
    funext K
    simp only [noncePiece, Plan.oldAt, if_pos hf]
  · have hlt : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at hj; omega
    have ho : rq.plan.oldAt j = some rq.plan.old[j - rq.plan.fresh] := by
      simp only [Plan.oldAt, if_neg hf, List.getElem?_eq_getElem hlt]
    generalize rq.plan.old[j - rq.plan.fresh] = x at ho
    have hx := oldAt_mem ho
    obtain ⟨⟨i, hi⟩, rq', hn', hroles, -⟩ := hold x hx
    cases hfi : z.index.find? (fun y => decide (y.1 = (x.1, x.2.val))) with
    | none => exact absurd (by simp) (List.find?_eq_none.1 hfi _ hi)
    | some y =>
      have hy := List.find?_some hfi
      simp only [decide_eq_true_eq] at hy
      obtain ⟨rq'', hn'', -, m, hm, h1, h2, -⟩ := hproto y (List.mem_of_find?_eq_some hfi)
      rw [hy] at hn'' h2
      have := hN.one _ hn'' _ hn' rfl
      simp only at this h2
      subst this
      have e : n = m := by
        simp only [n, if_neg hf, ho, Option.bind_some, RState.indexOf, hfi, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1, hm]
      rw [e, h1, h2, hroles]
      refine ⟨rfl, ?_⟩
      funext K
      have hc : toCap x.2.val = x.2 := Fin.ext (Nat.mod_eq_of_lt x.2.2)
      simp only [noncePiece, ho, hc, (hseed K).2 x hx]

/-- At a ready batch with its name, the records find a done run of the batch. -/
theorem records_ref {c : Corruption} {z : RState F M} {rq : Request} {sd : Sid} (hN : z.Names) (hR : z.Runs c)
    (hmem : (rq, sd) ∈ z.names) (hrd : z.ready c rq sd) :
    ∃ rr, (((runOf z rq.plan.roles sd 0).filter fun r => ¬ c.At rq.plan.roles (roleOf 0) ∧ r.done).orElse fun _ =>
        (runOf z rq.plan.roles sd 1).filter fun r => ¬ c.At rq.plan.roles (roleOf 1) ∧ r.done) = some rr ∧
      rr ∈ z.runs ∧ rr.sid = some sd ∧ rr.done := by
  have pick : ∀ (i : Signer) (r : Run F M),
      ((runOf z rq.plan.roles sd i).filter fun r => ¬ c.At rq.plan.roles (roleOf i) ∧ r.done) = some r →
      r ∈ z.runs ∧ r.sid = some sd ∧ r.done := by
    intro i r h
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    exact ⟨List.mem_of_find?_eq_some h1, (runOf_some h1).2.1, (of_decide_eq_true h2).2⟩
  obtain ⟨-, ⟨r0, hr0, hs0, hd0⟩, -⟩ := hrd
  obtain ⟨hplan, -⟩ := Run.request_some (request_of hN hmem hr0 hs0)
  obtain ⟨hparty, hhon, -⟩ := hR.honest r0 hr0
  rw [← hplan] at hparty hhon
  have hsome : ((runOf z rq.plan.roles sd r0.me).filter fun r => ¬ c.At rq.plan.roles (roleOf r0.me) ∧ r.done) = some r0 := by
    obtain hf | ⟨r1, hf⟩ : runOf z rq.plan.roles sd r0.me = none ∨ ∃ r1, runOf z rq.plan.roles sd r0.me = some r1 := by
      cases runOf z rq.plan.roles sd r0.me
      exacts [.inl rfl, .inr ⟨_, rfl⟩]
    · exact absurd (decide_eq_true ⟨rfl, hs0, hparty⟩) (List.find?_eq_none.1 hf r0 hr0)
    · have hp := runOf_some hf
      have e : r1 = r0 := hR.eq_of (List.mem_of_find?_eq_some hf) hr0 hp.1 hp.2.1 hs0
      subst e
      exact Option.filter_eq_some_iff.2 ⟨hf, decide_eq_true ⟨hhon, hd0⟩⟩
  obtain h0 | ⟨x, h0⟩ : ((runOf z rq.plan.roles sd 0).filter fun r => ¬ c.At rq.plan.roles (roleOf 0) ∧ r.done) = none ∨
      ∃ x, ((runOf z rq.plan.roles sd 0).filter fun r => ¬ c.At rq.plan.roles (roleOf 0) ∧ r.done) = some x := by
    cases (runOf z rq.plan.roles sd 0).filter fun r => ¬ c.At rq.plan.roles (roleOf 0) ∧ r.done
    exacts [.inl rfl, .inr ⟨_, rfl⟩]
  · have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h01 r0.me with hm | hm <;> rw [hm] at hsome
    · rw [h0] at hsome; cases hsome
    · exact ⟨r0, by rw [h0]; exact hsome, pick 1 r0 hsome⟩
  · exact ⟨x, by rw [h0]; rfl, pick 0 x h0⟩
end Join
end Records

section Records
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}
open Records

/-- **The records that the signers computed are the records from the seeds' own values**, at a ready batch with its name,
when the names and runs hold, the seeds are the view's at the batch's name and old names, the done runs' openings are true,
the parts under an honest dealer are the plain parts of its answers, which have its form, every part decodes, the batch's old
nonces joined signing, and signing holds their true records. -/
theorem records_eq_ideal [EarlyRule] (c : Corruption) (a : Rho × Mat) (piece : Party → ModPair)
    (v : SeedView F M) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (proto : Protocol.State M)
    (hN : z.Names) (hR : z.Runs c) (hmem : (rq, sd) ∈ z.names) (hrd : z.ready c rq sd)
    (hseed : ∀ K, Agree rq sd (seed K) (v.of rq.plan.roles K)) (hdone : z.DoneTrue a.2 v) (hparts : z.Parts c v)
    (hdealt' : ∀ d ∈ z.dealt, DealerForm a.2 d.1 d.2.1 (v.at d.1 d.2.1 0) (v.at d.1 d.2.1 1)
      (keyPieceAt piece d.1.plan.roles 0) (keyPieceAt piece d.1.plan.roles 1) d.2.2)
    (hdec : ∀ r ∈ z.runs, ∀ P, r.st.part = some P → (Part.tags F M P).isSome) (hold : z.OldJoined rq)
    (hproto : z.ProtoTrue v proto) :
    records c a piece seed rq sd z proto = ideal c a.2 piece seed rq sd z proto := by
  have hdealt : ∀ d ∈ z.dealt, DealerForm a.2 d.1 d.2.1 (v.of d.1.plan.roles 0) (v.of d.1.plan.roles 1)
      (keyPieceAt piece d.1.plan.roles 0) (keyPieceAt piece d.1.plan.roles 1) d.2.2 := by
    intro d hd
    exact dealerForm_congr (agree_at v d.1 d.2.1 0) (agree_at v d.1 d.2.1 1) (hdealt' d hd)
  have hseed' : ∀ K, Agree rq sd (seed K) (v.at rq sd K) := fun K => (hseed K).trans (agree_at v rq sd K).symm
  obtain ⟨rr, href, hrr, hrs, hrdone⟩ := records_ref (F := F) (M := M) hN hR hmem hrd
  have hrq := request_of hN hmem hrr hrs
  have hok : rq.plan.Ok := (Run.request_some hrq).1 ▸ (hR.honest rr hrr).2.2
  obtain ⟨hg, hw⟩ := hdone rr hrr hrdone rq sd hrq hrs
  have hmac : ∀ {α : Type} (r : Role) (f : Signer → α), macKeys r f f = f := fun r f => funext fun i => ite_self _
  have hfresh : (List.range rq.plan.fresh).map (fun k => (⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap k),
      (Run.inputs F M a.2 rr rq sd seed).gFresh rr.st (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec)) =
      freshOf seed rq sd := by
    refine List.map_congr_left fun k hk => ?_
    have hk' : (toCap k).val < rq.plan.fresh := lt_of_le_of_lt (Nat.mod_le _ _) (List.mem_range.1 hk)
    have e := hg (toCap k) hk'
    have e' : (Run.inputs F M a.2 rr rq sd seed).gFresh rr.st (toCap k) =
        Nunatak.gOf fun K => (seed K sd).nonce (toCap k) := by
      simp only [fun K => (hseed' K).1]
      exact e
    rw [e']
  have hkey : ∀ i : Signer, (match partOf z rq.plan.roles sd i with
      | some t => if ¬ c.At rq.plan.roles (roleOf i) then t.1
          else keyTags (seed (verifierPiece i) sd).batchKey (keyPieceAt piece rq.plan.roles (pieceOf i))
      | none => keyTags (seed (verifierPiece i) sd).batchKey (keyPieceAt piece rq.plan.roles (pieceOf i))) =
      if c.At rq.plan.roles 0 then ((if c.At rq.plan.roles 0 then partOf z rq.plan.roles sd i else none).map (·.1)).getD 0
      else keyTags (seed (verifierPiece i) sd).batchKey (keyPieceAt piece rq.plan.roles (pieceOf i)) := by
    intro i
    by_cases h0 : c.At rq.plan.roles 0
    · obtain ⟨tg, htg⟩ := partOf_isSome hR hrd hdec i (not_at_signer h0 i)
      rw [if_pos h0, if_pos h0, htg]
      exact if_pos (not_at_signer h0 i)
    · rw [if_neg h0]
      obtain hf | ⟨tg, hf⟩ : partOf z rq.plan.roles sd i = none ∨ ∃ tg, partOf z rq.plan.roles sd i = some tg := by
        cases partOf z rq.plan.roles sd i
        exacts [.inl rfl, .inr ⟨_, rfl⟩]
      · rw [hf]
      · have e := partOf_true hN hmem hseed hparts hdealt h0 i hf
        rw [hf]
        show (if _ then tg.1 else _) = _
        rw [e]
        exact ite_self _
  have hb : (⟨rq.plan.roles, fun i => (seed (verifierPiece i) sd).batchKey, fun i => match partOf z rq.plan.roles sd i with
      | some t => if ¬ c.At rq.plan.roles (roleOf i) then t.1
          else keyTags (seed (verifierPiece i) sd).batchKey (keyPieceAt piece rq.plan.roles (pieceOf i))
      | none => keyTags (seed (verifierPiece i) sd).batchKey (keyPieceAt piece rq.plan.roles (pieceOf i))⟩ : BatchRec) =
      newBatch c piece rq.plan.roles (fun i => (seed (verifierPiece i) sd).batchKey)
        (fun i => (seed (verifierPiece i) sd).batchKey)
        fun i => ((if c.At rq.plan.roles 0 then partOf z rq.plan.roles sd i else none).map (·.1)).getD 0 := by
    unfold newBatch
    simp only [hmac]
    exact congrArg _ (funext hkey)
  unfold records ideal
  dsimp only
  rw [href]
  dsimp only
  rw [hfresh]
  refine Prod.ext ?_ rfl
  dsimp only
  congr 1
  · exact congrArg (fun b => proto.batches ++ [b]) hb
  · congr 1
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < rq.plan.attempts.length := List.mem_range.1 ht
    have hcap : (toCap t).val = t := Nat.mod_eq_of_lt (lt_of_lt_of_le ht' hok.2.2.1)
    have hj : rq.plan.placeOf t < rq.plan.nonces := by
      refine hok.2.2.2.2.1 _ ?_
      unfold Plan.placeOf
      rw [List.getD_eq_getElem _ _ ht']
      exact List.getElem_mem ht'
    obtain ⟨hn1, hn2⟩ := nonce_at hN hseed hold hproto hj ⟨rq.plan.roles, 0, 0, fun _ => none, fun _ => false⟩
    generalize (proto.nonces ++ freshOf seed rq sd).getD _ _ = n at hn1 hn2 ⊢
    have ew := hw (toCap t) (by rw [hcap]; exact ht')
    unfold newAttempt
    simp only [hmac]
    rw [← hb, hn1, Protocol.AttemptRec.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hn2]
      simp only [fun K => (hseed' K).1, fun K => noncePiece_congr (hseed' K)]
      rw [hcap] at ew
      exact ew
    · funext i
      by_cases h0 : c.At rq.plan.roles 0
      · obtain ⟨tg, htg⟩ := partOf_isSome hR hrd hdec i (not_at_signer h0 i)
        unfold Records.partOf Records.runOf at htg
        rw [if_pos h0, if_pos h0, htg]
        exact if_pos (not_at_signer h0 i)
      · rw [if_neg h0]
        obtain hf | ⟨tg, hf⟩ : partOf z rq.plan.roles sd i = none ∨ ∃ tg, partOf z rq.plan.roles sd i = some tg := by
          cases partOf z rq.plan.roles sd i
          exacts [.inl rfl, .inr ⟨_, rfl⟩]
        · unfold Records.partOf Records.runOf at hf
          rw [hf]
        · have e := partOf_true hN hmem hseed hparts hdealt h0 i hf
          have e2 : tg.2 (toCap t) = attemptTags (seed (verifierPiece i) sd).batchKey.1
              ((seed (verifierPiece i) sd).attemptKey (toCap t))
              (xi (n.X (pieceOf i)), xi' a.2 n.g (pieceOf i) (n.X (pieceOf i)) ((seed (pieceOf i) sd).attempt (toCap t)))
              ((seed (pieceOf i) sd).eta (toCap t)) := by
            rw [e]
            show (if (toCap t).val < _ then _ else _) = _
            rw [if_pos (by rw [hcap]; exact ht'), Facts.sameTags.2.1 F M a.2 rq sd _ _ i _ (toCap t) n.g, hcap, hn2]
          unfold Records.partOf Records.runOf at hf
          rw [hf]
          show (if _ then tg.2 (toCap t) else _) = _
          rw [e2]
          exact ite_self _
end Records

namespace Records
/-! ## What a step keeps -/
section Carry
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The engine's state changes with no new part, answer of the dealer or index: each part that a run holds, a run of the same
signer, request and name held before; the names only grow; and the answers and the index stay. -/
def Calm (z z' : RState F M) : Prop :=
  (∀ y ∈ z'.runs, ∀ P, y.st.part = some P →
    ∃ x ∈ z.runs, x.me = y.me ∧ x.request = y.request ∧ x.sid = y.sid ∧ x.st.part = some P) ∧
  z.names ⊆ z'.names ∧ z'.dealt = z.dealt ∧ z'.index = z.index

theorem Calm.of_runs {z z' : RState F M} (hr : z'.runs = z.runs) (hn : z.names ⊆ z'.names) (hd : z'.dealt = z.dealt)
    (hi : z'.index = z.index) : Calm z z' :=
  ⟨fun y hy _ hP => ⟨y, hr ▸ hy, rfl, rfl, rfl, hP⟩, hn, hd, hi⟩
theorem Calm.refl (z : RState F M) : Calm z z := .of_runs rfl (fun _ h => h) rfl rfl
theorem Calm.trans {z z' z'' : RState F M} (h : Calm z z') (h' : Calm z' z'') : Calm z z'' := by
  refine ⟨fun y hy P hP => ?_, fun _ e => h'.2.1 (h.2.1 e), h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
  obtain ⟨x, hx, e1, e2, e3, e4⟩ := h'.1 y hy P hP
  obtain ⟨w, hw, f1, f2, f3, f4⟩ := h.1 x hx P e4
  exact ⟨w, hw, f1.trans e1, f2.trans e2, f3.trans e3, f4⟩
theorem Calm.slip (z : RState F M) (k : SlipKind) (b : Prop) : Calm z (z.slip k b) :=
  .of_runs (by simp) (by simp) (by simp) (by simp)
theorem Calm.named (z : RState F M) (rq : Request) (sd : Sid) : Calm z (z.named rq sd) := by
  unfold RState.named
  split_ifs <;> exact .of_runs (by simp [RState.reads]) (fun _ h => List.mem_append_left _ h) (by simp [RState.reads])
    (by simp [RState.reads])
theorem Calm.frame {z z' : RState F M} (h : z.Frame z') (hd : z'.dealt = z.dealt) : Calm z z' :=
  .of_runs h.1 (h.2.1 ▸ fun _ e => e) hd h.2.2.2.2.2.1
theorem Calm.addRun (z : RState F M) (nr : Run F M) (h : nr.st.part = none) :
    Calm z ({ z with runs := z.runs ++ [nr] } : RState F M) := by
  refine ⟨fun y hy P hP => ?_, fun _ e => e, rfl, rfl⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact ⟨y, hy, rfl, rfl, rfl, hP⟩
  · rw [List.mem_singleton.1 hy, h] at hP; cases hP
theorem Calm.setRun {z : RState F M} {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) (r' : Run F M)
    (h : r'.st.part = none ∨ (r.me = r'.me ∧ r.request = r'.request ∧ r.sid = r'.sid ∧ r.st.part = r'.st.part)) :
    Calm z (z.setRun i r') := by
  refine ⟨fun y hy P hP => ?_, fun _ e => e, rfl, rfl⟩
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact ⟨y, hy, rfl, rfl, rfl, hP⟩
  · rcases h with h | ⟨h1, h2, h3, h4⟩
    · rw [h] at hP; cases hP
    · exact ⟨r, List.mem_of_getElem? hi, h1, h2, h3, h4.trans hP⟩
theorem Calm.failRun {z : RState F M} {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) : Calm z (z.failRun i r) := by
  have h := Calm.setRun hi { r with st := { r.st with failed := true } } (.inr ⟨rfl, rfl, rfl, rfl⟩)
  unfold RState.failRun
  split_ifs
  · exact h
  · exact h.trans (.of_runs rfl (fun _ e => e) rfl rfl)

variable (c : Corruption) (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- The three facts, at a state of the engine and of the hook with random seeds. -/
def Tri (z : RState F M) (st : RandState F M) : Prop :=
  z.Parts c (st.view c Fpr keys) ∧ z.DealtTrue c A piece (st.view c Fpr keys) st ∧ z.ProtoTrue (st.view c Fpr keys) st.proto
/-- The three facts, the last once the done runs' openings are true. -/
def Goal (z : RState F M) (st : RandState F M) : Prop :=
  z.Parts c (st.view c Fpr keys) ∧ z.DealtTrue c A piece (st.view c Fpr keys) st ∧
    (z.DoneTrue A (st.view c Fpr keys) → z.ProtoTrue (st.view c Fpr keys) st.proto)

variable {c A piece Fpr keys}
theorem Tri.goal {z : RState F M} {st : RandState F M} (h : Tri c A piece Fpr keys z st) : Goal c A piece Fpr keys z st :=
  ⟨h.1, h.2.1, fun _ => h.2.2⟩

/-- The three facts pass through a calm change of the engine's state, more seeds drawn and steps of signing. -/
theorem Tri.calm {z z' : RState F M} {st st' : RandState F M} (h : Tri c A piece Fpr keys z st) (hN : z.Names)
    (hH : z.Held c st) (hc : Calm z z') (hg : Coin.Grow st st') (hk : NoncesKept st.proto st'.proto) :
    Tri c A piece Fpr keys z' st' := by
  obtain ⟨hP, hD, hQ⟩ := h
  refine ⟨fun y hy rq sd P hrq hsd hp h0 => ?_, fun d hd => ?_, fun e he => ?_⟩
  · obtain ⟨x, hx, e1, e2, e3, e4⟩ := hc.1 y hy P hp
    obtain ⟨d, hd, f1, f2, f3⟩ := hP x hx rq sd P (e2.trans hrq) (e3.trans hsd) e4 h0
    refine ⟨d, hc.2.2.1 ▸ hd, f1, f2, ?_⟩
    have hh := (hD d hd).1
    rw [f1, f2] at hh
    rw [f3, e1]
    unfold plainPart
    rw [of_grow c Fpr keys hg hh 0, of_grow c Fpr keys hg hh 1]
  · rw [hc.2.2.1] at hd
    obtain ⟨h1, h2, h3⟩ := hD d hd
    have ag : ∀ K, Agree d.1 d.2.1 ((st.view c Fpr keys).at d.1 d.2.1 K) ((st'.view c Fpr keys).at d.1 d.2.1 K) :=
      fun K => ((agree_at _ _ _ K).trans (agree_grow c Fpr keys hg h1 h2 K)).trans (agree_at _ _ _ K).symm
    exact ⟨held_grow c hg h1, fun o ho => held_grow c hg (h2 o ho), dealerForm_congr (ag 0) (ag 1) h3⟩
  · rw [hc.2.2.2] at he
    obtain ⟨rq, hn, hlt, n, hm, h1, h2, h3⟩ := hQ e he
    obtain ⟨rq', hn', hh⟩ := hH.2.2 e he
    have := hN.one _ hn' _ hn rfl
    simp only at this
    subst this
    obtain ⟨n', hm', g1, g2, g3⟩ := hk _ _ hm
    refine ⟨rq', hc.2.1 hn, hlt, n', hm', g1.trans h1, ?_, by rw [g3, g2, h3]⟩
    rw [g2, h2]
    funext K
    rw [of_grow c Fpr keys hg hh K]

/-- A calm change of the engine's state alone. -/
theorem Tri.calm' {z z' : RState F M} {st : RandState F M} (h : Tri c A piece Fpr keys z st) (hc : Calm z z') :
    Tri c A piece Fpr keys z' st := by
  obtain ⟨hP, hD, hQ⟩ := h
  refine ⟨fun y hy rq sd P hrq hsd hp h0 => ?_, fun d hd => hD d (hc.2.2.1 ▸ hd), fun e he => ?_⟩
  · obtain ⟨x, hx, e1, e2, e3, e4⟩ := hc.1 y hy P hp
    obtain ⟨d, hd, f1, f2, f3⟩ := hP x hx rq sd P (e2.trans hrq) (e3.trans hsd) e4 h0
    exact ⟨d, hc.2.2.1 ▸ hd, f1, f2, e1 ▸ f3⟩
  · obtain ⟨rq, hn, rest⟩ := hQ e (hc.2.2.2 ▸ he)
    exact ⟨rq, hc.2.1 hn, rest⟩

/-- After a read of a request's seeds. -/
theorem Tri.read {z z₀ : RState F M} {st : RandState F M} (h : Tri c A piece Fpr keys z st) (hN : z.Names)
    (hH : z.Held c st) (hc : Calm z z₀) {rq : Request} {sd : Sid}
    {q : (Piece → Sid → Seed F M) × RState F M × RandState F M} (hq : ReadFacts c Fpr keys rq sd z₀ st q) :
    Tri c A piece Fpr keys q.2.1 q.2.2 :=
  h.calm hN hH (hc.trans (.frame hq.2.2.2.2.2.1 hq.2.2.2.2.2.2)) hq.2.1 (hq.1 ▸ NoncesKept.refl _)

/-- A run takes a part that, under an honest dealer, is the plain part of an answer. -/
theorem Tri.setPart {z : RState F M} {st : RandState F M} (h : Tri c A piece Fpr keys z st) (i : ℕ) (r' : Run F M)
    (hp : ∀ rq sd P, r'.request = some rq → r'.sid = some sd → r'.st.part = some P → ¬ c.At rq.plan.roles 0 →
      ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ P = plainPart (st.view c Fpr keys) rq sd r'.me d.2.2) :
    Tri c A piece Fpr keys (z.setRun i r') st := by
  refine ⟨fun y hy => ?_, h.2.1, h.2.2⟩
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h.1 y hy
  · exact hp

/-- The honest dealer gives an answer on seeds that are held and are the view's. -/
theorem Tri.deal {z : RState F M} {st : RandState F M} (h : Tri c A piece Fpr keys z st) {rq : Request} {sd : Sid}
    {seed : Piece → Sid → Seed F M} (h1 : st.Held c rq.plan.roles sd) (h2 : ∀ o ∈ rq.plan.old, st.Held c rq.plan.roles o.1)
    (h3 : ∀ K, Agree rq sd (seed K) ((st.view c Fpr keys).of rq.plan.roles K))
    {out : (PartOne F M × B32) × (PartTwo F M × B32)}
    (h4 : DealerForm A rq sd (seed 0) (seed 1) (keyPieceAt piece rq.plan.roles 0) (keyPieceAt piece rq.plan.roles 1) out) :
    Tri c A piece Fpr keys ({ z with dealt := z.dealt ++ [(rq, sd, out)] } : RState F M) st := by
  refine ⟨fun y hy rq' sd' P hrq hsd hp h0 => ?_, fun d hd => ?_, h.2.2⟩
  · obtain ⟨d, hd, rest⟩ := h.1 y hy rq' sd' P hrq hsd hp h0
    exact ⟨d, List.mem_append_left _ hd, rest⟩
  · rcases List.mem_append.1 hd with hd | hd
    · exact h.2.1 d hd
    · rw [List.mem_singleton.1 hd]
      exact ⟨h1, h2, dealerForm_congr ((h3 0).trans (agree_at _ _ _ 0).symm) ((h3 1).trans (agree_at _ _ _ 1).symm) h4⟩

/-- A ready batch joins signing with the records that the signers computed. -/
theorem Tri.join [EarlyRule] {a : Rho × Mat} {z : RState F M} {st : RandState F M} (h : Tri c a.2 piece Fpr keys z st)
    {rq : Request} {sd : Sid} {seed : Piece → Sid → Seed F M} (hN : z.Names) (hR : z.Runs c) (hmem : (rq, sd) ∈ z.names)
    (hrd : z.ready c rq sd) (hseed : ∀ K, Agree rq sd (seed K) ((st.view c Fpr keys).of rq.plan.roles K)) :
    Goal c a.2 piece Fpr keys (z.join rq sd (records c a piece seed rq sd z st.proto).2)
      { st with proto := (records c a piece seed rq sd z st.proto).1 } := by
  obtain ⟨rr, href, hrr, hrs, hrdone⟩ := records_ref (F := F) (M := M) hN hR hmem hrd
  have hrec : ∃ b at', records c a piece seed rq sd z st.proto =
      (⟨b, st.proto.nonces ++ (List.range rq.plan.fresh).map (fun k => (⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap k),
        (Run.inputs F M a.2 rr rq sd seed).gFresh rr.st (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec)),
        at', st.proto.log⟩, (List.range rq.plan.fresh).map (st.proto.nonces.length + ·)) := by
    unfold records
    dsimp only
    rw [href]
    exact ⟨_, _, rfl⟩
  obtain ⟨b, at', hrec⟩ := hrec
  rw [hrec]
  refine ⟨h.1, h.2.1, fun hdone e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · obtain ⟨rq', hn, hlt, n, hm, rest⟩ := h.2.2 e he
    exact ⟨rq', hn, hlt, n, by
      show (st.proto.nonces ++ _)[e.2]? = some n
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1]; exact hm, rest⟩
  · dsimp only at he
    rw [List.zipWith_map_right, List.zipWith_self] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hk' := List.mem_range.1 hk
    obtain ⟨hg, -⟩ := hdone rr hrr hrdone rq sd (request_of hN hmem hrr hrs) hrs
    have eg := hg (toCap k) (lt_of_le_of_lt (Nat.mod_le _ _) hk')
    refine ⟨rq, hmem, hk', ⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap k),
      (Run.inputs F M a.2 rr rq sd seed).gFresh rr.st (toCap k), fun _ => none, fun _ => false⟩, ?_, rfl, ?_, ?_⟩
    · show (st.proto.nonces ++ _)[st.proto.nonces.length + k]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range hk']
      rfl
    · funext K
      exact congrArg (fun x : Seed F M => x.nonce (toCap k)) (hseed K).1
    · show (Run.inputs F M a.2 rr rq sd seed).gFresh rr.st (toCap k) =
        Nunatak.gOf fun K => (seed K sd).nonce (toCap k)
      simp only [fun K => ((hseed K).trans (agree_at _ rq sd K).symm).1]
      exact eg
end Carry
end Records

section Step
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
open Records

theorem Records.ora_leaves (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun r => r.2 = st) ((Hook.random W c a s piece Fpr keys).ora y st) :=
  leaves_map _ (leaves_true (fun _ => rfl) _)

/-- The taking of a body keeps the three facts. -/
theorem Records.take_goal (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (st : RandState F M) (hG : z.Good c)
    (hH : z.Held c st) (h : Tri c a.2 piece Fpr keys z st) (hi : z.runs[i]? = some r) :
    Leaves (fun r => r.2.1.Live → Goal c a.2 piece Fpr keys r.2.1 r.2.2)
      (z.takeBody (Hook.random W c a s piece Fpr keys) a.2 c piece i r b st) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    by_cases hg : ¬ r.st.failed ∧ ¬ r.done
    · rw [if_pos hg]
      refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece rq sd z st) fun q hq => ?_
      have t1 := h.read hG.names hH (.refl z) hq
      obtain ⟨seed, z1, s1⟩ := q
      refine leaves_bind_of (run_leaves c Fpr keys W a s piece (Inputs.take_leaves _ _ _ _) s1) fun q hT => ?_
      obtain ⟨⟨out, st'⟩, s2⟩ := q
      obtain ⟨hT, e2⟩ := hT
      dsimp only at hT e2 t1 ⊢
      subst e2
      have g1 : z1.Good c := hq.2.2.2.2.2.1.good hG
      have hr1 : z1.runs = z.runs := hq.2.2.2.2.2.1.1
      have hn1 : z1.names = z.names := hq.2.2.2.2.2.1.2.1
      have hi2 : ∀ k₁ k₂ k₃ : Prop, (((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).runs[i]? = some r :=
        fun _ _ _ => by simp only [RState.slip_runs, hr1, hi]
      have t2 : ∀ k₁ k₂ k₃ : Prop, Tri c a.2 piece Fpr keys
          ((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st')) s2 := fun k₁ k₂ k₃ =>
        t1.calm' ((((Calm.slip _ _ _).trans (Calm.slip _ _ _)).trans (Calm.slip _ _ _)).trans
          (Calm.setRun (hi2 k₁ k₂ k₃) _ (.inr ⟨rfl, rfl, rfl, hT.1.symm⟩)))
      rcases out with _ | o
      · refine leaves_pure fun _ => ?_
        by_cases hm : r.st.mine = []
        · rw [if_pos hm]; exact (t2 _ _ _).goal
        · rw [if_neg hm]; exact (t2 _ _ _).goal
      · dsimp only
        by_cases hdel : st'.delivered
        · rw [if_pos hdel, RState.keep_eq_keepAt]
          split_ifs with hready
          · have hnr := fun k₁ k₂ k₃ => (((g1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).namesRuns_set
              (r' := r.took st') (hi2 k₁ k₂ k₃) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              (z' := ((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st')).keepAt
                (r.took st') sd (fun k => (Run.inputs F M a.2 r rq sd seed).gFresh st' (toCap k))) rfl rfl rfl
            have hmem : (rq, sd) ∈ z.names := by
              obtain ⟨rq', e, n⟩ := hG.names.runs r (List.mem_of_getElem? hi) sd hsd
              rw [hrq] at e; cases e; exact n
            have hmem' : ∀ k₁ k₂ k₃ : Prop, (rq, sd) ∈
                (((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st')).keepAt
                (r.took st') sd (fun k => (Run.inputs F M a.2 r rq sd seed).gFresh st' (toCap k))).names := fun _ _ _ => by
              simp only [RState.keepAt, RState.setRun, RState.slip_names, hn1]; exact hmem
            have t3 : ∀ k₁ k₂ k₃ : Prop, Tri c a.2 piece Fpr keys
                (((((z1.slip .coin k₁).slip .dealerRel k₂).slip .signerRel k₃).setRun i (r.took st')).keepAt
                (r.took st') sd (fun k => (Run.inputs F M a.2 r rq sd seed).gFresh st' (toCap k))) s2 := t2
            refine leaves_pure fun _ => ?_
            exact (t3 _ _ _).join (hnr _ _ _).1 (hnr _ _ _).2 (hmem' _ _ _) hready hq.2.2.2.2.1
          · exact leaves_pure fun _ => (t2 _ _ _).goal
        · rw [if_neg hdel]; exact leaves_pure fun _ => (t2 _ _ _).goal
    · rw [if_neg hg]; refine leaves_pure ?_; exact fun _ => h.goal
  · refine leaves_pure ?_; exact fun _ => h.goal

/-- The taking of the dealer's part keeps the three facts. -/
theorem Records.part_goal (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M)
    (st : RandState F M) (hG : z.Good c) (hH : z.Held c st) (h : Tri c a.2 piece Fpr keys z st) (hi : z.runs[i]? = some r)
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (hp : r.st.part = none)
    (hform : match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1) :
    Leaves (fun r => r.2.1.Live → Goal c a.2 piece Fpr keys r.2.1 r.2.2)
      ((Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece).part i r rq sd x mac (z, st)) := by
  refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece rq sd z st) fun q hq => ?_
  have t1 := h.read hG.names hH (.refl z) hq
  obtain ⟨seed, z1, s1⟩ := q
  refine leaves_bind_of (run_leaves c Fpr keys W a s piece (leaves_true (P := fun _ => True) (fun _ => trivial) _) s1)
    fun q e => ?_
  obtain ⟨mac', s2⟩ := q
  have e2 : s2 = s1 := e.2
  subst e2
  have hag : ∀ K, seed K sd = (s2.view c Fpr keys).of rq.plan.roles K sd := fun K => (hq.2.2.2.2.1 K).1
  have hi2 : ∀ b, (z1.slip .part b).runs[i]? = some r := fun b => by
    rw [RState.slip_runs]; exact (show z1.runs = z.runs from hq.2.2.2.2.2.1.1) ▸ hi
  have t2 : ∀ b, Tri c a.2 piece Fpr keys (z1.slip .part b) s2 := fun b => t1.calm' (Calm.slip _ _ _)
  have fin : ∀ (k : Prop) (P : Part F M) (r' : Run F M), r'.request = r.request → r'.sid = r.sid → r'.me = r.me →
      r'.st.part = some P → (¬ c.At rq.plan.roles 0 → ∃ d ∈ z1.dealt, d.1 = rq ∧ d.2.1 = sd ∧
        P = plainPart (s2.view c Fpr keys) rq sd r.me d.2.2) →
      Tri c a.2 piece Fpr keys ((z1.slip .part k).setRun i r') s2 := by
    intro k P r' e1 e2 e3 e4 hd
    refine (t2 k).setPart i r' fun rq' sd' P' f1 f2 f3 h0 => ?_
    rw [e1, hrq] at f1; rw [e2, hsd] at f2; rw [e4] at f3
    cases f1; cases f2; cases f3
    rw [RState.slip_dealt, e3]
    exact hd h0
  rcases x with p | p
  · have hme : r.me = 0 := hform
    have key : ∀ mac', mac = mac' → ¬ (mac = mac' ∧ ¬ (¬ c.At rq.plan.roles 0 → ∃ d ∈ z1.dealt, d.1 = rq ∧ d.2.1 = sd ∧
        d.2.2.1 = (p.restrict rq, mac))) → ¬ c.At rq.plan.roles 0 → ∃ d ∈ z1.dealt, d.1 = rq ∧ d.2.1 = sd ∧
        (Sum.inl ((p.restrict rq - ((Run.inputs F M a.2 r rq sd seed).seedD sd).padOne).restrict rq) : Part F M) =
          plainPart (s2.view c Fpr keys) rq sd r.me d.2.2 := by
      intro mac' hm hn h0
      obtain ⟨d, hd, f1, f2, f3⟩ := (not_not.1 fun g => hn ⟨hm, g⟩) h0
      refine ⟨d, hd, f1, f2, ?_⟩
      rw [plainPart, if_pos hme, f3, ← hag 0]
      simp only [Run.inputs, hme]
      rfl
    dsimp only
    split
    · rename_i hm
      refine leaves_bind_of (run_leaves c Fpr keys W a s piece (leaves_true (P := fun _ => True) (fun _ => trivial) _) s2)
        fun q e => ?_
      obtain ⟨gs, s3⟩ := q
      have e3 : s3 = s2 := e.2
      subst e3
      dsimp only
      split
      · refine leaves_bind_of (run_leaves c Fpr keys W a s piece (Inputs.send_leaves _ _ _) s3) fun q hst => ?_
        obtain ⟨⟨out, st'⟩, s4⟩ := q
        obtain ⟨e4, e5⟩ := hst
        dsimp only at e4 e5
        subst e4 e5
        refine leaves_pure fun hl => ?_
        refine Tri.goal ?_
        refine fin _ _ _ ?_ ?_ ?_ ?_ (key mac' hm.1 (RState.live_of_slip (z := z1) (k := .part) hl).1) <;> rfl
      · refine leaves_pure fun hl => ?_
        refine Tri.goal ?_
        refine fin _ _ _ ?_ ?_ ?_ ?_ (key mac' hm.1 (RState.live_of_slip (z := z1) (k := .part) hl).1) <;> rfl
    · refine leaves_pure fun _ => ?_
      refine Tri.goal ((t2 _).calm' (Calm.setRun (r := r) (hi2 _) { r with st := { r.st with failed := true } } (.inl hp)))
  · have hme : r.me = 1 := hform
    have key : ∀ mac', mac = mac' → ¬ (mac = mac' ∧ ¬ (¬ c.At rq.plan.roles 0 → ∃ d ∈ z1.dealt, d.1 = rq ∧ d.2.1 = sd ∧
        d.2.2.2 = (p.restrict rq, mac))) → ¬ c.At rq.plan.roles 0 → ∃ d ∈ z1.dealt, d.1 = rq ∧ d.2.1 = sd ∧
        (Sum.inr ((p.restrict rq - ((Run.inputs F M a.2 r rq sd seed).seedD sd).padTwo (toCount rq.plan.fresh)
          (toCount rq.plan.attempts.length)).restrict rq) : Part F M) =
          plainPart (s2.view c Fpr keys) rq sd r.me d.2.2 := by
      intro mac' hm hn h0
      obtain ⟨d, hd, f1, f2, f3⟩ := (not_not.1 fun g => hn ⟨hm, g⟩) h0
      refine ⟨d, hd, f1, f2, ?_⟩
      rw [plainPart, if_neg (by rw [hme]; decide), f3, ← hag 1]
      simp only [Run.inputs, hme]
      rfl
    dsimp only
    split
    · rename_i hm
      refine leaves_bind_of (run_leaves c Fpr keys W a s piece (leaves_true (P := fun _ => True) (fun _ => trivial) _) s2)
        fun q e => ?_
      obtain ⟨gs, s3⟩ := q
      have e3 : s3 = s2 := e.2
      subst e3
      dsimp only
      split
      · refine leaves_bind_of (run_leaves c Fpr keys W a s piece (Inputs.send_leaves _ _ _) s3) fun q hst => ?_
        obtain ⟨⟨out, st'⟩, s4⟩ := q
        obtain ⟨e4, e5⟩ := hst
        dsimp only at e4 e5
        subst e4 e5
        refine leaves_pure fun hl => ?_
        refine Tri.goal ?_
        refine fin _ _ _ ?_ ?_ ?_ ?_ (key mac' hm.1 (RState.live_of_slip (z := z1) (k := .part) hl).1) <;> rfl
      · refine leaves_pure fun hl => ?_
        refine Tri.goal ?_
        refine fin _ _ _ ?_ ?_ ?_ ?_ (key mac' hm.1 (RState.live_of_slip (z := z1) (k := .part) hl).1) <;> rfl
    · refine leaves_pure fun _ => ?_
      refine Tri.goal ((t2 _).calm' (Calm.setRun (r := r) (hi2 _) { r with st := { r.st with failed := true } } (.inl hp)))

/-- **Each step of the real engine keeps the three facts**, from a good state whose seeds are held: on live results, a run's
part under an honest dealer is the plain part of one of its answers, its answers have its form, and, once the done runs'
openings are true, signing holds the true record of each nonce that joined. -/
theorem records_step (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M) (hG : z.Good c)
    (hH : z.Held c st) (hP : z.Parts c (st.view c Fpr keys)) (hD : z.DealtTrue c a.2 piece (st.view c Fpr keys) st)
    (hQ : z.ProtoTrue (st.view c Fpr keys) st.proto) :
    Leaves (fun r => r.2.1.Live → r.2.1.Parts c (r.2.2.view c Fpr keys) ∧
        r.2.1.DealtTrue c a.2 piece (r.2.2.view c Fpr keys) r.2.2 ∧
        (r.2.1.DoneTrue a.2 (r.2.2.view c Fpr keys) → r.2.1.ProtoTrue (r.2.2.view c Fpr keys) r.2.2.proto))
      (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece) x (z, st)) := by
  have h : Tri c a.2 piece Fpr keys z st := ⟨hP, hD, hQ⟩
  show Leaves (fun r => r.2.1.Live → Goal c a.2 piece Fpr keys r.2.1 r.2.2)
    (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece) x (z, st))
  have same : ∀ {β : Type} (o : β), Leaves (fun r : β × RState F M × RandState F M =>
      r.2.1.Live → Goal c a.2 piece Fpr keys r.2.1 r.2.2)
      (pure (o, (z, st)) : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) _) := fun _ _ => h.goal
  rcases x with y | x
  · refine leaves_bind_of (ora_leaves W c a s piece Fpr keys y st) fun q e => ?_
    obtain ⟨r, s'⟩ := q
    have e' : s' = st := e
    subst e'
    refine leaves_pure fun _ => Tri.goal (h.calm' ?_)
    rcases y with y | q
    · exact Calm.slip _ _ _
    · cases q with
      | sid rq => exact (Calm.named z rq r).trans (Calm.slip _ _ _)
      | digest salt sd x =>
        exact (Calm.of_runs (z' := { z with forgerKeys := z.forgerKeys ++ [salt] }) rfl (fun _ e => e) rfl rfl).trans
          (Calm.slip _ _ _)
      | mac k x =>
        exact (Calm.of_runs (z' := { z with forgerKeys := z.forgerKeys ++ [k] }) rfl (fun _ e => e) rfl rfl).trans
          (Calm.slip _ _ _)
      | coin => exact Calm.slip _ _ _
      | weights => exact Calm.slip _ _ _
  cases x with
  | start plan =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => leaves_pure fun _ => Tri.goal (h.calm' ?_)
      exact ((Calm.slip z .fresh (∃ r ∈ z.runs, r.own = n)).trans
        (Calm.of_runs (z' := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan) rfl (fun _ e => e) rfl rfl)).trans
        (Calm.addRun _ _ rfl)
    · exact same _
  | join plan n₁ =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => leaves_bind_of (ora_leaves W c a s piece Fpr keys _ st) fun q e => ?_
      obtain ⟨sd, s'⟩ := q
      have e' : s' = st := e
      subst e'
      refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece _ _ _ s') fun q hq => ?_
      have t1 := h.read hG.names hH ((Calm.slip _ _ _).trans (Calm.named _ _ _)) hq
      obtain ⟨seed, z', s''⟩ := q
      exact leaves_pure fun _ => Tri.goal (Tri.calm' t1 (Calm.addRun z' _ rfl))
    · exact same _
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs with hg
      · refine leaves_bind_of (ora_leaves W c a s piece Fpr keys _ st) fun q e => ?_
        obtain ⟨sd, s'⟩ := q
        have e' : s' = st := e
        subst e'
        refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece _ _ _ s') fun q hq => ?_
        have t1 := h.read hG.names hH (Calm.named _ _ _) hq
        obtain ⟨seed, z', s''⟩ := q
        have hm := List.mem_of_getElem? hr
        have hi : z'.runs[i]? = some r := by
          rw [show z'.runs = _ from hq.2.2.2.2.2.1.1, RState.named_runs]; exact hr
        exact leaves_pure fun _ => Tri.goal (Tri.calm' t1 (Calm.setRun hi { r with other := some n₂, sid := some sd }
          (.inl (hG.noName r hm (hG.otherName r hm hg.2)).1)))
      · exact same _
    · exact same _
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs
    · refine leaves_bind_of (ora_leaves W c a s piece Fpr keys _ st) fun q e => ?_
      obtain ⟨sd, s'⟩ := q
      have e' : s' = st := e
      subst e'
      refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece rq sd (z.named rq sd) s') fun q hq => ?_
      have t1 := h.read hG.names hH (Calm.named _ _ _) hq
      obtain ⟨seed, z2, s2⟩ := q
      dsimp only
      split_ifs
      · refine leaves_bind_of (run_leaves c Fpr keys W a s piece (dealer_leaves _ _ _ _ _ _ _) s2) fun q e => ?_
        obtain ⟨out, s3⟩ := q
        obtain ⟨e1, e2⟩ := e
        dsimp only at e1 e2
        subst e2
        exact leaves_pure fun _ => Tri.goal (Tri.deal t1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 e1)
      · exact leaves_pure fun _ => Tri.goal t1
    · exact same _
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hg
        · exact part_goal W c a s piece Fpr keys i r rq sd x mac z st hG hH h hr hrq hsd hg.1 hg.2.2
        · exact same _
      · exact same _
    · exact same _
  | body i b =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · split_ifs
        · exact take_goal W c a s piece Fpr keys i r b z st hG hH h hr
        · exact same _
      · exact same _
    · exact same _
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · split_ifs
        · exact same _
        · split
          · split
            · split_ifs
              · exact take_goal W c a s piece Fpr keys i r _ z st hG hH h hr
              · exact leaves_pure fun _ => Tri.goal (h.calm' (Calm.failRun hr))
            · exact same _
          · exact same _
      · exact same _
    · exact same _
  | sign x =>
    have hs : ∀ y : Protocol.Ask M, Leaves (fun r : y.Reply × RState F M × RandState F M =>
        r.2.1.Live → Goal c a.2 piece Fpr keys r.2.1 r.2.2)
        ((fun r => (r.1, (z, r.2))) <$> (Hook.random W c a s piece Fpr keys).sign y st) := fun y =>
      leaves_map _ (leaves_map _ (leaves_mono (Coin.lv_via (parties_noncesKept W c a s piece y st.proto) _)
        fun r hr _ => Tri.goal (h.calm hG.names hH (.refl z) (fun _ _ e => e) hr)))
    have hx := hs x
    cases x
    all_goals first
      | exact same _
      | exact hx
  | spoil i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs
      · exact leaves_pure fun _ => Tri.goal (h.calm' (Calm.failRun hr))
      · exact same _
    · exact same _
  | view i => exact same _
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · refine leaves_bind_of (seedsZ_leaves c Fpr keys W a s piece _ _ z st) fun q hq => ?_
        have t1 := h.read hG.names hH (.refl z) hq
        obtain ⟨seed, z', s'⟩ := q
        exact leaves_pure fun _ => Tri.goal t1
      · exact same _
    · exact same _
end Step

section AtJoin
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}
open Records

/-- In a good state, the old nonces of a run's request have joined signing. -/
theorem RState.Good.oldJoined {c : Corruption} {z : RState F M} (h : z.Good c) {r : Run F M} (hr : r ∈ z.runs)
    {rq : Request} (hrq : r.request = some rq) : z.OldJoined rq := by
  intro o ho
  have hplan := (Run.request_some hrq).1
  rw [hplan] at ho
  obtain ⟨g, hg⟩ := h.taken r hr o ho
  obtain ⟨rq', hn, h1, h2, w, hw, -, h4, h5⟩ := h.kept _ hg
  obtain ⟨x, hx, e, hfull⟩ := h.settledFull _ (h.doneJoined w hw h5 _ h4)
  have := h.names.one _ hx _ hn e
  simp only at this h1 h2
  refine ⟨hfull _ (this ▸ h2), rq', hn, by rw [hplan, h1], h2⟩

/-- **The records agree where a taken body makes a batch join.** The state `z1` is good, holds the run `r` of the request and
its name, and meets the three facts on the view `v`; the seeds read are the view's; the run keeps its part as it takes the
body; and at the point where the batch joins it is ready and the done runs' openings are true. -/
theorem records_eq_ideal_join [EarlyRule] (c : Corruption) (a : Rho × Mat) (piece : Party → ModPair)
    (v : SeedView F M) (seed : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (z1 : RState F M)
    (st' : RunState F M) (k₁ k₂ k₃ : Prop) (proto : Protocol.State M) (hG : z1.Good c) (hi : z1.runs[i]? = some r)
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (hpart : st'.part = r.st.part)
    (hseed : ∀ K, Agree rq sd (seed K) (v.of rq.plan.roles K)) (hP : z1.Parts c v)
    (hD : ∀ d ∈ z1.dealt, DealerForm a.2 d.1 d.2.1 (v.at d.1 d.2.1 0) (v.at d.1 d.2.1 1)
      (keyPieceAt piece d.1.plan.roles 0) (keyPieceAt piece d.1.plan.roles 1) d.2.2)
    (hQ : z1.ProtoTrue v proto) (hrd : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).ready c rq sd)
    (hdone : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).DoneTrue a.2 v) :
    records c a piece seed rq sd (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃) proto =
      ideal c a.2 piece seed rq sd (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃) proto := by
  have hr := List.mem_of_getElem? hi
  have eruns : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).runs = z1.runs.set i (r.took st') := by
    simp only [joinPoint, RState.keep, RState.setRun, RState.slip_runs]
  have enames : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).names = z1.names := by
    simp only [joinPoint, RState.keep, RState.setRun, RState.slip_names]
  have eread : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).read = z1.read := by
    simp only [joinPoint, RState.keep, RState.setRun, RState.slip_read]
  have edealt : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).dealt = z1.dealt := by
    simp only [joinPoint, RState.keep, RState.setRun, RState.slip_dealt]
  have eindex : (joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃).index = z1.index := by
    simp only [joinPoint, RState.keep, RState.setRun, RState.slip_index]
  generalize joinPoint a.2 i r rq sd seed z1 st' k₁ k₂ k₃ = z4 at *
  obtain ⟨hN, hR⟩ := hG.namesRuns_set (r' := r.took st') hi ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ enames eread eruns
  have mem : ∀ y ∈ z4.runs, y ∈ z1.runs ∨ y = r.took st' := fun y hy => List.mem_or_eq_of_mem_set (eruns ▸ hy)
  refine records_eq_ideal c a piece v seed rq sd z4 proto hN hR ?_ hrd hseed hdone ?_ (edealt ▸ hD) ?_ ?_ ?_
  · obtain ⟨rq', e, n⟩ := hG.names.runs r hr sd hsd
    rw [hrq] at e; cases e; exact enames ▸ n
  · intro y hy rq' sd' P f1 f2 f3 h0
    rw [edealt]
    rcases mem y hy with hy | rfl
    · exact hP y hy rq' sd' P f1 f2 f3 h0
    · exact hP r hr rq' sd' P f1 f2 (hpart.symm.trans f3) h0
  · intro y hy P f
    rcases mem y hy with hy | rfl
    · exact hG.decodes y hy P f
    · exact hG.decodes r hr P (hpart.symm.trans f)
  · intro o ho
    rw [eindex, enames]
    exact hG.oldJoined hr hrq o ho
  · intro e he
    rw [eindex] at he
    rw [enames]
    exact hQ e he

/-- **The records agree at each point of the next step where a batch joins**, from a good state whose seeds are held and that
meets the three facts, if at each such point the done runs' openings are true on the view of the hook's state there. -/
theorem settleTrue_of_done [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (z : RState F M) (st : RandState F M)
    (hG : z.Good c) (hH : z.Held c st) (hP : z.Parts c (st.view c Fpr keys))
    (hD : z.DealtTrue c a.2 piece (st.view c Fpr keys) st) (hQ : z.ProtoTrue (st.view c Fpr keys) st.proto)
    (hdone : ∀ i r b rq sd P, z.runs[i]? = some r → z.Route c r b → r.request = some rq → r.sid = some sd →
      r.st.part = some P →
      Leaves (fun q => Leaves (fun q2 => ∀ k₁, q2.1.2.delivered →
          ¬ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P →
          ¬ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 } →
          let k₂ := q2.1.2.delivered ∧ falseDealerAt c a.2 q.2.1 q.1 rq sd { r with st := q2.1.2 } P
          let k₃ := q2.1.2.delivered ∧ falseSignerAt c a.2 q.1 rq sd { r with st := q2.1.2 }
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).ready c rq sd →
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).Live →
          (joinPoint a.2 i r rq sd q.1 q.2.1 q2.1.2 k₁ k₂ k₃).DoneTrue a.2 (q2.2.view c Fpr keys))
        ((Hook.random W c a s piece Fpr keys).run ((Run.inputs F M a.2 r rq sd q.1).take P r.st b) q.2.2))
        ((Hook.random W c a s piece Fpr keys).seedsZ c rq sd z st)) :
    SettleTrue W c a s piece Fpr keys z st := by
  intro i r b rq sd P hi hroute hrq hsd hp
  refine leaves_mono (leaves_and (hdone i r b rq sd P hi hroute hrq hsd hp)
    (seedsZ_leaves c Fpr keys W a s piece rq sd z st)) fun q hq => ?_
  obtain ⟨h1, hq⟩ := hq
  have t1 := Tri.read (A := a.2) (piece := piece) ⟨hP, hD, hQ⟩ hG.names hH (.refl z) hq
  refine leaves_mono (leaves_and h1 (run_leaves c Fpr keys W a s piece (Inputs.take_leaves _ _ _ _) q.2.2)) fun q2 h2 => ?_
  obtain ⟨h2, hTake, e⟩ := h2
  intro k₁ hdel n₁ n₂ k₂ k₃ hrd hl
  have hd := h2 k₁ hdel n₁ n₂ hrd hl
  rw [e] at hd ⊢
  exact records_eq_ideal_join c a piece (q.2.2.view c Fpr keys) q.1 i r rq sd q.2.1 q2.1.2 k₁ k₂ k₃ q.2.2.proto
    (hq.2.2.2.2.2.1.good hG) (hq.2.2.2.2.2.1.1 ▸ hi) hrq hsd hTake.1 hq.2.2.2.2.1 t1.1 (fun d hd => (t1.2.1 d hd).2.2)
    t1.2.2 hrd hd

/-- **Under an honest dealer, the second signer's part holds the dealer's halves**, since it is the plain part of an answer
that has the dealer's form. -/
theorem dealtIn_of {c : Corruption} {A : Mat} {piece : Party → ModPair} {v : SeedView F M} {z : RState F M}
    {st : RandState F M} (hP : z.Parts c v) (hD : z.DealtTrue c A piece v st) : z.DealtIn c A v := by
  intro r hr rq sd P hrq hsd hp h0 hme side k _
  obtain ⟨d, hd, e1, e2, e3⟩ := hP r hr rq sd P hrq hsd hp h0
  obtain ⟨rq', sd', out⟩ := d
  simp only at e1 e2 e3
  subst e1 e2
  obtain ⟨-, ⟨y, hy⟩⟩ := (hD _ hd).2.2
  simp only at hy
  rw [plainPart, if_neg (by rw [hme]; decide), hy, ← (agree_at v rq' sd' 1).1, two_unpad] at e3
  rw [e3, Facts.restrict.2.2.2.2.2.2.1 F M A rq' sd' _ _ _ rfl]
end AtJoin
end Nunatak.Engine
