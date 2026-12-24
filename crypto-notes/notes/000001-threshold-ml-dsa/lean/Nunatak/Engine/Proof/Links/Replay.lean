import Nunatak.Engine.Proof.Links.Lift
import Nunatak.Engine.Proof.Links.Digests
/-! # The dealer's answers may be stored and replayed

On a live state each name has one request, so a repeated request to the dealer makes the calls of its first answer again and
finds them in the table. The honest signer of a batch with a corrupt signer takes only a part that the dealer gave, and what it
computes from that part is stored or is in the table. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts Tools
open scoped ENNReal

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

section Held
variable (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (A : Mat) (keys : Party → PairKey) (pc : Party → ModPair)
  (Θ : SeedTable F M)
/-- Run `r`, if it is under roles with a corrupt signer and has a part, holds the plain part of the stored answer. -/
def HoldsPlain (G : Store F M) (r : Run F M) : Prop :=
  ¬ BothHonest c r.plan.roles → ∀ P, r.st.part = some P → ∃ sd S, r.request = some S.rq ∧ r.sid = some sd ∧ G sd = some S ∧
    P = plainFor S.rq sd (fetched c Fpr keys Θ S.rq sd) r.me S.out
/-- The table fixes each stored answer, each answer that the dealer gave is stored, and each run toward a corrupt signer holds
the plain part of the stored answer. -/
structure Held (z : RState F M) (G : Store F M) (T : Table F M) : Prop where
  stored : ∀ sd S, G sd = some S →
    replay T (firstAnswer A S.rq sd (fetched c Fpr keys Θ S.rq sd) False c pc) = some S ∧ (S.rq, sd) ∈ z.names
  dealt : ∀ d ∈ z.dealt, ∃ S, G d.2.1 = some S ∧ S.rq = d.1 ∧ S.out = d.2.2
  parts : ∀ r ∈ z.runs, HoldsPlain Fpr c keys Θ G r
/-- The tie between the engine with two honest signers on shapes and the engine with stored answers. -/
def RelStore (z : RState F M) (st : EagerState F M) (T : Table F M) (u' : EagerState F M × Store F M) (T' : Table F M) : Prop :=
  u'.1 = st ∧ T' = T ∧ z.slips = [] ∧ Tidy c z ∧ Held Fpr c A keys pc Θ z u'.2 T
variable {Fpr c A keys pc Θ} {z z' : RState F M} {G : Store F M} {T T' : Table F M}
theorem Held.move (h : Held Fpr c A keys pc Θ z G T) (e : Extends T T') (h1 : z.names ⊆ z'.names) (h2 : z'.dealt = z.dealt)
    (h3 : ∀ r ∈ z'.runs, r ∈ z.runs ∨ HoldsPlain Fpr c keys Θ G r) : Held Fpr c A keys pc Θ z' G T' :=
  ⟨fun sd S hS => ⟨replayMono _ _ _ _ e (h.stored sd S hS).1, h1 (h.stored sd S hS).2⟩, h2 ▸ h.dealt,
    fun r hr => (h3 r hr).elim (h.parts r) id⟩
theorem holdsPlain_none {r : Run F M} (h : r.st.part = none) : HoldsPlain Fpr c keys Θ G r := fun _ P e => by
  rw [h] at e; cases e
theorem HoldsPlain.same {r r' : Run F M} (h : HoldsPlain Fpr c keys Θ G r) (e : SameRun r r') (hp : r'.st.part = r.st.part) :
    HoldsPlain Fpr c keys Θ G r' := by
  unfold HoldsPlain
  rw [e.request, e.1, e.2.1, e.2.2.2.2, hp]; exact h
theorem Held.moves {New : Part F M → Prop} {i : ℕ} {r : Run F M} (h : Held Fpr c A keys pc Θ z G T) (e : Extends T T')
    (hr : r ∈ z.runs) (m : Moves New i r z z') (hN : ∀ P, New P → BothHonest c r.plan.roles) : Held Fpr c A keys pc Θ z' G T' := by
  obtain ⟨r', e1, e2, e3⟩ := m.runs
  refine h.move e (by rewrite [m.names]; exact fun _ h => h) m.dealt fun x hx => ?_
  rcases List.mem_or_eq_of_mem_set (e3 ▸ hx) with hx | rfl
  · exact Or.inl hx
  · refine Or.inr (e2.elim ((h.parts r hr).same e1) fun ⟨P, hP, _⟩ hb => ?_)
    rw [e1.2.1] at hb; exact absurd (hN P hP) hb
theorem RelStore.move {st : EagerState F M} {u' : EagerState F M × Store F M} (h : RelStore Fpr c A keys pc Θ z st T u' T')
    (h1 : z'.slips = []) (h2 : Tidy c z') (h3 : z.names ⊆ z'.names) (h4 : z'.dealt = z.dealt)
    (h5 : ∀ r ∈ z'.runs, r ∈ z.runs ∨ HoldsPlain Fpr c keys Θ u'.2 r) : RelStore Fpr c A keys pc Θ z' st T u' T' :=
  ⟨h.1, h.2.1, h1, h2, h.2.2.2.2.move (extends_refl _) h3 h4 h5⟩
theorem RelStore.noted {st : EagerState F M} (h : RelStore Fpr c A keys pc Θ z st T (st, G) T) {rq : Request} {sd : Sid}
    (hl : (noted Fpr c keys Θ rq sd z st).slips = []) :
    RelStore Fpr c A keys pc Θ (noted Fpr c keys Θ rq sd z st) (st.fetch c Θ rq sd) T (st.fetch c Θ rq sd, G) T :=
  ⟨rfl, rfl, hl, h.2.2.2.1.congr (noted_runs ..) (noted_names ..), h.2.2.2.2.move (extends_refl _)
    (by rewrite [noted_names]; exact fun _ h => h) (noted_dealt ..) fun r hr => Or.inl (noted_runs Fpr keys Θ rq sd z st ▸ hr)⟩
end Held

section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) {c : Corruption} (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) {κ : FieldKernel F M} (pc : Party → ModPair)
  (Θ : SeedTable F M) {z : RState F M} {st : EagerState F M} {G : Store F M} {T : Table F M}

theorem oracles_grow {α : Type} {p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) α} {r : α × Table F M}
    (hr : r ∈ (lawWith (oracles H E) p T).support) : Extends T r.2 := by
  rw [lawWith_oracles] at hr; exact replayGrows _ _ _ r hr
/-- Two programs whose results differ by the map of parts and the stored values beside them, or are dead alike. -/
theorem res_of_lift {α : Type}
    {p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (α × (RState F M × EagerState F M))} {p' : PMF _}
    (m : Match (fun r r' => r' = (beside G (liftParts (strip c) r.1), r.2)) (lawWith (oracles H E) p T) p')
    (hL : Leaves (fun q => q.2.1.slips = [] → Tidy c q.2.1 ∧ ∀ T', Extends T T' → Held Fpr c a.2 keys pc Θ q.2.1 G T') p) :
    Match (Res (strip c) (RelStore Fpr c a.2 keys pc Θ)) (lawWith (oracles H E) p T) p' :=
  m.mono fun r hr r' _ e => by
    subst e
    by_cases hl : r.1.2.1.slips = []
    · have := lawWith_leaves hL T r hr hl
      exact Or.inl ⟨rfl, rfl, rfl, rfl, hl, this.1, this.2 _ (oracles_grow H E hr)⟩
    · exact Or.inr (First.of_eq hl rfl)
theorem match_lift {α : Type}
    (p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (α × (RState F M × EagerState F M))) :
    Match (fun r r' => r' = (beside G (liftParts (strip c) r.1), r.2)) (lawWith (oracles H E) p T)
      (lawWith (oracles H E) (beside G <$> liftParts (strip c) <$> p) T) := by
  rw [lawWith_map, lawWith_map, PMF.map_comp]
  have := Match.same (Rel := fun r r' => r' = (beside G (liftParts (strip c) r.1), r.2)) (lawWith (oracles H E) p T)
    (f := id) (g := fun r => (beside G (liftParts (strip c) r.1), r.2)) fun _ _ => rfl
  rwa [PMF.map_id] at this
variable (c κ) in
/-- A program of the honest parties under the hook, and a program with the same law. -/
theorem match_same_law {α β β' : Type} {Rel : β × Table F M → β' × Table F M → Prop} {p : Ask F M α}
    {q : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) α}
    (e : lawWith (oracles H E) q T = lawWith (ro (ν F M)) p T)
    {k : α × EagerState F M → Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) β}
    {k' : α → Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) β'}
    (h : ∀ r ∈ (lawWith (ro (ν F M)) p T).support,
      Match Rel (lawWith (oracles H E) (k (r.1, st)) r.2) (lawWith (oracles H E) (k' r.1) r.2)) :
    Match Rel (lawWith (oracles H E) ((hookEager H E Fpr c a s named keys κ Θ).run p st >>= k) T)
      (lawWith (oracles H E) (q >>= k') T) := by
  rw [Hook.run_still _ (plugFive H E Fpr c a s named keys κ Θ).ora fun _ _ => rfl, bind_map_left, lawWith_seq, lawWith_seq, e,
    show lawWith (oracles H E) (p.via _) T = _ from lawWith_run H E Fpr c a s named keys κ Θ p T]
  exact Match.draw _ h
variable (c κ) in
/-- A program of the honest parties whose value the table fixes drops out. -/
theorem law_run_replay {α β : Type} {p : Ask F M α} {x : α} (h : replay T p = some x)
    (k : α × EagerState F M → Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) β) :
    lawWith (oracles H E) ((hookEager H E Fpr c a s named keys κ Θ).run p st >>= k) T = lawWith (oracles H E) (k (x, st)) T := by
  rw [Hook.run_still _ (plugFive H E Fpr c a s named keys κ Θ).ora fun _ _ => rfl, bind_map_left, lawWith_seq,
    show lawWith (oracles H E) (p.via _) T = _ from lawWith_run H E Fpr c a s named keys κ Θ p T, replayHolds _ p T x h,
    PMF.pure_bind]
theorem settle_mapParts (hκ : κ.Reads c) {rq : Request} {sd : Sid} {y : RState F M}
    (h : c.At rq.plan.roles 0 → Still (strip c) sd y) (u : EagerState F M) :
    settleAt H E Fpr c a s named keys κ Θ rq sd (mapParts (strip c) y) u =
      (hookEager H E Fpr c a s named keys κ Θ).settle (fetched c Fpr keys Θ rq sd) rq sd y u := by
  have e1 := hκ (fetched c Fpr keys Θ rq sd) (fetched c Fpr keys Θ rq sd) rq sd (mapParts (strip c) y) y u.proto
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
  simp only [settleAt, Hook.eager, e1, ideal_mapParts _ _ _ h]

omit [EarlyRule] in
/-- A run under two honest signers reads nothing of the secret fields of a hidden seed. -/
theorem view_stayed {rq : Request} (sd : Sid) (hb : BothHonest c rq.plan.roles) :
    (if c.active then Play.dealer else Play.quiet : Play F M).view (fetched c Fpr keys (stayed Θ) rq sd) =
      (if c.active then Play.dealer else Play.quiet : Play F M).view (fetched c Fpr keys Θ rq sd) := by
  by_cases ha : c.active = true
  · have h0 := at_zero_of_both hb ha
    simp only [if_pos ha, Play.dealer, Play.shifted, fetched_off Fpr keys (stayed Θ) Θ sd h0 (K := 0) (by decide),
      fetched_off Fpr keys (stayed Θ) Θ sd h0 (K := 1) (by decide)]
  · simp only [if_neg ha, Play.quiet, of_stay Fpr keys Θ rq sd (·.linkMac) fun _ => rfl]

/-- The dealer's step. -/
theorem match_deal (h : RelStore Fpr c a.2 keys pc Θ z st T (st, G) T) (rq : Request) (t₁ t₂ : B32) :
    Match (Res (strip c) (RelStore Fpr c a.2 keys pc Θ))
      (lawWith (oracles H E) ((Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).deal rq t₁ t₂ (z, st)) T)
      (lawWith (oracles H E) ((opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ).deal rq t₁ t₂
        (mapParts (strip c) z, st, G)) T) := by
  simp only [Ops.honest, Ops.play, Ops.ofHook, opsAt, opsWith, dealWith]
  have hL : Leaves (fun q => q.2 = st) ((hookEager H E Fpr c a s named keys κ Θ).ora (.inr (.sid rq)) st) := fun _ => rfl
  refine match_seq (Match.refl (R := Eq) _ fun _ _ => rfl) ?_
  rintro ⟨⟨sd, st'⟩, T₁⟩ hq _ - rfl
  obtain rfl : st = st' := (lawWith_leaves hL T _ hq).symm
  have eT : Extends T T₁ := oracles_grow H E hq
  dsimp only
  rw [← mapParts_named, seedsZ_raw, show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (_, st) = _ from
    seedsZ_stay H E Fpr c a s named keys κ Θ rq sd _ st, pure_bind, pure_bind, ← mapParts_noted]
  dsimp only
  rw [of_stay Fpr keys Θ rq sd (·.requestTag) (fun _ => rfl) 0, of_stay Fpr keys Θ rq sd (·.requestTag) (fun _ => rfl) 1]
  by_cases hl₁ : (noted Fpr c keys Θ rq sd (z.named rq sd) st).slips = []
  swap
  · refine match_first (First.of_eq hl₁ rfl) ?_ ?_ _ _
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
    · split_ifs
      · split
        · exact leaves_pure (List.prefix_refl _)
        · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
  have hl₀ := nil_of_prefix (noted_slips ..) hl₁
  have h₀ : RelStore Fpr c a.2 keys pc Θ (z.named rq sd) st T₁ (st, G) T₁ :=
    ⟨rfl, rfl, hl₀, h.2.2.2.1.name hl₀, h.2.2.2.2.move eT (by rw [named_names]; exact List.subset_append_left _ _)
      (named_dealt _ _ _) fun r hr => Or.inl (named_runs z rq sd ▸ hr)⟩
  have hn : (rq, sd) ∈ (noted Fpr c keys Θ rq sd (z.named rq sd) st).names := by rw [noted_names]; exact names_named _ _ _
  obtain ⟨-, -, -, ht, k⟩ := h₀.noted (rq := rq) (sd := sd) hl₁
  split_ifs
  swap
  · exact match_ret (Or.inl ⟨rfl, rfl, rfl, rfl, hl₁, ht, k⟩)
  rw [dealer_eq a.2 rq sd _ c pc]
  cases hG : G sd with
  | some S =>
    obtain ⟨e1, e2⟩ := k.stored sd S hG
    obtain rfl : S.rq = rq := ht.one _ e2 _ hn rfl
    rw [law_run_replay H E Fpr c a s named keys κ Θ (replay_map e1)]
    refine match_ret (Or.inl ⟨rfl, rfl, rfl, rfl, hl₁, ht.congr rfl rfl, k.stored, fun d hd => ?_, k.parts⟩)
    rcases List.mem_append.1 hd with hd | hd
    · exact k.dealt d hd
    · obtain rfl := List.mem_singleton.1 hd
      exact ⟨S, hG, rfl, rfl⟩
  | none =>
    rw [Hook.run_still _ (plugFive H E Fpr c a s named keys κ Θ).ora fun _ _ => rfl, via_map, bind_map_left, bind_map_left]
    refine match_seq (Match.refl (R := Eq) _ fun _ _ => rfl) ?_
    rintro ⟨S, T₂⟩ hS _ - rfl
    have hS' : (S, T₂) ∈ (lawWith (ro (ν F M)) (firstAnswer a.2 rq sd (fetched c Fpr keys Θ rq sd) False c pc) T₁).support :=
      lawWith_run H E Fpr c a s named keys κ Θ _ T₁ ▸ hS
    have e1 := replayRecords _ _ T₁ (noDraw_firstAnswer a.2 rq sd _ c pc) _ hS'
    have e2 := rq_of_replay e1
    have eT₂ : Extends T₁ T₂ := replayGrows _ _ _ _ hS'
    have old : ∀ n S', G n = some S' → update G sd (some S) n = some S' := fun n S' e => by
      rwa [update_of_ne fun e' => by rw [e', hG] at e; cases e]
    refine match_ret (Or.inl ⟨rfl, rfl, rfl, rfl, hl₁, ht.congr rfl rfl, fun n S' e => ?_, fun d hd => ?_, fun r hr hb P hP => ?_⟩)
    · dsimp only at e ⊢
      by_cases en : n = sd
      · subst en
        rw [update_self] at e; cases e
        rw [e2]; exact ⟨e1, hn⟩
      · rw [update_of_ne en] at e
        exact ⟨replayMono _ _ _ _ eT₂ (k.stored n S' e).1, (k.stored n S' e).2⟩
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨S', f1, f2⟩ := k.dealt d hd
        exact ⟨S', old _ _ f1, f2⟩
      · obtain rfl := List.mem_singleton.1 hd
        exact ⟨S, update_self .., e2, rfl⟩
    · obtain ⟨n, S', f1, f2, f3, f4⟩ := k.parts r hr hb P hP
      exact ⟨n, S', f1, f2, old _ _ f3, f4⟩

/-- A run toward a corrupt signer takes its part. -/
theorem match_part {z₁ : RState F M} (h : RelStore Fpr c a.2 keys pc Θ z₁ st T (st, G) T) {i : ℕ} {r : Run F M} {rq : Request}
    {sd : Sid} (x : Part F M) (mac : B32) (hr : r ∈ z₁.runs) (hq : r.request = some rq) (hs : r.sid = some sd)
    (hf : match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1) (hb : ¬ BothHonest c r.plan.roles) (hp : r.st.part = none)
    {base : Ops F M (EW H E) _ _ (EagerState F M)} {z₀ : RState F M} {st₀ : EagerState F M}
    (e : base.seeds rq sd (z₀, st₀) = pure (fetched c Fpr keys (stayed Θ) rq sd, mapParts (strip c) z₁, st)) :
    Match (Res (strip c) (RelStore Fpr c a.2 keys pc Θ))
      (lawWith (oracles H E) (Play.real.partAfter (hookEager H E Fpr c a s named keys κ Θ) a.2 c (fetched c Fpr keys Θ rq sd)
        i r rq sd x mac z₁ st) T)
      (lawWith (oracles H E) (beside G <$> stagePart (plugFive H E Fpr c a s named keys κ Θ) a.2 base c i r rq sd x mac z₀ st₀ G)
        T) := by
  obtain ⟨-, -, hl, ht, k⟩ := h
  dsimp only at k
  have hc : c.At rq.plan.roles (roleOf (1 - r.me)) := plan_of_request hq ▸ at_other hb (ht.honest r hr)
  have h0 : ¬ c.At rq.plan.roles 0 := fun h => absurd (At.unique h hc) (Fin.succ_ne_zero _).symm
  rw [partAfter_eq, stagePart_eq, e, pure_bind, map_bind]
  dsimp only
  rw [of_stay Fpr keys Θ rq sd (·.linkMac) (fun _ => rfl) (pieceOf r.me)]
  refine match_same_law H E Fpr c a s named keys κ Θ (lawWith_run H E Fpr c a s named keys κ Θ _ _) ?_
  rintro ⟨mac', T₁⟩ hm
  have eT : Extends T T₁ := replayGrows _ _ _ _ hm
  have k₁ := k.move eT (fun _ h => h) rfl fun _ h => Or.inl h
  dsimp only
  rw [← mapParts_slip, show (mapParts (strip c) z₁).dealt = z₁.dealt from rfl]
  have fail : Res (strip c) (RelStore Fpr c a.2 keys pc Θ)
      (((none : Option (Option (Body F) × Bool)), z₁.setRun i { r with st := { r.st with failed := true } }, st), T₁)
      (beside G (none, (mapParts (strip c) z₁).setRun i { r with st := { r.st with failed := true } }, st), T₁) := by
    have m : Moves (fun _ => False) i r z₁ (z₁.setRun i { r with st := { r.st with failed := true } }) :=
      moves_setRun _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (Or.inl rfl)
    refine Or.inl ⟨rfl, ?_, rfl, rfl, hl, ht.moves hr m fun _ => False.elim,
      k₁.moves (extends_refl _) hr m fun _ => False.elim⟩
    rw [mapParts_setRun, mapRun_of_none _ (by exact hp)]; rfl
  by_cases hm : mac = mac'
  swap
  · rw [if_neg hm, RState.slip, if_neg fun h => hm h.1]
    unfold partEnd stageEnd
    dsimp only
    split
    · rw [if_neg fun h => hm h.1]; exact match_ret fail
    · exact match_ret fail
  subst hm
  by_cases hgv : Given c rq sd (cutPart rq x) mac z₁.dealt
  swap
  · refine match_first (z := z₁.slip .part (mac = mac ∧ ¬ Given c rq sd (cutPart rq x) mac z₁.dealt))
      (First.of_eq (fun h => not_of_slip_nil h ⟨rfl, hgv⟩) rfl) ?_ (leaves_map _ ?_) _ _
    · generalize (if mac = mac then _ else none : Option (Part F M)) = o
      unfold partEnd
      split
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
        · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
    · unfold stageEnd
      split
      · rw [if_neg fun h => hgv h.2]; exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
  obtain ⟨d, hd, e1, e2, e3⟩ := hgv h0
  obtain ⟨S, hS, e4, e5⟩ := k.dealt d hd
  rw [e2] at hS
  obtain rfl : S.rq = rq := e4.trans e1
  have fx := fixes_of_replay (k₁.stored sd S hS).1 r.me hc r.gOld
  have hP : Play.real.plain (Run.inputs F M a.2 r S.rq sd (fetched c Fpr keys Θ S.rq sd)) (cutPart S.rq x) =
      some (plainFor S.rq sd (fetched c Fpr keys Θ S.rq sd) r.me S.out) := by
    have := fx.tags
    rcases x with p | p
    · have e6 : d.2.2.1 = (p.restrict S.rq, mac) := e3
      simp only [Play.real, Inputs.unpad, Run.inputs, cutPart, plainFor, hf, if_true, e5, e6] at this ⊢
      exact if_pos this
    · have e6 : d.2.2.2 = (p.restrict S.rq, mac) := e3
      simp only [Play.real, Inputs.unpad, Run.inputs, cutPart, plainFor, hf, if_neg (show ¬ (1 : Signer) = 0 by decide), e5,
        e6] at this ⊢
      exact if_pos this
  have hφ : strip c r.plan r.me (plainFor S.rq sd (fetched c Fpr keys Θ S.rq sd) r.me S.out) = S.part r.me :=
    (if_neg hb).trans fx.part
  have done : ∀ (o : Option (Option (Body F) × Bool)) (l : List (Body F)) (T₂ : Table F M), Extends T₁ T₂ →
      Res (strip c) (RelStore Fpr c a.2 keys pc Θ)
      ((o, z₁.setRun i { r with st := { r.st with part := some (plainFor S.rq sd (fetched c Fpr keys Θ S.rq sd) r.me S.out), mine := l }, gs := some S.gs }, st), T₂)
      (beside G (o, (mapParts (strip c) z₁).setRun i { r with st := { r.st with part := some (S.part r.me), mine := l }, gs := some S.gs }, st), T₂) := fun o l T₂ e₂ => by
    refine Or.inl ⟨rfl, ?_, rfl, rfl, hl, ht.set rfl rfl (ht.honest r hr) (ht.named r hr) fun p ep => ?_,
      k₁.move e₂ (fun _ h => h) rfl fun y hy => ?_⟩
    · rw [mapParts_setRun, ← hφ]; rfl
    · by_contra hme
      have : r.me = 0 := by revert hme; generalize r.me = m; decide +revert
      simp only [plainFor, if_pos this] at ep
      exact absurd (congrArg (Option.map Sum.isRight) ep) (by simp)
    · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact Or.inl hy
      · exact Or.inr fun _ P e => ⟨sd, S, hq, hs, hS, (Option.some.inj e).symm⟩
  rw [if_pos rfl, hP, hS, RState.slip, if_neg fun h => h.2 hgv]
  unfold partEnd stageEnd
  dsimp only
  rw [if_pos ⟨rfl, hgv⟩, law_run_replay H E Fpr c a s named keys κ Θ 
    (show replay T₁ (Play.real.digests (Run.inputs F M a.2 r S.rq sd (fetched c Fpr keys Θ S.rq sd)) _) = _ from fx.digests)]
  dsimp only
  split_ifs with h0'
  · rw [Play.send, Hook.run_still _ (plugFive H E Fpr c a s named keys κ Θ).ora fun _ _ => rfl, via_bind, bind_map_left,
      bind_assoc, map_bind, lawWith_seq, lawWith_seq, nextBody_setPart, ← nextBody_setPart _ _ _ _ r.st (some (plainFor S.rq sd
        (fetched c Fpr keys Θ S.rq sd) r.me S.out)),
      show lawWith (oracles H E) (Plug.nextBody _ (Run.inputs F M a.2 r S.rq sd (fetched c Fpr keys (stayed Θ) S.rq sd)) _ _ _) T₁ =
        _ from law_plugNext H E Fpr a s named keys κ Θ sd hc r.gOld fx _ _,
      show lawWith (oracles H E) (Prog.via (plugFive H E Fpr c a s named keys κ Θ).ora (Play.real.next _ _ _)) T₁ = _ from
        lawWith_run H E Fpr c a s named keys κ Θ _ T₁]
    refine Match.draw _ fun q hq' => match_ret ?_
    have := done (some (some q.1, false)) (r.st.mine ++ [q.1]) q.2 (replayGrows _ _ _ _ hq')
    rwa [RState.seen, if_pos (show c.At S.rq.plan.roles (roleOf (Run.inputs F M a.2 r S.rq sd _).other) from hc)]
  · exact match_ret (done _ _ _ (extends_refl _))

/-- A run toward a corrupt signer takes a body. -/
theorem match_take (hκ : κ.Reads c) {z₁ : RState F M} {i : ℕ} {r : Run F M} {sd : Sid} {S : Stored F M} {P : Part F M}
    (b : Body F) (hb : ¬ BothHonest c r.plan.roles) (hc : c.At S.rq.plan.roles (roleOf (1 - r.me))) (hP : r.st.part = some P)
    (fx : Fixes a.2 S.rq sd (fetched c Fpr keys Θ S.rq sd) T (inputsAt Fpr c a keys S.rq sd r.me r.gOld Θ) P S) :
    Match (fun q q' => q' = (beside G (liftParts (strip c) q.1), q.2))
      (lawWith (oracles H E) (Play.real.takeAfter (hookEager H E Fpr c a s named keys κ Θ) a.2 c (fetched c Fpr keys Θ S.rq sd)
        (fetched c Fpr keys Θ S.rq sd) i r S.rq sd P b z₁ st) T)
      (lawWith (oracles H E) (beside G <$> ((plugFive H E Fpr c a s named keys κ Θ).take
          (inputsAt Fpr c a keys S.rq sd r.me r.gOld (stayed Θ)) S
          ((fetched c Fpr keys (stayed Θ) S.rq sd (pieceOf (1 - r.me)) sd).coins r.me) (mapRun (strip c) r).st b >>= fun q =>
        stageClose (plugFive H E Fpr c a s named keys κ Θ) a.2 c i (mapRun (strip c) r) b S.rq sd
          (fetched c Fpr keys (stayed Θ) S.rq sd) S q.1 q.2 (mapParts (strip c) z₁) st)) T) := by
  have h0 : ¬ c.At S.rq.plan.roles 0 := fun h => absurd (At.unique h hc) (Fin.succ_ne_zero _).symm
  rw [takeAfter_real _ _ _ _ _ _ _ _ _ _ hc, 
    show (mapRun (strip c) r).st = { r.st with part := r.st.part.map (strip c r.plan r.me) } from rfl, take_setPart,
    bind_map_left, map_bind]
  refine match_same_law H E Fpr c a s named keys κ Θ (law_plugTake H E Fpr a s named keys κ Θ sd hc r.gOld fx _ _ _ _ _) ?_
  rintro ⟨⟨out, st₁⟩, T₁⟩ hq
  have hp : st₁.part = r.st.part := lawWith_leaves (part_take _ _ _ _ _ _ _) T _ hq
  dsimp only
  have e1 : ownTabs a.2 S.rq sd (fetched c Fpr keys (stayed Θ) S.rq sd) S.dealt (1 - r.me) =
      tabOwn a.2 S.rq sd (fetched c Fpr keys Θ S.rq sd) (1 - r.me) := by
    have hd := fx.dealt
    dsimp only at hd
    generalize r.me = me at hc hd
    fin_cases me
    · rw [hd]; exact ownTabs_one _ _ _ (fetched_off Fpr keys _ _ sd hc (by decide))
    · exact ownTabs_zero _ _ _ _ (fetched_off Fpr keys _ _ sd hc (by decide))
  have e2 : ∀ o j, (Run.inputs F M a.2 (mapRun (strip c) r) S.rq sd (fetched c Fpr keys (stayed Θ) S.rq sd)).secondTables
      { st₁ with part := o } j = (Run.inputs F M a.2 r S.rq sd (fetched c Fpr keys Θ S.rq sd)).secondTables st₁ j := fun o j => by
    rw [show Run.inputs F M a.2 (mapRun (strip c) r) S.rq sd _ = _ from inputsAt_stayed Fpr a keys Θ sd hc r.gOld,
      secondTables_seedD]
    exact congrFun (Honest.secondTables_eq _ fun _ => rfl) j
  have e3 : ∀ d, ({ mapRun (strip c) r with st := { st₁ with part := r.st.part.map (strip c r.plan r.me) }, done := d } : Run F M) =
      mapRun (strip c) { r with st := st₁, done := d } := fun d => by simp only [mapRun, hp]
  rw [stageClose_closing, e3, show (mapRun (strip c) r).me = r.me from rfl, e1, e2,
    of_stay Fpr keys Θ S.rq sd (·.coins) (fun _ => rfl) (pieceOf (1 - r.me)), ← mapParts_slip, ← mapParts_slip,
    closing_map c (settle := (hookEager H E Fpr c a s named keys κ Θ).settle (fetched c Fpr keys Θ S.rq sd) S.rq sd)
      (settle' := (plugFive H E Fpr c a s named keys κ Θ).settle S.rq sd)
      fun y u => settle_mapParts H E Fpr a s named keys Θ hκ (fun h => absurd h h0) u]
  exact match_lift H E _

theorem tied_store (hκ : κ.Reads c) : Tied (strip c) (RelStore Fpr c a.2 keys pc Θ) (oracles H E) (oracles H E) c
    (Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc)
    (opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ) where
  adds := adds_play _ _ _ c pc
  adds' := adds_opsAt H E Fpr a s named keys κ pc Θ _
  live h := h.2.2.1
  start h r h1 h2 h3 := h.move h.2.2.1 (h.2.2.2.1.add rfl rfl h3 (fun _ e => by rw [h2] at e; cases e) h1) (fun _ h => h) rfl
    fun x hx => (List.mem_append.1 hx).imp_right fun e => by rw [List.mem_singleton.1 e]; exact holdsPlain_none h1
  named h rq sd hl := h.move hl (h.2.2.2.1.name hl) (by rw [named_names]; exact List.subset_append_left _ _)
    (named_dealt _ _ _) fun r hr => Or.inl (named_runs _ rq sd ▸ hr)
  joined h r rq sd h1 h2 h3 h4 h5 := h.move h.2.2.1
    (h.2.2.2.1.add rfl rfl h5 (fun _ e => by rw [h3] at e; cases e; exact ⟨rq, h2, h4⟩) h1) (fun _ h => h) rfl
    fun x hx => (List.mem_append.1 hx).imp_right fun e => by rw [List.mem_singleton.1 e]; exact holdsPlain_none h1
  adopted h i r n₂ sd h1 h2 h3 h4 := h.move h.2.2.1 (h.2.2.2.1.adopt (List.mem_of_getElem? h1) h2 h4) (fun _ h => h) rfl
    fun x hx => (List.mem_or_eq_of_mem_set hx).imp_right fun e hb P hP => by
      subst e
      obtain ⟨_, _, f, -⟩ := h.2.2.2.2.parts r (List.mem_of_getElem? h1) hb P hP
      simp [Run.request, h3] at f
  failed {z _ _ _ _} h i r h1 :=
    have m := moves_failRun (New := fun _ => False) z i r
    ⟨h.1, h.2.1, by rw [RState.slips_failRun]; exact h.2.2.1, h.2.2.2.1.moves (List.mem_of_getElem? h1) m fun _ => False.elim,
      h.2.2.2.2.moves (extends_refl _) (List.mem_of_getElem? h1) m fun _ => False.elim⟩
  runName h r hr rq sd h1 h2 := h.2.2.2.1.runName hr h1 h2
  ora := by
    rintro z _ _ ⟨st, G⟩ T ⟨rfl, rfl, hl, ht, k⟩ (e | y)
    · exact Empty.elim e
    have keep : ∀ (z' : RState F M) (hid : List B32), (z'.slips = [] → Tidy c z') → z.names ⊆ z'.names → z'.dealt = z.dealt →
        z'.runs = z.runs → (z'.keyCheck hid).slips = [] →
        Tidy c (z'.keyCheck hid) ∧ ∀ T', Extends T T' → Held Fpr c a.2 keys pc Θ (z'.keyCheck hid) G T' :=
      fun z' hid h1 h2 h3 h4 h5 => ⟨(h1 (nil_of_prefix (RState.slips_slip _ _ _) h5)).congr (slip_runs _ _ _) (slip_names _ _ _),
        fun T' e => k.move e (by rw [RState.keyCheck, slip_names]; exact h2) ((slip_dealt _ _ _).trans h3)
          fun r hr => Or.inl (by rwa [RState.keyCheck, slip_runs, h4] at hr)⟩
    suffices h : (opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ).ora (.inr y) (mapParts (strip c) z, st, G) =
        beside G <$> liftParts (strip c) <$> (Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).ora (.inr y) (z, st) ∧
        Leaves (fun q => q.2.1.slips = [] → Tidy c q.2.1 ∧ ∀ T', Extends T T' → Held Fpr c a.2 keys pc Θ q.2.1 G T')
          ((Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).ora (.inr y) (z, st)) by
      rw [h.1]; exact res_of_lift H E Fpr a keys pc Θ (match_lift H E _) h.2
    cases y with
    | sid rq =>
      refine ⟨congrArg (Prog.ask _) (funext fun sd => ?_), fun sd => keep _ _ ht.name
        (by rw [named_names]; exact List.subset_append_left _ _) (named_dealt _ _ _) (named_runs _ _ _)⟩
      show Prog.ret (sd, ((mapParts (strip c) z).named rq sd).keyCheck st.hiddenKeys, st, G) =
        Prog.ret (sd, mapParts (strip c) ((z.named rq sd).keyCheck st.hiddenKeys), st, G)
      rw [← mapParts_named, RState.keyCheck, RState.keyCheck, mapParts_slip]; rfl
    | coin s' gs cs =>
      exact ⟨congrArg (Prog.ask _) (funext fun v => congrArg (fun y => Prog.ret (v, y, st, G))
        (mapParts_slip (strip c) z _ _).symm), fun _ => keep _ _ (fun _ => ht.congr rfl rfl) (fun _ h => h) rfl rfl⟩
    | weights x =>
      exact ⟨congrArg (Prog.ask _) (funext fun v => congrArg (fun y => Prog.ret (v, y, st, G))
        (mapParts_slip (strip c) z _ _).symm), fun _ => keep _ _ (fun _ => ht.congr rfl rfl) (fun _ h => h) rfl rfl⟩
    | digest k' s' x =>
      exact ⟨congrArg (Prog.ask _) (funext fun v => congrArg (fun y => Prog.ret (v, y, st, G))
        (mapParts_slip (strip c) { z with forgerKeys := z.forgerKeys ++ [k'] } _ _).symm), fun _ => keep _ _ (fun _ => ht.congr rfl rfl) (fun _ h => h) rfl rfl⟩
    | mac k' x =>
      exact ⟨congrArg (Prog.ask _) (funext fun v => congrArg (fun y => Prog.ret (v, y, st, G))
        (mapParts_slip (strip c) { z with forgerKeys := z.forgerKeys ++ [k'] } _ _).symm), fun _ => keep _ _ (fun _ => ht.congr rfl rfl) (fun _ h => h) rfl rfl⟩
  sid := by
    rintro z _ _ ⟨st, G⟩ T ⟨rfl, rfl, hl, ht, k⟩ rq
    simp only [opsAt, opsWith, Ops.stage, lawWith_map]
    have m := Match.same (Rel := fun r r' => r.1.1 = r'.1.1 ∧ RelStore Fpr c a.2 keys pc Θ z r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (oracles H E) ((Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).sid rq (z, st)) T) (f := id)
      (g := fun r => ((r.1.1, r.1.2, G), r.2)) fun r hr =>
        ⟨rfl, rfl, rfl, hl, ht, k.move (oracles_grow H E hr) (fun _ h => h) rfl fun _ h => Or.inl h⟩
    rwa [PMF.map_id] at m
  seeds := by
    rintro z st' T' ⟨st, G⟩ T h rq sd _
    obtain rfl : st = st' := h.1
    obtain rfl : T = T' := h.2.1
    simp only [opsAt, opsWith, Ops.stage, baseStay, Ops.honest, Ops.play, Ops.ofHook, seedsZ_raw, seedsZ_stay, map_pure,
      ← mapParts_noted]
    refine match_ret ?_
    by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
    · exact Or.inl ⟨⟨congrFun (of_stay Fpr keys Θ rq sd (·.requestTag) (fun _ => rfl) 0 sd).symm 0,
        congrFun (of_stay Fpr keys Θ rq sd (·.requestTag) (fun _ => rfl) 1 sd).symm 1,
        (of_stay Fpr keys Θ rq sd (·.onlineMac) (fun _ => rfl) 2 sd).symm⟩, rfl, h.noted hl, noted_runs .., noted_names ..⟩
    · exact Or.inr (First.of_eq hl rfl)
  deal := by
    rintro z st' T' ⟨st, G⟩ T h rq t₁ t₂ - -
    obtain rfl : st = st' := h.1
    obtain rfl : T = T' := h.2.1
    exact match_deal H E Fpr a s named keys pc Θ h rq t₁ t₂
  part := by
    rintro z st' T' ⟨st, G⟩ T h i r rq sd x mac hr hq hs hp hf
    obtain rfl : st = st' := h.1
    obtain rfl : T = T' := h.2.1
    by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
    swap
    · refine match_first (First.of_eq hl (z' := noted Fpr c keys Θ rq sd (mapParts (strip c) z) st) (by rw [← mapParts_noted]; rfl))
        ?_ (leaves_mono (part_facts H E Fpr a s named keys κ pc Θ _ sd x mac hq hf).2 fun q ⟨_, m, _⟩ => m.slips) _ _
      simp only [Ops.honest, Ops.play, seedsZ_raw, pure_bind]
      exact leaves_mono (moves_partAfter (B := fun _ => True) _ _ _ c (fun _ _ _ => leaves_true (fun _ => trivial) _)
        _ _ _ _ _ _ _ _ trivial) fun _ m => m.1.slips
    have h₁ := h.noted hl
    have hm : r ∈ (noted Fpr c keys Θ rq sd z st).runs := by rw [noted_runs]; exact List.mem_of_getElem? hr
    simp only [Ops.honest, Ops.play, seedsZ_raw, pure_bind, opsAt, opsWith, Ops.stage, Play.pick]
    by_cases hb : BothHonest c r.plan.roles
    · simp only [if_pos hb, baseStay, Ops.honest, Ops.play, seedsZ_stay, pure_bind, Play.pick, ← mapParts_noted,
        view_stayed Fpr keys Θ sd (plan_of_request hq ▸ hb)]
      rw [partAfter_map _ _ c (h := hookEager H E Fpr c a s named keys κ Θ) (h' := hookStay H E Fpr c a s named keys κ Θ) rfl _ _
        fun r' e => mapRun_both (c := c) (by rw [e]; exact hb)]
      refine res_of_lift H E Fpr a keys pc Θ (match_lift H E _) (leaves_mono (moves_partAfter (B := fun _ => True) _ _ _ c
        (fun _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _ trivial) fun q m _ =>
        ⟨h₁.2.2.2.1.moves hm m.1 fun p e => ?_, fun T' e => h₁.2.2.2.2.moves e hm m.1 fun _ _ => hb⟩)
      by_cases ha : c.active = true
      · rw [if_pos ha] at e; exact side_of_unpad hf e
      · rw [if_neg ha] at e
        rcases x with x | x
        · cases e
        · exact hf
    · simp only [if_neg hb]
      exact match_part H E Fpr a s named keys pc Θ h₁ x mac hm hq hs hf hb hp
        ((seedsZ_stay H E Fpr c a s named keys κ Θ rq sd _ _).trans (by rw [mapParts_noted]))
  take := by
    rintro z st' T' ⟨st, G⟩ T h i r b hr
    obtain rfl : st = st' := h.1
    obtain rfl : T = T' := h.2.1
    by_cases hg : ∃ rq sd P, r.request = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed ∧ ¬ r.done
    swap
    · have e : (Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).take i r b (z, st) = pure (none, z, st) := by
        simp only [Ops.honest, Ops.play]
        split
        · rename_i h1 h2 h3
          exact if_neg fun h4 => hg ⟨_, _, _, h1, h2, h3, h4⟩
        · rfl
      rw [e, take_idle H E Fpr a s named keys κ pc Θ]
      · exact res_same h _
      · rintro ⟨rq, sd, P, h1, h2, h3, h4⟩
        obtain ⟨P', h5⟩ := Option.isSome_iff_exists.1 ((mapRun_isSome (strip c) r).symm.trans (by rw [h3]; rfl))
        exact hg ⟨rq, sd, P', h1, h2, h5, h4⟩
    obtain ⟨rq, sd, P, hq, hs, hP, hg⟩ := hg
    have hm₀ := List.mem_of_getElem? hr
    have hP' : (mapRun (strip c) r).st.part = some (strip c r.plan r.me P) := by simp only [mapRun, hP, Option.map_some]
    by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
    swap
    · refine match_first (First.of_eq hl (z' := noted Fpr c keys Θ rq sd (mapParts (strip c) z) st) (by rw [← mapParts_noted]; rfl))
        ?_ (leaves_mono (take_facts H E Fpr a s named keys κ pc Θ _ b (r := mapRun (strip c) r) hq hs hP' hg fun p e => ?_).2
          fun q ⟨m, _⟩ => m.elim (·.slips) fun e => by rw [e]) _ _
      · simp only [Ops.honest, Ops.play, hq, hs, hP, if_pos hg, seedsZ_raw, pure_bind]
        exact leaves_mono (moves_takeAfter (B := fun _ => True) _ _ _ c (fun _ _ _ => leaves_true (fun _ => trivial) _)
          (fun _ _ _ _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _ _ trivial) fun _ m => m.1.slips
      · rcases P with P | P
        · unfold strip at e; split_ifs at e <;> cases e
        · exact h.2.2.2.1.form r hm₀ P hP
    have h₁ := h.noted hl
    have hm : r ∈ (noted Fpr c keys Θ rq sd z st).runs := by rw [noted_runs]; exact hm₀
    have hL : ∀ π : Play F M, Leaves (fun q => q.2.1.slips = [] → Tidy c q.2.1 ∧ ∀ T', Extends T T' →
        Held Fpr c a.2 keys pc Θ q.2.1 G T') (π.takeAfter (hookEager H E Fpr c a s named keys κ Θ) a.2 c
        (π.view (fetched c Fpr keys Θ rq sd)) (fetched c Fpr keys Θ rq sd) i r rq sd P b (noted Fpr c keys Θ rq sd z st)
        (st.fetch c Θ rq sd)) := fun π =>
      leaves_mono (moves_takeAfter (B := fun _ => True) π _ _ c (fun _ _ _ => leaves_true (fun _ => trivial) _)
        (fun _ _ _ _ _ _ => leaves_true (fun _ => trivial) _) _ _ _ _ _ _ _ _ _ trivial) fun q m _ =>
        ⟨h₁.2.2.2.1.moves hm m.1 fun _ => False.elim, fun T' e => h₁.2.2.2.2.moves e hm m.1 fun _ => False.elim⟩
    simp only [Ops.honest, Ops.play, hq, hs, hP, if_pos hg, seedsZ_raw, pure_bind, opsAt, opsWith, Ops.stage, Play.pick]
    by_cases hb : BothHonest c r.plan.roles
    · have hb' : BothHonest c rq.plan.roles := plan_of_request hq ▸ hb
      have hn := h₁.2.2.2.1.runName hm hq hs
      simp only [mapRun_both hb, if_pos hb, baseStay, Ops.honest, Ops.play, hq, hs, hP, if_pos hg, seedsZ_stay, pure_bind,
        Play.pick, ← mapParts_noted, view_stayed Fpr keys Θ sd hb']
      rw [takeAfter_map _ _ c (h := hookEager H E Fpr c a s named keys κ Θ) (h' := hookStay H E Fpr c a s named keys κ Θ) rfl _
        (fetched c Fpr keys Θ rq sd) _ _ (fun r' e => mapRun_both (c := c) (by rw [e]; exact hb)) _ _ _ _ (h₁.2.2.2.1.still hn hb')
        fun y u hy => settle_mapParts H E Fpr a s named keys Θ hκ (fun _ => hy) u]
      exact res_of_lift H E Fpr a keys pc Θ (match_lift H E _) (hL _)
    · obtain ⟨sd', S, f1, f2, f3, f4⟩ := h₁.2.2.2.2.parts r hm hb P hP
      obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans f2)
      obtain rfl : rq = S.rq := Option.some.inj (hq.symm.trans f1)
      have hc : c.At S.rq.plan.roles (roleOf (1 - r.me)) := plan_of_request hq ▸ at_other hb (h.2.2.2.1.honest r hm₀)
      have fx := fixes_of_replay (h₁.2.2.2.2.stored sd S f3).1 r.me hc r.gOld
      rw [← f4] at fx
      rw [if_neg hb, if_neg (show ¬ BothHonest c (mapRun (strip c) r).plan.roles from hb)]
      simp only [stageTake, show (mapRun (strip c) r).request = some S.rq from hq, show (mapRun (strip c) r).sid = some sd from hs,
        hP', if_pos (show ¬ (mapRun (strip c) r).st.failed ∧ ¬ (mapRun (strip c) r).done from hg)]
      rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds S.rq sd _ = _ from
        seedsZ_stay H E Fpr c a s named keys κ Θ S.rq sd _ _, pure_bind, ← mapParts_noted]
      dsimp only
      rw [show G sd = some S from f3]
      exact res_of_lift H E Fpr a keys pc Θ (match_take H E Fpr a s named keys Θ hκ b hb hc hP fx) (hL Play.real)
  sign := by
    rintro z _ _ ⟨st, G⟩ T ⟨rfl, rfl, hl, ht, k⟩ x
    simp only [opsAt, opsWith, Ops.stage, lawWith_map]
    have m := Match.same (Rel := fun r r' => r.1.1 = r'.1.1 ∧ RelStore Fpr c a.2 keys pc Θ z r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (oracles H E) ((Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc).sign x (z, st)) T) (f := id)
      (g := fun r => ((r.1.1, r.1.2, G), r.2)) fun r hr =>
        ⟨rfl, rfl, rfl, hl, ht, k.move (oracles_grow H E hr) (fun _ h => h) rfl fun _ h => Or.inl h⟩
    rwa [PMF.map_id] at m
end Host

theorem replayHop : ReplayHop := by
  intro _ H E F M Fpr c a s named keys κ hκ pc Θ α p f hf
  have m := (tied_store H E Fpr a s named keys pc Θ hκ).run p (z := RState.init F M) (s := EagerState.init)
    (t := fun _ => none) (s' := (EagerState.init, fun _ => none)) (t' := fun _ => none)
    ⟨rfl, rfl, rfl, tidy_init, fun _ _ h => (by cases h), fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  refine m.mean_eq fun r r' rr => ?_
  rcases rr with ⟨e1, e2, e3, -⟩ | ⟨e1, e2⟩
  · simp only [seenEager, seenStage, e1, e2, e3]; rfl
  · exact (hf _ _ _ (List.length_pos_iff.2 e1)).trans
      (hf _ _ _ (List.length_pos_iff.2 fun e => e1 (List.head?_eq_none_iff.1 (by rw [e2, e]; rfl)))).symm
end Nunatak.Engine.Links
