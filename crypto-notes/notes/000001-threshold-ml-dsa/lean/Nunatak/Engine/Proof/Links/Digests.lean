import Nunatak.Engine.Proof.Links.Calls
/-! # The digests under a hidden salt are uniform draws

The engine with drawn digests runs on the table of the engine with stored answers, cut to the points that the forger may read.
On a live state each value at a digest lies under a salt of the forger's, or under a hidden salt at a name that the dealer has
answered. So the six digests of a first answer under a hidden salt are at new points, and no live step reads them again. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts
open scoped ENNReal

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

/-- The forger's keys are not hidden keys; each value at a digest is under a key of the forger's, or under a hidden key at a name
with stored values; and each hidden seed read at its request's name has its keys noted. -/
structure Keys (Θ : SeedTable F M) (z : RState F M) (st : EagerState F M) (G : Store F M) (T : Table F M) : Prop where
  apart : ∀ k ∈ z.forgerKeys, k ∉ st.hiddenKeys
  digest : ∀ salt sd x, T (.digest salt sd x) ≠ none → salt ∈ z.forgerKeys ∨ (salt ∈ st.hiddenKeys ∧ (G sd).isSome)
  noted : Noted Θ z.names st
/-- The tie between the engine with stored answers and the engine with drawn digests. -/
def RelCut (c : Corruption) (Θ : SeedTable F M) (z : RState F M) (u : EagerState F M × Store F M) (T : Table F M)
    (u' : EagerState F M × Store F M) (T' : Table F M) : Prop :=
  u' = u ∧ T' = cut (Open z.forgerKeys) T ∧ z.slips = [] ∧ Tidy c z ∧ Keys Θ z u.1 u.2 T
/-- What a part of a step keeps that notes no key. -/
def After (c : Corruption) (z : RState F M) (st : EagerState F M) (G : Store F M)
    (q : RState F M × EagerState F M × Store F M) : Prop :=
  q.1.forgerKeys = z.forgerKeys ∧ (q.1.slips = [] → Tidy c q.1) ∧ z.names ⊆ q.1.names ∧ q.2.1.hiddenKeys = st.hiddenKeys ∧
    q.2.1.readSeeds = st.readSeeds ∧ ∀ n, (G n).isSome → (q.2.2 n).isSome

section Keys
variable {c : Corruption} {Θ : SeedTable F M} {z z' : RState F M} {st st' : EagerState F M} {G G' : Store F M}
  {T T' : Table F M}
theorem Keys.table (k : Keys Θ z st G T) (h : ∀ y, ¬ Open z.forgerKeys y → T' y = T y) : Keys Θ z st G T' :=
  ⟨k.apart, fun salt sd x hx => by
    by_cases e : salt ∈ z.forgerKeys
    · exact Or.inl e
    · exact k.digest salt sd x (h (.digest salt sd x) e ▸ hx), k.noted⟩
theorem Keys.after (k : Keys Θ z st G T) (h : After c z st G (z', st', G')) : Keys Θ z' st' G' T := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h3 h4 h5 h6
  refine ⟨by rw [h1, h4]; exact k.apart, fun salt sd x hx => ?_, fun n hn => ?_⟩
  · rw [h1, h4]; exact (k.digest salt sd x hx).imp_right fun e => ⟨e.1, h6 _ e.2⟩
  · rw [h4]; exact (k.noted.mono h3) n (h5 ▸ hn)
/-- More keys of the forger's, none of them hidden, open no further value of the table. -/
theorem Keys.grow (k : Keys Θ z st G T) (h1 : z.forgerKeys ⊆ z'.forgerKeys) (h2 : st.hiddenKeys ⊆ st'.hiddenKeys)
    (h3 : ∀ k ∈ z'.forgerKeys, k ∉ st'.hiddenKeys) (h4 : Noted Θ z'.names st') :
    Keys Θ z' st' G T ∧ cut (Open z'.forgerKeys) T = cut (Open z.forgerKeys) T := by
  refine ⟨⟨h3, fun salt sd x hx => (k.digest salt sd x hx).imp (fun e => h1 e) fun e => ⟨h2 e.1, e.2⟩, h4⟩, funext fun y => ?_⟩
  cases y with
  | digest salt sd x =>
    by_cases e : salt ∈ z.forgerKeys
    · simp only [cut, Open, e, h1 e]
    · by_cases e' : salt ∈ z'.forgerKeys
      · simp only [cut, Open, e, e', if_true, if_false]
        by_contra hx
        exact (k.digest salt sd x hx).elim e fun f => h3 salt e' (h2 f.1)
      · simp only [cut, Open, e, e']
  | _ => rfl
theorem RelCut.move {u u' : EagerState F M × Store F M} (h : RelCut c Θ z u T u' T') (h1 : z'.forgerKeys = z.forgerKeys)
    (h2 : z'.slips = []) (h3 : Tidy c z') (h4 : z.names ⊆ z'.names) : RelCut c Θ z' u T u' T' :=
  ⟨h.1, h1 ▸ h.2.1, h2, h3, h.2.2.2.2.after (c := c) ⟨h1, fun _ => h3, h4, rfl, rfl, fun _ h => h⟩⟩
theorem After.moves {New : Part F M → Prop} {i : ℕ} {r : Run F M} (ht : Tidy c z) (hr : r ∈ z.runs) (m : Moves New i r z z')
    (hN : ∀ p, New (.inr p) → r.me = 1) (h : st'.hiddenKeys = st.hiddenKeys ∧ st'.readSeeds = st.readSeeds) :
    After c z st G (z', st', G) :=
  ⟨m.keys, fun _ => ht.moves hr m hN, by rewrite [m.names]; exact fun _ h => h, h.1, h.2, fun _ h => h⟩
end Keys

section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) {c : Corruption} (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (pc : Party → ModPair)
  {Θ : SeedTable F M} {z : RState F M} {st : EagerState F M} {G : Store F M} {T : Table F M}

/-- A part of a step that calls only points that the forger may read, and notes no key, runs alike in both engines. -/
theorem match_open {α : Type}
    {p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (α × (RState F M × EagerState F M × Store F M))}
    (k : Keys Θ z st G T) (hA : Asks (OpenAt H E z.forgerKeys) p) (hL : Leaves (fun q => After c z st G q.2) p) :
    Match (Res (fun _ _ P => P) (RelCut c Θ)) (lawWith (oracles H E) p T)
      (lawWith (oracles H E) p (cut (Open z.forgerKeys) T)) :=
  (match_oracles_cut H E hA T).mono fun r hr r' _ ⟨e1, e2, e3⟩ => by
    have h := lawWith_leaves hL T r hr
    by_cases hl : r.1.2.1.slips = []
    · exact Or.inl ⟨by rw [e1], by rw [mapParts_id, e1], by rw [e1], by rw [e2, h.1], hl, h.2.1 hl, (k.table e3).after h⟩
    · exact Or.inr (First.of_eq hl (by rw [e1]))

/-- A read of the seeds with no slip keeps the tie. -/
theorem RelCut.noted {T' : Table F M} (h : RelCut c Θ z (st, G) T (st, G) T') {rq : Request} {sd : Sid} (hn : (rq, sd) ∈ z.names)
    (hl : (noted Fpr c keys Θ rq sd z st).slips = []) :
    RelCut c Θ (noted Fpr c keys Θ rq sd z st) (st.fetch c Θ rq sd, G) T (st.fetch c Θ rq sd, G) T' := by
  obtain ⟨-, e, -, ht, k⟩ := h
  obtain ⟨k', e'⟩ := k.grow (noted_sub Fpr keys Θ rq sd z st) fetch_hid (noted_apart Fpr keys Θ rq sd z st hl)
    (by rw [noted_names]; exact k.noted.fetch hn)
  exact ⟨rfl, e.trans e'.symm, hl, ht.congr (noted_runs ..) (noted_names ..), k'⟩

variable (c Θ) in
/-- The dealer's first answer under a hidden salt: its digests are at new points. -/
theorem match_first_answer (rq : Request) (sd : Sid) {K : List B32} (hK : (fetched c Fpr keys Θ rq sd 1 sd).salt ∉ K)
    (hT : ∀ x, T (.digest (fetched c Fpr keys Θ rq sd 1 sd).salt sd x) = none) :
    Match (fun r r' => r.1 = r'.1 ∧ r'.2 = cut (Open K) r.2 ∧
        ∀ y, ¬ Open K y → (∀ x, y ≠ .digest (fetched c Fpr keys Θ rq sd 1 sd).salt sd x) → r.2 y = T y)
      (lawWith (ro (ν F M)) (firstAnswer a.2 rq sd (fetched c Fpr keys Θ rq sd) False c pc) T)
      (lawWith (ro (ν F M)) (firstAnswer a.2 rq sd (fetched c Fpr keys Θ rq sd) True c pc) (cut (Open K) T)) := by
  generalize fetched c Fpr keys Θ rq sd = raw at *
  have hf : ∀ {P : Call F M → Prop}, (∀ x, P (.weights x)) → (∀ k x, P (.mac k x)) → ∀ p₁ p₂ pf,
      Asks P (finish a.2 rq sd raw c pc p₁ p₂ pf) := fun h1 h2 _ _ _ =>
    ⟨h1 _, fun _ => ⟨h1 _, fun _ => ⟨h2 _ _, fun _ => ⟨h2 _ _, fun _ => trivial⟩⟩⟩⟩
  have hA : Asks (fun y => Open K y ∨ ∃ x, y = .digest (raw 1 sd).salt sd x) (firstAnswer a.2 rq sd raw False c pc) := by
    unfold firstAnswer
    rw [if_neg id]
    exact Asks.bind (Asks.bind (Asks.call (Or.inr ⟨_, rfl⟩)) fun _ => asks_proveFS (fun _ => Or.inr ⟨_, rfl⟩)
      (fun _ _ => Or.inl trivial) ..) fun _ => hf (fun _ => Or.inl trivial) (fun _ _ => Or.inl trivial) _ _ _
  refine Match.mono (Rel := fun r r' => r.1 = r'.1 ∧ r'.2 = cut (Open K) r.2) ?_ fun r hr r' _ e =>
    ⟨e.1, e.2, fun y h1 h2 => asks_keeps _ hA T r hr y fun h => h.elim h1 fun ⟨x, e⟩ => h2 x e⟩
  unfold firstAnswer
  rw [if_neg id, if_pos trivial]
  refine match_seq (Rel := fun r r' => r.1 = r'.1 ∧ r'.2 = cut (Open K) r.2) ?_ fun r _ r' _ ⟨e1, e2⟩ => ?_
  · have m := match_fresh (ν F M) (fresh_proveFS (K := K) (salt := (raw 1 sd).salt) sd (tabOne a.2 rq sd raw).1
      (tabOne a.2 rq sd raw).2.1 (tabTwo a.2 rq sd raw).2.1 (tabOne a.2 rq sd raw).2.2 (tabTwo a.2 rq sd raw).2.2
      (raw 0 sd).proofDealer ((raw 1 sd).proofDealer 0) (dealtPair a.2 rq sd raw)) T fun y _ hy d e => hy (e ▸ hT d)
    rw [drawn_same hK ⟨a.2, rq, sd, 0, raw 0, raw 2, fun _ => 0⟩] at m
    exact m
  · rw [← e1, e2]
    exact (match_cut _ (hf (fun _ => trivial) (fun _ _ => trivial) _ _ _) _).mono fun _ _ _ _ e => ⟨e.1, e.2.1⟩

theorem unpad_side {I : Inputs F M} {x P : Part F M} (h : I.unpad x = some P) : P.isRight = x.isRight := by
  rcases x with x | x <;> simp only [Inputs.unpad, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    rw [← h.2] <;> rfl
theorem dealer_plain (I : Inputs F M) (x : Part F M) : Play.dealer.plain I x = I.unpad x := by
  simp only [Play.dealer, Play.shifted]
theorem side_of_unpad {I : Inputs F M} {rq : Request} {x : Part F M} {me : Signer}
    (hf : match x with | .inl _ => me = 0 | .inr _ => me = 1) {p : PartTwo F M}
    (h : Play.dealer.plain I (cutPart rq x) = some (.inr p)) : me = 1 := by
  rcases x with x | x
  · rw [dealer_plain] at h
    exact absurd (unpad_side h) (by simp [cutPart])
  · exact hf
theorem side_of_stored {S : Stored F M} {me : Signer} {p : PartTwo F M} (h : (.inr p : Part F M) = S.part me) : me = 1 := by
  unfold Stored.part at h
  split_ifs at h with e
  revert e; fin_cases me <;> simp

variable (c Θ) in
/-- With a corrupt dealer, the second signer's salt is among the forger's keys after a read. -/
theorem salt_open {r : Run F M} {rq : Request} (sd : Sid) (hq : r.request = some rq) (hb : BothHonest c r.plan.roles)
    (ha : c.active = true) (hme : r.me = 1) (z : RState F M) (st : EagerState F M) :
    ((Run.inputs F M a.2 r rq sd (Play.dealer.view (fetched c Fpr keys (stayed Θ) rq sd))).seedD sd).salt ∈
      (noted Fpr c keys Θ rq sd z st).forgerKeys := by
  have h0 : c.At rq.plan.roles 0 := plan_of_request hq ▸ at_zero_of_both hb ha
  have hn : ¬ hiddenKey c (rq.plan.roles (lacking 1)) := fun h => absurd ((hiddenKey_of_at h0 _).1 h) (by decide)
  have e := of_stay (c := c) Fpr keys Θ rq sd (·.salt) (fun _ => rfl) 1 sd
  simp only [Run.inputs, hme]
  exact (e ▸ noted_salt Fpr keys Θ rq sd z st hn : (fetched c Fpr keys (stayed Θ) rq sd 1 sd).salt ∈ _)

variable (Θ) in
theorem keeps_ora (hid : List B32) (rd : List (Party × Sid)) (y : Call F M) (u : EagerState F M)
    (h : u.hiddenKeys = hid ∧ u.readSeeds = rd) : Leaves (fun r => r.2.hiddenKeys = hid ∧ r.2.readSeeds = rd)
      ((hookStay H E Fpr c a s named keys κ Θ).ora (.inr y) u) := fun _ => h

variable (Θ) in
theorem keeps_settle (hid : List B32) (rd : List (Party × Sid)) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (z : RState F M) (u : EagerState F M) (h : u.hiddenKeys = hid ∧ u.readSeeds = rd) :
    Leaves (fun r => r.1.hiddenKeys = hid ∧ r.1.readSeeds = rd)
      ((hookStay H E Fpr c a s named keys κ Θ).settle seed rq sd z u) := fun _ => h
variable (Θ) in
theorem keeps_plugSettle (rq : Request) (sd : Sid) (z : RState F M) (u : EagerState F M) :
    Leaves (fun r => r.1.hiddenKeys = u.hiddenKeys ∧ r.1.readSeeds = u.readSeeds)
      ((plugFive H E Fpr c a s named keys κ Θ).settle rq sd z u) := fun _ => ⟨rfl, rfl⟩
variable (Θ) in
theorem asks_ora (K : List B32) (y : Call F M) (u : EagerState F M) (h : Open K y) :
    Asks (OpenAt H E K) ((hookStay H E Fpr c a s named keys κ Θ).ora (.inr y) u) := ⟨h, fun _ => trivial⟩
variable (Θ) in
theorem asks_settle (K : List B32) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M)
    (u : EagerState F M) : Asks (OpenAt H E K) ((hookStay H E Fpr c a s named keys κ Θ).settle seed rq sd z u) :=
  fun _ => trivial

variable (Θ) in
/-- The taking of a part, once the seeds are read. -/
theorem part_facts (d : Request → Prop) {i : ℕ} {r : Run F M} {rq : Request} (sd : Sid) (x : Part F M) (mac : B32)
    (hq : r.request = some rq) (hf : match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1) :
    Asks (OpenAt H E (noted Fpr c keys Θ rq sd z st).forgerKeys)
      ((opsAt H E Fpr c a s named keys κ d pc Θ).part i r rq sd x mac (z, st, G)) ∧
    Leaves (fun q => ∃ New, Moves New i r (noted Fpr c keys Θ rq sd z st) q.2.1 ∧ (∀ p, New (.inr p) → r.me = 1) ∧
        (q.2.2.1.hiddenKeys = (st.fetch c Θ rq sd).hiddenKeys ∧ q.2.2.1.readSeeds = (st.fetch c Θ rq sd).readSeeds) ∧
        q.2.2.2 = G) ((opsAt H E Fpr c a s named keys κ d pc Θ).part i r rq sd x mac (z, st, G)) := by
  have e := seedsZ_stay H E Fpr c a s named keys κ Θ rq sd z st
  simp only [opsAt, opsWith, Ops.stage]
  by_cases hb : BothHonest c r.plan.roles
  · simp only [if_pos hb, baseStay, Ops.honest, Ops.play, e, pure_bind, Play.pick]
    refine ⟨Asks.map _ (asks_partAfter _ _ _ _ (asks_ora H E Fpr a s named keys κ Θ _) (fun _ _ => trivial)
      _ _ _ _ _ _ _ _ _ fun P hP => ?_), leaves_map _ (leaves_mono (moves_partAfter _ _ _ _
        (keeps_ora H E Fpr a s named keys κ Θ _ _) _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩) fun q hq => ⟨_, hq.1, fun p hp => ?_, hq.2, rfl⟩)⟩
    · by_cases ha : c.active = true
      · rw [if_pos ha] at hP ⊢
        have hs : ∀ p, P = .inr p → _ := fun p e =>
          salt_open Fpr c a keys Θ sd hq hb ha (side_of_unpad hf (hP.trans (congrArg some e))) z st
        exact ⟨asks_digests _ _ hs, fun _ => asks_dealer_next _ _ _ hs⟩
      · rw [if_neg ha]; exact ⟨trivial, fun _ => trivial⟩
    · by_cases ha : c.active = true
      · rw [if_pos ha] at hp; exact side_of_unpad hf hp
      · rw [if_neg ha] at hp
        rcases x with x | x
        · cases hp
        · exact hf
  · simp only [if_neg hb]
    refine ⟨Asks.map _ ?_, leaves_map _ (leaves_mono (moves_stagePart _ _ _ c
      (D := fun z₁ s₁ => z₁ = noted Fpr c keys Θ rq sd z st ∧ s₁ = st.fetch c Θ rq sd) _ _ _ _ _ _ _ _ _ ?_)
      fun q ⟨_, ⟨e1, e2⟩, m⟩ => ⟨_, e1 ▸ m, fun p ⟨S, hS⟩ => side_of_stored hS, by rw [show (beside G q).2.2.1 = _ from e2]; exact ⟨rfl, rfl⟩,
        rfl⟩)⟩
    · unfold stagePart
      rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (z, st) = _ from e, pure_bind]
      refine Asks.bind (Asks.call trivial) fun _ => ?_
      dsimp only
      split
      · exact Asks.ite (fun _ => Asks.ite (fun _ => (asks_nextBody H E Fpr c a s named keys κ Θ _ _ _ _).bind fun _ => trivial)
          fun _ => trivial) fun _ => trivial
      · trivial
    · rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (z, st) = _ from e]
      exact leaves_pure ⟨rfl, rfl⟩

variable (Θ) in
/-- The taking of a body by a run that has its part and still takes bodies, once the seeds are read. -/
theorem take_facts (d : Request → Prop) {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} (b : Body F)
    (hq : r.request = some rq) (hs : r.sid = some sd) (hP : r.st.part = some P) (hg : ¬ r.st.failed ∧ ¬ r.done)
    (hf : ∀ p, P = .inr p → r.me = 1) :
    Asks (OpenAt H E (noted Fpr c keys Θ rq sd z st).forgerKeys)
      ((opsAt H E Fpr c a s named keys κ d pc Θ).take i r b (z, st, G)) ∧
    Leaves (fun q => (Moves (fun _ => False) i r (noted Fpr c keys Θ rq sd z st) q.2.1 ∨ q.2.1 = noted Fpr c keys Θ rq sd z st) ∧
        (q.2.2.1.hiddenKeys = (st.fetch c Θ rq sd).hiddenKeys ∧ q.2.2.1.readSeeds = (st.fetch c Θ rq sd).readSeeds) ∧
        q.2.2.2 = G) ((opsAt H E Fpr c a s named keys κ d pc Θ).take i r b (z, st, G)) := by
  have e := seedsZ_stay H E Fpr c a s named keys κ Θ rq sd z st
  simp only [opsAt, opsWith, Ops.stage]
  by_cases hb : BothHonest c r.plan.roles
  · simp only [if_pos hb, baseStay, Ops.honest, Ops.play, hq, hs, hP, if_pos hg, e, pure_bind, Play.pick]
    refine ⟨Asks.map _ (asks_takeAfter _ _ _ _ (asks_ora H E Fpr a s named keys κ Θ _) (asks_settle H E Fpr a s named keys κ Θ _)
      _ _ _ _ _ _ _ _ _ _ ?_ ?_), leaves_map _ (leaves_mono (moves_takeAfter _ _ _ _
        (keeps_ora H E Fpr a s named keys κ Θ _ _) (keeps_settle H E Fpr a s named keys κ Θ _ _) _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩)
        fun q hq => ⟨Or.inl hq.1, hq.2, rfl⟩)⟩
    · by_cases ha : c.active = true
      · rw [if_pos ha]
        exact fun _ _ _ => asks_dealer_accepts _ _ _ _ _ (fun p e => salt_open Fpr c a keys Θ sd hq hb ha (hf p e) z st) _
      · rw [if_neg ha]; exact fun _ _ _ => trivial
    · by_cases ha : c.active = true
      · rw [if_pos ha]
        exact fun _ => asks_dealer_next _ _ _ fun p e => salt_open Fpr c a keys Θ sd hq hb ha (hf p e) z st
      · rw [if_neg ha]; exact fun _ => trivial
  · simp only [if_neg hb, stageTake, hq, hs, hP, if_pos hg]
    rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (z, st) = _ from e, pure_bind]
    dsimp only
    cases G sd with
    | none => exact ⟨trivial, Or.inr rfl, ⟨rfl, rfl⟩, rfl⟩
    | some S =>
      refine ⟨Asks.map _ ((asks_plugTake H E Fpr c a s named keys κ Θ _ _ _ _ _).bind fun _ =>
        asks_stageClose H E Fpr c a s named keys κ Θ ..), leaves_map _ (leaves_bind_of (part_plugTake _ _ _ _ _ _) fun q hp =>
        leaves_mono (moves_stageClose _ _ c (B := fun u u' => u'.hiddenKeys = u.hiddenKeys ∧ u'.readSeeds = u.readSeeds)
          (fun _ => ⟨rfl, rfl⟩) (keeps_plugSettle H E Fpr a s named keys κ Θ) _ _ _ _ _ _ _ _ _ hp _ _)
        fun q hq => ⟨Or.inl hq.1, hq.2, rfl⟩)⟩

variable (Θ) in
/-- A run that lacks its name or its part, or takes no more bodies, ignores a body. -/
theorem take_idle (d : Request → Prop) (i : ℕ) {r : Run F M} (b : Body F)
    (hg : ¬ ∃ rq sd P, r.request = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed ∧ ¬ r.done) :
    (opsAt H E Fpr c a s named keys κ d pc Θ).take i r b (z, st, G) = pure (none, z, st, G) := by
  simp only [opsAt, opsWith, Ops.stage, baseStay, Ops.honest, Ops.play, stageTake]
  rcases h1 : r.request with _ | rq <;> rcases h2 : r.sid with _ | sd <;> rcases h3 : r.st.part with _ | P <;>
    try (split_ifs <;> rfl)
  simp only [if_neg fun h4 => hg ⟨_, _, _, h1, h2, h3, h4⟩, ite_self]
  rfl
variable (Θ) in
theorem adds_opsAt (d : Request → Prop) : (opsAt H E Fpr c a s named keys κ d pc Θ).AddsSlips :=
  adds_opsWith _ _ _ c (adds_play _ _ _ c pc) pc _

/-- A call of the forger under a key: the key joins the forger's keys. -/
theorem match_keyed {α : Type} (k : Keys Θ z st G T) (ht : Tidy c z) (key : B32)
    {p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (α × (RState F M × EagerState F M × Store F M))}
    (hA : Asks (OpenAt H E (z.forgerKeys ++ [key])) p)
    (hL : Leaves (fun q => q.2 = (RState.keyCheck { z with forgerKeys := z.forgerKeys ++ [key] } st.hiddenKeys, st, G)) p) :
    Match (Res (fun _ _ P => P) (RelCut c Θ)) (lawWith (oracles H E) p T)
      (lawWith (oracles H E) p (cut (Open z.forgerKeys) T)) := by
  by_cases hk : key ∈ st.hiddenKeys
  · refine Match.of_forall fun r hr r' hr' => Or.inr ?_
    rw [lawWith_leaves hL _ r hr, lawWith_leaves hL _ r' hr']
    refine First.of_eq (fun h => not_of_slip_nil h (Or.inl ⟨key, by simp, hk⟩)) rfl
  · obtain ⟨k', e⟩ := k.grow (z' := { z with forgerKeys := z.forgerKeys ++ [key] }) (st' := st) (List.subset_append_left _ _)
      (fun _ h => h) (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        exacts [k.apart x hx, List.mem_singleton.1 hx ▸ hk]) k.noted
    rw [← e]
    refine match_open H E k' hA (leaves_mono hL fun q hq => ?_)
    rw [hq]
    exact ⟨slip_keys _ _ _, fun _ => ht.congr (slip_runs _ _ _) (slip_names _ _ _), by rewrite [RState.keyCheck, slip_names]; exact fun _ h => h,
      rfl, rfl, fun _ h => h⟩

variable (Θ) in
theorem match_sid (K : List B32) (rq : Request) (T : Table F M) :
    Match (fun r r' => r.1 = r'.1 ∧ r.1.2 = st ∧ r'.2 = cut (Open K) r.2 ∧ ∀ y, ¬ Open K y → r.2 y = T y)
      (lawWith (oracles H E) ((baseStay H E Fpr c a s named keys κ Θ pc).sid rq (z, st)) T)
      (lawWith (oracles H E) ((baseStay H E Fpr c a s named keys κ Θ pc).sid rq (z, st)) (cut (Open K) T)) := by
  have hL : Leaves (fun q => q.2 = st) ((baseStay H E Fpr c a s named keys κ Θ pc).sid rq (z, st)) := fun _ => rfl
  have hA : Asks (OpenAt H E K) ((baseStay H E Fpr c a s named keys κ Θ pc).sid rq (z, st)) := ⟨trivial, fun _ => trivial⟩
  exact (match_oracles_cut H E hA T).mono fun r hr r' _ e => ⟨e.1, lawWith_leaves hL T r hr, e.2⟩

variable (c Θ) in
theorem tied_cut : Tied (fun _ _ P => P) (RelCut c Θ) (oracles H E) (oracles H E) c
    (opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ)
    (opsAt H E Fpr c a s named keys κ (fun rq => ¬ c.At rq.plan.roles 2) pc Θ) where
  adds := adds_opsAt H E Fpr a s named keys κ pc Θ _
  adds' := adds_opsAt H E Fpr a s named keys κ pc Θ _
  live h := h.2.2.1
  start h r h1 h2 h3 := h.move rfl h.2.2.1 (h.2.2.2.1.add rfl rfl h3 (fun _ e => by rw [h2] at e; cases e) h1) fun _ h => h
  named h rq sd hl := h.move (named_keys _ _ _) hl (h.2.2.2.1.name hl) (by rw [named_names]; exact List.subset_append_left _ _)
  joined h r rq sd h1 h2 h3 h4 h5 := h.move rfl h.2.2.1
    (h.2.2.2.1.add rfl rfl h5 (fun _ e => by rw [h3] at e; cases e; exact ⟨rq, h2, h4⟩) h1) fun _ h => h
  adopted h i r n₂ sd h1 h2 _ h4 := h.move rfl h.2.2.1 (h.2.2.2.1.adopt (List.mem_of_getElem? h1) h2 h4) fun _ h => h
  failed {z _ _ _ _} h i r h1 :=
    have m := moves_failRun (New := fun _ => False) z i r
    h.move m.keys (by rw [RState.slips_failRun]; exact h.2.2.1)
      (h.2.2.2.1.moves (List.mem_of_getElem? h1) m fun _ => False.elim) (by rewrite [m.names]; exact fun _ h => h)
  runName h r hr rq sd h1 h2 := h.2.2.2.1.runName hr h1 h2
  ora := by
    rintro z ⟨st, G⟩ T _ _ ⟨rfl, rfl, hl, ht, k⟩ (e | y)
    · exact Empty.elim e
    rw [mapParts_id]
    have plain : After c z st G (z.keyCheck st.hiddenKeys, st, G) :=
      ⟨slip_keys _ _ _, fun _ => ht.congr (slip_runs _ _ _) (slip_names _ _ _),
        by rewrite [RState.keyCheck, slip_names]; exact fun _ h => h, rfl, rfl, fun _ h => h⟩
    cases y with
    | sid rq =>
      refine match_open H E k ⟨trivial, fun _ => trivial⟩ fun sd => ?_
      show After c z st G ((z.named rq sd).keyCheck st.hiddenKeys, st, G)
      refine ⟨(slip_keys _ _ _).trans (named_keys _ _ _), fun h => (ht.name (nil_of_prefix (RState.slips_slip _ _ _) h)).congr
        (slip_runs _ _ _) (slip_names _ _ _), ?_, rfl, rfl, fun _ h => h⟩
      rw [RState.keyCheck, slip_names, named_names]; exact List.subset_append_left _ _
    | coin s' gs cs => exact match_open H E k ⟨trivial, fun _ => trivial⟩ fun _ => plain
    | weights x => exact match_open H E k ⟨trivial, fun _ => trivial⟩ fun _ => plain
    | digest salt s' x => exact match_keyed H E k ht salt ⟨by simp [OpenAt, Open], fun _ => trivial⟩ fun _ => rfl
    | mac key x => exact match_keyed H E k ht key ⟨trivial, fun _ => trivial⟩ fun _ => rfl
  sid := by
    rintro z ⟨st, G⟩ T _ _ ⟨rfl, rfl, hl, ht, k⟩ rq
    rw [mapParts_id]
    simp only [opsAt, opsWith, Ops.stage, lawWith_map]
    exact (match_sid H E Fpr a s named keys κ pc Θ _ rq T).map fun r _ r' _ ⟨e1, e0, e2, e3⟩ =>
      ⟨by rw [e1], by rw [e1], e2, hl, ht, by rw [e0]; exact k.table e3⟩
  seeds := by
    rintro z ⟨st, G⟩ T _ _ h rq sd hn
    obtain rfl := h.1
    rw [mapParts_id]
    have e := seedsZ_stay H E Fpr c a s named keys κ Θ rq sd z st
    simp only [opsAt, opsWith, Ops.stage, baseStay, Ops.honest, Ops.play, Ops.ofHook, e, map_pure]
    refine match_ret ?_
    by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, (mapParts_id _).symm, h.noted Fpr keys hn hl, noted_runs .., noted_names ..⟩
    · exact Or.inr (First.of_eq hl rfl)
  deal := by
    rintro z ⟨st, G⟩ T _ _ ⟨rfl, rfl, hl, ht, k⟩ rq t₁ t₂ h0 _
    rw [mapParts_id]
    simp only [opsAt, opsWith, dealWith]
    refine match_seq (match_sid H E Fpr a s named keys κ pc Θ _ rq T) ?_
    rintro ⟨⟨sd, st'⟩, T₁⟩ - ⟨_, _⟩ - ⟨rfl, e0, rfl, e3⟩
    obtain rfl : st = st' := e0.symm
    dsimp only at e3 ⊢
    have e := seedsZ_stay H E Fpr c a s named keys κ Θ rq sd (z.named rq sd) st
    rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (z.named rq sd, st) = _ from e, pure_bind, pure_bind]
    dsimp only
    by_cases hl₁ : (noted Fpr c keys Θ rq sd (z.named rq sd) st).slips = []
    swap
    · refine match_first (First.of_eq hl₁ rfl) ?_ ?_ _ _
      all_goals
        split_ifs
        · split
          · exact leaves_pure (List.prefix_refl _)
          · exact leaves_bind_all _ fun _ => leaves_pure (List.prefix_refl _)
        · exact leaves_pure (List.prefix_refl _)
    have hl₀ := nil_of_prefix (noted_slips ..) hl₁
    have h₀ : RelCut c Θ (z.named rq sd) (st, G) T₁ (st, G) (cut (Open z.forgerKeys) T₁) :=
      RelCut.move ⟨rfl, rfl, hl, ht, k.table e3⟩ (named_keys _ _ _) hl₀ (ht.name hl₀)
        (by rw [named_names]; exact List.subset_append_left _ _)
    have h₁ := h₀.noted Fpr keys (names_named _ _ _) hl₁
    split_ifs
    swap
    · exact match_ret (Or.inl ⟨rfl, (mapParts_id _).symm, h₁⟩)
    cases hG : G sd with
    | some S => exact match_ret (Or.inl ⟨rfl, (mapParts_id _).symm, h₁.move rfl hl₁ (h₁.2.2.2.1.congr rfl rfl) fun _ h => h⟩)
    | none =>
      rw [h₁.2.1]
      have mono : ∀ (S : Stored F M) n, (G n).isSome → (update G sd (some S) n).isSome := fun S n h => by
        by_cases e : n = sd
        · subst e; simp
        · rwa [update_of_ne e]
      by_cases h2 : c.At rq.plan.roles 2
      · have hn : ¬ hiddenKey c (rq.plan.roles (lacking 1)) := fun h => absurd ((hiddenKey_of_at h2 _).1 h) (by decide)
        rw [show (¬ c.At rq.plan.roles 2) = False from eq_false (not_not.2 h2)]
        refine match_open H E h₁.2.2.2.2 (Asks.bind (asks_run H E Fpr c a s named keys κ Θ ?_) fun _ => trivial)
          (leaves_bind_all _ fun S => leaves_pure ⟨rfl, fun _ => h₁.2.2.2.1.congr rfl rfl, fun _ h => h, rfl, rfl, mono S⟩)
        have hs := noted_salt Fpr keys Θ rq sd (z.named rq sd) st hn
        unfold firstAnswer
        rw [if_neg id]
        exact Asks.bind (Asks.bind (Asks.call hs) fun _ => asks_proveFS (fun _ => hs) (fun _ _ => trivial) ..) fun _ =>
          ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
      · have hh : hiddenKey c (rq.plan.roles (lacking 1)) := by
          by_cases h1 : c.At rq.plan.roles 1
          · exact (hiddenKey_of_at h1 _).2 rfl
          · exact fun ha => absurd (at_zero_of_both ⟨h1, h2⟩ ha) h0
        have hs := h₀.2.2.2.2.noted.salt Fpr keys (names_named _ _ _) h₀.2.2.2.1.one hh
        have hK := fun h => h₁.2.2.2.2.apart _ h hs
        rw [show (¬ c.At rq.plan.roles 2) = True from eq_true h2]
        have m := match_first_answer Fpr c a keys pc Θ rq sd hK (T := T₁) fun x => by_contra fun hx =>
          (h₁.2.2.2.2.digest _ _ _ hx).elim hK fun f => by simp [hG] at f
        rw [← lawWith_run H E Fpr c a s named keys κ Θ, ← lawWith_run H E Fpr c a s named keys κ Θ] at m
        refine match_seq m fun r _ r' _ ⟨f1, f2, f3⟩ => match_ret ?_
        refine Or.inl ⟨by rw [f1], by rw [mapParts_id, f1], by rw [f1], f2, hl₁, h₁.2.2.2.1.congr rfl rfl,
          h₁.2.2.2.2.apart, fun salt sd' x hx => ?_, h₁.2.2.2.2.noted⟩
        by_cases o : salt ∈ (noted Fpr c keys Θ rq sd (z.named rq sd) st).forgerKeys
        · exact Or.inl o
        by_cases o' : ∀ x', Call.digest (M := M) salt sd' x ≠ .digest (fetched c Fpr keys Θ rq sd 1 sd).salt sd x'
        · exact (h₁.2.2.2.2.digest salt sd' x (f3 (.digest salt sd' x) o o' ▸ hx)).imp_right fun f => ⟨f.1, mono _ _ f.2⟩
        · obtain ⟨x', o'⟩ := not_forall.1 o'
          obtain ⟨rfl, rfl, -⟩ := Call.digest.inj (not_not.1 o')
          exact Or.inr ⟨hs, by simp⟩
  part := by
    rintro z ⟨st, G⟩ T _ _ h i r rq sd x mac hr hq hs _ hf
    obtain rfl := h.1
    rw [mapParts_id]
    obtain ⟨hA, hL⟩ := part_facts H E Fpr a s named keys κ pc Θ (z := z) (st := st) (G := G) (fun _ => False) (i := i) sd x mac hq hf
    by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
    · have h₁ := h.noted Fpr keys (h.2.2.2.1.runName (List.mem_of_getElem? hr) hq hs) hl
      rw [h₁.2.1]
      refine match_open H E h₁.2.2.2.2 hA (leaves_mono hL fun ⟨_, z', st', G'⟩ ⟨New, m, h1, h2, h3⟩ => ?_)
      obtain rfl : G' = G := h3
      exact After.moves h₁.2.2.2.1 (by rw [noted_runs]; exact List.mem_of_getElem? hr) m h1 h2
    · have := leaves_mono hL fun q ⟨_, m, _⟩ => m.slips
      exact match_first (First.of_eq hl rfl) this this _ _
  take := by
    rintro z ⟨st, G⟩ T _ T' h i r b hr
    obtain rfl := h.1
    rw [mapParts_id, mapRun_id]
    by_cases hg : ∃ rq sd P, r.request = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed ∧ ¬ r.done
    · obtain ⟨rq, sd, P, hq, hs, hP, hg⟩ := hg
      have hm := List.mem_of_getElem? hr
      obtain ⟨hA, hL⟩ := take_facts H E Fpr a s named keys κ pc Θ (z := z) (st := st) (G := G) (fun _ => False) (i := i) b hq hs
        hP hg fun p e => h.2.2.2.1.form r hm p (e ▸ hP)
      by_cases hl : (noted Fpr c keys Θ rq sd z st).slips = []
      · have h₁ := h.noted Fpr keys (h.2.2.2.1.runName hm hq hs) hl
        rw [h₁.2.1]
        refine match_open H E h₁.2.2.2.2 hA (leaves_mono hL fun ⟨_, z', st', G'⟩ ⟨m, h2, h3⟩ => ?_)
        obtain rfl : G' = G := h3
        rcases m with m | m
        · exact After.moves h₁.2.2.2.1 (by rw [noted_runs]; exact hm) m (fun _ => False.elim) h2
        · obtain rfl : z' = _ := m
          exact ⟨rfl, fun _ => h₁.2.2.2.1, fun _ h => h, h2.1, h2.2, fun _ h => h⟩
      · have := leaves_mono hL fun q ⟨m, _⟩ => m.elim (·.slips) fun e => by rw [e]
        exact match_first (First.of_eq hl rfl) this this _ _
    · rw [take_idle H E Fpr a s named keys κ pc Θ _ _ _ hg, take_idle H E Fpr a s named keys κ pc Θ _ _ _ hg]
      exact match_ret (Or.inl ⟨rfl, (mapParts_id _).symm, h⟩)
  sign := by
    rintro z ⟨st, G⟩ T _ _ ⟨rfl, rfl, hl, ht, k⟩ x
    rw [mapParts_id]
    refine (match_oracles_cut H E (p := (opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ).sign x (z, st, G))
      (Asks.map _ (Asks.map _ ((Asks.all _).via fun _ _ => Asks.call trivial))) T).mono fun r hr r' _ ⟨e1, e2, e3⟩ => ?_
    have hL : Leaves (fun q => q.2.1.hiddenKeys = st.hiddenKeys ∧ q.2.1.readSeeds = st.readSeeds ∧ q.2.2 = G)
        ((opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ).sign x (z, st, G)) :=
      leaves_map _ (leaves_map _ (leaves_true (fun _ => ⟨rfl, rfl, rfl⟩) _))
    have := lawWith_leaves hL T r hr
    exact ⟨by rw [e1], by rw [e1], e2, hl, ht, (k.table e3).after (c := c)
      ⟨rfl, fun _ => ht, fun _ h => h, this.1, this.2.1, fun _ h => this.2.2 ▸ h⟩⟩
end Host

theorem digestHop : DigestHop := by
  intro _ H E F M Fpr c a s named keys κ pc Θ α p f hf
  have m := (tied_cut H E Fpr c a s named keys κ pc Θ).run p (z := RState.init F M) (s := (EagerState.init, fun _ => none))
    (t := fun _ => none) (s' := (EagerState.init, fun _ => none)) (t' := fun _ => none)
    ⟨rfl, funext fun _ => (ite_self _).symm, rfl, tidy_init,
      ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ h => absurd rfl h, fun _ h => absurd h List.not_mem_nil⟩⟩
  refine m.mean_eq fun r r' rr => ?_
  rcases rr with ⟨e1, e2, e3, -⟩ | ⟨e1, e2⟩
  · rw [mapParts_id] at e2
    simp only [seenStage, e1, e2, e3]
  · exact (hf _ _ _ (List.length_pos_iff.2 e1)).trans
      (hf _ _ _ (List.length_pos_iff.2 fun e => e1 (List.head?_eq_none_iff.1 (by rw [e2, e]; rfl)))).symm
end Nunatak.Engine.Links
