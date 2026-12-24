import Nunatak.Engine.Proof.SimHop.A1Join
/-! # The tie of the simulator's states to the compact simulator's

A state of the simulator (its own state and the ideal state of signing) is *tied* to a state of the compact simulator when
the tables, seeds and keys agree, the compact state of signing is the ideal state renamed by the numbers of the nonces and
attempts that joined, the index holds their places, and each planted batch that has not joined has in the ideal state the
records that its waiting values give (`TieG`). Four maps that no host holds (`Ghost`) name the batch that owns each ideal nonce
and attempt, and the numbers of each planted batch's nonces and attempts.

This file also proves that the tie passes through the oracles' calls, the reads of seeds and the steps of signing. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Links

variable {F : Field₂} {M : EtaMac}

/-- The batch that owns each ideal nonce and each ideal attempt, and for each planted batch the number of its first fresh nonce
and the numbers of its attempts. -/
structure Ghost where
  (oN oA : ℕ → Sid) (n0 : Sid → ℕ) (as : Sid → List ℕ)

/-- The ideal number of the nonce at place `j` of the plan of a planted batch `sd`. -/
def nonceNo (n0 : Sid → ℕ) (plan : Plan) (sd : Sid) (j : ℕ) : ℕ :=
  match plan.oldAt j with | none => n0 sd + j | some x => n0 x.1 + x.2.val

section Tie
variable (c : Corruption) (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)

/-- The ideal state holds the records of the planted batch `sd` from the signing fields `f`: each fresh nonce, not yet served,
and each attempt whose nonce has a record, under distinct numbers that the batch owns. -/
structure Waits (G : Ghost) (planted : Sid → Option Request) (st : Protocol.State M) (sd : Sid) (rq : Request)
    (f : Piece → Laws.Fields M) : Prop where
  nonce : ∀ k < rq.plan.fresh, st.nonces[G.n0 sd + k]? = some (nonceRec rq.plan.roles f k)
  len : (G.as sd).length = rq.plan.attempts.length
  inj : ∀ t < rq.plan.attempts.length, ∀ t' < rq.plan.attempts.length, HasRecord planted rq (rq.plan.placeOf t) →
    HasRecord planted rq (rq.plan.placeOf t') → (G.as sd)[t]? = (G.as sd)[t']? → t = t'
  attempt : ∀ t < rq.plan.attempts.length, HasRecord planted rq (rq.plan.placeOf t) → ∃ j n, (G.as sd)[t]? = some j ∧
    G.oA j = sd ∧ st.nonces[nonceNo G.n0 rq.plan sd (rq.plan.placeOf t)]?.map fixedOf = some (fixedOf n) ∧
    st.attempts[j]? = some (attemptRec c A (batchRec c piece rq.plan.roles f 0) (nonceNo G.n0 rq.plan sd (rq.plan.placeOf t)) n f t 0)

/-- A planted batch: its request is named and planted, its seed is held, the simulator noted its numbers, its fresh nonces have
records with its roles and the known pieces, and either it joined under these numbers, or its waiting values give its
records. -/
structure PlantedAt (G : Ghost) (names : List (Request × Sid)) (settled : List Sid) (lx : Index) (zs : SimState F M)
    (st : Protocol.State M) (ps : PState F M) (sd : Sid) (rq : Request) : Prop where
  mem : (rq, sd) ∈ names
  plants : Plants c rq
  seed : (zs.seeds (c.party, sd)).isSome
  plantOf : ∃ nb, zs.plantOf sd = some (nb, (List.range rq.plan.fresh).map (G.n0 sd + ·), G.as sd)
  nonce : ∀ k < rq.plan.fresh, G.oN (G.n0 sd + k) = sd ∧ ∃ n, st.nonces[G.n0 sd + k]? = some n ∧ n.roles = rq.plan.roles ∧
    ∀ L ≠ hiddenPiece c rq.plan.roles, n.X L = (knownOf Fpr keys rq L sd).nonce (toCap k)
  joined : sd ∈ settled → ps.waiting sd = none ∧ ∀ k < rq.plan.fresh, look lx (sd, k) = some (G.n0 sd + k)
  waiting : sd ∉ settled → ∃ ω, ps.waiting sd = some ω ∧
    Waits c A piece G ps.planted st sd rq (fieldsAt c rq.plan.roles (fun K => knownOf Fpr keys rq K sd) ω)

/-- **The tie**, over the names, the names read, the batches that joined and the index `zx` of the compact simulator's engine,
the simulator's index `lx`, its state and ideal state, and the compact simulator's state and table. -/
structure TieG (G : Ghost) (names : List (Request × Sid)) (read settled : List Sid) (zx lx : Index) (zs : SimState F M)
    (st : Protocol.State M) (ps : PState F M) (T : Table F M) : Prop where
  table : T = zs.ro
  seeds : ps.seeds = zs.seeds
  readSeeds : ps.readSeeds = zs.readSeeds
  hiddenKeys : ps.hiddenKeys = zs.hiddenKeys
  counts : zs.counts = (st.batches.length, st.nonces.length, st.attempts.length)
  fits : Fits (lx.map (·.2)) zs.attempts st
  proto : setB ps.proto [] = rename (lx.map (·.2)) zs.attempts st
  pindex : ps.index = zx
  index : zx = places lx
  named : ∀ sd ∈ settled, sd ∈ names.map (·.2)
  entry : ∀ e ∈ lx, e.1.1 ∈ settled ∧ G.oN e.2 = e.1.1 ∧
    ∃ rq n, (rq, e.1.1) ∈ names ∧ st.nonces[e.2]? = some n ∧ n.roles = rq.plan.roles
  owner : ∀ j ∈ zs.attempts, G.oA j ∈ settled
  held : ∀ sd, (zs.seeds (c.party, sd)).isSome → sd ∈ names.map (·.2) ∨ sd ∈ read
  plants : ∀ x ∈ names, Plants c x.1 → ps.planted x.2 = some x.1
  planted : ∀ sd rq, ps.planted sd = some rq → PlantedAt c A piece Fpr keys G names settled lx zs st ps sd rq
  unplanted : ∀ sd, ps.planted sd = none → zs.plantOf sd = none ∧ ps.waiting sd = none

/-- The tie as the walk reads it: for some owners and numbers. -/
def TieA (z : RState F M) (lx : Index) (zs : SimState F M) (st : Protocol.State M) (ps : PState F M) (T : Table F M) : Prop :=
  ∃ G, TieG c A piece Fpr keys G z.names z.read z.settled z.index lx zs st ps T

/-- What a read of the seeds shows: at the request's name, the seed of each pair whose key the adversary holds is the PRF's. -/
def KnownAt (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : Prop :=
  ∀ K, ¬ hiddenKey c (rq.plan.roles (lacking K)) → seed K sd = knownOf Fpr keys rq K sd

variable {c A piece Fpr keys} {G : Ghost} {names : List (Request × Sid)} {read settled : List Sid} {zx lx : Index}
  {zs : SimState F M} {st : Protocol.State M} {ps : PState F M} {T : Table F M}

theorem fixed_some {st st' : Protocol.State M} {k : ℕ} {n : Protocol.NonceRec}
    (h : st'.nonces[k]?.map fixedOf = st.nonces[k]?.map fixedOf) (e : st.nonces[k]? = some n) :
    ∃ n', st'.nonces[k]? = some n' ∧ n'.roles = n.roles ∧ n'.X = n.X := by
  rw [e] at h
  obtain ⟨n', h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp only [fixedOf, Prod.mk.injEq] at h2
  exact ⟨n', h1, h2.1, h2.2.1⟩

/-- The tie passes through a change of the two states of signing that a step makes. -/
theorem TieG.frame (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {st' : Protocol.State M}
    (hF : Framed (lx.map (·.2)) zs.attempts st st') (hf : Fits (lx.map (·.2)) zs.attempts st') {p : Protocol.State M}
    (hp : setB p [] = rename (lx.map (·.2)) zs.attempts st') :
    TieG c A piece Fpr keys G names read settled zx lx zs st' { ps with proto := p } T := by
  refine ⟨h.table, h.seeds, h.readSeeds, h.hiddenKeys, by rw [h.counts, hF.batches, hF.nonces, hF.attempts], hf, hp,
    h.pindex, h.index, h.named, fun e he => ?_, h.owner, h.held, h.plants, fun sd rq hs => ?_, h.unplanted⟩
  · obtain ⟨a1, a2, rq, n, a3, a4, a5⟩ := h.entry e he
    obtain ⟨n', b1, b2, -⟩ := fixed_some (hF.fixed _) a4
    exact ⟨a1, a2, rq, n', a3, b1, b2.trans a5⟩
  · have P := h.planted sd rq hs
    refine ⟨P.mem, P.plants, P.seed, P.plantOf, fun k hk => ?_, P.joined, fun hn => ?_⟩
    · obtain ⟨a1, n, a2, a3, a4⟩ := P.nonce k hk
      obtain ⟨n', b1, b2, b3⟩ := fixed_some (hF.fixed _) a2
      exact ⟨a1, n', b1, b2.trans a3, fun L hL => b3 ▸ a4 L hL⟩
    · obtain ⟨ω, a1, W⟩ := P.waiting hn
      refine ⟨ω, a1, fun k hk => hF.idle _ (fun hm => ?_) _ (W.nonce k hk) fun _ => rfl, W.len, W.inj, fun t ht hr => ?_⟩
      · obtain ⟨e, he, e2⟩ := List.mem_map.1 hm
        obtain ⟨b1, b2, -⟩ := h.entry e he
        exact hn (by rw [← (P.nonce k hk).1, ← e2, b2]; exact b1)
      · obtain ⟨j, n, b1, b2, b3, b4⟩ := W.attempt t ht hr
        exact ⟨j, n, b1, b2, (hF.fixed _).trans b3, (hF.other j fun hm => hn (b2 ▸ h.owner j hm)).trans b4⟩

/-- The tie passes through a change of the table, and of the seeds, reads and keys alike on both sides, that drops no seed and
adds one of the corrupt party's hidden pair only at a name that was given or read. -/
theorem TieG.reseed (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) (T' : Table F M)
    (S : Party × Sid → Option (Seed F M)) (rs : List (Party × Sid)) (hk : List B32)
    (h1 : ∀ sd, (zs.seeds (c.party, sd)).isSome → (S (c.party, sd)).isSome)
    (h2 : ∀ sd, (S (c.party, sd)).isSome → sd ∈ names.map (·.2) ∨ sd ∈ read) :
    TieG c A piece Fpr keys G names read settled zx lx { zs with ro := T', seeds := S, readSeeds := rs, hiddenKeys := hk } st
      { ps with seeds := S, readSeeds := rs, hiddenKeys := hk } T' :=
  ⟨rfl, rfl, rfl, rfl, h.counts, h.fits, h.proto, h.pindex, h.index, h.named, h.entry, h.owner, h2, h.plants,
    fun sd rq hs => let P := h.planted sd rq hs
      ⟨P.mem, P.plants, h1 sd P.seed, P.plantOf, P.nonce, P.joined, P.waiting⟩, h.unplanted⟩

theorem TieG.read_mono (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {read' : List Sid}
    (hr : ∀ x ∈ read, x ∈ read') : TieG c A piece Fpr keys G names read' settled zx lx zs st ps T :=
  ⟨h.table, h.seeds, h.readSeeds, h.hiddenKeys, h.counts, h.fits, h.proto, h.pindex, h.index, h.named, h.entry, h.owner,
    fun sd hs => (h.held sd hs).imp_right (hr sd), h.plants, h.planted, h.unplanted⟩
end Tie

/-! ## Programs of the plain world -/
section Plain
variable {H : Bytes → Out} {E : Rho → Mat} {α β τ Z : Type} {V : Z → Type}

/-- The law of a program of the world with a fixed hash and a fixed ExpandA, which calls nothing. -/
def wlaw (p : (EW H E).Prog α) : PMF α := LowerBounds.Exact.law p
theorem wlaw_pure (a : α) : wlaw (pure a : (EW H E).Prog α) = PMF.pure a := LowerBounds.Exact.law_pure a
theorem wlaw_map (f : α → β) (p : (EW H E).Prog α) : wlaw (f <$> p) = (wlaw p).map f := LowerBounds.Exact.law_map f p
theorem wlaw_sample (q : PMF α) : wlaw (sample q : (EW H E).Prog α) = q := LowerBounds.Exact.law_sample q

theorem lawWith_via_plain (g : (y : (EW H E).Q ⊕ Z) → τ → PMF (Two (EW H E).R V y × τ)) (p : (EW H E).Prog α) (t : τ) :
    lawWith g (p.via fun y => call (R := Two (EW H E).R V) (Sum.inl y)) t = (wlaw p).map (·, t) := by
  induction p with
  | ret a => exact ((congrArg (PMF.map (·, t)) (wlaw_pure a)).trans (PMF.pure_map _ _)).symm
  | draw l k ih =>
    rw [show wlaw (Prog.draw l k) = l.bind fun b => wlaw (k b) from LowerBounds.Exact.law_draw l k, PMF.map_bind]
    exact congrArg l.bind (funext ih)
  | ask x k ih => exact Empty.elim x

theorem law_leaves {P : α → Prop} {p : (EW H E).Prog α} (hp : Leaves P p) : ∀ r ∈ (wlaw p).support, P r := by
  intro r hr
  rw [show wlaw p = _ from LowerBounds.Exact.law_eq p] at hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves hp _ x hx
end Plain

section Steps
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

theorem oracles_some {T : Table F M} {q : Call F M} {v : Call.Reply F M q} (h : T q = some v) :
    oracles H E (.inr q) T = PMF.pure (v, T) := by
  show wlaw (H := H) (E := E) (keeps (ν F M) (.inr q) T) = _
  simp only [keeps, h]; exact wlaw_pure _
theorem oracles_none {T : Table F M} {q : Call F M} (h : T q = none) :
    oracles H E (.inr q) T = (ν F M q).map fun v => (v, update T q (some v)) := by
  show wlaw (H := H) (E := E) (keeps (ν F M) (.inr q) T) = _
  simp only [keeps, h]; exact (wlaw_map _ _).trans (congrArg _ (wlaw_sample _))

/-- The simulator's table of oracles answers as the host of the engine's oracles does. -/
theorem lawWith_fromTable (T : Table F M) (q : Call F M) (st : Protocol.State M) :
    lawWith (idealParties H E c a s named) (fromTable (EW H E) T q) st = (oracles H E (.inr q) T).map (·, st) := by
  unfold fromTable
  cases hq : T q with
  | some v => rw [oracles_some H E hq, PMF.pure_map]; rfl
  | none =>
    rw [oracles_none H E hq]
    simp only [lawWith_map, lawWith_sample, PMF.map_comp]
    refine congrArg (fun f => PMF.map f (ν F M q)) (funext fun v => ?_)
    simp only [Function.comp, Prod.mk.injEq, true_and, and_true]
    funext q'
    by_cases e : q' = q
    · subst e; simp
    · simp [e]

variable {Fpr c a s named keys}

theorem tie_sign {z : RState F M} {lx zs st ps T} (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T)
    (x : Protocol.Ask M) (hx : IsStep x) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).sign x zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).sign x ps) T) := by
  obtain ⟨G, h⟩ := e
  have hp : ps.proto = setB (rename (lx.map (·.2)) zs.attempts st) ps.proto.batches := by rw [← h.proto]; rfl
  have hR := rename_holds (EW H E) c a s (truePiece c s named) _ _ st h.fits
  have hb := parties_batches (EW H E) c a s (truePiece c s named) x hx (rename (lx.map (·.2)) zs.attempts st) ps.proto.batches
  rw [← hp] at hb
  simp only [hookCompact, Hook.planted]
  rw [lawWith_map, lawWith_via_plain, hb]
  cases hy : toIdeal (fun j => zs.attempts[j]?) x with
  | none =>
    rw [hR.2 x hx hy, map_pure', wlaw_pure, PMF.pure_map, PMF.pure_map]
    exact Match.pure ⟨rfl, G, h.frame Framed.refl h.fits rfl⟩
  | some y =>
    obtain ⟨h1, h2⟩ := hR.1 x y hy
    rw [← h1, wlaw_map, wlaw_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine Match.same (wlaw (Protocol.parties (EW H E) c a s (truePiece c s named) (.inr y) st))
      (f := fun r => (((fromIdeal x y r.1).getD (refuse x), zs), r.2)) fun r hr => ?_
    exact ⟨rfl, G, h.frame (law_leaves (parties_framed _ _ _ _ _ h.fits hy) r hr) (law_leaves h2 r hr) rfl⟩

theorem TieG.retable {A : Mat} {piece : Party → ModPair} {G names read settled zx lx zs st ps T}
    (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) (T' : Table F M) :
    TieG c A piece Fpr keys G names read settled zx lx { zs with ro := T' } st ps T' :=
  ⟨rfl, h.seeds, h.readSeeds, h.hiddenKeys, h.counts, h.fits, h.proto, h.pindex, h.index, h.named, h.entry, h.owner, h.held,
    h.plants, fun sd rq hs => let P := h.planted sd rq hs
      ⟨P.mem, P.plants, P.seed, P.plantOf, P.nonce, P.joined, P.waiting⟩, h.unplanted⟩

/-- A call of the engine's oracles, from the simulator's table and from the host's. -/
theorem match_table (T : Table F M) (q : Call F M) (st : Protocol.State M) :
    Match (fun r r' => r = ((r'.1, r'.2), st)) (lawWith (idealParties H E c a s named) (fromTable (EW H E) T q) st)
      (lawWith (oracles H E) (call (R := Two (EW H E).R (Call.Reply F M)) (.inr q)) T) := by
  rw [lawWith_fromTable, lawWith_call]
  have := Match.same (Rel := fun r r' => r = ((r'.1, r'.2), st)) (oracles H E (.inr q) T) (f := (·, st)) (g := id)
    fun _ _ => rfl
  rwa [PMF.map_id] at this

theorem tie_ora {z : RState F M} {lx zs st ps T} (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T)
    (y : (EW H E).Q ⊕ Call F M) (hy : ∀ rq, y ≠ .inr (.sid rq)) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).ora y zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).ora y ps) T) := by
  obtain ⟨G, h⟩ := e
  rcases y with y | q
  · exact Empty.elim y
  obtain rfl := h.table
  refine match_seq (match_table H E zs.ro q st) fun r _ r' _ e => ?_
  subst e
  cases q with
  | sid rq => exact absurd rfl (hy rq)
  | _ => exact match_ret ⟨rfl, G, h.retable _⟩

theorem tie_src {z : RState F M} {lx zs st ps T} (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T)
    (p : Party) (o : Option Request) (sd : Sid) (hsd : sd ∈ z.names.map (·.2) ∨ sd ∈ z.read) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ (¬ hiddenKey c p → r'.1.1 = Fpr (keys p) sd) ∧
        TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).src p o sd zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).src p o sd ps) T) := by
  obtain ⟨G, h⟩ := e
  simp only [hookCompact, Hook.planted]
  by_cases hk : hiddenKey c p
  swap
  · rw [if_neg hk, if_neg hk]; exact match_ret ⟨rfl, fun _ => rfl, G, h⟩
  rw [if_pos hk, if_pos hk]
  obtain ⟨proto, S, rs, hid, pl, wt, ix⟩ := ps
  obtain ⟨ro, S', pl', cn, at', rs', hid'⟩ := zs
  obtain rfl : S = S' := h.seeds
  obtain rfl : rs = rs' := h.readSeeds
  obtain rfl : hid = hid' := h.hiddenKeys
  obtain rfl : T = ro := h.table
  have note : ∀ (S' : Party × Sid → Option (Seed F M)) (v : Seed F M),
      (∀ sd, (S (c.party, sd)).isSome → (S' (c.party, sd)).isSome) →
      (∀ sd, (S' (c.party, sd)).isSome → sd ∈ z.names.map (·.2) ∨ sd ∈ z.read) →
      Match (fun r r' => r.1.1 = r'.1.1 ∧ (¬ hiddenKey c p → r'.1.1 = Fpr (keys p) sd) ∧
          TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
        (lawWith (idealParties H E c a s named) (match o with
          | some rq => pure (v, if (p, sd) ∈ rs then (⟨T, S', pl', cn, at', rs, hid⟩ : SimState F M) else
              ⟨T, S', pl', cn, at', rs ++ [(p, sd)], hid ++ keysOf (pieceLackedBy rq.plan.roles p) v⟩)
          | none => pure (v, ⟨T, S', pl', cn, at', rs, hid⟩)) st)
        (lawWith (oracles H E) (match o with
          | some rq => pure (v, if (p, sd) ∈ rs then (⟨proto, S', rs, hid, pl, wt, ix⟩ : PState F M) else
              ⟨proto, S', rs ++ [(p, sd)], hid ++ keysOf (pieceLackedBy rq.plan.roles p) v, pl, wt, ix⟩)
          | none => pure (v, ⟨proto, S', rs, hid, pl, wt, ix⟩)) T) := by
    intro S' v h1 h2
    cases o with
    | none => exact match_ret ⟨rfl, fun n => absurd hk n, G, h.reseed T S' rs hid h1 h2⟩
    | some rq =>
      refine match_ret ⟨rfl, fun n => absurd hk n, G, ?_⟩
      dsimp only
      split_ifs
      · exact h.reseed T S' rs hid h1 h2
      · exact h.reseed T S' _ _ h1 h2
  unfold drawHidden
  dsimp only
  cases hv : S (p, sd) with
  | some v => exact note S v (fun _ x => x) h.held
  | none =>
    refine Match.draw (unif (Seed F M)) fun v _ => note (update S (p, sd) (some v)) v (fun s' x => ?_) fun s' x => ?_
    · by_cases e : (c.party, s') = (p, sd)
      · rw [e, update_self]; rfl
      · rw [update_of_ne e]; exact x
    · by_cases e : (c.party, s') = (p, sd)
      · cases e; exact hsd
      · rw [update_of_ne e] at x; exact h.held s' x

theorem tie_fetch {z : RState F M} {lx zs st ps T} (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T)
    (p : Party) {rq : Request} {sd : Sid} (hn : (rq, sd) ∈ z.names) (hr : ∀ o ∈ rq.plan.old, o.1 ∈ z.read) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ (¬ hiddenKey c p → r'.1.1 sd = Fpr (keys p) sd) ∧
        TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).fetch p rq sd zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).fetch p rq sd ps) T) := by
  have olds : ∀ (l : List (Sid × Fin cap)), (∀ o ∈ l, o.1 ∈ z.read) → ∀ (acc : List (Sid × Seed F M)) {zs st ps T},
      TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T →
      Match (fun r r' => r.1.1 = r'.1.1 ∧ TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
        (lawWith (idealParties H E c a s named) (l.foldlM (fun (acc : List (Sid × Seed F M) × SimState F M) x => do
          let (v, s) ← (Hook.planted (EW H E) c a Fpr keys named).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, zs)) st)
        (lawWith (oracles H E) (l.foldlM (fun (acc : List (Sid × Seed F M) × PState F M) x => do
          let (v, s) ← (hookCompact H E Fpr c a s named keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, ps)) T) := by
    intro l hl
    induction l with
    | nil => exact fun acc _ _ _ _ e => match_ret ⟨rfl, e⟩
    | cons x l ih =>
      intro acc zs st ps T e
      simp only [List.foldlM_cons, bind_assoc]
      refine match_seq (tie_src H E e p none x.1 (Or.inr (hl x (by simp)))) fun r _ r' _ ⟨e1, _, e2⟩ => ?_
      obtain ⟨⟨v, s₁⟩, t₁⟩ := r
      obtain ⟨⟨v', s₁'⟩, t₁'⟩ := r'
      obtain rfl : v = v' := e1
      exact ih (fun o ho => hl o (by simp [ho])) _ e2
  unfold Hook.fetch
  refine match_seq (tie_src H E e p (some rq) sd (Or.inl (List.mem_map.2 ⟨_, hn, rfl⟩))) fun r _ r' _ ⟨e1, e2, e3⟩ => ?_
  obtain ⟨⟨v, s₁⟩, t₁⟩ := r
  obtain ⟨⟨v', s₁'⟩, t₁'⟩ := r'
  obtain rfl : v = v' := e1
  refine match_seq (olds _ hr [] e3) fun r _ r' _ ⟨e4, e5⟩ => ?_
  obtain ⟨⟨l, s₂⟩, t₂⟩ := r
  obtain ⟨⟨l', s₂'⟩, t₂'⟩ := r'
  obtain rfl : l = l' := e4
  refine match_ret ⟨rfl, fun hk => ?_, e5⟩
  simp only [if_true]
  exact e2 hk

theorem tie_seeds {z : RState F M} {lx zs st ps T} (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T)
    (rq : Request) (sd : Sid) (hn : (rq, sd) ∈ z.names) (hr : ∀ o ∈ rq.plan.old, o.1 ∈ z.read) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ KnownAt c Fpr keys rq sd r'.1.1 ∧
        TieA c a.2 (truePiece c s named) Fpr keys z lx r.1.2 r.2 r'.1.2 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).seeds rq sd zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).seeds rq sd ps) T) := by
  unfold Hook.seeds
  refine match_seq (tie_fetch H E e _ hn hr) fun r _ r' _ ⟨e1, k0, e2⟩ => ?_
  obtain ⟨⟨v0, s₁⟩, t₁⟩ := r
  obtain ⟨⟨v0', s₁'⟩, t₁'⟩ := r'
  obtain rfl : v0 = v0' := e1
  refine match_seq (tie_fetch H E e2 _ hn hr) fun r _ r' _ ⟨e1, k1, e3⟩ => ?_
  obtain ⟨⟨v1, s₂⟩, t₂⟩ := r
  obtain ⟨⟨v1', s₂'⟩, t₂'⟩ := r'
  obtain rfl : v1 = v1' := e1
  refine match_seq (tie_fetch H E e3 _ hn hr) fun r _ r' _ ⟨e1, k2, e4⟩ => ?_
  obtain ⟨⟨v2, s₃⟩, t₃⟩ := r
  obtain ⟨⟨v2', s₃'⟩, t₃'⟩ := r'
  obtain rfl : v2 = v2' := e1
  refine match_ret ⟨rfl, fun K hK => ?_, e4⟩
  fin_cases K
  · exact k0 hK
  · exact k1 hK
  · exact k2 hK
end Steps
end Nunatak.Engine.SimHop
