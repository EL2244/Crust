import Nunatak.Engine.Proof.Slips.KeyTie
/-! # The engine's states over the two hooks, and the read of a request's seeds

Over the hook with random seeds and the hook with labels, the engine's states agree in all that a party reads, in the
names and the dealer's answers, and in the slips of each kind but key. The keys that the first notes for the forger are noted by the host that keeps the keys, and a key slip of the first means that a key is met
there (`Notes`). Each operation on the engine's state keeps this relation. -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The engine's states over the two hooks agree in all but the forger's keys and the key slips, the forger's keys of the first are
noted in `l`, and a key slip of the first means that a key is met in `l`. -/
structure Notes (z z' : RState F M) (l : LSt F M) : Prop where
  runs : z.runs = z'.runs
  kept : z.kept = z'.kept
  dropped : z.dropped = z'.dropped
  index : z.index = z'.index
  settled : z.settled = z'.settled
  dealt : z.dealt = z'.dealt
  names : z.names = z'.names
  read : z.read = z'.read
  slips : z'.slips = z.slips.filter (· ≠ .key)
  fk : ∀ k ∈ z.forgerKeys, k ∈ l.fk
  met : SlipKind.key ∈ z.slips → Met l.fk l.hid

namespace Notes
variable {z z' : RState F M} {l l' : LSt F M} (N : Notes z z' l)
include N
theorem grew {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey} (g : Grew c Fpr keys l l') :
    Notes z z' l' :=
  { N with
    fk := fun k h => g.fk k (N.fk k h)
    met := fun h => by obtain ⟨x, e⟩ := g.hid; rw [e]; exact (N.met h).mono g.fk x }
theorem slip {k : SlipKind} (hk : k ≠ .key) {b b' : Prop} (e : b ↔ b') : Notes (z.slip k b) (z'.slip k b') l := by
  unfold RState.slip
  by_cases hb : b
  · rw [if_pos hb, if_pos (e.1 hb)]
    refine { N with slips := ?_, met := fun h => ?_ }
    · simp [N.slips, List.filter_append, hk]
    · exact N.met ((List.mem_append.1 h).resolve_right fun h => hk (List.mem_singleton.1 h).symm)
  · rw [if_neg hb, if_neg fun h => hb (e.2 h)]; exact N
theorem keyCheck {hid : List B32} (h : hid.Subperm l.hid) : Notes (z.keyCheck hid) (z'.keyCheck []) l := by
  have e : z'.keyCheck [] = z' := if_neg (by simp)
  rw [e]
  unfold RState.keyCheck RState.slip
  split_ifs with hb
  swap
  · exact N
  refine { N with slips := by simp [N.slips, List.filter_append], met := fun _ => ?_ }
  rcases hb with ⟨k, h1, h2⟩ | hb
  · exact Or.inl ⟨k, N.fk k h1, h.subset h2⟩
  · obtain ⟨x, hp, hs⟩ := h
    exact Or.inr fun n => hb (hp.nodup_iff.1 (n.sublist hs))
theorem reads (plan : Plan) : Notes (z.reads plan) (z'.reads plan) l := { N with read := congrArg (· ++ _) N.read }
theorem named (rq : Request) (sd : Sid) : Notes (z.named rq sd) (z'.named rq sd) l := by
  unfold RState.named
  have N' : Notes (if rq.plan.Ok then z.reads rq.plan else z) (if rq.plan.Ok then z'.reads rq.plan else z') l := by
    split_ifs
    exacts [N.reads _, N]
  have N'' := N'.slip (k := .clash) (by decide) (b := (if rq.plan.Ok then z.reads rq.plan else z).clash rq sd)
    (b' := (if rq.plan.Ok then z'.reads rq.plan else z').clash rq sd) (by unfold RState.clash; rw [N'.names, N'.read])
  exact { N'' with names := congrArg (· ++ _) N'.names }
theorem fresh (n : B32) : Notes (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) (z'.slip .fresh (∃ r ∈ z'.runs, r.own = n)) l :=
  N.slip (by decide) (by rw [N.runs])
theorem part (a h : Prop) (f : Request × Sid × (PartOne F M × B32) × (PartTwo F M × B32) → Prop) :
    Notes (z.slip .part (a ∧ ¬ (h → ∃ d ∈ z.dealt, f d))) (z'.slip .part (a ∧ ¬ (h → ∃ d ∈ z'.dealt, f d))) l :=
  N.slip (by decide) (by rw [N.dealt])
theorem note (ks ks' : List B32) (h : ∀ k ∈ ks, k ∈ l.fk) :
    Notes { z with forgerKeys := z.forgerKeys ++ ks } { z' with forgerKeys := z'.forgerKeys ++ ks' } l :=
  { N with fk := fun k hk => (List.mem_append.1 hk).elim (N.fk k) (h k) }
theorem known (c : Corruption) (rq : Request) (sd : Sid) (seed seed' : Piece → Sid → Seed F M)
    (h : ∀ K, ¬ hiddenKey c (rq.plan.roles (lacking K)) → ∀ k ∈ keysOf K (seed K sd), k ∈ l.fk) :
    Notes (z.known c rq sd seed) (z'.known c rq sd seed') l := by
  have h' : ∀ K, ∀ k ∈ (if hiddenKey c (rq.plan.roles (lacking K)) then [] else keysOf K (seed K sd)), k ∈ l.fk := fun K k hk => by
    split_ifs at hk with e
    · simp at hk
    · exact h K e k hk
  refine { N with fk := fun k hk => ?_ }
  simp only [RState.known, List.mem_append] at hk
  rcases hk with ((hk | hk) | hk) | hk
  exacts [N.fk k hk, h' 0 k hk, h' 1 k hk, h' 2 k hk]
theorem gOf (p : Party) (plan : Plan) : z.gOf p plan = z'.gOf p plan := by
  funext j; unfold RState.gOf; rw [N.kept]
theorem takes (p : Party) (plan : Plan) : z.takes p plan ↔ z'.takes p plan := by
  unfold RState.takes; rw [N.kept, N.dropped]
theorem ready (c : Corruption) (rq : Request) (sd : Sid) : z.ready c rq sd ↔ z'.ready c rq sd := by
  unfold RState.ready; rw [N.runs, N.settled]
theorem add {r r' : Run F M} (e : r = r') : Notes { z with runs := z.runs ++ [r] } { z' with runs := z'.runs ++ [r'] } l :=
  { N with runs := by rw [N.runs, e] }
theorem setRun (i : ℕ) (r : Run F M) : Notes (z.setRun i r) (z'.setRun i r) l :=
  { N with runs := congrArg (List.set · i r) N.runs }
theorem drop (p : Party) (plan : Plan) : Notes (z.drop p plan) (z'.drop p plan) l :=
  { N with dropped := congrArg (· ++ _) N.dropped }
theorem failRun (i : ℕ) (r : Run F M) : Notes (z.failRun i r) (z'.failRun i r) l := by
  unfold RState.failRun; split_ifs
  exacts [N.setRun _ _, (N.setRun _ _).drop _ _]
theorem keep (r : Run F M) (I : Inputs F M) (pD pC : Party) : Notes (z.keep r I) (z'.keep r (labIn I pD pC)) l :=
  { N with kept := congrArg (· ++ _) N.kept }
theorem join (rq : Request) (sd : Sid) (idx : List ℕ) : Notes (z.join rq sd idx) (z'.join rq sd idx) l :=
  { N with index := congrArg (· ++ _) N.index, settled := congrArg (· ++ _) N.settled }
theorem deal (d : List (Request × Sid × (PartOne F M × B32) × (PartTwo F M × B32))) :
    Notes { z with dealt := z.dealt ++ d } { z' with dealt := z'.dealt ++ d } l := { N with dealt := congrArg (· ++ d) N.dealt }
end Notes

/-- The seeds of each piece for a request, with each key replaced by the label of the party that lacks the piece. -/
def labAll (rq : Request) (seed : Piece → Sid → Seed F M) : Piece → Sid → Seed F M :=
  fun K s => lab (rq.plan.roles (lacking K)) (seed K s)
/-- The seed at a request's own name of the key that a party lacks, with the group of keys that the request uses of it. -/
def seedLacked (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (p : Party) : Seed F M × Bool :=
  (seed (pieceLackedBy rq.plan.roles p) sd, grpOf p rq)
theorem grpOf_roles (rq : Request) (K : Piece) : grpOf (rq.plan.roles (lacking K)) rq = decide (K = 2) := by
  simp [grpOf, pieceLackedBy]
theorem seedLacked_roles (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (K : Piece) :
    seedLacked rq sd seed (rq.plan.roles (lacking K)) = (seed K sd, decide (K = 2)) := by
  simp [seedLacked, grpOf, pieceLackedBy]
theorem seedLacked_dealer (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (i : Signer) :
    seedLacked rq sd seed (rq.plan.roles (lacking (pieceOf i))) = (seed (pieceOf i) sd, false) := by
  rw [seedLacked_roles]; fin_cases i <;> rfl
theorem Notes.falseDealerAt {z z' : RState F M} {l : LSt F M} (N : Notes z z' l) (c : Corruption) (A : Mat)
    (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (r : Run F M) (P : Part F M) :
    falseDealerAt c A z seed rq sd r P ↔ falseDealerAt c A z' (labAll rq seed) rq sd r P := by
  have e : ∀ (r : Run F M) P st, (Run.inputs F M A r rq sd (labAll rq seed)).dealerTables P st =
      (Run.inputs F M A r rq sd seed).dealerTables P st := fun r P st => dealerTables_lab (Run.inputs F M A r rq sd seed) _ _ P st
  simp only [Engine.falseDealerAt, e, N.runs]
theorem falseSignerAt_lab (c : Corruption) (A : Mat) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (r : Run F M) :
    falseSignerAt c A seed rq sd r ↔ falseSignerAt c A (labAll rq seed) rq sd r := by
  have e : (Run.inputs F M A r rq sd (labAll rq seed)).secondTables r.st = (Run.inputs F M A r rq sd seed).secondTables r.st :=
    secondTables_lab (Run.inputs F M A r rq sd seed) _ _ r.st
  have e' : localAtDealer A rq sd (labAll rq seed 0) (labAll rq seed 1) = localAtDealer A rq sd (seed 0) (seed 1) :=
    localAtDealer_lab A rq sd (seed 0) (seed 1) _ _
  simp only [falseSignerAt, e, e']
  rfl
theorem Notes.records [EarlyRule] {z z' : RState F M} {l : LSt F M} (N : Notes z z' l) (c : Corruption) (a : Rho × Mat)
    (piece : Party → ModPair) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (st : Protocol.State M) :
    records c a piece (labAll rq seed) rq sd z' st = records c a piece seed rq sd z st := by
  have e1 := N.runs
  have e2 := N.index
  clear N
  obtain ⟨runs, _, _, index, _, _, _, _, _, _⟩ := z
  obtain ⟨runs', _, _, index', _, _, _, _, _, _⟩ := z'
  cases e1; cases e2
  rfl

variable [EarlyRule] {H : Bytes → Out} {E : Rho → Mat} {c : Corruption} {Fpr : PairKey → Sid → Seed F M}
  {a : Rho × Mat} {sk : Pair} {piece : Party → ModPair} {keys : Party → PairKey}
  {st : RandState F M} {T : Tab (Call.Reply F M)} {s : Protocol.State M × Sid} {l : LSt F M}
/-- The seeds of one key for a request. -/
theorem tied_fetch (t : Tie st T s l) (p : Party) (rq : Request) (sd : Sid) :
    Tied H E c Fpr keys (fun r r' => r'.1.1 = (fun s' => lab p (r.1.1 s')) ∧ r'.1.2.2 = sd ∧
        Tie r.1.2 r.2 r'.1.2 r'.2 ∧ Grew c Fpr keys l r'.2 ∧ Has c Fpr keys r'.2 (p, sd) (r.1.1 sd, grpOf p rq))
      ((randomHook H E c Fpr a sk piece keys).fetch p rq sd st) T ((labelled H E c a sk piece false).fetch p rq sd s) l := by
  have fold : ∀ (xs : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) {st T s l}, Tie st T s l →
      Tied H E c Fpr keys (fun r r' => r'.1.1 = r.1.1.map (fun y => (y.1, lab p y.2)) ∧ r'.1.2.2 = s.2 ∧
          Tie r.1.2 r.2 r'.1.2 r'.2 ∧ Grew c Fpr keys l r'.2)
        (xs.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) (x : Sid × Fin cap) => do
          let (v, s) ← (randomHook H E c Fpr a sk piece keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, st)) T
        (xs.foldlM (fun (acc : List (Sid × Seed F M) × Protocol.State M × Sid) (x : Sid × Fin cap) => do
          let (v, s) ← (labelled H E c a sk piece false).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc.map fun y => (y.1, lab p y.2), s)) l := by
    intro xs
    induction xs with
    | nil => intro acc st T s l t; exact Tied.pure ⟨rfl, rfl, t, Grew.refl l⟩
    | cons x xs ih =>
      intro acc st T s l t
      simp only [List.foldlM_cons, bind_assoc, pure_bind]
      refine (tied_src t p none x.1).bind ?_
      rintro ⟨v, st'⟩ T' ⟨_, s'⟩ l' ⟨rfl, e, t', g, -⟩
      have := ih (acc ++ [(x.1, v)]) t'
      rw [List.map_append] at this
      exact this.mono fun _ _ _ _ h => ⟨h.1, h.2.1.trans e, h.2.2.1, g.trans h.2.2.2⟩
  unfold Hook.fetch
  refine (tied_src t p (some rq) sd).bind ?_
  rintro ⟨v, st'⟩ T' ⟨_, s'⟩ l' ⟨rfl, e, t', g, hv⟩
  refine (fold rq.plan.old [] t').bind ?_
  rintro ⟨olds, st''⟩ T'' ⟨_, s''⟩ l'' ⟨rfl, e', t'', g'⟩
  refine Tied.pure ⟨funext fun s' => ?_, e'.trans e, t'', g.trans g', ?_⟩
  · dsimp only
    split_ifs
    · rfl
    · rw [List.find?_map]
      simp only [Function.comp_def]
      generalize List.find? _ olds = o
      cases o <;> rfl
  · dsimp only
    rw [if_pos rfl]
    exact (hv rq rfl).grew g'
/-- The seeds of each piece for a request, with the engine's notes. -/
theorem tied_seedsZ {z z' : RState F M} (N : Notes z z' l) (t : Tie st T s l) (rq : Request) (sd : Sid) :
    Tied H E c Fpr keys (fun r r' => r'.1.1 = labAll rq r.1.1 ∧ r'.1.2.2.2 = sd ∧ Notes r.1.2.1 r'.1.2.1 r'.2 ∧
        Tie r.1.2.2 r.2 r'.1.2.2 r'.2 ∧ ∀ q, Has c Fpr keys r'.2 (q, sd) (seedLacked rq sd r.1.1 q))
      ((randomHook H E c Fpr a sk piece keys).seedsZ c rq sd z st) T
      ((labelled H E c a sk piece false).seedsZ c rq sd z' s) l := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc, pure_bind]
  refine (tied_fetch t _ rq sd).bind ?_
  rintro ⟨s0, st0⟩ T0 ⟨_, u0⟩ l0 ⟨rfl, -, t0, g0, h0⟩
  refine (tied_fetch t0 _ rq sd).bind ?_
  rintro ⟨s1, st1⟩ T1 ⟨_, u1⟩ l1 ⟨rfl, -, t1, g1, h1⟩
  refine (tied_fetch t1 _ rq sd).bind ?_
  rintro ⟨s2, st2⟩ T2 ⟨_, u2⟩ l2 ⟨rfl, e, t2, g2, h2⟩
  have has : ∀ K, Has c Fpr keys l2 (rq.plan.roles (lacking K), sd)
      (![s0, s1, s2] K sd, grpOf (rq.plan.roles (lacking K)) rq) := fun K => by
    fin_cases K
    exacts [h0.grew (g1.trans g2), h1.grew g2, h2]
  refine Tied.pure ⟨funext fun K => by fin_cases K <;> rfl, e, ?_, t2, fun q => ?_⟩
  · refine ((N.grew (g0.trans (g1.trans g2))).known c rq sd _ _ fun K hK k hk => ?_).keyCheck t2.hid
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((keysOf_subperm _ _).subset hk)
    have := has K j ((mem_grpSlots.1 hj).trans (grpOf_roles rq K).symm)
    unfold LSt.keyAt at this
    rw [if_neg hK] at this
    split_ifs at this with hm
    exact Option.some.inj this ▸ hm
  · have := has (pieceLackedBy rq.plan.roles q)
    rwa [show rq.plan.roles (lacking (pieceLackedBy rq.plan.roles q)) = q by simp [pieceLackedBy]] at this
end Nunatak.Engine.Slips
