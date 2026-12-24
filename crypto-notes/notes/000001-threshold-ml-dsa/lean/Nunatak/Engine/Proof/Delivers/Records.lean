import Nunatak.Engine.Proof.Delivers.Setup
/-! # The records of an honest batch

With the honest dealer's parts and all halves true, each signer's roundings and masked high bits are the true ones, and the
records with which the batch joins signing are those of the ideal preprocessing on the seeds' values. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac}

theorem toCap_val {j : ℕ} (h : j < cap) : (toCap j).val = j := Nat.mod_eq_of_lt h
theorem toCap_fin (k : Fin cap) : toCap k.val = k := Fin.ext (toCap_val k.isLt)
theorem oldAt_fresh {p : Plan} {j : ℕ} (h : j < p.fresh) : p.oldAt j = none := if_pos h

theorem dealerWith_congr (δ : (side : Side) → Halves side) (A : Mat) (rq : Request) (s : Sid) {sA sB sA' sB' : Sid → Seed F M}
    (keyA keyB : ModPair) (hA : sA s = sA' s) (hB : sB s = sB' s)
    (hc : dealerCoord A rq s sA sB = dealerCoord A rq s sA' sB') (hd : dealtHalves A rq s sA sB = dealtHalves A rq s sA' sB')
    (t1 : signingTags A rq s sA sB 0 keyA = signingTags A rq s sA' sB' 0 keyA)
    (t2 : signingTags A rq s sB sA 1 keyB = signingTags A rq s sB' sA' 1 keyB) :
    dealerWith δ A rq s sA sB keyA keyB = dealerWith δ A rq s sA' sB' keyA keyB := by
  unfold dealerWith
  rw [hA, hB, hc, hd, t1, t2]

theorem macKeys_self {α : Type} (r : Role) (k : Signer → α) : macKeys r k k = k := by funext i; simp [macKeys]
theorem not_at (p : Party) (roles : Roles) (r : Role) : (⟨p, false⟩ : Corruption).At roles r ↔ False :=
  ⟨fun h => Bool.noConfusion h.1, False.elim⟩
theorem state_ext {s s' : Protocol.State M} (h1 : s.batches = s'.batches) (h2 : s.nonces = s'.nonces)
    (h3 : s.attempts = s'.attempts) (h4 : s.log = s'.log) : s = s' := by
  cases s; cases s'; simp_all
/-- The records of a batch with two honest signers, from their runs, parts and tags. -/
theorem records_of (c : Corruption) (a : Rho × Mat) (piece : Party → ModPair) (seed : Piece → Sid → Seed F M) (rq : Request)
    (sd : Sid) (z : RState F M) (st : Protocol.State M) (R : Signer → Run F M) (P : Signer → Part F M)
    (T : Signer → (Fin 256 → Tag) × (Fin cap → AttemptTags M))
    (hrun : ∀ i, (z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)) = some (R i))
    (hh : ∀ i, ¬ c.At rq.plan.roles (roleOf i)) (hd : (R 0).done = true) (hp : ∀ i, (R i).st.part = some (P i))
    (ht : ∀ i, Part.tags F M (P i) = some (T i)) :
    records c a piece seed rq sd z st =
      (⟨st.batches ++ [⟨rq.plan.roles, fun i => (seed (verifierPiece i) sd).batchKey, fun i => (T i).1⟩],
        st.nonces ++ (List.range rq.plan.fresh).map fun k => ⟨rq.plan.roles, fun K => (seed K sd).nonce (toCap k),
          (Run.inputs F M a.2 (R 0) rq sd seed).gFresh (R 0).st (toCap k), fun _ => none, fun _ => false⟩,
        st.attempts ++ (List.range rq.plan.attempts.length).map fun t =>
          ⟨⟨rq.plan.roles, fun i => (seed (verifierPiece i) sd).batchKey, fun i => (T i).1⟩,
            if rq.plan.placeOf t < rq.plan.fresh then st.nonces.length + rq.plan.placeOf t
            else ((rq.plan.oldAt (rq.plan.placeOf t)).bind fun x => z.indexOf (x.1, x.2.val)).getD 0,
            fun K => (seed K sd).attempt (toCap t), fun i => (seed (pieceOf i) sd).eta (toCap t),
            (Run.inputs F M a.2 (R 0) rq sd seed).w1Hat (R 0).st (toCap t),
            fun i => (seed (verifierPiece i) sd).attemptKey (toCap t), fun i => (T i).2 (toCap t),
            fun _ => none, fun _ => none, none, none, none, none, none, false⟩, st.log⟩,
        (List.range rq.plan.fresh).map (st.nonces.length + ·)) := by
  have hpart (i : Signer) : ((z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)).bind
      (·.st.part)).bind (Part.tags F M) = some (T i) := by
    rw [hrun, Option.bind_some, hp, Option.bind_some, ht]
  unfold records
  simp only [hpart]
  simp only [hrun, hh, not_false_eq_true, true_and, Option.filter, hd, decide_true, if_true, Option.orElse_some]

namespace Ctx
variable (G : Ctx F M) (o : (x : Call F M) → Call.Reply F M x)
/-- The dealer that adds `δ`, on the engine's seeds. -/
def deal (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) : Deal F M :=
  ⟨δ, G.a.2, rq, sd, G.seeds rq sd 0, G.seeds rq sd 1, keyPieceAt G.piece rq.plan.roles 0, keyPieceAt G.piece rq.plan.roles 1⟩
/-- The exchange on its parts. -/
def exOf (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) (g : Signer → ℕ → Vec 5 (ZMod 8)) : Ex F M :=
  (G.deal δ rq sd).ex o (G.seeds rq sd 2) g
theorem exOf_seed (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) (g : Signer → ℕ → Vec 5 (ZMod 8)) :
    (G.exOf o δ rq sd g).seed = G.seeds rq sd := three_eta (G.seeds rq sd)
/-- The seeds by the PRF. -/
abbrev prf (rq : Request) : Piece → Sid → Seed F M := seedOf F M G.Fpr G.key rq.plan.roles
theorem seeds_here (rq : Request) (sd : Sid) (K : Piece) : G.seeds rq sd K sd = G.prf rq K sd := fetched_here _ _ _
theorem seeds_piece (rq : Request) (sd : Sid) (K : Piece) (j : ℕ) :
    noncePiece (G.seeds rq sd K) sd rq.plan j = noncePiece (G.prf rq K) sd rq.plan j := noncePiece_fetched _ _ _ _
theorem coord_seeds (rq : Request) (sd : Sid) :
    dealerCoord G.a.2 rq sd (G.seeds rq sd 0) (G.seeds rq sd 1) = dealerCoord G.a.2 rq sd (G.prf rq 0) (G.prf rq 1) := by
  funext side k i
  cases side <;> simp only [dealerCoord, seeds_here, seeds_piece]
theorem dealt_seeds (rq : Request) (sd : Sid) :
    dealtHalves G.a.2 rq sd (G.seeds rq sd 0) (G.seeds rq sd 1) = dealtHalves G.a.2 rq sd (G.prf rq 0) (G.prf rq 1) := by
  unfold dealtHalves; rw [coord_seeds]
theorem tags_seeds (rq : Request) (sd : Sid) (K K' L : Piece) (key : ModPair) :
    signingTags G.a.2 rq sd (G.seeds rq sd K) (G.seeds rq sd K') L key = signingTags G.a.2 rq sd (G.prf rq K) (G.prf rq K') L key := by
  simp only [signingTags, seeds_here, seeds_piece]
theorem adding_eq (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) :
    dealerAdding δ G.a.2 G.piece G.Fpr G.key rq sd = (G.deal δ rq sd).prog := by
  exact (dealerWith_congr δ _ rq sd _ _ (G.seeds_here rq sd 0) (G.seeds_here rq sd 1) (G.coord_seeds rq sd)
    (G.dealt_seeds rq sd) (G.tags_seeds rq sd 0 1 0 _) (G.tags_seeds rq sd 1 0 1 _)).symm

variable {G}
theorem msg_one (K : Known) (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) (g : Signer → ℕ → Vec 5 (ZMod 8)) :
    (G.exOf o δ rq sd g).P 0 = G.plainOne rq sd ((G.deal δ rq sd).msg o).1.1 :=
  congrArg Sum.inl (K.restrict.2.2.1 F M rq _ _).symm
theorem msg_two (K : Known) (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) (g : Signer → ℕ → Vec 5 (ZMod 8)) :
    (G.exOf o δ rq sd g).P 1 = G.plainTwo rq sd ((G.deal δ rq sd).msg o).2.1 :=
  congrArg Sum.inr (K.restrict.2.2.2.1 F M rq _ _).symm
theorem msg_restrict (K : Known) (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) :
    ((((G.deal δ rq sd).msg o).1.1.restrict rq, ((G.deal δ rq sd).msg o).1.2),
      (((G.deal δ rq sd).msg o).2.1.restrict rq, ((G.deal δ rq sd).msg o).2.2)) = (G.deal δ rq sd).msg o :=
  Prod.ext (Prod.ext (K.restrict.1 F M rq _ 0).2.2 rfl) (Prod.ext (K.restrict.2.1 F M rq _ 0).2.2 rfl)
theorem good_one (K : Known) (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) :
    G.GoodOne o rq sd ((G.deal δ rq sd).msg o) := by
  refine ⟨?_, ?_⟩
  · rw [show ((G.deal δ rq sd).msg o).1.1.restrict rq = ((G.deal δ rq sd).msg o).1.1 from
      congrArg (·.1.1) (msg_restrict o K δ rq sd)]
    rfl
  · rw [← msg_one o K δ rq sd 0, exOf, Deal.tags_one o _ _ K]; rfl
theorem good_two (K : Known) (δ : (side : Side) → Halves side) (rq : Request) (sd : Sid) :
    G.GoodTwo o rq sd ((G.deal δ rq sd).msg o) := by
  refine ⟨?_, ?_⟩
  · rw [show ((G.deal δ rq sd).msg o).2.1.restrict rq = ((G.deal δ rq sd).msg o).2.1 from
      congrArg (·.2.1) (msg_restrict o K δ rq sd)]
    rfl
  · rw [← msg_two o K δ rq sd 0, exOf, Deal.tags_two o _ _ K]; rfl
/-- Both signers take the parts of a dealer that adds a difference on the plan, with equal digests. -/
theorem parted_deal (K : Known) {δ : (side : Side) → Halves side} {rq : Request} (hδ : OnPlan rq.plan δ) (sd : Sid)
    (g : Signer → ℕ → Vec 5 (ZMod 8)) :
    parted o (G.exOf o δ rq sd g) ![G.GoodOne o rq sd ((G.deal δ rq sd).msg o), G.GoodTwo o rq sd ((G.deal δ rq sd).msg o)] =
      (G.exOf o δ rq sd g).runs o (some ((G.deal δ rq sd).fs o).2.1) 0 := by
  funext j
  unfold parted Ex.runs
  rw [decide_eq_false (show ¬ (j = 0 ∧ 0 = (G.exOf o δ rq sd g).T + 11) by omega)]
  rcases signer_cases j with rfl | rfl
  · rw [if_pos (by exact good_one o K δ rq sd), exOf, Deal.digests_one]
  · rw [if_pos (by exact good_two o K δ rq sd), exOf, Deal.digests_two o _ _ K hδ]

/-- The roundings that the signers kept of the plan's old nonces are true. -/
def TrueOld (G : Ctx F M) (rq : Request) (sd : Sid) (g : Signer → ℕ → Vec 5 (ZMod 8)) : Prop :=
  (∀ i j, rq.plan.fresh ≤ j → j < rq.plan.nonces → g i j = gOf fun K => noncePiece (G.prf rq K) sd rq.plan j) ∧
  ∀ j, rq.plan.fresh ≤ j → g 0 j = g 1 j
theorem trueOld_of_stock {z : RState F M} {st : Protocol.State M} {rq : Request} (sd : Sid)
    (h : ∀ x ∈ rq.plan.old, InStock G.Fpr G.key z st rq.plan.roles x) : TrueOld G rq sd (keptOf z rq.plan) := by
  have key (i : Signer) (j : ℕ) (x : Sid × Fin cap) (hx : rq.plan.oldAt j = some x) :
      keptOf z rq.plan i j = gOf fun K => noncePiece (G.prf rq K) sd rq.plan j := by
    obtain ⟨h1, -, h3⟩ := (h x (oldAt_mem hx)).1 i
    simp only [keptOf, RState.gOf, noncePiece, hx]
    cases e : z.kept.find? fun k => k.1 = rq.plan.roles (roleOf i) ∧ k.2.1 = x.1 ∧ k.2.2.1 = x.2.val with
    | none => exact absurd (List.find?_eq_none.1 e _ h1) (by simp)
    | some y =>
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      exact h3 y (List.mem_of_find?_eq_some e) this.1 this.2.1 this.2.2
  refine ⟨fun i j h1 h2 => ?_, fun j _ => ?_⟩
  · have hj : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at h2; omega
    exact key i j _ ((if_neg (by omega)).trans (List.getElem?_eq_getElem hj))
  · cases e : rq.plan.oldAt j with
    | none => simp only [keptOf, RState.gOf, e]
    | some x => rw [key 0 j x e, key 1 j x e]
theorem takes_of_stock {z : RState F M} {st : Protocol.State M} {plan : Plan} (ok : plan.Ok)
    (h : ∀ x ∈ plan.old, InStock G.Fpr G.key z st plan.roles x) (i : Signer) : z.takes (plan.roles (roleOf i)) plan :=
  ⟨ok, fun x hx => ⟨⟨_, ((h x hx).1 i).1⟩, ((h x hx).1 i).2.1⟩⟩

section Honest
variable {rq : Request} {sd : Sid} {g : Signer → ℕ → Vec 5 (ZMod 8)}
theorem honest_ex (K : Known) (ok : rq.plan.Ok) (old : TrueOld G rq sd g) : (G.exOf o 0 rq sd g).Honest o :=
  Deal.honest o _ _ K (Deal.onPlan_zero _) ok old.2 (Deal.passes_zero o K rfl ok)
/-- A signer with all halves true computes the true roundings and masked high bits. -/
theorem rounds_at (K : Known) (ok : rq.plan.Ok) (old : TrueOld G rq sd g) (i : Signer) {st : RunState F M}
    (h1 : Inputs.halvesOf st true = (G.exOf o 0 rq sd g).hs (G.exOf o 0 rq sd g).T i)
    (h2 : Inputs.halvesOf st false = (G.exOf o 0 rq sd g).hs (G.exOf o 0 rq sd g).T (1 - i)) :
    (∀ k : Fin cap, k.val < rq.plan.fresh →
      ((G.exOf o 0 rq sd g).I i).gFresh st k = gOf fun K => (G.prf rq K sd).nonce k) ∧
    ∀ a : Fin cap, a.val < rq.plan.attempts.length → ((G.exOf o 0 rq sd g).I i).w1Hat st a =
      highBitsOf G.a.2 (fun K => noncePiece (G.prf rq K) sd rq.plan (rq.plan.placeOf a)) (fun K => (G.prf rq K sd).attempt a) +
        (G.prf rq 0 sd).eta a + (G.prf rq 1 sd).eta a := by
  have e3 : ![G.seeds rq sd 0, G.seeds rq sd 1, ((G.exOf o 0 rq sd g).I i).seedC] = G.seeds rq sd := three_eta _
  have hold (j : Signer) : Facts.HoldsOn ((G.deal 0 rq sd).own j) (((G.exOf o 0 rq sd g).I i).secondTables st j) := by
    rw [Ex.second_full K.causal old.2 i j h1 h2, ← Deal.u_eq o (G.seeds rq sd 2) g K (Deal.onPlan_zero _) j]
    exact Ex.holds_own K j
  have := K.rounds F M ((G.exOf o 0 rq sd g).I i) st (G.seeds rq sd 0) (G.seeds rq sd 1) (G.deal 0 rq sd).h ok
    (by rcases signer_cases i with rfl | rfl <;> rfl)
    (fun j a b => by rw [e3]; exact (old.1 i j a b).trans (congrArg gOf (funext fun K => (G.seeds_piece rq sd K j).symm)))
    (Deal.holds_zero (d := G.deal 0 rq sd) K rfl) (hold 0) (hold 1)
  rw [e3] at this
  simp only [← seeds_here, ← seeds_piece]
  exact this

/-- The records of a batch whose first signer is delivered with all halves true. -/
theorem records_eq (K : Known) (ok : rq.plan.Ok) (old : TrueOld G rq sd g) {pre : List (Run F M)}
    (fit : Fit G (G.exOf o 0 rq sd g) pre) {z z₀ : RState F M} {s : Signer → RunState F M} {done : Bool}
    {gs : Option (Fin 6 → B64)} (hz : z.runs = pair pre fun j => (G.exOf o 0 rq sd g).run j (s j) (![true, done] j) gs)
    (hs : ∀ j, (s j).part = some ((G.exOf o 0 rq sd g).P j)) (hi : z.index = z₀.index)
    (h1 : Inputs.halvesOf (s 0) true = (G.exOf o 0 rq sd g).hs (G.exOf o 0 rq sd g).T 0)
    (h2 : Inputs.halvesOf (s 0) false = (G.exOf o 0 rq sd g).hs (G.exOf o 0 rq sd g).T (1 - 0)) (st : Protocol.State M) :
    records G.c G.a G.piece (G.seeds rq sd) rq sd z st =
      (joined G.a.2 G.piece G.Fpr G.key rq sd z₀ st, (List.range rq.plan.fresh).map (st.nonces.length + ·)) := by
  have hrun (i : Signer) : (z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)) =
      some ((G.exOf o 0 rq sd g).run i (s i) (![true, done] i) gs) := by
    rw [hz]
    refine pair_find _ i (fun r hr => ?_) ?_ ?_
    · have : r.sid ≠ some sd := fit.fresh r hr
      simp [this]
    · exact decide_eq_true ⟨rfl, rfl, rfl⟩
    · exact fun e => other_ne i (of_decide_eq_true e).1
  have hh (i : Signer) : ¬ G.c.At rq.plan.roles (roleOf i) := fit.honest i
  have hI := inputs_eq fit 0 (s 0) true gs
  obtain ⟨r1, r2⟩ := rounds_at o K ok old 0 h1 h2
  have htag (i : Signer) : Part.tags F M ((G.exOf o 0 rq sd g).P i) = some
      ((signingTags G.a.2 rq sd (G.prf rq (pieceOf i)) (G.prf rq (verifierPiece i)) (pieceOf i)
          (keyPieceAt G.piece rq.plan.roles (pieceOf i))).1,
        fun a => if a.val < rq.plan.attempts.length then
          (signingTags G.a.2 rq sd (G.prf rq (pieceOf i)) (G.prf rq (verifierPiece i)) (pieceOf i)
            (keyPieceAt G.piece rq.plan.roles (pieceOf i))).2 a else 0) := by
    rw [← tags_seeds]
    rcases signer_cases i with rfl | rfl
    · exact Deal.tags_one o _ _ K
    · exact Deal.tags_two o _ _ K
  change Run.inputs F M G.a.2 _ rq sd (G.seeds rq sd) = _ at hI
  rw [records_of G.c G.a G.piece (G.seeds rq sd) rq sd z st _ _ _ hrun hh rfl hs htag]
  refine Prod.ext (state_ext ?_ ?_ ?_ rfl) rfl
  · simp only [joined, newBatch, macKeys_self, not_at, if_false, seeds_here]
    rfl
  · refine congrArg (st.nonces ++ ·) (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    have hk' : (toCap k).val < rq.plan.fresh := by rw [toCap_val (hk.trans_le ok.1)]; exact hk
    have e2 := r1 _ hk'
    rw [← hI] at e2
    simp only [noncePiece, oldAt_fresh hk, seeds_here]
    exact congrArg (fun x => (⟨rq.plan.roles, fun K => (G.prf rq K sd).nonce (toCap k), x, fun _ => none, fun _ => false⟩ :
      Protocol.NonceRec)) e2
  · refine congrArg (st.attempts ++ ·) (List.map_congr_left fun t ht => ?_)
    rw [List.mem_range] at ht
    have e1 : (toCap t).val = t := toCap_val (ht.trans_le ok.2.2.1)
    have ht' : (toCap t).val < rq.plan.attempts.length := by rw [e1]; exact ht
    have e2 := r2 _ ht'
    rw [e1, ← hI] at e2
    have e3 (i : Signer) := K.sameTags.2.1 F M G.a.2 rq sd (G.prf rq (pieceOf i)) (G.prf rq (verifierPiece i)) i
      (keyPieceAt G.piece rq.plan.roles (pieceOf i)) (toCap t)
      (gOf fun K => noncePiece (G.prf rq K) sd rq.plan (rq.plan.placeOf t))
    rw [e1] at e3
    simp only [newAttempt, newBatch, macKeys_self, not_at, if_false, seeds_here, if_pos ht', RState.indexOf, hi, e3]
    exact congrArg (fun x => (⟨_, _, _, _, x, _, _, _, _, _, _, _, _, _, _⟩ : Protocol.AttemptRec M)) e2
end Honest
end Ctx
end Nunatak.Engine.Delivery
