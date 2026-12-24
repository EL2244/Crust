import ExactSeeds.Proof.RoundsViews
import ExactSeeds.Witness.BatchDealing
import ExactSeeds.Witness.RunsCarried
import ExactSeeds.Witness.RunsGames
/-! # Witnesses for batches in rounds: true entries give output, short stocks and false entries do not, and the games can be won -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Batch ExactSeeds.Proof ExactSeeds.Proof.Batch
open Common hiding law
open Protocol (State partsOf newOf)
open LowerBounds.Exact (fixedHash)

/-! ## True entries -/

/-- The last step of the batch was accepted, it has gone on, and its note marks the first `m` parts of each kind as giving output. -/
def WentWell {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} (m : ℕ)
    (r : (Shown Δ × Opened) × Desk Δ × State Γ.N (Held Δ.rule)) : Prop :=
  r.1.1 = .inl .done ∧ r.2.1.gone 0 = true ∧ ∃ z ∈ r.2.1.note 0, ∀ P, ∀ i < m, z.Gives P i
/-- For any pieces of the corrupt dealers there are a session and true entries, under which a batch of `k` attempts on new parts and
`k` gates goes well for the first `m` except with chance `7 · 2^-70`, and a run on these can give a signature that the stock verifier
accepts. The premises of the claim on a carried part hold too, with stocks that cover both batches. No witness here shows a run in rounds
that signs on a carried part. `second_signs` shows this on true values. -/
def GivesOutput {Γ : Profile} {G : Program Γ.N} (Δ : Dealing G) (C : Finset (Fin Γ.N)) (k m : ℕ) : Prop :=
  ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (p p' : Δ.Pieces), size s.1 ≤ 4 → size s.2 ≤ 4 →
    ∃ x, x.msg = msg ∧ (∃ e, e.pieces = p ∧ Honest C s x (x.first k k) e ∧
      (view H C k a s (prepare C 0 (x.first k k) e)).toOuterMeasure {r | ¬ WentWell m r} ≤ 7 / 2 ^ 70 ∧
      ∃ o ∈ (outcome H C k a s (sign H C · x k m k e)).support, ∃ σ ∈ o.1,
        accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True) ∧
    ∃ e e' : Entering Δ, e.pieces = p ∧ e'.pieces = p' ∧ Honest C s x (x.first 1 1) e ∧ e'.True (second x) ∧ Γ.carry = true ∧
      Stocked G (x.first 1 1) 1 ∧ Stocked G (second x) 1
theorem givesOutput_of {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {k m : ℕ} (h : Suits Γ G)
    (hσ : Γ.σ = design) (carry : Γ.carry = true) (hC : #C ≤ Γ.f) (hm : 0 < m) (mk : m ≤ k) (ties : ∀ r p F D, ∃ y, Δ.Tie r p F y D)
    (stock : ∀ b r, (∀ P, made r P ≤ k) → Names b r m → Stocked G r m)
    (one : ∀ b r, (∀ P, made r P ≤ 1) → Names b r 1 → Stocked G r 1) : GivesOutput Δ C k m := fun H a s msg p p' h1 h2 => by
  obtain ⟨x₀, rfl, F⟩ := fits_met (ρ := Δ.rule) h.1 (⟨a.2, 0, ⟨∅, none, 0, 0, 0, []⟩, p, fun _ => none, .blank⟩, .blank) hC h1 h2 msg
  let x : Completes.Session Γ Δ.rule := { x₀ with named := (Δ.known p).named }
  choose y hy using ties
  let e (r p) : Entering Δ := ⟨p, fun F o => y r p F (if F = .round then o.diff else 0)⟩
  have hon (r) : Honest C s x r (e r p) := ⟨⟨F.1, F.2, F.3, fun g i => let r := named_range (Δ.known p) g i
    ⟨r.1, r.2.trans_eq (by rw [h.2.2.2])⟩, F.5⟩, h, fun _ _ => hy .., rfl⟩
  have size (k P) : made (x.first k k) P = k := by cases P <;> simp [made, Completes.Session.first]
  have st := stock 0 _ (fun P => (size k P).le) names_first
  refine ⟨x, rfl, ⟨e _ p, rfl, hon _, ?_, ?_⟩, e _ p, e _ p', rfl, rfl, hon _, fun _ _ => hy .., carry,
    one 0 _ (fun P => (size 1 P).le) names_first, one 1 _ (fun P => by cases P <;> simp [made, second]) names_second⟩
  · have := congrArg (mean · fun r => ind (¬ (r.1.1 = .inl .done ∧ r.2.1 = true ∧ ∃ z ∈ r.2.2, ∀ P, ∀ i < m, z P i)))
      (goesOn H Γ G Δ C k a s x k k _ (hon _) le_rfl)
    simp only [mean_map, Option.mem_def, Option.map_eq_some_iff, Option.some.injEq, exists_eq_left', true_and,
      exists_exists_and_eq_and] at this
    refine ((mean_ind ..).symm.trans this).le.trans (le_trans (le_of_eq ?_) (Batch.short_le h.2.1 names_first st))
    simp only [Batch.short, ← mean_ind, Opened.UpTo, size, min_eq_left mk]
  · have := roundsCanSign_of canSign H Γ G Δ C k a s x k m k _ (hon _) hσ st hm mk (hm.trans_le mk) le_rfl
    rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at this
    obtain ⟨o, ho, c⟩ := this
    obtain ⟨σ, eq⟩ := Option.ne_none_iff_exists'.1 c
    exact ⟨o, ho, σ, eq, roundsAccepted_of accepted (roundsCarried_of Proof.oneAttempt runCarried) H Γ G Δ C k a s x k m k _ (e (second x) p)
      o σ eq (.inl ⟨hon _, hm, mk, hm.trans_le mk, le_rfl, ho⟩)⟩
/-- The digit lines of each use, from a row of counts. -/
def perPart (x : Stocks) {N : ℕ} (_ : BatchReq N) (u : Use) : ℕ := match u.1 with | .low => x.low | .kept => x.kept | .fresh => x.fresh
/-- Among nine holders with any four corrupt, and among seventeen with any eight, batches on the circulant codes go on and give output
at each row of counts. -/
theorem batchesGive : ∀ x ∈ stockRows,
    (∀ groups (C : Finset (Fin 9)) (h : #C ≤ 4), GivesOutput (Γ := allOnline 4)
      ((nine C h).dealing (lines := fun _ => x.nonce) (digits := perPart x) (by norm_num) groups) C x.k x.m) ∧
    ∀ groups (C : Finset (Fin 17)) (h : #C ≤ 8), GivesOutput (Γ := allOnline 8)
      ((codedSeventeen C h).dealing (lines := fun _ => x.nonce) (digits := perPart x) (by norm_num) groups) C x.k x.m := fun x hx => by
  have c : 0 < x.m ∧ x.m ≤ x.k ∧ 1623 ≤ x.nonce ∧ 56 ≤ x.low ∧ 44 ≤ x.kept ∧ 41 ≤ x.fresh := by revert x; decide
  refine ⟨fun groups C h => ?_, fun groups C h => ?_⟩
  all_goals
    exact givesOutput_of ⟨allOnline_valid (by norm_num), onCodes_sound _ (by norm_num) (by norm_num) .., rfl, rfl⟩ rfl rfl h c.1 c.2.1
      (codedTies _ _ _) (fun b r size names => (roundsCounts _ _ b r (onCodes_sound _ (by norm_num) (by norm_num) ..) rfl x hx size names
        le_rfl fun _ => ⟨le_rfl, le_rfl, le_rfl⟩).1) fun b r size names => (roundsCounts _ _ b r
          (onCodes_sound _ (by norm_num) (by norm_num) ..) rfl _ (.head _) size names c.2.2.1 fun _ => c.2.2.2).1

/-! ## Controls -/

section Controls
variable {N : ℕ} {G : Program N} {b m : ℕ} {r : BatchReq N}
theorem short_one (h : ∀ o : Opened, ¬ o.UpTo G b r m) : Batch.short G b r m = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun o _ => h o
theorem pick_none {n t : ℕ} {keep : ℕ → Prop} (h : n ≤ t) : Batch.pick n keep t = none :=
  List.getElem?_eq_none ((List.length_filter_le ..).trans (List.length_range.le.trans h))
/-- Control: with fewer nonce lines than the first `m` parts of a kind need, or fewer digit lines for one use than these parts have slots,
one of them always gives no output. Fresh parts come after all new kept parts. -/
theorem tooFewLines (h : G.lines r < 768 * min m r.kept ∨ (0 < min m r.fresh ∧ G.lines r < 768 * r.kept + 512 * min m r.fresh) ∨
    ∃ u, G.digits r u < (G.lay u.1).slots * min m (made r u.1)) : Batch.short G b r m = 1 := short_one fun o all => by
  rcases h with h | h | ⟨⟨P, s⟩, h⟩
  · have lt : min m r.kept - 1 < min m (made r .kept) := by show _ < min m r.kept; omega
    refine (all .kept _ lt).1.2.2 nofun 767 (by decide) ?_
    rw [lineAt, if_pos ⟨lt.trans_le (min_le_right ..), by decide⟩, pick_none (by simp only [first, if_true]; omega)]
  · have lt : min m r.fresh - 1 < min m (made r .fresh) := by show _ < min m r.fresh; omega
    refine (all .fresh _ lt).1.2.2 nofun 511 (by decide) ?_
    rw [lineAt, if_pos ⟨lt.trans_le (min_le_right ..), by decide⟩, pick_none (by simp only [first, reduceCtorEq, if_false]; omega)]
  · have pos := (G.lay P).pos
    obtain ⟨n, hn⟩ : ∃ n, min m (made r P) = n + 1 := Nat.exists_eq_succ_of_ne_zero fun c => by simp [c] at h
    refine (all P n (by omega)).1.2.1 s ((G.lay P).slots - 1) (by omega) ?_
    rw [digitAt, if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩, pick_none (by rw [hn, Nat.mul_succ] at h; dsimp only at h ⊢; omega)]
/-- Control: one request, whose attempt names new parts that the batch does not make, is always short, whatever the stocks. -/
theorem namesNeeded (G : Program N) : Batch.short G 0 ⟨∅, none, 0, 0, 0, [((0, 0), (0, 0))]⟩ 1 = 1 :=
  short_one fun _ all => Nat.lt_irrefl 0 (((all .low 0 Nat.one_pos).2 rfl).1 rfl).1
/-- Control: if the first entry breaks its tie, the coordinator gets no signature, and nothing is signed or given. -/
theorem falseEntryStops (H : Bytes → Out) {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ}
    (a : Rho × Mat) {s : Pair} {x : Completes.Session Γ Δ.rule} {k m g : ℕ} {e : Entering Δ} (F : Completes.Fits C s x) (h : Suits Γ G)
    (named : x.named = (Δ.known e.pieces).named) (hc : k ≤ cap) (lie : ∀ o, ¬ Δ.Tie (x.first k g) e.pieces .nonce (e.named .nonce o) 0) :
    outcome H C cap a s (sign H C · x k m g e) = pure (none, ∅, ∅) := by
  obtain ⟨_, _, e₀, rfl⟩ := Runs.ends_approve (E := scene H Δ C cap a s) x.S x.msg (State.start (Held.empty _))
  obtain ⟨s₁, s₂, e₁, e₂, e₃⟩ := serve_go (named ▸ Runs.mayBatch_first (E := scene H Δ C cap a s) (g := g)
    (Runs.Blank.start.approve x.S x.msg) F.sets.1 ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc)
  have spoil (st : (scene H Δ C cap a s).St) : ∃ y st', (scene H Δ C cap a s).host (.inr (.spoil 0)) st = pure (y, st') ∧
      st'.given = st.given ∧ st'.signed = st.signed := by
    simp only [Runs.Scene.host, Protocol.host]
    split <;> exact ⟨_, _, rfl, rfl, rfl⟩
  choose y st' e₄ e₅ using spoil
  have no (reqs note os) : let u : Desk Δ × (ℕ → Option Opened) := (⟨reqs, Function.update (fun _ => false) 0 true, note⟩, os)
      (∀ F y o, simSteps H a.2 (.inr (.enter 0 F y o)) u = pure (.inl .refused, u)) ∧
        ∀ o, simSteps H a.2 (.inr (.finish 0 o)) u = pure (.inl .refused, u) := ⟨fun _ _ _ => by simp [steps], fun _ => by simp [steps]⟩
  have first (o reqs note os) : simSteps H a.2 (.inr (.enter 0 .nonce (e.named .nonce (begun a.2 0 (x.first k g) e o).seen)
      (begun a.2 0 (x.first k g) e o).seen)) (⟨reqs, fun _ => false, Function.update note 0 (some (begun a.2 0 (x.first k g) e o))⟩, os) =
      going (simulator _ Γ Δ) ⟨reqs, fun _ => false, Function.update note 0 (some (begun a.2 0 (x.first k g) e o))⟩ os
        (begun a.2 0 (x.first k g) e o) true := by
    rw [simSteps, steps_inr, moving, living, if_neg nofun]
    exact (if_neg (show ¬ (_ ≠ none ∨ Family.nonce = .round ∧ _) by simp [begun])).trans (if_neg fun c => lie _ c.2)
  rw [Batch.outcome_eq h, sign, sim_outer_seq H a.2 (quiet_toAll _ fun _ => rfl), serve_seq, e₀, pure_bind, batch]
  simp only [prepare, move, serve_seq (simSteps H a.2), serve_call, firstSim, sim_name H a.2 _ _ (x.first k g), bind_assoc, pure_bind,
    List.foldlM_cons, List.foldlM_nil, sim_outer H a.2 (quiet_toAll (x := (.join · 0)) (x.first k g).prep fun _ => rfl), bind_map_left]
  erw [e₁, sim_begin H a.2 e open_first]
  simp only [bind_assoc, pure_bind, Sum.elim_inr, id, firstSim, first, going, passing, simulator, bind_map_left, serve_seq, serve_sample,
    serve_call, map_bind]
  refine ((Prog.Same.right _ fun o => ?_).trans (.sample_const _ (pure _))).env_law _ |>.trans (LowerBounds.Exact.law_pure _)
  erw [e₂]
  simp only [bind_assoc, pure_bind, if_true, serve_map, serve_call]
  refine .trans (.right _ fun v => .of_eq ?_) (same_const _ (pure (none, ∅, ∅)))
  erw [e₄]
  simp only [show (begun a.2 0 (x.first k g) e o).b = 0 from rfl, map_pure, pure_bind, no,
    serve_pure, Sum.inl.injEq, reduceCtorEq, false_and, if_false, seenOf, e₅, e₃]
  exact congrArg pure (Prod.ext rfl (Prod.ext (Set.ext fun _ => iff_of_false List.not_mem_nil id)
    (Set.ext fun _ => iff_of_false List.not_mem_nil id)))
end Controls

/-! ## The games can be won -/

/-- The forger that generates a key, has it stored, and picks a valid signature with no bound on its work. -/
def keySolver (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (msg : Bytes) :
    KeyForger (.plain H expandA) Γ Δ :=
  .ask (.inr .generate) fun y => .ask (.inr (.store 0)) fun _ => match y with
    | .inl (.key pk) => .ret (0, msg, pick H pk msg)
    | _ => .ret (0, msg, heavy)
/-- It starts one run of key generation, and wins the three games on many keys with batches in rounds with chance 1. -/
theorem keysRoundsWon (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (cap : ℕ) (msg : Bytes) : let W := World.plain H expandA; let B := keySolver H expandA Γ Δ msg
    Generates W Γ Δ B 1 ∧ (∀ strong, W.Pr (keysGame W Γ Δ C cap strong B) = 1) ∧ ∀ k, 0 < k → W.Pr (Batch.manyKeys W Γ Δ C cap k B) = 1 := by
  intro W B
  have won (new) (h : ∀ σ, new (State.start (Held.empty _)) msg σ) : W.Pr (keysWin W Γ Δ C cap new B) = 1 := pr_one fun x hx => by
    have e : keysWin W Γ Δ C cap new B = W.matrix >>= fun a => sample Stock.key >>= fun s =>
        accepts (fixedHash H) 55 (.of a (image a.2 s)) msg (pick H (a, image a.2 s) msg) >>= fun y =>
          pure (y ∧ new (State.start (Held.empty _)) msg (pick H (a, image a.2 s) msg)) := rfl
    rw [e] at hx
    obtain ⟨a, -, hx⟩ := mem_seq hx
    obtain ⟨s, hs, hx⟩ := mem_seq hx
    replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
    erw [pick_verifies H a (Stock.key_short hs).1 (Stock.key_short hs).2 msg, pure_bind] at hx
    exact mem_pure hx ▸ ⟨trivial, h _⟩
  refine ⟨⟨le_rfl, fun y => ⟨le_rfl, fun _ => by split <;> trivial⟩⟩, fun strong => won _ fun σ => ?_, fun k hk => won _ fun _ => ?_⟩
  · cases strong <;> exact List.not_mem_nil
  · simpa [Approvals.votes, State.start] using hk
end ExactSeeds.Witness
