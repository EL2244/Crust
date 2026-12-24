import Refine.Nunatak.Witness.Reaches
/-!
# Honest signers sign with a corrupt dealer

The adversary corrupts the dealer, names the tags that an honest dealer would give on the values that it names, and carries the
signers' messages. With a positive chance the crate's E₁ gives a signature that the crate mldsa's verifier accepts.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function
open nunatak (Abort)

/-- The values v with the true tags under the matrix A, for pieces 0 of the key. The commitments of A and B read no rounding. -/
def trueTags (A : Mat) (v : Code.Named) : Code.Named := { v with
  tags := fun i => keyTags (v.keys i) 0
  dealt := fun t i => attemptTags (v.keys i).1 (v.once t i)
    (xi (v.X 0 (pieceOf i)), xi' A 0 (pieceOf i) (v.X 0 (pieceOf i)) (v.P t (pieceOf i))) (v.eta t i) }
/-- The adversary as the dealer, on the empty context and message. -/
def dealer (sid : Std.Array U8 64#usize) (v : Code.Named) : Code.Adversary (Said (Bool × Bytes)) :=
  ⟨Mat, fun k => pure (0, k.1.2), fun A => (courier sid (trueTags A v)).rest ()⟩
/-- **Honest signers sign with a corrupt dealer**, for all outside calls, MACs, pair keys, names and values that the adversary
names. -/
def Dealing : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (pair : Party → Bytes) sid v, PairKeys pair →
  0 < world.Pr ((fun r => Signed r.1 r.2.1) <$> run C mac ⟨0, true⟩ pair (dealer sid v))

/-- The dealer is corrupt. -/
abbrev dealing : Corruption := ⟨0, true⟩
variable {mac : Mac} {K : Keys} {N : Notes} {st : MState}
/-- A run against the model's parties. -/
abbrev among {β : Type} (mac : Mac) (K : Keys) (A : Prog Move Move.Reply β) (N : Notes) (st : MState) :=
  (A.serve (relay mac dealing K.a.1) N).serve (model dealing K) st
theorem among_ask {β : Type} (m : Move) (k : m.Reply → Prog Move Move.Reply β) : among mac K (.ask m k) N st =
    below mac dealing K m N st >>= fun r => among mac K (k r.1.1) r.1.2 r.2 := Prog.serve_bind _ _ _ _
theorem among_step {β : Type} {m : Move} {k : m.Reply → Prog Move Move.Reply β} {a N' st'}
    (e : below mac dealing K m N st = pure ((a, N'), st')) : among mac K (.ask m k) N st = among mac K (k a) N' st' := by
  rw [among_ask, e]; rfl
theorem signer_plays {α : Type} (h : Alive K) {p : Party} (hp : (0 : Party) ≠ p) {prog : Run α} {e N' st'}
    (E : sem (model dealing K) prog N st = pure ((e, N'), st')) :
    (Code.play dealing K.a.1 p N prog).serve (model dealing K) st = pure ((some e, N'), st') := by
  rw [Code.play, if_pos ⟨h, fun x => hp x.2⟩, serve_map]
  exact congrArg (_ <$> ·) E
theorem xi'_free (A g g' x p) (i : Signer) : xi' A g (pieceOf i) x p = xi' A g' (pieceOf i) x p := by
  have h : pieceOf i ≠ 2 := by revert i; decide
  unfold xi' wOf
  simp only [if_neg h]
theorem dealer_batch (zero : K.piece 1 = 0 ∧ K.piece 2 = 0) (S : Bytes) (hS : S.length = 64) (w : Code.Named) (x p)
    (ht : ∀ i, w.tags i = keyTags (w.keys i) 0) (hd : ∀ i, w.dealt 0 i = attemptTags (w.keys i).1 (w.once 0 i)
      (xi (w.X 0 (pieceOf i)), xi' K.a.2 0 (pieceOf i) (w.X 0 (pieceOf i)) (w.P 0 (pieceOf i))) (w.eta 0 i)) :
    Reach (fun y => ∃ key, y.1.2 = { noNotes with
        names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S key } ∧
      ∃ r₀ k₀, Holding r₀ k₀ y.2 r₀ k₀ ∧ Dealt K r₀ k₀ ∧ r₀.message = (fun _ => none) ∧ k₀.live = (fun _ => none) ∧
        k₀.spent = (fun _ => false) ∧ r₀.P = update (w.P 0) 2 p ∧ k₀.X = update (w.X 0) 2 x)
      (below mac dealing K (.batch (Equiv.refl _) S plan₁ w) noNotes ⟨[], [], [], []⟩) := by
  have run : Runnable noNotes.names (Equiv.refl _) S plan₁ :=
    ⟨hS, by simp [noNotes], by simp [noNotes], valid_plan, ⟨rfl, rfl, rfl⟩, by simp [plan₁]⟩
  have e : prepare noNotes.names (Equiv.refl _) S plan₁ w = (do
      let tags ← askModel (.batch (Equiv.refl _) w.keys w.tags)
      let g ← askModel (.nonce 0 (w.X 0))
      let s ← askModel (.prepare 0 0 (w.P 0) (w.eta 0) (w.once 0) (w.dealt 0))
      pure ((tags, [g], [s]), ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩)) := by
    have f : plan₁.fresh.val = 1 ∧ plan₁.old.val = [] ∧ plan₁.attempts.val = [0#usize] := by simp [plan₁]
    unfold prepare
    rw [f.1, f.2.1, f.2.2]
    simp only [noNotes, List.range_one, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.length_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, List.length_cons,
      zero_add]
    erw [List.idxOf_cons_self]
  have n₀ : dealing.At (Equiv.refl _) 0 := ⟨rfl, rfl⟩
  have h (i : Signer) : pieceOf i ≠ lackedBy (dealing.role (Equiv.refl _)) := by revert i; decide
  have k {α : Type} (a b : Signer → α) (i) : macKeys (dealing.role (Equiv.refl _)) a b i = a i := if_neg (by revert i; decide)
  have z (i : Signer) : keyPieceAt K.piece (Equiv.refl _) (pieceOf i) = 0 := by
    fin_cases i
    exacts [zero.2, zero.1]
  simp only [below, relay, if_pos run, e]
  refine ⟨0, mem_unif _, Classical.arbitrary _, mem_unif _, x, mem_unif _, ?_⟩
  show Reach _ (model _ K (.inr (.prepare 0 0 _ _ _ _)) ⟨[_], [_], [], []⟩ >>= _)
  simp only [model, Protocol.parties, List.getElem?_cons_zero, if_true]
  refine ⟨p, mem_unif _, 0, mem_unif _, Classical.arbitrary _, mem_unif _, _, rfl, _, _, ⟨rfl, ⟨.refl _, .refl _⟩, rfl⟩,
    ⟨rfl, rfl, fun i => ?_, fun i => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [newAttempt, newBatch, if_pos n₀, hd, etaValues, k, update_of_ne (h i), if_neg (h i)]
    rw [xi'_free]
  · simp only [newAttempt, newBatch, if_pos n₀, ht, k, z]
theorem signer_keeps (h : Alive K) (sid : Std.Array U8 64#usize) (i : Signer) (e : N.party (roleOf i) = ⟨[], [], [], none, 0, none⟩)
    (e' : N.names.plans[N.names.batch (bytes sid.val)]? = some (Equiv.refl _, plan₁)) (new : (bytes sid.val, roleOf i) ∉ N.kept) :
    below mac dealing K (.keep sid i) N st = pure ((some (.ok ()), keptBy (bytes sid.val) i N), st) := by
  have k : keep (bytes sid.val) plan₁ ⟨[], [], [], none, 0, none⟩ = .ok (note (bytes sid.val) false false false none 0) := by
    simp [keep, plan₁, note, List.range_succ]; rfl
  have f : (note (bytes sid.val) false false false none 0).forget = note (bytes sid.val) false false false none 0 := by
    simp [Note.forget, note]
  have r := keep_run (p := roleOf i) (plan := plan₁) (bytes sid.val) { N with kept := (bytes sid.val, roleOf i) :: N.kept }
  simp only [e, k, f] at r
  simp only [below, relay, e']
  rw [if_neg (by exact new)]
  exact signer_plays h (Fin.succ_ne_zero i).symm (congrArg (·.serve (model dealing K) st) r)
theorem dealer_low (sid v) (h : Alive K) (H : Shared K) (zero : K.piece 1 = 0 ∧ K.piece 2 = 0)
    (whole : Whole (cOf Refine.Nunatak.H (muOf K.a K.t [0, 0]) 0)) :
    Reach (fun y => ¬ y.1.2.forged = true ∧ ∃ r k σ, Dealt K r k ∧ Passing K r k [0, 0] σ ∧ y.1.1 = some (.ok (true, sigBytes σ)))
      (among mac K ((dealer sid v).rest K.a.2) noNotes ⟨[], [], [], []⟩) := by
  obtain ⟨x, p, σ, w, -, pass⟩ := canComplete Refine.Nunatak.H K.a K.s K.piece (Equiv.refl _) 2
    ((trueTags K.a.2 v).X 0) ((trueTags K.a.2 v).P 0) [0, 0]
    H.1 H.2.1 H.2.2
  show Reach _ (among mac K (.ask _ _) _ _)
  rw [among_ask]
  refine (dealer_batch zero _ (by simp) (trueTags K.a.2 v) x p (fun _ => rfl) fun _ => rfl).bind ?_
  rintro ⟨⟨_, N₀⟩, st⟩ ⟨key, e₀, r₀, k₀, g, D, a, b, d, e₁, e₂⟩
  have P : Passing K r₀ k₀ [0, 0] σ := ⟨⟨2, by rw [e₁, e₂, g.roles]; exact pass⟩, by rw [e₁, e₂, w]; exact whole⟩
  dsimp only at e₀ g ⊢
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇⟩ : (∀ p, N₀.party p = ⟨[], [], [], none, 0, none⟩) ∧
      N₀.names.plans[N₀.names.batch (bytes sid.val)]? = some (Equiv.refl _, plan₁) ∧ N₀.kept = [] ∧ N₀.approvals 2 = [] ∧
      N₀.names.attempt (bytes sid.val, 0) = 0 ∧ N₀.link (bytes sid.val) = key ∧ N₀.forged = false := by
    rw [e₀]; exact ⟨fun _ => rfl, by simp [Names.batch], rfl, rfl, by simp [Names.attempt], by simp, rfl⟩
  clear e₀
  have k₁ := signer_keeps (mac := mac) (st := st) h sid 0 (z₁ _) z₂ (by simp [z₃])
  have k₂ := signer_keeps (mac := mac) (st := st) (N := keptBy (bytes sid.val) 0 N₀) h sid 1
    (by simp [keptBy, Notes.upd, roleOf, z₁]) z₂ (by simp [keptBy, Notes.upd, roleOf, z₃])
  have n₀ : Noted (bytes sid.val) key (keptBy (bytes sid.val) 1 (keptBy (bytes sid.val) 0 N₀))
      (note (bytes sid.val) false false false none 0) (note (bytes sid.val) false false false none 0) [] [] :=
    ⟨(keptBy_second ..).2.trans (keptBy_first ..), (keptBy_second ..).1, z₄, z₅, z₆, z₇, by simp⟩
  have lS : (bytes sid.val).length = 64 := by simp
  generalize keptBy (bytes sid.val) 1 (keptBy (bytes sid.val) 0 N₀) = N₁ at *
  generalize bytes sid.val = S at n₀ lS
  have n := slice_val (x := []) (by simp)
  obtain ⟨N₂, approved, n₂⟩ : ∃ N₂, below mac dealing K (.step (.approve 2 rr (slice []) (slice []))) N₁ st =
      pure ((some (.ok ()), N₂), st) ∧ Noted S key N₂ (note S false false false none 0) (note S false false false none 0)
        [(([0, 0], rr), false)] [] := by
    refine ⟨{ N₁ with approvals := update N₁.approvals 2 (N₁.approvals 2 ++ [(([0, 0], rr), false)]) }, ?_,
      n₀.first, n₀.second, by simp [n₀.approvals], n₀.names, n₀.link, n₀.clean, n₀.sealed⟩
    simp only [below, relay, relayStep, n.1, n.2]
    rw [if_neg (by simp)]
    exact signer_plays h (by decide) (by rw [if_neg (by simp [Valid, rr])]; rfl)
  obtain ⟨N₃, st₃, r₃, k₃, E₃, n₃, g₃, a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := call_sign (mac := mac) (q := 0) (act := true) (K := K)
    (ctx := []) (msg := []) (M := [0, 0]) (by simp) rfl n₂ g (congrFun a 0) (congrFun d 0) (congrFun b 0)
  obtain ⟨N₄, st₄, r₄, k₄, E₄, n₄, g₄, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := call_answer (mac := mac) (q := 0) (act := true) lS D n₃ g₃
    a₁ a₂ (a₅.trans (congrFun a 1)) (a₆.trans (congrFun d 1)) (a₇.trans (congrFun b 1))
  obtain ⟨N₅, st₅, r₅, k₅, E₅, n₅, g₅, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₀⟩ :=
    call_open (q := 0) (act := true) D H P n₄ g₄ b₁ (b₂.trans a₃) (b₃.trans a₄) b₄
  obtain ⟨N₆, st₆, r₆, k₆, _, _, E₆, n₆, g₆, d₁, d₂, d₃, d₄, d₅, d₆⟩ :=
    call_test (q := 0) (act := true) D H P n₅ g₅ (c₇.trans b₅) (c₈.trans b₆) (c₉.trans b₇) (c₀.trans b₈) c₆
  obtain ⟨N₇, st₇, E₇, u⟩ := call_finish (q := 0) (act := true) D H P n₆ g₆ (d₁.trans c₁) (d₂.trans c₂) (d₃.trans c₃)
    (d₄.trans c₄) (d₅.trans c₅) d₆
  obtain ⟨s₁, s₂⟩ := slice_val (x := m₁ mac S key [0, 0] r₀) (by simp [m₁, frame, x₁, lS])
  obtain ⟨s₃, s₄⟩ := slice_val (x := frame 0 [item 3 0 (x₂ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₂])
  obtain ⟨s₅, s₆⟩ := slice_val (x := frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₃])
  obtain ⟨s₇, s₈⟩ := slice_val (x := frame 0 [item 4 0 (x₄ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₄])
  have f₃ : below mac dealing K (.step (.sign 1 rr (slice []) (slice []) 1#usize)) N₂ st = pure ((some (.ok (m₁ mac S key [0, 0] r₀)), N₃), st₃) := by
    simp only [below, relay, relayStep, n.1]; rw [if_neg (by simp [n.2])]; exact signer_plays h (by decide) E₃
  have f₄ : below mac dealing K (.step (.cosign 2 0 (slice (m₁ mac S key [0, 0] r₀)))) N₃ st₃ = pure ((some (.ok (frame 0 [item 3 0 (x₂ mac K S key [0, 0] r₀ k₀)])), N₄), st₄) := by
    simp only [below, relay, relayStep, s₁, n₃.approvals, List.getElem?_cons_zero]
    rw [if_neg (by rw [s₂]; simp [m₁, frame, x₁, lS])]; exact signer_plays h (by decide) E₄
  have f₅ : below mac dealing K (.step (.signing 1 (slice (frame 0 [item 3 0 (x₂ mac K S key [0, 0] r₀ k₀)])))) N₄ st₄ =
      pure ((some (.ok (false, frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)])), N₅), st₅) := by
    simp only [below, relay, relayStep, s₃]; rw [if_neg (by rw [s₄]; simp [frame, item, x₂])]; exact signer_plays h (by decide) E₅
  have f₆ : below mac dealing K (.step (.cosign 2 0 (slice (frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)])))) N₅ st₅ =
      pure ((some (.ok (frame 0 [item 4 0 (x₄ mac K S key [0, 0] r₀ k₀)])), N₆), st₆) := by
    simp only [below, relay, relayStep, s₅, n₅.approvals, List.getElem?_cons_zero]
    rw [if_neg (by rw [s₆]; simp [frame, item, x₃])]; exact signer_plays h (by decide) E₆
  have f₇ : below mac dealing K (.step (.signing 1 (slice (frame 0 [item 4 0 (x₄ mac K S key [0, 0] r₀ k₀)])))) N₆ st₆ =
      pure ((some (.ok (true, sigBytes σ)), N₇), st₇) := by
    simp only [below, relay, relayStep, s₇]; rw [if_neg (by rw [s₈]; simp [frame, item, x₄])]; exact signer_plays h (by decide) E₇
  simp only [Prog.bind, closing]
  rw [among_step k₁, among_step k₂, among_step approved, among_step f₃]
  simp only [sent, id]
  rw [among_step f₄]
  simp only [sent, id]
  rw [among_step f₅]
  simp only [sent, id]
  rw [among_step f₆]
  simp only [sent, id]
  rw [among_step f₇]
  exact ⟨by simp [u], r₀, k₀, σ, D, P, rfl⟩
theorem dealt : Dealing := by
  intro W C mac pair sid v hp
  have full : Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
      y.2.1.1 = some (.ok (true, sigBytes σ))) (fullRun mac dealing pair (dealer sid v)) := by
    refine ⟨0, mem_unif _, 0, zero_key, ?_⟩
    have at0 (A : Mat) : let K := keysOf dealing pair (0, A) 0 0
        Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
          y.2.1.1 = some (.ok (true, sigBytes σ))) (among mac K ((dealer sid v).rest K.a.2) noNotes ⟨[], [], [], []⟩ >>=
          fun y => pure (K, y)) :=
      (dealer_low sid v (alive_zero ..) (shared_zero ..) ⟨rfl, rfl⟩ (by
        rw [show (keysOf dealing pair (0, A) 0 0).t = 0 from image_zero _]; exact whole_zero A)).bind
        fun _ y => ⟨y.1, alive_zero .., shared_zero .., y.2⟩
    exact at0 _
  exact Reach.pos ((Reach.transfer (sim_run parties W C mac _ hp _) full).mono fun y ⟨_, ⟨e₁, F, e₂, _⟩, h⟩ =>
    accepted_of F (e₁ ▸ e₂ ▸ h))

end Refine.Nunatak.Witness
