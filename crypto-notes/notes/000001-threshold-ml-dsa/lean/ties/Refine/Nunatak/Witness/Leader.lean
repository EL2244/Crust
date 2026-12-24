import Refine.Nunatak.Witness.Insider
/-!
# An honest E₂ signs with a corrupt E₁

The adversary corrupts E₁ and runs E₁'s three steps on the values that it named or was shown and on E₂'s replies. With a positive
chance the crate's E₂ answers, tests and releases under its approval, and the adversary's last step gives a signature that the
crate mldsa's verifier accepts.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function
open nunatak (Abort)

/-- The adversary as E₁, on the empty context and message. A body follows 14 bytes in each reply of E₂. -/
def leader (mac : Mac) (sid : Std.Array U8 64#usize) (v : Code.Named) : Code.Adversary (Said (Bool × Bytes)) where
  σ := Key
  first k := pure (0, k)
  rest k := .ask (.batch (Equiv.refl _) (bytes sid.val) plan₁ v) fun shown => .ask (.keep sid 1) fun _ =>
    .ask (.step (.approve 2 rr (slice []) (slice []))) fun _ =>
    let L : Link := ⟨mac, .ofFn v.link⟩
    let log := header (bytes sid.val) 0 [0, 0]
    let x := step1 (view k v shown) L log
    .ask (.step (.cosign 2 0 (slice (frame 1 [0 :: (bytes sid.val ++ le 4 0 ++ le 4 x.length ++ x)])))) fun a =>
    match step3 (view k v shown) L (log ++ x) [0, 0] ((sent id a).drop 14) with
    | .ok (some (ch, hi), y) => .ask (.step (.cosign 2 0 (slice (frame 0 [item 1 0 y])))) fun b =>
      match step5 (view k v shown) L (log ++ x ++ (sent id a).drop 14 ++ y) [0, 0] ch hi ((sent id b).drop 14) with
      | .ok (some σ) => .ret (some (.ok (true, σ)))
      | _ => .ret none
    | _ => .ret none
/-- **An honest E₂ signs with a corrupt E₁**, for all outside calls, MACs, pair keys, names and values that the adversary names. -/
def Led : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (pair : Party → Bytes) sid v, PairKeys pair →
  0 < world.Pr ((fun r => Signed r.1 r.2.1) <$> run C mac ⟨1, true⟩ pair (leader mac sid v))

/-- The values that E₁'s steps read are the same in both settings. -/
structure Knows (S' S : Setting) : Prop where
  key : S'.a = S.a ∧ S'.t = S.t ∧ S'.n.g = S.n.g
  once : S'.r.key 1 = S.r.key 1 ∧ S'.r.batch.key 1 = S.r.batch.key 1
  shown : S'.r.maskedW1 = S.r.maskedW1 ∧ S'.r.tag 0 = S.r.tag 0 ∧ S'.r.batch.keyTag 0 = S.r.batch.keyTag 0
  own : S'.r.eta 0 = S.r.eta 0 ∧ S'.n.X 0 = S.n.X 0 ∧ S'.n.X 2 = S.n.X 2 ∧ S'.r.P 0 = S.r.P 0 ∧ S'.r.P 2 = S.r.P 2
  v : ∀ c, S'.v c 0 = S.v c 0 ∧ S'.v c 2 = S.v c 2
theorem Knows.one {S' S} (h : Knows S' S) (L log) : step1 S' L log = step1 S L log := by
  simp only [step1, h.shown.2.1, h.own.1]
theorem Knows.three {S' S} (h : Knows S' S) (L log msg x) : step3 S' L log msg x = step3 S L log msg x := by
  have b (c) : proverTag S'.r c 0 = proverTag S.r c 0 := by simp only [proverTag, h.shown.2.1, h.shown.2.2]
  unfold step3
  dsimp only
  rw [b, (h.v _).1, (h.v _).2, h.key.1, h.key.2.1, h.once.1, h.shown.1, h.own.1]
theorem Knows.five {S' S} (h : Knows S' S) (L log msg ch hi x) : step5 S' L log msg ch hi x = step5 S L log msg ch hi x := by
  have a : expectedTag S'.r ch.2.2 1 = expectedTag S.r ch.2.2 1 := by funext y; simp only [expectedTag, h.once.1, h.once.2]
  have d : update (fun K => dither (S'.n.X K)) 1 = update (fun K => dither (S.n.X K)) 1 := by
    funext u K; fin_cases K <;> simp [h.own.2.1, h.own.2.2.1]
  unfold step5 assemble
  dsimp only
  rw [a, d, (h.v _).1, (h.v _).2, h.key.1, h.key.2.1, h.key.2.2, h.own.2.2.2.1, h.own.2.2.2.2]

/-- E₁ is corrupt. -/
abbrev leading : Corruption := ⟨1, true⟩
theorem at_leading (r : Role) : leading.At (Equiv.refl _) r ↔ r = 1 := by simp [Corruption.At, Corruption.role, eq_comm]
variable {mac : Mac} {K : Keys} {S key M : Bytes} {r₀ r : Protocol.AttemptRec etaMac} {k₀ k : Protocol.NonceRec}
  {N : Notes} {st : MState} {σ : Sig}
theorem flag_leading {t s d} (h : (N.party 2).roles t = some rr) : N.flag leading 2 t s d = N :=
  if_neg fun ⟨⟨r, e, x⟩, _⟩ => by obtain rfl := Option.some.inj (h.symm.trans e); exact absurd (x rfl) (by decide)
theorem told {α : Type} (h : Holding r₀ k₀ st r k) (a : α) (s) : received (leading.At k.roles 1) a s = some a :=
  if_pos (by rw [h.roles, at_leading])
theorem one_item' {c : Corruption} {i : Item} {l N' st'} (e : sem (model leading K) (cosignItem mac c 2 0 i) N st = pure ((.ok l, N'), st')) :
    sem (model leading K) (rest mac c [i]) N st =
      if ∃ s ∈ (N'.party 2).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none
      then pure ((.ok (frame 0 l), N'.upd 2 Note.finish), st'.endSession 2) else pure ((.ok (frame 0 l), N'), st') := by
  have m : sem (model leading K) ([i].mapM (cosignItem mac c 2 0)) N st = pure ((.ok [l], N'), st') := by
    simp only [List.mapM_cons, List.mapM_nil, pure_bind]
    rw [sem_bind_ok _ _ _ e]; rfl
  unfold rest
  rw [sem_bind_ok _ _ _ (sem_orEnd_ok m), sem_bind_ok _ _ _ (sem_me ..)]
  split
  · rw [sem_bind_ok _ _ _ (sem_endSession _ _ _ 2 (model_abandon _ K 2))]; simp
  · simp
theorem cosign_first' {c : Corruption} {M' n₁ ap last} (hS : S.length = 64) (n : Noted S key N n₁ (note S false false false none 0) ap last) :
    sem (model leading K) (cosignFrame mac c 2 0 true M' rr (m₁ mac S key M r₀)) N st = sem (model leading K)
      (check mac c 2 throw 0 "1" 832 (header S 0 M') (x₁ mac S key M r₀) >>= fun _ =>
        change 2 ({ · with session := some ⟨M', 0, rr, [], false⟩ }) >>= fun _ => rest mac c [startItem S (x₁ mac S key M r₀)])
      (N.upd 2 fun _ => note S false false false none 0) (st.endSession 2) := by
  unfold cosignFrame
  dsimp only
  rw [if_neg (by simp), m₁, read_frame true 1 le_rfl (read_start S hS _ (by simp [x₁])), Option.elim_some,
    sem_bind_ok _ _ _ (sem_orEnd_ok (sem_pure ..))]
  rw [if_pos (by simp [frame]), sem_bind_ok _ _ _ (sem_endSession _ N st 2 (model_abandon _ K 2)), sem_bind_ok _ _ _ (sem_me ..)]
  simp only [upd_party, n.second, note_finish, note_session, List.head?_cons, Option.bind_some]
  rw [sem_bind_ok _ _ _ ((Second.sem_findAttempt ..).trans (by rw [upd_party, n.second, note_finish, note_found])),
    sem_bind_ok _ _ _ (sem_me ..), if_neg (by simp [frame, n.second])]
  congr 1
  simp only [Notes.upd, n.second, note_finish]
theorem second_answer {n₁} (hS : S.length = 64) (D : Dealt K r₀ k₀) (n : Noted S key N n₁ (note S false false false none 0) [((M, rr), false)] [])
    (h : Holding r₀ k₀ st r k) (b : r.message 1 = none) (d : k.spent 1 = false) (e : k.live 1 = none) :
    ∃ N' st' r' k', sem (model leading K) (cosign mac leading 2 0 true M rr (m₁ mac S key M r₀)) N st =
        pure ((.ok (frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)]), N'), st') ∧
      Noted S key N' n₁ (note S false true true (some ⟨M, 0, rr, [.answered 0 (log₂ mac K S key M r₀ k₀)], false⟩) 0) [((M, rr), false)]
        [] ∧ Holding r₀ k₀ st' r' k' ∧ r'.message 1 = some M ∧ r'.challenge 1 = some (trueCh K r₀ k₀ M) ∧ k'.live 1 = some 0 ∧ k'.spent 1 = false := by
  have h' := h.ends 2
  obtain ⟨e₁, e₂, -⟩ := same_msgs (K := K) (M := M) h'.same.1 h'.same.2
  let N₂ := N.upd 2 fun _ => note S false false false (some ⟨M, 0, rr, [], false⟩) 0
  have id' : (N₂.party 2).id 0 = (S, 0) := by simp [N₂]
  have lk : N₂.linkAt mac 2 0 = ⟨mac, key⟩ := by simp [N₂, Notes.linkAt, n.link]
  have x : x₁ mac S key M r₀ = step1 (K.at r (k.endBy 2)) ⟨mac, key⟩ (header S 0 M) := by rw [step1, e₁]; rfl
  have E := Second.answerItem_eq (model leading K) mac leading (N := N₂) (K := K) (c' := leading) (j := 0)
    (i := startItem S (x₁ mac S key M r₀)) (z := ⟨M, 0, rr, [], false⟩)
    (by simp [N₂]) (gate_first n) (by rw [id']; exact n.names.symm) h'.find (by rw [h'.roles]; rfl) b
    (by simp [NonceRec.endBy, d, e]) (by rw [h'.roles, at_leading]; decide) (fun _ _ => rfl)
    fun _ _ => ⟨told h' _ _, .inl (by rw [h'.roles, at_leading])⟩
  have two := honest2 ⟨mac, key⟩ (header S 0 M) M (D.same h'.same.1 h'.same.2)
  rw [← x, e₂, same_ch h'.same.1 h'.same.2] at two
  have m : Second.message2 K r (k.endBy 2) (trueCh K r₀ k₀ M) = msg2 K r₀ k₀ M := by
    rw [← e₂, ← same_ch h'.same.1 h'.same.2]; rfl
  have heard : Second.heard N₂ mac leading 2 0 "1" 832 (header S 0 M) (x₁ mac S key M r₀) = N₂ := by
    unfold Second.heard
    rw [flag_leading (by simp [N₂]), ite_self]
  simp only [Second.answerOut, id', lk, two, heard, m] at E
  have first : sem (model leading K) (check mac leading 2 throw 0 "1" 832 (header S 0 M) (x₁ mac S key M r₀))
      (N.upd 2 fun _ => note S false false false none 0) (st.endSession 2) =
      pure ((.ok (), N.upd 2 fun _ => note S false false false none 0), st.endSession 2) := by
    rw [Second.sem_check', if_neg (by simp [x₁]), if_neg (not_not.2 (by
      rw [show Notes.linkAt _ mac 2 0 = ⟨mac, key⟩ by simp [Notes.linkAt, n.link]]; exact sealed_seal ..)), flag_leading (by simp)]
  have I := cosign_first' (mac := mac) (K := K) (M := M) (r₀ := r₀) (st := st) (c := leading) (M' := M) hS n
  rw [sem_bind_ok _ _ _ first, sem_bind_ok _ _ _ (sem_change' ..), upd_upd] at I
  replace I := I.trans (one_item' ((Second.cosignItem_start _ _ _ rfl).trans (sem_bind_ok _ _ _ E)))
  rw [if_neg (by simp [N₂])] at I
  refine ⟨_, _, _, _, forgets I, ?_,
    h'.put _ h.same.1 h.same.2, by simp, by simp, by simp [NonceRec.serve],
    by simp [NonceRec.serve, NonceRec.endBy, d, e]⟩
  refine ⟨?_, ?_, n.approvals, n.names, n.link, n.clean, by simp⟩
  · simp only [N₂, upd_party_ne _ _ _ (show (1 : Party) ≠ 2 by decide), seal_party]; exact n.first
  · simp [N₂, log₂, log₁, log₀, x₂, note_forget]
theorem second_test {n₁} (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noted S key N n₁ (note S false true true (some ⟨M, 0, rr, [.answered 0 (log₂ mac K S key M r₀ k₀)], false⟩) 0) [((M, rr), false)]
      []) (h : Holding r₀ k₀ st r k) (a : r.message 1 = some M)
    (a' : r.challenge 1 = some (trueCh K r₀ k₀ M)) (b : k.live 1 = some 0) (d : k.spent 1 = false) :
    ∃ N' st', sem (model leading K) (cosign mac leading 2 0 true M rr (frame 0 [item 1 0 (x₃ mac K S key M r₀ k₀)])) N st =
        pure ((.ok (frame 0 [item 4 0 (x₄ mac K S key M r₀ k₀)]), N'), st') ∧
      N'.forged = false := by
  obtain ⟨-, -, e₃, e₄⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have rd : read3 (x₃ mac K S key M r₀ k₀) = some (msg3 K r₀ k₀ M) := reads.three ..
  have E := Second.cosignItem_eq (model leading K) mac leading (N := N) (K := K) (c' := leading) (j := 0) (p := 2) (t := 0)
    (k := 0) (i := ⟨1, 0, none, x₃ mac K S key M r₀ k₀⟩) (log := log₂ mac K S key M r₀ k₀) (by simp) (by simp [n.second, Note.steps])
    (by simp [n.second, n.names]) h.find (by rw [h.roles]; rfl) a a' b d (by rw [h.roles, at_leading]; decide) (fun _ _ => rfl)
    (fun x => by cases x) fun _ _ _ => told h _ _
  have D' := D.same h.same.1 h.same.2
  have four := honest4 ⟨mac, key⟩ (log₂ mac K S key M r₀ k₀) M D' H (P.same h.same.1 h.same.2)
  have m : Second.message4 K r k (trueCh K r k M) (msg3 K r k M) = some (msg4 K r k M) :=
    if_pos (passing_facts M D' H (P.same h.same.1 h.same.2)).2.1
  rw [e₃, e₄, same_ch h.same.1 h.same.2] at four m
  have id' : ((N.taken 2 0).party 2).id 0 = (S, 0) := by simp [n.second]
  have lk : (N.taken 2 0).linkAt mac 2 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.second]
  have rel : Second.isReleased (N.taken 2 0) 2 0 = false := by simp [Second.isReleased, n.second, n.approvals]
  have heard : Second.heard ((N.taken 2 0).upd 2 (·.drop 0)) mac leading 2 0 "3" 8155 (log₂ mac K S key M r₀ k₀)
      (x₃ mac K S key M r₀ k₀) = (N.taken 2 0).upd 2 (·.drop 0) := by
    unfold Second.heard
    rw [flag_leading (by simp [n.second]), ite_self]
  have fresh : ((N.taken 2 0).party 2).spent 0 = false := by simp [n.second]
  simp only [Second.answeredOut, Second.testOut, fresh, rel, id', lk, show step4 _ _ _ _ (x₃ mac K S key M r₀ k₀) = _ from four, heard,
    rd, Option.getD_some, m, OfNat.one_ne_ofNat, if_false, ne_eq, not_true, Bool.false_eq_true, if_true] at E
  have I := one_item' E
  rw [if_pos ⟨_, by simp [n.second]; rfl, rfl, by simp [Stage.attempt]⟩] at I
  refine ⟨_, _, forgets (Eq.trans ?_ I), n.clean⟩
  · unfold cosignFrame
    dsimp only
    rw [if_neg (by simp), read_frame true 0 (by simp) (read_item true 1 (by simp) (by simp) _ (by simp [x₃])), Option.elim_some,
      sem_bind_ok _ _ _ (sem_orEnd_ok (sem_pure ..))]
    rw [if_neg (by simp [frame]), sem_bind_ok _ _ _ (sem_me ..)]
    simp only [n.second, note_session, ne_eq, not_true, or_self, if_false]
    rfl
/-- A run against the model's parties. -/
abbrev beneath {β : Type} (mac : Mac) (K : Keys) (A : Prog Move Move.Reply β) (N : Notes) (st : MState) :=
  (A.serve (relay mac leading K.a.1) N).serve (model leading K) st
theorem beneath_ask {β : Type} (m : Move) (k : m.Reply → Prog Move Move.Reply β) : beneath mac K (.ask m k) N st =
    below mac leading K m N st >>= fun r => beneath mac K (k r.1.1) r.1.2 r.2 := Prog.serve_bind _ _ _ _
theorem beneath_step {β : Type} {m : Move} {k : m.Reply → Prog Move Move.Reply β} {a N' st'}
    (e : below mac leading K m N st = pure ((a, N'), st')) : beneath mac K (.ask m k) N st = beneath mac K (k a) N' st' := by
  rw [beneath_ask, e]; rfl
theorem second_plays {α : Type} (h : Alive K) {prog : Run α} {e N' st'}
    (E : sem (model leading K) prog N st = pure ((e, N'), st')) :
    (Code.play leading K.a.1 2 N prog).serve (model leading K) st = pure ((some e, N'), st') := by
  rw [Code.play, if_pos ⟨h, by decide⟩, serve_map]
  exact congrArg (_ <$> ·) E
/-- The batch can draw any hidden pieces, and shows E₁ what its steps read. -/
theorem leading_batch (zero : K.piece 0 = 0 ∧ K.piece 2 = 0) (S : Bytes) (hS : S.length = 64) (v : Code.Named) (x p) :
    Reach (fun y => y.1.2 = { noNotes with
        names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S (.ofFn v.link) } ∧
      ∃ r₀ k₀, Holding r₀ k₀ y.2 r₀ k₀ ∧ Dealt K r₀ k₀ ∧ r₀.message 1 = none ∧ k₀.live 1 = none ∧ k₀.spent 1 = false ∧
        r₀.P = update (v.P 0) 1 p ∧ k₀.X = update (v.X 0) 1 x ∧ Knows (view (K.a, K.t) v y.1.1) (K.at r₀ k₀))
      (below mac leading K (.batch (Equiv.refl _) S plan₁ v) noNotes ⟨[], [], [], []⟩) := by
  have run : Runnable noNotes.names (Equiv.refl _) S plan₁ :=
    ⟨hS, by simp [noNotes], by simp [noNotes], valid_plan, ⟨rfl, rfl, rfl⟩, by simp [plan₁]⟩
  have e : prepare noNotes.names (Equiv.refl _) S plan₁ v = (do
      let tags ← askModel (.batch (Equiv.refl _) v.keys v.tags)
      let g ← askModel (.nonce 0 (v.X 0))
      let s ← askModel (.prepare 0 0 (v.P 0) (v.eta 0) (v.once 0) (v.dealt 0))
      pure ((tags, [g], [s]), ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩)) := by
    have f : plan₁.fresh.val = 1 ∧ plan₁.old.val = [] ∧ plan₁.attempts.val = [0#usize] := by simp [plan₁]
    unfold prepare
    rw [f.1, f.2.1, f.2.2]
    simp only [noNotes, List.range_one, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.length_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, List.length_cons,
      zero_add]
    erw [List.idxOf_cons_self]
  have n₀ : ¬ leading.At (Equiv.refl _) 0 := by rw [at_leading]; decide
  have n₁ : leading.At (Equiv.refl _) 1 := (at_leading _).2 rfl
  have entry {α : Type} (f : Signer → α) : leading.entry (Equiv.refl _) f = some (f 0) := by
    rw [Corruption.entry, if_pos n₁]
  simp only [below, relay, if_pos run, e]
  refine ⟨0, mem_unif _, Classical.arbitrary _, mem_unif _, x, mem_unif _, ?_⟩
  show Reach _ (model _ K (.inr (.prepare 0 0 _ _ _ _)) ⟨[_], [_], [], []⟩ >>= _)
  simp only [model, Protocol.parties, List.getElem?_cons_zero, if_true]
  refine ⟨p, mem_unif _, 0, mem_unif _, Classical.arbitrary _, mem_unif _, by simp only [linkKey, if_pos (Or.inl n₁)],
    _, _, ⟨rfl, ⟨.refl _, .refl _⟩, rfl⟩, ⟨rfl, rfl, fun i => if_neg n₀, fun i => if_neg n₀⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun c => ?_⟩
  · simp only [view, newBatch, entry]; exact ⟨rfl, rfl, rfl⟩
  · exact ⟨congrArg (responsePiece _ _ _ _ _ c) zero.2.symm, congrArg (responsePiece _ _ _ _ _ c) zero.1.symm⟩
theorem second_keep (S : Bytes) (e : N.party 2 = ⟨[], [], [], none, 0, none⟩) : sem (model leading K) (do
      change 2 ({ · with working := none })
      match keep S plan₁ (← me 2) with
      | .ok n => change 2 fun _ => n
      | .error e => change 2 (dropPlan plan₁); throw e) N st =
    pure ((.ok (), N.upd 2 fun _ => note S false false false none 0), st) := by
  rw [sem_bind_ok _ _ _ (sem_change' ..), sem_bind_ok _ _ _ (sem_me ..), upd_party, e, show keep S plan₁ _ =
    .ok (note S false false false none 0) by simp [keep, plan₁, note, List.range_succ]; rfl]
  exact (sem_change' ..).trans (by rw [upd_upd]; rfl)
theorem leader_low (sid v) (h : Alive K) (H : Shared K) (zero : K.piece 0 = 0 ∧ K.piece 2 = 0)
    (whole : Whole (cOf Refine.Nunatak.H (muOf K.a K.t [0, 0]) 0)) :
    Reach (fun y => ¬ y.1.2.forged = true ∧ ∃ r k σ, Dealt K r k ∧ Passing K r k [0, 0] σ ∧ y.1.1 = some (.ok (true, sigBytes σ)))
      (beneath mac K ((leader mac sid v).rest (K.a, K.t)) noNotes ⟨[], [], [], []⟩) := by
  obtain ⟨x, p, σ, w, -, pass⟩ := canComplete Refine.Nunatak.H K.a K.s K.piece (Equiv.refl _) 1 (v.X 0) (v.P 0) [0, 0]
    H.1 H.2.1 H.2.2
  unfold leader
  rw [beneath_ask]
  refine (leading_batch zero _ (by simp) v x p).bind ?_
  rintro ⟨⟨shown, N₀⟩, st⟩ ⟨rfl, r₀, k₀, g, D, a, b, d, e₁, e₂, knows⟩
  have P : Passing K r₀ k₀ [0, 0] σ := ⟨⟨1, by rw [e₁, e₂, g.roles]; exact pass⟩, by rw [e₁, e₂, w]; exact whole⟩
  generalize hS : bytes sid.val = S at *
  generalize List.ofFn v.link = key at *
  have lS : S.length = 64 := by simp [← hS]
  have n := slice_val (x := []) (by simp)
  obtain ⟨N₁, kept, n₁⟩ : ∃ N₁, below mac leading K (.keep sid 1) { noNotes with
      names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S key } st =
      pure ((some (.ok ()), N₁), st) ∧ Noted S key N₁ (N₁.party 1) (note S false false false none 0) [] [] := by
    simp only [below, relay, hS, Names.batch, List.idxOf_cons_self, List.getElem?_cons_zero, Equiv.refl_apply]
    rw [if_neg (by simp [noNotes])]
    exact ⟨_, second_plays h (forgets (second_keep S rfl)), rfl, by simp [roleOf, note, Note.forget], rfl,
      by simp [Names.attempt], by simp, rfl, by simp⟩
  obtain ⟨N₂, approved, n₂⟩ : ∃ N₂, below mac leading K (.step (.approve 2 rr (slice []) (slice []))) N₁ st =
      pure ((some (.ok ()), N₂), st) ∧ Noted S key N₂ (N₁.party 1) (note S false false false none 0) [(([0, 0], rr), false)] [] := by
    refine ⟨{ N₁ with approvals := update N₁.approvals 2 (N₁.approvals 2 ++ [(([0, 0], rr), false)]) }, ?_,
      n₁.first, n₁.second, by simp [n₁.approvals], n₁.names, n₁.link, n₁.clean, n₁.sealed⟩
    simp only [below, relay, relayStep, n.1, n.2]
    rw [if_neg (by simp)]
    exact second_plays h (by rw [if_neg (by simp [Valid, rr])]; rfl)
  obtain ⟨N₃, st₃, r₃, k₃, E₃, n₃, g₃, b₁, b₂, b₃, b₄⟩ := second_answer (mac := mac) lS D n₂ g a d b
  obtain ⟨N₄, st₄, E₄, u⟩ := second_test D H P n₃ g₃ b₁ b₂ b₃ b₄
  obtain ⟨s₁, s₂⟩ := slice_val (x := m₁ mac S key [0, 0] r₀) (by simp [m₁, frame, x₁, lS])
  obtain ⟨s₃, s₄⟩ := slice_val (x := frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₃])
  have body (j : Fin 256) (y : Bytes) : (frame 0 [item j 0 y]).drop 14 = y := by
    rw [show frame 0 [item j 0 y] = (0 :: le 4 1 ++ j :: (le 4 0 ++ le 4 y.length)) ++ y by simp [item, frame]]
    exact List.drop_left' (by simp)
  have one : step1 (view (K.a, K.t) v shown) ⟨mac, key⟩ (header S 0 [0, 0]) = x₁ mac S key [0, 0] r₀ := knows.one ..
  have three : step3 (view (K.a, K.t) v shown) ⟨mac, key⟩ (header S 0 [0, 0] ++ x₁ mac S key [0, 0] r₀) [0, 0]
      (x₂ mac K S key [0, 0] r₀ k₀) = .ok (some (trueCh K r₀ k₀ [0, 0], (msg2 K r₀ k₀ [0, 0]).2.2), x₃ mac K S key [0, 0] r₀ k₀) :=
    (knows.three ..).trans (honest3 _ _ _ D H P)
  have five : step5 (view (K.a, K.t) v shown) ⟨mac, key⟩ (header S 0 [0, 0] ++ x₁ mac S key [0, 0] r₀ ++
      x₂ mac K S key [0, 0] r₀ k₀ ++ x₃ mac K S key [0, 0] r₀ k₀) [0, 0] (trueCh K r₀ k₀ [0, 0]) (msg2 K r₀ k₀ [0, 0]).2.2
      (x₄ mac K S key [0, 0] r₀ k₀) = .ok (some (sigBytes σ)) := (knows.five ..).trans (honest5 _ _ _ D H P)
  dsimp only
  rw [beneath_step kept, beneath_step approved, one, show frame 1 [_] = m₁ mac S key [0, 0] r₀ from rfl,
    beneath_step (a := some (.ok _)) (by
    simp only [below, relay, relayStep, n₂.approvals, List.getElem?_cons_zero, s₁]
    rw [if_neg (by rw [s₂]; simp [m₁, frame, x₁, lS])]; exact second_plays h E₃)]
  simp only [sent, id, body, three]
  rw [beneath_step (a := some (.ok _)) (by
    simp only [below, relay, relayStep, n₃.approvals, List.getElem?_cons_zero, s₃]
    rw [if_neg (by rw [s₄]; simp [frame, item, x₃])]; exact second_plays h E₄)]
  simp only [sent, id, body, five]
  exact ⟨by simp [u], r₀, k₀, σ, D, P, rfl⟩
theorem led : Led := by
  intro W C mac pair sid v hp
  have full : Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
      y.2.1.1 = some (.ok (true, sigBytes σ))) (fullRun mac leading pair (leader mac sid v)) := by
    refine ⟨0, mem_unif _, 0, zero_key, ?_⟩
    have at0 (A : Mat) : let K := keysOf leading pair (0, A) 0 0
        Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
          y.2.1.1 = some (.ok (true, sigBytes σ))) (beneath mac K ((leader mac sid v).rest (K.a, K.t)) noNotes ⟨[], [], [], []⟩ >>=
          fun y => pure (K, y)) :=
      (leader_low sid v (alive_zero ..) (shared_zero ..) ⟨rfl, rfl⟩ (by
        rw [show (keysOf leading pair (0, A) 0 0).t = 0 from image_zero _]; exact whole_zero A)).bind
        fun _ y => ⟨y.1, alive_zero .., shared_zero .., y.2⟩
    exact at0 _
  exact Reach.pos ((Reach.transfer (sim_run parties W C mac _ hp _) full).mono fun y ⟨_, ⟨e₁, F, e₂, _⟩, h⟩ =>
    accepted_of F (e₁ ▸ e₂ ▸ h))

end Refine.Nunatak.Witness
