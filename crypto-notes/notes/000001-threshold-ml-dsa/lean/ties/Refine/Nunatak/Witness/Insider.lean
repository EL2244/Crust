import Refine.Nunatak.Witness.Reaches
/-!
# An honest E₁ signs with a corrupt E₂

The adversary corrupts E₂ and runs E₂'s two steps on the values that it named or was shown and on E₁'s messages. With a positive
chance the crate's E₁ takes both answers and gives a signature that the crate mldsa's verifier accepts. So the game with an
active corruption shows the adversary enough to sign, and E₁'s tests pass on a corrupt signer's true values.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function
open nunatak (Abort)

/-- What E₂ holds of the attempt: the public key, the values that the adversary named, and those that the batch showed. Its
pieces of the key are 0, as it names them. -/
def view (k : Key) (v : Code.Named) (shown : Option Code.Shown) : Setting :=
  let w := (shown.bind fun y => y.2.2[0]?.join).getD (0, 0, 0, 0)
  ⟨k.1, k.2, 0, ⟨Equiv.refl _, v.X 0, (shown.bind fun y => y.2.1[0]?.join).getD 0, fun _ => none, fun _ => false⟩,
    ⟨⟨Equiv.refl _, v.keys, fun _ => (shown.bind (·.1)).getD 0⟩, 0, v.P 0, v.eta 0, w.1, v.once 0, fun _ => w.2, fun _ => none,
      fun _ => none, none, none, none, none, none, false⟩⟩
/-- The adversary as E₂, on the empty context and message. A body follows 78 bytes in E₁'s first message and 14 in its second. -/
def insider (mac : Mac) (sid : Std.Array U8 64#usize) (v : Code.Named) : Code.Adversary (Said (Bool × Bytes)) where
  σ := Key
  first k := pure (0, k)
  rest k := .ask (.batch (Equiv.refl _) (bytes sid.val) plan₁ v) fun shown => .ask (.keep sid 0) fun _ =>
    .ask (.step (.sign 1 rr (slice []) (slice []) 1#usize)) fun a =>
    let L : Link := ⟨mac, .ofFn v.link⟩
    let log := header (bytes sid.val) 0 [0, 0]
    let x := (sent id a).drop 78
    match step2 (view k v shown) L log [0, 0] x with
    | .error _ => .ret none
    | .ok (ch, y) => .ask (.step (.signing 1 (slice (frame 0 [item 3 0 y])))) fun b =>
      match step4 (view k v shown) L (log ++ x ++ y) ch ((sent (·.2) b).drop 14) with
      | .error _ => .ret none
      | .ok (_, z) => .ask (.step (.signing 1 (slice (frame 0 [item 4 0 z])))) .ret
/-- **An honest E₁ signs with a corrupt E₂**, for all outside calls, MACs, pair keys, names and values that the adversary names. -/
def Inside : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (pair : Party → Bytes) sid v, PairKeys pair →
  0 < world.Pr ((fun r => Signed r.1 r.2.1) <$> run C mac ⟨2, true⟩ pair (insider mac sid v))

/-- The values that E₂'s steps read are the same in both settings. -/
structure Sees (S' S : Setting) : Prop where
  key : S'.a = S.a ∧ S'.t = S.t
  once : S'.r.key 0 = S.r.key 0 ∧ S'.r.batch.key 0 = S.r.batch.key 0
  shown : S'.r.maskedW1 = S.r.maskedW1 ∧ S'.r.tag 1 = S.r.tag 1 ∧ S'.r.batch.keyTag 1 = S.r.batch.keyTag 1
  own : S'.r.eta 1 = S.r.eta 1 ∧ S'.n.X 1 = S.n.X 1 ∧ S'.r.P 1 = S.r.P 1
  v : ∀ c, S'.v c 1 = S.v c 1 ∧ S'.v c 2 = S.v c 2
theorem Sees.two {S' S} (h : Sees S' S) (L log msg x) : step2 S' L log msg x = step2 S L log msg x := by
  simp only [step2, h.key.1, h.key.2, h.once.1, h.shown.1, h.shown.2.1, h.own.1, fun c => (h.v c).1]
theorem Sees.four {S' S} (h : Sees S' S) (L log ch x) : step4 S' L log ch x = step4 S L log ch x := by
  have a : expectedTag S'.r ch.2.2 0 = expectedTag S.r ch.2.2 0 := by funext y; simp only [expectedTag, h.once.1, h.once.2]
  have b : proverTag S'.r ch.2.2 1 = proverTag S.r ch.2.2 1 := by simp only [proverTag, h.shown.2.1, h.shown.2.2]
  unfold step4
  dsimp only
  rw [a, b, h.key.2, (h.v _).1, (h.v _).2, h.own.2.1, h.own.2.2]

/-- E₂ is corrupt. -/
abbrev second : Corruption := ⟨2, true⟩
theorem at_second (r : Role) : second.At (Equiv.refl _) r ↔ r = 2 := by simp [Corruption.At, Corruption.role, eq_comm]
variable {mac : Mac} {K : Keys} {S key M : Bytes} {r₀ r : Protocol.AttemptRec etaMac} {k₀ k : Protocol.NonceRec}
  {N : Notes} {st : MState} {σ : Sig}
/-- E₁'s note, the name and the link, with no forgery noted. -/
structure Noting (S key : Bytes) (N : Notes) (n : Note) : Prop where
  first : N.party 1 = n
  names : N.names.attempt (S, 0) = 0
  link : N.link S = key
  clean : N.forged = false
theorem flag_second {t s d} (h : (N.party 1).roles t = some rr) : N.flag second 1 t s d = N :=
  if_neg fun ⟨⟨r, e, x⟩, _⟩ => by obtain rfl := Option.some.inj (h.symm.trans e); exact absurd (x rfl) (by decide)
theorem answers (h : Holding r₀ k₀ st r k) (a : (N.party 1).id 0 = (S, 0)) (b : N.names.attempt (S, 0) = 0) :
    Answers (model second K) second K 1 N st 0 r k 0 :=
  ⟨by rw [a, b]; exact h.find, by rw [h.roles]; rfl, by rw [h.roles, at_second]; decide, fun _ _ => rfl⟩
theorem heard {α : Type} (h : Holding r₀ k₀ st r k) (a : α) (s) : received (second.At k.roles 2) a s = some a :=
  if_pos (by rw [h.roles, at_second])
theorem first_sign (n : Noting S key N (note S false false false none 0)) (h : Holding r₀ k₀ st r k)
    (a : r.message 0 = none) (b : k.spent 0 = false) (d : k.live 0 = none) :
    ∃ N' st' r' k', sem (model second K) (sign mac 1 rr [] [] 1) N st = pure ((.ok (m₁ mac S key [0, 0] r₀), N'), st') ∧
      Noting S key N' (note S false true true (some ⟨[0, 0], 1, rr, [.started 0 (log₁ mac S key [0, 0] r₀)], false⟩) 1) ∧
      Holding r₀ k₀ st' r' k' ∧ r'.message 0 = some [0, 0] ∧ k'.live 0 = some 0 ∧ k'.spent 0 = false := by
  have h' := h.ends 1
  let N₁ := N.upd 1 fun _ => note S false false false (some ⟨[0, 0], 1, rr, [], false⟩) 0
  have id' : (N₁.party 1).id 0 = (S, 0) := by simp [N₁]
  have j' : N₁.names.attempt (S, 0) = 0 := n.names
  have E := startOne_eq (mac := mac) (msg := [0, 0]) (answers (K := K) h' id' j') a (by simp [NonceRec.endBy, b, d])
    (by simp [NonceRec.endBy, d])
  have pk : picks (note S false false false (some ⟨[0, 0], 1, rr, [], false⟩) 0) ⟨[0, 0], 1, rr, [], false⟩ = [0] := by
    simp [picks, note, Note.spent, Note.busy, Note.roles, Note.Named]
  obtain ⟨e₁, -⟩ := same_msgs (K := K) (M := [0, 0]) h.same.1 h.same.2
  have lk : N₁.linkAt mac 1 0 = ⟨mac, key⟩ := by simp [N₁, Notes.linkAt, n.link]
  have x : step1 (K.at r (k.endBy 1)) (N₁.linkAt mac 1 0) (header S 0 [0, 0]) = x₁ mac S key [0, 0] r₀ := by
    rw [lk, step1, e₁]; rfl
  refine ⟨(startOut mac second K 1 r (k.endBy 1) N₁ (st.endSession 1) [0, 0] 0).1.2, _, _, _, ?_, ?_,
    h'.put (if second.At (k.endBy 1).roles 2 then [([0, 0], none)] else [])
      (r' := { r with message := update r.message 0 (some [0, 0]), sent1 := some (r.eta 0, (r.tag 0).2.2) })
      (k' := (k.endBy 1).serve 0 (some 0)) h.same.1 h.same.2, by simp, by simp [NonceRec.serve],
    by simp [NonceRec.serve, NonceRec.endBy, b, d]⟩
  · unfold sign
    rw [if_neg (by simp [Valid, rr]), if_neg (by simp [rr]),
      sem_bind_ok _ _ _ (sem_endSession _ N st 1 (model_abandon _ K 1)), if_neg (by simp), sem_bind_ok _ _ _ (sem_change' ..),
      upd_upd, show N.upd 1 _ = N₁ by simp only [N₁, Notes.upd, Function.comp, n.first, note_finish]; rfl]
    have s : sem (model second K) (startSet mac 1) N₁ (st.endSession 1) = pure (Outcome.after (fun y => .ok [y])
        (startOut mac second K 1 r (k.endBy 1) N₁ (st.endSession 1) [0, 0] 0)) := by
      unfold startSet
      rw [sem_bind_ok _ _ _ (sem_me ..)]
      simp only [N₁, upd_party, note_session, pk, List.length_singleton, lt_irrefl, if_false, List.mapM_cons, List.mapM_nil,
        pure_bind]
      exact sem_after E fun _ _ _ => rfl
    rw [sem_bind_ok _ _ _ (s.trans rfl), if_neg (by simp)]
    simp only [startOut, id', j', x]
    rfl
  · simp only [startOut, id', x]
    refine ⟨?_, n.names, n.link, n.clean⟩
    simp only [N₁, upd_party, seal_party, note_use]; rfl
theorem first_open (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noting S key N (note S false true true (some ⟨M, 1, rr, [.started 0 (log₁ mac S key M r₀)], false⟩) 1))
    (h : Holding r₀ k₀ st r k) (a : r.message 0 = some M) (b : k.live 0 = some 0) (d : k.spent 0 = false) :
    ∃ N' st' r' k', sem (model second K) (signing mac second 1 (frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)])) N st =
        pure ((.ok (false, frame 0 [item 1 0 (x₃ mac K S key M r₀ k₀)]), N'), st') ∧
      Noting S key N' (note S true false true (some ⟨M, 1, rr, [.opened 0 (log₃ mac K S key M r₀ k₀) (msg2 K r₀ k₀ M).2.2], false⟩) 1) ∧
      Holding r₀ k₀ st' r' k' ∧ r'.message 0 = some M ∧ r'.challenge 0 = some (trueCh K r₀ k₀ M) ∧
      r'.topHeard = some (msg2 K r₀ k₀ M).2.2 ∧ k'.live 0 = some 0 ∧ k'.spent 0 = true := by
  obtain ⟨-, e₂, e₃, -⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have id' : ((N.taken 1 0).party 1).id 0 = (S, 0) := by simp [n.first]
  have j' : (N.taken 1 0).names.attempt (S, 0) = 0 := n.names
  have lk : (N.taken 1 0).linkAt mac 1 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.first]
  have E := openItem_eq (mac := mac) (c := second) (pos := 0) (log := log₁ mac S key M r₀) (x := x₂ mac K S key M r₀ k₀)
    (answers (K := K) h id' j') a (by rw [id', j']; exact b) d (by simp [n.first]) fun _ _ => heard h _ _
  have three := honest3 ⟨mac, key⟩ (log₁ mac S key M r₀) M (D.same h.same.1 h.same.2) H (P.same h.same.1 h.same.2)
  rw [e₂, e₃, same_ch h.same.1 h.same.2] at three
  have m : (((K.at r k).v (trueCh K r₀ k₀ M).2.2 0, proverTag r (trueCh K r₀ k₀ M).2.2 0) : Msg3) = msg3 K r₀ k₀ M := by
    rw [← e₃, ← same_ch h.same.1 h.same.2]; rfl
  simp only [openOut, id', j', lk, show step3 _ _ _ _ (x₂ mac K S key M r₀ k₀) = _ from three,
    flag_second (N := N.taken 1 0) (t := 0) (by simp [n.first]), m] at E
  have I := signingItem_open (i := ⟨3, 0, none, x₂ mac K S key M r₀ k₀⟩) (by simp [n.first, Note.steps]) rfl E
  refine ⟨_, _, _, _, signing_opens (congrArg Note.session n.first)
    (read_frame false 0 (by simp) (read_item false 3 (by simp) (by simp) _ (by simp [x₂]))) (answers_one (by exact nofun) _ _)
    (I.trans rfl), ⟨?_, n.names, n.link, n.clean⟩, h.put _ h.same.1 h.same.2, a, by simp, rfl, b, by simp [NonceRec.spend]⟩
  simp only [upd_party, seal_party, n.first, note_steps, note_drop, Option.map_some, note_forget]; rfl
theorem first_finish (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noting S key N (note S true false true (some ⟨M, 1, rr, [.opened 0 (log₃ mac K S key M r₀ k₀) (msg2 K r₀ k₀ M).2.2], false⟩) 1))
    (h : Holding r₀ k₀ st r k) (a : r.message 0 = some M) (a' : r.challenge 0 = some (trueCh K r₀ k₀ M))
    (a'' : r.topHeard = some (msg2 K r₀ k₀ M).2.2) (b : k.live 0 = some 0) (d : k.spent 0 = true) :
    ∃ N' st', sem (model second K) (signing mac second 1 (frame 0 [item 4 0 (x₄ mac K S key M r₀ k₀)])) N st =
      pure ((.ok (true, sigBytes σ), N'), st') ∧ N'.forged = false := by
  obtain ⟨-, e₂, -, e₄⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have id' : ((N.taken 1 0).party 1).id 0 = (S, 0) := by simp [n.first]
  have j' : (N.taken 1 0).names.attempt (S, 0) = 0 := n.names
  have lk : (N.taken 1 0).linkAt mac 1 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.first]
  have E := finishItem_eq (mac := mac) (c := second) (log := log₃ mac K S key M r₀ k₀) (x := x₄ mac K S key M r₀ k₀)
    (answers (K := K) h id' j') a a' a'' (by rw [id', j']; exact b) d (fun _ _ _ => heard h _ _) fun _ _ _ _ _ => heard h _ _
  have five := honest5 ⟨mac, key⟩ (log₃ mac K S key M r₀ k₀) M (D.same h.same.1 h.same.2) H (P.same h.same.1 h.same.2)
  rw [e₂, e₄, same_ch h.same.1 h.same.2] at five
  simp only [finishOut, lk, show step5 _ _ _ _ _ _ (x₄ mac K S key M r₀ k₀) = _ from five,
    flag_second (N := N.taken 1 0) (t := 0) (by simp [n.first])] at E
  have I := signingItem_release (i := ⟨4, 0, none, x₄ mac K S key M r₀ k₀⟩) (by simp [n.first, Note.steps]) rfl E
  refine ⟨((N.taken 1 0).upd 1 Note.finish).upd 1 Note.forget,
    (st.put ((N.taken 1 0).names.attempt (((N.taken 1 0).party 1).id 0)) r (k.serve 0 none) []).endSession 1, ?_, n.clean⟩
  unfold signing
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  simp only [n.first, note_session, read_frame false 0 (by simp) (read_item false 4 (by simp) (by simp) _
    (show (x₄ mac K S key M r₀ k₀).length < _ by simp [x₄]))]
  refine forgets (sem_orEnd_ok ?_)
  rw [if_neg (not_not.2 (answers_one (by exact nofun) _ _))]
  simp only [List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]
  erw [sem_bind_ok _ _ _ (I.trans rfl)]
  exact sem_bind_ok _ _ _ (sem_endSession _ _ _ 1 (model_abandon _ K 1))
/-- A run against the model's parties. -/
abbrev under {β : Type} (mac : Mac) (K : Keys) (A : Prog Move Move.Reply β) (N : Notes) (st : MState) :=
  (A.serve (relay mac second K.a.1) N).serve (model second K) st
theorem under_ask {β : Type} (m : Move) (k : m.Reply → Prog Move Move.Reply β) : under mac K (.ask m k) N st =
    below mac second K m N st >>= fun r => under mac K (k r.1.1) r.1.2 r.2 := Prog.serve_bind _ _ _ _
theorem under_step {β : Type} {m : Move} {k : m.Reply → Prog Move Move.Reply β} {a N' st'}
    (e : below mac second K m N st = pure ((a, N'), st')) : under mac K (.ask m k) N st = under mac K (k a) N' st' := by
  rw [under_ask, e]; rfl
theorem first_plays {α : Type} (h : Alive K) {prog : Run α} {e N' st'} (E : sem (model second K) prog N st = pure ((e, N'), st')) :
    (Code.play second K.a.1 1 N prog).serve (model second K) st = pure ((some e, N'), st') := by
  rw [Code.play, if_pos ⟨h, by decide⟩, serve_map]
  exact congrArg (_ <$> ·) E
/-- The batch can draw any hidden pieces, and shows E₂ what its steps read. -/
theorem second_batch (zero : K.piece 0 = 0 ∧ K.piece 1 = 0) (S : Bytes) (hS : S.length = 64) (v : Code.Named) (x p) :
    Reach (fun y => y.1.2 = { noNotes with
        names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S (.ofFn v.link) } ∧
      ∃ r₀ k₀, Holding r₀ k₀ y.2 r₀ k₀ ∧ Dealt K r₀ k₀ ∧ r₀.message 0 = none ∧ k₀.live 0 = none ∧ k₀.spent 0 = false ∧
        r₀.P = update (v.P 0) 0 p ∧ k₀.X = update (v.X 0) 0 x ∧ Sees (view (K.a, K.t) v y.1.1) (K.at r₀ k₀))
      (below mac second K (.batch (Equiv.refl _) S plan₁ v) noNotes ⟨[], [], [], []⟩) := by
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
  have n₀ : ¬ second.At (Equiv.refl _) 0 := by rw [at_second]; decide
  have n₁ : ¬ second.At (Equiv.refl _) 1 := by rw [at_second]; decide
  have n₂ : second.At (Equiv.refl _) 2 := (at_second _).2 rfl
  have entry {α : Type} (f : Signer → α) : second.entry (Equiv.refl _) f = some (f 1) := by
    rw [Corruption.entry, if_neg n₁, if_pos n₂]
  simp only [below, relay, if_pos run, e]
  refine ⟨0, mem_unif _, Classical.arbitrary _, mem_unif _, x, mem_unif _, ?_⟩
  show Reach _ (model _ K (.inr (.prepare 0 0 _ _ _ _)) ⟨[_], [_], [], []⟩ >>= _)
  simp only [model, Protocol.parties, List.getElem?_cons_zero, if_true]
  refine ⟨p, mem_unif _, 0, mem_unif _, Classical.arbitrary _, mem_unif _, by simp only [linkKey, if_pos (Or.inr n₂)],
    _, _, ⟨rfl, ⟨.refl _, .refl _⟩, rfl⟩, ⟨rfl, rfl, fun i => if_neg n₀, fun i => if_neg n₀⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl⟩, fun c => ?_⟩
  · simp only [view, newBatch, entry]; exact ⟨rfl, rfl, rfl⟩
  · exact ⟨congrArg (responsePiece _ _ _ _ _ c) zero.2.symm, congrArg (responsePiece _ _ _ _ _ c) zero.1.symm⟩
theorem first_keep (S : Bytes) (e : N.party 1 = ⟨[], [], [], none, 0, none⟩) : sem (model second K) (do
      change 1 ({ · with working := none })
      match keep S plan₁ (← me 1) with
      | .ok n => change 1 fun _ => n
      | .error e => change 1 (dropPlan plan₁); throw e) N st =
    pure ((.ok (), N.upd 1 fun _ => note S false false false none 0), st) := by
  rw [sem_bind_ok _ _ _ (sem_change' ..), sem_bind_ok _ _ _ (sem_me ..), upd_party, e, show keep S plan₁ _ =
    .ok (note S false false false none 0) by simp [keep, plan₁, note, List.range_succ]; rfl]
  exact (sem_change' ..).trans (by rw [upd_upd]; rfl)
theorem insider_low (sid v) (h : Alive K) (H : Shared K) (zero : K.piece 0 = 0 ∧ K.piece 1 = 0)
    (whole : Whole (cOf Refine.Nunatak.H (muOf K.a K.t [0, 0]) 0)) :
    Reach (fun y => ¬ y.1.2.forged = true ∧ ∃ r k σ, Dealt K r k ∧ Passing K r k [0, 0] σ ∧ y.1.1 = some (.ok (true, sigBytes σ)))
      (under mac K ((insider mac sid v).rest (K.a, K.t)) noNotes ⟨[], [], [], []⟩) := by
  obtain ⟨x, p, σ, w, -, pass⟩ := canComplete Refine.Nunatak.H K.a K.s K.piece (Equiv.refl _) 0 (v.X 0) (v.P 0) [0, 0]
    H.1 H.2.1 H.2.2
  unfold insider
  rw [under_ask]
  refine (second_batch zero _ (by simp) v x p).bind ?_
  rintro ⟨⟨shown, N₀⟩, st⟩ ⟨rfl, r₀, k₀, g, D, a, b, d, e₁, e₂, sees⟩
  have P : Passing K r₀ k₀ [0, 0] σ := ⟨⟨0, by rw [e₁, e₂, g.roles]; exact pass⟩, by rw [e₁, e₂, w]; exact whole⟩
  generalize hS : bytes sid.val = S at *
  generalize List.ofFn v.link = key at *
  have lS : S.length = 64 := by simp [← hS]
  have n := slice_val (x := []) (by simp)
  obtain ⟨N₁, kept, n₁⟩ : ∃ N₁, below mac second K (.keep sid 0) { noNotes with
      names := ⟨[S], [((S, 0), Equiv.refl _)], [(S, 0)], [(Equiv.refl _, plan₁)]⟩, link := update noNotes.link S key } st =
      pure ((some (.ok ()), N₁), st) ∧ Noting S key N₁ (note S false false false none 0) := by
    simp only [below, relay, hS, Names.batch, List.idxOf_cons_self, List.getElem?_cons_zero, Equiv.refl_apply]
    rw [if_neg (by simp [noNotes])]
    exact ⟨_, first_plays h (forgets (first_keep S rfl)), by simp [roleOf, note, Note.forget], by simp [Names.attempt],
      by simp, rfl⟩
  obtain ⟨N₂, st₂, r₂, k₂, E₂, n₂, g₂, b₁, b₂, b₃⟩ := first_sign (mac := mac) (K := K) n₁ g a d b
  obtain ⟨N₃, st₃, r₃, k₃, E₃, n₃, g₃, c₁, c₂, c₃, c₄, c₅⟩ := first_open D H P n₂ g₂ b₁ b₂ b₃
  obtain ⟨N₄, st₄, E₄, u⟩ := first_finish D H P n₃ g₃ c₁ c₂ c₃ c₄ c₅
  obtain ⟨s₁, s₂⟩ := slice_val (x := frame 0 [item 3 0 (x₂ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₂])
  obtain ⟨s₃, s₄⟩ := slice_val (x := frame 0 [item 4 0 (x₄ mac K S key [0, 0] r₀ k₀)]) (by simp [frame, item, x₄])
  have one : (m₁ mac S key [0, 0] r₀).drop 78 = x₁ mac S key [0, 0] r₀ := by
    rw [show m₁ mac S key [0, 0] r₀ = (1 :: le 4 1 ++ 0 :: (S ++ le 4 0 ++ le 4 (x₁ mac S key [0, 0] r₀).length)) ++
      x₁ mac S key [0, 0] r₀ by simp [m₁, frame]]
    exact List.drop_left' (by simp [lS])
  have three : (frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)]).drop 14 = x₃ mac K S key [0, 0] r₀ k₀ := by
    rw [show frame 0 [item 1 0 (x₃ mac K S key [0, 0] r₀ k₀)] = (0 :: le 4 1 ++ 1 :: (le 4 0 ++
      le 4 (x₃ mac K S key [0, 0] r₀ k₀).length)) ++ x₃ mac K S key [0, 0] r₀ k₀ by simp [item, frame]]
    exact List.drop_left' (by simp)
  have two : step2 (view (K.a, K.t) v shown) ⟨mac, key⟩ (header S 0 [0, 0]) [0, 0] (x₁ mac S key [0, 0] r₀) =
      .ok (trueCh K r₀ k₀ [0, 0], x₂ mac K S key [0, 0] r₀ k₀) := (sees.two ..).trans (honest2 _ _ _ D)
  have four : step4 (view (K.a, K.t) v shown) ⟨mac, key⟩ (header S 0 [0, 0] ++ x₁ mac S key [0, 0] r₀ ++ x₂ mac K S key [0, 0] r₀ k₀)
      (trueCh K r₀ k₀ [0, 0]) (x₃ mac K S key [0, 0] r₀ k₀) = .ok (true, x₄ mac K S key [0, 0] r₀ k₀) :=
    (sees.four ..).trans (honest4 _ _ _ D H P)
  dsimp only
  rw [under_step kept, under_step (a := some (.ok _)) (by
    simp only [below, relay, relayStep, n.1]; rw [if_neg (by simp [n.2])]; exact first_plays h E₂)]
  simp only [sent, id, one, two]
  rw [under_step (a := some (.ok _)) (by
    simp only [below, relay, relayStep, s₁]; rw [if_neg (by rw [s₂]; simp [frame, item, x₂])]; exact first_plays h E₃)]
  simp only [sent, three, four]
  rw [under_step (a := some (.ok _)) (by
    simp only [below, relay, relayStep, s₃]; rw [if_neg (by rw [s₄]; simp [frame, item, x₄])]; exact first_plays h E₄)]
  exact ⟨by simp [u], r₀, k₀, σ, D, P, rfl⟩
theorem inside : Inside := by
  intro W C mac pair sid v hp
  have full : Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
      y.2.1.1 = some (.ok (true, sigBytes σ))) (fullRun mac second pair (insider mac sid v)) := by
    refine ⟨0, mem_unif _, 0, zero_key, ?_⟩
    have at0 (A : Mat) : let K := keysOf second pair (0, A) 0 0
        Reach (fun y => ¬ y.2.1.2.forged = true ∧ Alive y.1 ∧ Shared y.1 ∧ ∃ r k σ, Dealt y.1 r k ∧ Passing y.1 r k [0, 0] σ ∧
          y.2.1.1 = some (.ok (true, sigBytes σ))) (under mac K ((insider mac sid v).rest (K.a, K.t)) noNotes ⟨[], [], [], []⟩ >>=
          fun y => pure (K, y)) :=
      (insider_low sid v (alive_zero ..) (shared_zero ..) ⟨rfl, rfl⟩ (by
        rw [show (keysOf second pair (0, A) 0 0).t = 0 from image_zero _]; exact whole_zero A)).bind
        fun _ y => ⟨y.1, alive_zero .., shared_zero .., y.2⟩
    exact at0 _
  exact Reach.pos ((Reach.transfer (sim_run parties W C mac _ hp _) full).mono fun y ⟨_, ⟨e₁, F, e₂, _⟩, h⟩ =>
    accepted_of F (e₁ ▸ e₂ ▸ h))

end Refine.Nunatak.Witness
