import Refine.Nunatak.Witness.Honest
import Refine.Nunatak.Proof.ItemsSecond
import Refine.Nunatak.Proof.Party.Mid
import Refine.Nunatak.Proof.Game.Moves
/-! # The calls of an honest session on one attempt, against the model's parties -/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-! ## Framing -/

theorem cut_append (a b : Bytes) {n : ℕ} (h : a.length = n) : cut n (a ++ b) = some (a, b) := by
  subst h; simp [cut]
theorem number_one (k : Fin 256) : number [k] = k.val := by simp [number]
theorem read_frame (first : Bool) (new : Fin 256) (hn : new.val ≤ first.toNat) {y : Bytes} {i : Item}
    (h : readItem first y = some (i, [])) : readItems first (frame new [y]) = some [i] := by
  have e : frame new [y] = [new] ++ (le 4 1 ++ y) := by simp [frame]
  simp only [readItems, e, cut_append (n := 1) [new] _ rfl, cut_append (le 4 1) y (le_length 4 1), Option.bind_eq_bind, Option.bind_some,
    number_one, number_le]
  simp [readMany, h, hn]
theorem read_item (first : Bool) (k : Fin 256) (hk : k.val ≠ 0) (fit : if first then k.val ≤ 2 else 3 ≤ k.val ∧ k.val ≤ 6)
    (body : Bytes) (hb : body.length < 2 ^ 32) : readItem first (item k 0 body) = some (⟨k, 0, none, body⟩, []) := by
  have e : item k 0 body = [k] ++ (le 4 0 ++ (le 4 body.length ++ (body ++ []))) := by simp [item]
  have l : number (le 4 body.length) = body.length := by rw [number_le]; exact Nat.mod_eq_of_lt (by norm_num at hb ⊢; exact hb)
  simp only [readItem, e, cut_append (n := 1) [k] _ rfl, Option.bind_eq_bind, Option.bind_some, number_one, if_neg (not_not.2 fit),
    if_neg hk, cut_append (le 4 0) _ (le_length 4 0), cut_append (le 4 body.length) _ (le_length 4 _), l,
    cut_append body [] rfl, number_le]
  rfl
theorem read_start (S : Bytes) (hS : S.length = 64) (body : Bytes) (hb : body.length < 2 ^ 32) :
    readItem true (0 :: (S ++ le 4 0 ++ le 4 body.length ++ body)) = some (⟨0, 0, some (S, 0), body⟩, []) := by
  have e : 0 :: (S ++ le 4 0 ++ le 4 body.length ++ body) = [0] ++ ((S ++ le 4 0) ++ (le 4 body.length ++ (body ++ []))) := by simp
  have l : number (le 4 body.length) = body.length := by rw [number_le]; exact Nat.mod_eq_of_lt (by norm_num at hb ⊢; exact hb)
  simp only [readItem, e, cut_append (n := 1) [0] _ rfl, Option.bind_eq_bind, Option.bind_some, number_one, Fin.val_zero, if_true,
    Nat.zero_le, not_true, if_false, cut_append (S ++ le 4 0) _ (show (S ++ le 4 0).length = 68 by simp [hS]),
    cut_append (le 4 body.length) _ (le_length 4 _), l, cut_append body [] rfl, List.take_left' hS, List.drop_left' hS, number_le]
  rfl

/-! ## One batch with one nonce and one attempt -/

/-- Party 0 deals, party 1 is E₁ and party 2 is E₂. -/
def rr : nunatak.Roles := ⟨0#usize, 1#usize, 2#usize⟩
/-- The note of a signer that has kept the batch S. -/
def note (S : Bytes) (spent busy used : Bool) (z : Option Session) (made : ℕ) : Note :=
  ⟨[(S, rr)], [⟨(S, 0), rr, spent, busy⟩], [⟨0, 0, 0, used⟩], z, made, none⟩
section
variable (S : Bytes) (sp bz u : Bool) (z : Option Session) (m : ℕ)
@[simp] theorem note_id : (note S sp bz u z m).id 0 = (S, 0) := rfl
@[simp] theorem note_roles : (note S sp bz u z m).roles 0 = some rr := rfl
@[simp] theorem note_spent : (note S sp bz u z m).spent 0 = sp := rfl
@[simp] theorem note_busy : (note S sp bz u z m).busy 0 = bz := rfl
@[simp] theorem note_used : (note S sp bz u z m).attempts[0]!.used = u := rfl
@[simp] theorem note_session : (note S sp bz u z m).session = z := rfl
@[simp] theorem note_use : (note S sp bz u z m).use 0 = note S sp true true z m := rfl
@[simp] theorem note_drop : (note S sp bz u z m).drop 0 = note S true false u z m := rfl
@[simp] theorem note_steps (g) : (note S sp bz u z m).onSteps g = note S sp bz u (z.map fun z => { z with steps := g z.steps }) m := rfl
@[simp] theorem note_in (g) : (note S sp bz u z m).inSession g = note S sp bz u (z.map g) m := rfl
@[simp] theorem note_finish : (note S sp bz u none m).finish = note S sp bz u none m := rfl
theorem note_named : ¬ (note S sp bz u z m).Named 0 := by simp [Note.Named, note]
theorem note_forget (y) : (note S sp bz u (some y) m).forget = note S sp bz u (some y) m := if_pos (.inl rfl)
theorem note_found : Second.found (note S sp bz u z m) 2 (S, 0) = some 0 := by
  simp [Second.found, note, Note.id, Note.roles, rr]
end

variable {mac : Mac} {q : Party} {act : Bool} {K : Keys} {S key M : Bytes} {r₀ r : Protocol.AttemptRec etaMac} {k₀ k : Protocol.NonceRec}
  {N : Notes} {st : MState} {σ : Sig}
/-- The notes of both signers, E₂'s approval and the last MAC made, with no forgery noted. -/
structure Noted (S key : Bytes) (N : Notes) (n₁ n₂ : Note) (ap : List ((Bytes × nunatak.Roles) × Bool)) (last : List (Bytes × String × Bytes)) :
    Prop where
  first : N.party 1 = n₁
  second : N.party 2 = n₂
  approvals : N.approvals 2 = ap
  names : N.names.attempt (S, 0) = 0
  link : N.link S = key
  clean : N.forged = false
  sealed : ∀ e ∈ last, e ∈ N.sealed
/-- The attempt's record in the model holds the values r₀ and k₀. -/
structure Holding (r₀ : Protocol.AttemptRec etaMac) (k₀ : Protocol.NonceRec) (st : MState) (r : Protocol.AttemptRec etaMac)
    (k : Protocol.NonceRec) : Prop where
  find : st.find 0 = some (r, k)
  same : SameR r₀ r ∧ SameN k₀ k
  roles : k.roles = Equiv.refl _
theorem Dealt.same (D : Dealt K r₀ k₀) (a : SameR r₀ r) (b : SameN k₀ k) : Dealt K r k := by
  obtain ⟨a₁, -, a₃, a₄, a₅, a₆, a₇⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  exact ⟨by rw [b₂, b₃]; exact D.g, by rw [a₃, a₄, a₅, b₂]; exact D.masked,
    by rw [a₁, a₃, a₄, a₆, a₇, b₂, b₃]; exact D.tags, by rw [a₁, b₁]; exact D.keys⟩
theorem Passing.same (P : Passing K r₀ k₀ M σ) (a : SameR r₀ r) (b : SameN k₀ k) : Passing K r k M σ := by
  unfold Passing at *; rw [a.2.2.1, b.1, b.2.1]; exact P
theorem same_ch (a : SameR r₀ r) (b : SameN k₀ k) : trueCh K r k M = trueCh K r₀ k₀ M := by
  unfold trueCh; rw [a.2.2.1, b.2.1]
theorem same_msgs (a : SameR r₀ r) (b : SameN k₀ k) : (r.eta 0, (r.tag 0).2.2) = (r₀.eta 0, (r₀.tag 0).2.2) ∧
    msg2 K r k M = msg2 K r₀ k₀ M ∧ msg3 K r k M = msg3 K r₀ k₀ M ∧ msg4 K r k M = msg4 K r₀ k₀ M := by
  have t (c i) : proverTag r c i = proverTag r₀ c i := by simp only [proverTag, a.1, a.2.2.2.2.2.2]
  simp only [msg2, msg3, msg4, same_ch a b, v_same a b, t, a.2.2.1, a.2.2.2.1, a.2.2.2.2.2.2, b.2.1, and_self]
theorem free (q : Party) (ρ : Roles) (i : Role) : ¬ (⟨q, false⟩ : Corruption).At ρ i := fun h => by cases h.1
/-- No party is corrupt, or the dealer alone. -/
theorem apart [h : Fact (act = true → q = 0)] {ρ : Roles} {i : Role} (e : ρ = Equiv.refl _) (hi : i ≠ 0) :
    ¬ (⟨q, act⟩ : Corruption).At ρ i := fun x => hi (by subst e; exact x.2.symm.trans (h.out x.1))
instance : Fact (false = true → q = 0) := ⟨nofun⟩
instance : Fact (true = true → (0 : Party) = 0) := ⟨fun _ => rfl⟩
theorem Holding.put (h : Holding r₀ k₀ st r k) {r' k'} (more) (a : SameR r₀ r') (b : SameN k₀ k') :
    Holding r₀ k₀ (st.put 0 r' k' more) r' k' :=
  ⟨find_put h.find (a.2.1.trans h.same.1.2.1.symm), ⟨a, b⟩, b.1.trans (h.same.2.1.symm.trans h.roles)⟩
theorem Holding.ends (h : Holding r₀ k₀ st r k) (p : Party) : Holding r₀ k₀ (st.endSession p) r (k.endBy p) :=
  ⟨find_endSession h.find, h.same, h.roles⟩
theorem flag_same {c p t s d} (h : (((N.party p).id t).1, s, d) ∈ N.sealed) : N.flag c p t s d = N := if_neg fun x => x.2 h

variable (mac K S key M r₀ k₀)
/-- The transcript and the four messages of the attempt. -/
def log₀ : Bytes := header S 0 M
def x₁ : Bytes := Link.seal ⟨mac, key⟩ "1" (log₀ S M) (body1 (r₀.eta 0, (r₀.tag 0).2.2))
def log₁ : Bytes := log₀ S M ++ x₁ mac S key M r₀
def x₂ : Bytes := Link.seal ⟨mac, key⟩ "2" (log₁ mac S key M r₀) (body2 (msg2 K r₀ k₀ M))
def log₂ : Bytes := log₁ mac S key M r₀ ++ x₂ mac K S key M r₀ k₀
def x₃ : Bytes := Link.seal ⟨mac, key⟩ "3" (log₂ mac K S key M r₀ k₀) (body3 (msg3 K r₀ k₀ M))
def log₃ : Bytes := log₂ mac K S key M r₀ k₀ ++ x₃ mac K S key M r₀ k₀
def x₄ : Bytes := Link.seal ⟨mac, key⟩ "4" (log₃ mac K S key M r₀ k₀) (body4 (some (msg4 K r₀ k₀ M)))
def m₁ : Bytes := frame 1 [0 :: (S ++ le 4 0 ++ le 4 (x₁ mac S key M r₀).length ++ x₁ mac S key M r₀)]
variable {mac K S key M r₀ k₀}

theorem call_sign [Fact (act = true → q = 0)] {ctx msg n₂ ap} (hc : ctx.length ≤ 255) (hM : M = formatted ctx msg)
    (n : Noted S key N (note S false false false none 0) n₂ ap []) (h : Holding r₀ k₀ st r k)
    (a : r.message 0 = none) (b : k.spent 0 = false) (d : k.live 0 = none) :
    ∃ N' st' r' k', sem (model ⟨q, act⟩ K) (sign mac 1 rr ctx msg 1) N st = pure ((.ok (m₁ mac S key M r₀), N'), st') ∧
      Noted S key N' (note S false true true (some ⟨M, 1, rr, [.started 0 (log₁ mac S key M r₀)], false⟩) 1) n₂ ap
        [(S, "1", log₀ S M ++ body1 (r₀.eta 0, (r₀.tag 0).2.2))] ∧ Holding r₀ k₀ st' r' k' ∧
      r'.message 0 = some M ∧ r'.sent1 = some (r₀.eta 0, (r₀.tag 0).2.2) ∧ k'.live 0 = some 0 ∧ k'.spent 0 = false ∧
      r'.message 1 = r.message 1 ∧ k'.spent 1 = k.spent 1 ∧ k'.live 1 = k.live 1 ∧
      N'.sealed.length = N.sealed.length + 1 := by
  have h' := h.ends 1
  let N₁ := N.upd 1 fun _ => note S false false false (some ⟨M, 1, rr, [], false⟩) 0
  have A : Answers (model ⟨q, act⟩ K) ⟨q, act⟩ K 1 N₁ (st.endSession 1) 0 r (k.endBy 1) 0 :=
    ⟨by simpa [N₁, n.names] using h'.find, by rw [h'.roles]; rfl, apart h'.roles (by decide), fun _ _ => rfl⟩
  have E := startOne_eq (mac := mac) (msg := M) A a (by simp [NonceRec.endBy, b, d]) (by simp [NonceRec.endBy, d])
  have pk : picks (note S false false false (some ⟨M, 1, rr, [], false⟩) 0) ⟨M, 1, rr, [], false⟩ = [0] := by
    simp [picks, note, Note.spent, Note.busy, Note.roles, Note.Named]
  obtain ⟨e₁, -⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have id' : (N₁.party 1).id 0 = (S, 0) := by simp [N₁]
  have j' : N₁.names.attempt (S, 0) = 0 := n.names
  have lk : N₁.linkAt mac 1 0 = ⟨mac, key⟩ := by simp [N₁, Notes.linkAt, n.link]
  have x : step1 (K.at r (k.endBy 1)) (N₁.linkAt mac 1 0) (header S 0 M) = x₁ mac S key M r₀ := by
    rw [lk, step1, e₁]; rfl
  refine ⟨(startOut mac ⟨q, act⟩ K 1 r (k.endBy 1) N₁ (st.endSession 1) M 0).1.2, _, _, _, ?_, ?_, h'.put [] (r' := { r with message := update r.message 0 (some M), sent1 := some (r.eta 0, (r.tag 0).2.2) })
    (k' := (k.endBy 1).serve 0 (some 0)) h.same.1 h.same.2, by simp, congrArg some e₁, by simp [NonceRec.serve],
    by simp [NonceRec.serve, NonceRec.endBy, b, d], by simp, by simp [NonceRec.serve, NonceRec.endBy, h.roles, roleOf],
    by simp [NonceRec.serve, NonceRec.endBy, h.roles, roleOf], rfl⟩
  · unfold sign
    rw [if_neg (by simp [Valid, rr]), if_neg (by simp [rr]),
      sem_bind_ok _ _ _ (sem_endSession _ N st 1 (model_abandon _ K 1)), if_neg (by omega), sem_bind_ok _ _ _ (sem_change' ..), upd_upd, show N.upd 1 _ = N₁ by
      simp only [N₁, Notes.upd, Function.comp, n.first, note_finish, hM]; rfl]
    have s : sem (model ⟨q, act⟩ K) (startSet mac 1) N₁ (st.endSession 1) = pure (Outcome.after (fun y => .ok [y])
        (startOut mac ⟨q, act⟩ K 1 r (k.endBy 1) N₁ (st.endSession 1) M 0)) := by
      unfold startSet
      rw [sem_bind_ok _ _ _ (sem_me ..)]
      simp only [N₁, upd_party, note_session, pk, List.length_singleton, lt_irrefl, if_false, List.mapM_cons, List.mapM_nil,
        pure_bind]
      exact sem_after E fun _ _ _ => rfl
    rw [sem_bind_ok _ _ _ (s.trans rfl), if_neg (by simp)]
    simp only [startOut, id', j', x, if_neg (apart (q := q) (act := act) (i := 2) h'.roles (by decide))]
    rfl
  · simp only [startOut, id', x]
    refine ⟨?_, ?_, n.approvals, n.names, n.link, n.clean, by simp [log₀, e₁]⟩
    · simp only [N₁, upd_party, seal_party, note_use]; rfl
    · simp only [N₁, upd_party_ne _ _ _ (show (2 : Party) ≠ 1 by decide), seal_party]; exact n.second

theorem sem_orEnd_ok {α : Type} {h : Host} {p : Party} {x : Run α} {a N' st'} (e : sem h x N st = pure ((.ok a, N'), st')) :
    sem h (orEnd p x) N st = pure ((.ok a, N'), st') := by rw [sem_orEnd, e]; rfl
/-- The end of cosign, after its tests. -/
def rest (mac : Mac) (c : Corruption) (items : List Item) : Wire.Run Bytes := do
  let out ← orEnd 2 (items.mapM (cosignItem mac c 2 0))
  if ∃ s ∈ (← me 2).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none then endSession 2
  pure (frame 0 out.flatten)
theorem one_item {c : Corruption} {i : Item} {l N' st'} (e : sem (model ⟨q, act⟩ K) (cosignItem mac c 2 0 i) N st = pure ((.ok l, N'), st')) :
    sem (model ⟨q, act⟩ K) (rest mac c [i]) N st =
      if ∃ s ∈ (N'.party 2).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none
      then pure ((.ok (frame 0 l), N'.upd 2 Note.finish), st'.endSession 2) else pure ((.ok (frame 0 l), N'), st') := by
  have m : sem (model ⟨q, act⟩ K) ([i].mapM (cosignItem mac c 2 0)) N st = pure ((.ok [l], N'), st') := by
    simp only [List.mapM_cons, List.mapM_nil, pure_bind]
    rw [sem_bind_ok _ _ _ e]; rfl
  unfold rest
  rw [sem_bind_ok _ _ _ (sem_orEnd_ok m), sem_bind_ok _ _ _ (sem_me ..)]
  split
  · rw [sem_bind_ok _ _ _ (sem_endSession _ _ _ 2 (model_abandon _ K 2))]; simp
  · simp
theorem forgets {α : Type} {h : Host} {p : Party} {x : Run α} {e N' st'} (E : sem h x N st = pure ((e, N'), st')) :
    sem h (thenForget p x) N st = pure ((e, N'.upd p Note.forget), st') := by rw [Code.sem_forgets, E]; rfl
/-- The start of attempt 0 of the batch S. -/
abbrev startItem (S x : Bytes) : Item := ⟨0, 0, some (S, 0), x⟩
/-- E₂ opens a session on its message M' for a first message. -/
theorem cosign_first {c : Corruption} {M' n₁ ap last} (hS : S.length = 64) (n : Noted S key N n₁ (note S false false false none 0) ap last) :
    sem (model ⟨q, act⟩ K) (cosignFrame mac c 2 0 true M' rr (m₁ mac S key M r₀)) N st = sem (model ⟨q, act⟩ K)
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
theorem gate_first {M' n₁ last x} (n : Noted S key N n₁ (note S false false false none 0) [((M', rr), false)] last) :
    Second.gate (N.upd 2 fun _ => note S false false false (some ⟨M', 0, rr, [], false⟩) 0) 2 0 (startItem S x)
      ⟨M', 0, rr, [], false⟩ = .ok 0 := by
  simp [Second.gate, Second.isReleased, n.approvals, note_found, note_named, -List.getElem!_eq_getElem?_getD]
theorem call_answer [Fact (act = true → q = 0)] {n₁} (hS : S.length = 64) (D : Dealt K r₀ k₀) (n : Noted S key N n₁ (note S false false false none 0) [((M, rr), false)]
      [(S, "1", log₀ S M ++ body1 (r₀.eta 0, (r₀.tag 0).2.2))]) (h : Holding r₀ k₀ st r k) (a : r.message 0 = some M)
    (s : r.sent1 = some (r₀.eta 0, (r₀.tag 0).2.2)) (b : r.message 1 = none) (d : k.spent 1 = false) (e : k.live 1 = none) :
    ∃ N' st' r' k', sem (model ⟨q, act⟩ K) (cosign mac ⟨q, act⟩ 2 0 true M rr (m₁ mac S key M r₀)) N st =
        pure ((.ok (frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)]), N'), st') ∧
      Noted S key N' n₁ (note S false true true (some ⟨M, 0, rr, [.answered 0 (log₂ mac K S key M r₀ k₀)], false⟩) 0) [((M, rr), false)]
        [(S, "2", log₁ mac S key M r₀ ++ body2 (msg2 K r₀ k₀ M))] ∧ Holding r₀ k₀ st' r' k' ∧
      r'.message 0 = some M ∧ k'.live 0 = k.live 0 ∧ k'.spent 0 = k.spent 0 ∧ r'.sent2 = some (msg2 K r₀ k₀ M) ∧
      r'.message 1 = some M ∧ r'.challenge 1 = some (trueCh K r₀ k₀ M) ∧ k'.live 1 = some 0 ∧ k'.spent 1 = false := by
  have h' := h.ends 2
  obtain ⟨e₁, e₂, -⟩ := same_msgs (K := K) (M := M) h'.same.1 h'.same.2
  let N₂ := N.upd 2 fun _ => note S false false false (some ⟨M, 0, rr, [], false⟩) 0
  have id' : (N₂.party 2).id 0 = (S, 0) := by simp [N₂]
  have lk : N₂.linkAt mac 2 0 = ⟨mac, key⟩ := by simp [N₂, Notes.linkAt, n.link]
  have x : x₁ mac S key M r₀ = step1 (K.at r (k.endBy 2)) ⟨mac, key⟩ (header S 0 M) := by rw [step1, e₁]; rfl
  have E := Second.answerItem_eq (model ⟨q, act⟩ K) mac ⟨q, act⟩ (N := N₂) (K := K) (c' := ⟨q, act⟩) (j := 0)
    (i := startItem S (x₁ mac S key M r₀)) (z := ⟨M, 0, rr, [], false⟩)
    (by simp [N₂]) (gate_first n) (by rw [id']; exact n.names.symm) h'.find (by rw [h'.roles]; rfl) b
    (by simp [NonceRec.endBy, d, e]) (apart h'.roles (by decide)) (fun _ _ => rfl)
    fun _ _ => ⟨(if_neg (apart h'.roles (by decide))).trans (s.trans (congrArg some (reads.one ..).symm)), .inr a⟩
  have two := honest2 ⟨mac, key⟩ (header S 0 M) M (D.same h'.same.1 h'.same.2)
  rw [← x, e₂, same_ch h'.same.1 h'.same.2] at two
  have m : Second.message2 K r (k.endBy 2) (trueCh K r₀ k₀ M) = msg2 K r₀ k₀ M := by
    rw [← e₂, ← same_ch h'.same.1 h'.same.2]; rfl
  have heard : Second.heard N₂ mac ⟨q, act⟩ 2 0 "1" 832 (header S 0 M) (x₁ mac S key M r₀) = N₂ := by
    unfold Second.heard
    rw [flag_same, ite_self]
    simpa [N₂, x₁, Link.seal, log₀] using n.sealed _ (List.mem_singleton_self _)
  simp only [Second.answerOut, id', lk, two, heard, m] at E
  have first : sem (model ⟨q, act⟩ K) (check mac ⟨q, act⟩ 2 throw 0 "1" 832 (header S 0 M) (x₁ mac S key M r₀))
      (N.upd 2 fun _ => note S false false false none 0) (st.endSession 2) =
      pure ((.ok (), N.upd 2 fun _ => note S false false false none 0), st.endSession 2) := by
    rw [Second.sem_check', if_neg (by simp [x₁]), if_neg (not_not.2 (by
      rw [show Notes.linkAt _ mac 2 0 = ⟨mac, key⟩ by simp [Notes.linkAt, n.link]]; exact sealed_seal ..)), flag_same]
    simpa [x₁, Link.seal, log₀] using n.sealed _ (List.mem_singleton_self _)
  have I := cosign_first (mac := mac) (q := q) (act := act) (K := K) (M := M) (r₀ := r₀) (st := st) (c := ⟨q, act⟩) (M' := M) hS n
  rw [sem_bind_ok _ _ _ first, sem_bind_ok _ _ _ (sem_change' ..), upd_upd] at I
  replace I := I.trans (one_item ((Second.cosignItem_start _ _ _ rfl).trans (sem_bind_ok _ _ _ E)))
  rw [if_neg (by simp [N₂])] at I
  refine ⟨_, _, _, _, forgets I, ?_,
    h'.put _ h.same.1 h.same.2, by simpa using a, by simp [NonceRec.serve, NonceRec.endBy, h.roles, roleOf],
    by simp [NonceRec.serve, NonceRec.endBy, h.roles, roleOf], rfl, by simp, by simp, by simp [NonceRec.serve],
    by simp [NonceRec.serve, NonceRec.endBy, d, e]⟩
  refine ⟨?_, ?_, n.approvals, n.names, n.link, n.clean, by simp [log₁, log₀]⟩
  · simp only [N₂, upd_party_ne _ _ _ (show (1 : Party) ≠ 2 by decide), seal_party]; exact n.first
  · simp [N₂, log₂, log₁, log₀, x₂, note_forget]
theorem answers_one {u : Stage} (hu : u.attempt ≠ none) (k body) : AnswersAll [u] [⟨k, 0, none, body⟩] := by
  refine ⟨by simp, fun pos => ?_⟩
  cases pos <;> simp [hu]
theorem signing_opens {h : Host} {c p z reply i y N' st'} (hz : (N.party p).session = some z) (hr : readItems false reply = some [i])
    (all : AnswersAll z.steps [i]) (e : sem h (signingItem mac c p i) N st = pure ((.ok ([y], true, none), N'), st')) :
    sem h (signing mac c p reply) N st = pure ((.ok (false, frame 0 [y]), N'.upd p Note.forget), st') := by
  unfold signing
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  simp only [hz, hr]
  refine forgets (sem_orEnd_ok ?_)
  rw [if_neg (not_not.2 all)]
  simp only [List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]
  rw [sem_bind_ok _ _ _ e]
  simp
theorem signing_ends {c p z reply i b N' st'} (hz : (N.party p).session = some z) (hr : readItems false reply = some [i])
    (all : AnswersAll z.steps [i])
    (e : sem (model ⟨q, act⟩ K) (signingItem mac c p i) N st = pure ((.ok ([], false, some b), N'), st')) :
    sem (model ⟨q, act⟩ K) (signing mac c p reply) N st =
      pure ((.ok (true, b), (N'.upd p Note.finish).upd p Note.forget), st'.endSession p) := by
  unfold signing
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  simp only [hz, hr]
  refine forgets (sem_orEnd_ok ?_)
  rw [if_neg (not_not.2 all)]
  simp only [List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]
  rw [sem_bind_ok _ _ _ e]
  simp only [List.filterMap_cons, List.filterMap_nil, List.getLast?_singleton]
  exact sem_bind_ok _ _ _ (sem_endSession _ _ _ p (model_abandon _ K p))
theorem call_open [Fact (act = true → q = 0)] {n₂ ap} (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noted S key N (note S false true true (some ⟨M, 1, rr, [.started 0 (log₁ mac S key M r₀)], false⟩) 1) n₂ ap
      [(S, "2", log₁ mac S key M r₀ ++ body2 (msg2 K r₀ k₀ M))]) (h : Holding r₀ k₀ st r k) (a : r.message 0 = some M)
    (b : k.live 0 = some 0) (d : k.spent 0 = false) (s : r.sent2 = some (msg2 K r₀ k₀ M)) :
    ∃ N' st' r' k', sem (model ⟨q, act⟩ K) (signing mac ⟨q, act⟩ 1 (frame 0 [item 3 0 (x₂ mac K S key M r₀ k₀)])) N st =
        pure ((.ok (false, frame 0 [item 1 0 (x₃ mac K S key M r₀ k₀)]), N'), st') ∧
      Noted S key N' (note S true false true (some ⟨M, 1, rr, [.opened 0 (log₃ mac K S key M r₀ k₀) (msg2 K r₀ k₀ M).2.2], false⟩) 1)
        n₂ ap [(S, "3", log₂ mac K S key M r₀ k₀ ++ body3 (msg3 K r₀ k₀ M))] ∧ Holding r₀ k₀ st' r' k' ∧
      r'.message 0 = some M ∧ r'.challenge 0 = some (trueCh K r₀ k₀ M) ∧ r'.topHeard = some (msg2 K r₀ k₀ M).2.2 ∧
      k'.live 0 = some 0 ∧ k'.spent 0 = true ∧ r'.sent3 = some (msg3 K r₀ k₀ M) ∧ r'.message 1 = r.message 1 ∧
      r'.challenge 1 = r.challenge 1 ∧ k'.live 1 = k.live 1 ∧ k'.spent 1 = k.spent 1 := by
  obtain ⟨-, e₂, e₃, -⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have id' : ((N.taken 1 0).party 1).id 0 = (S, 0) := by simp [n.first]
  have j' : (N.taken 1 0).names.attempt (S, 0) = 0 := n.names
  have lk : (N.taken 1 0).linkAt mac 1 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.first]
  have A : Answers (model ⟨q, act⟩ K) ⟨q, act⟩ K 1 (N.taken 1 0) st 0 r k 0 :=
    ⟨by rw [id', j']; exact h.find, by rw [h.roles]; rfl, apart h.roles (by decide), fun _ _ => rfl⟩
  have E := openItem_eq (mac := mac) (c := ⟨q, act⟩) (pos := 0) (log := log₁ mac S key M r₀) (x := x₂ mac K S key M r₀ k₀) A a
    (by rw [id', j']; exact b) d (by simp [n.first]) fun _ _ => (if_neg (apart h.roles (by decide))).trans (s.trans (congrArg some (reads.two ..).symm))
  have three := honest3 ⟨mac, key⟩ (log₁ mac S key M r₀) M (D.same h.same.1 h.same.2) H (P.same h.same.1 h.same.2)
  rw [e₂, e₃, same_ch h.same.1 h.same.2] at three
  have m : (((K.at r k).v (trueCh K r₀ k₀ M).2.2 0, proverTag r (trueCh K r₀ k₀ M).2.2 0) : Msg3) = msg3 K r₀ k₀ M := by
    rw [← e₃, ← same_ch h.same.1 h.same.2]; rfl
  have fl : (N.taken 1 0).flag ⟨q, act⟩ 1 0 "2" (log₁ mac S key M r₀ ++ (x₂ mac K S key M r₀ k₀).take 3872) = N.taken 1 0 :=
    flag_same (by simpa [n.first, x₂, Link.seal] using n.sealed _ (List.mem_singleton_self _))
  simp only [openOut, id', j', lk, show step3 _ _ _ _ (x₂ mac K S key M r₀ k₀) = _ from three, fl, m] at E
  have I := signingItem_open (i := ⟨3, 0, none, x₂ mac K S key M r₀ k₀⟩) (by simp [n.first, Note.steps]) rfl E
  refine ⟨_, _, _, _, signing_opens (congrArg Note.session n.first)
    (read_frame false 0 (by simp) (read_item false 3 (by simp) (by simp) _ (by simp [x₂]))) (answers_one (by exact nofun) _ _)
    (I.trans rfl), ?_, h.put _ h.same.1 h.same.2, a, by simp, rfl, b, by simp [NonceRec.spend], rfl, rfl, by simp,
    rfl, by simp [NonceRec.spend]⟩
  refine ⟨?_, ?_, n.approvals, n.names, n.link, n.clean, by simp [log₂]⟩
  · simp only [upd_party, seal_party, n.first, note_steps, note_drop, Option.map_some, note_forget]; rfl
  · simp only [upd_party_ne _ _ _ (show (2 : Party) ≠ 1 by decide), seal_party]; exact n.second
theorem call_test [Fact (act = true → q = 0)] {n₁} (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noted S key N n₁ (note S false true true (some ⟨M, 0, rr, [.answered 0 (log₂ mac K S key M r₀ k₀)], false⟩) 0) [((M, rr), false)]
      [(S, "3", log₂ mac K S key M r₀ k₀ ++ body3 (msg3 K r₀ k₀ M))]) (h : Holding r₀ k₀ st r k) (a : r.message 1 = some M)
    (a' : r.challenge 1 = some (trueCh K r₀ k₀ M)) (b : k.live 1 = some 0) (d : k.spent 1 = false)
    (s : r.sent3 = some (msg3 K r₀ k₀ M)) :
    ∃ N' st' r' k' n₂ ap, sem (model ⟨q, act⟩ K) (cosign mac ⟨q, act⟩ 2 0 true M rr (frame 0 [item 1 0 (x₃ mac K S key M r₀ k₀)])) N st =
        pure ((.ok (frame 0 [item 4 0 (x₄ mac K S key M r₀ k₀)]), N'), st') ∧
      Noted S key N' n₁ n₂ ap [(S, "4", log₃ mac K S key M r₀ k₀ ++ body4 (some (msg4 K r₀ k₀ M)))] ∧ Holding r₀ k₀ st' r' k' ∧
      r'.message 0 = r.message 0 ∧ r'.challenge 0 = r.challenge 0 ∧ r'.topHeard = r.topHeard ∧ k'.live 0 = k.live 0 ∧
      k'.spent 0 = k.spent 0 ∧ r'.sent4 = some (some (msg4 K r₀ k₀ M)) := by
  obtain ⟨-, -, e₃, e₄⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have rd : read3 (x₃ mac K S key M r₀ k₀) = some (msg3 K r₀ k₀ M) := reads.three ..
  have E := Second.cosignItem_eq (model ⟨q, act⟩ K) mac ⟨q, act⟩ (N := N) (K := K) (c' := ⟨q, act⟩) (j := 0) (p := 2) (t := 0)
    (k := 0) (i := ⟨1, 0, none, x₃ mac K S key M r₀ k₀⟩) (log := log₂ mac K S key M r₀ k₀) (by simp) (by simp [n.second, Note.steps])
    (by simp [n.second, n.names]) h.find (by rw [h.roles]; rfl) a a' b d (apart h.roles (by decide)) (fun _ _ => rfl) (fun x => by cases x)
    fun _ _ _ => (if_neg (apart h.roles (by decide))).trans (s.trans (by rw [rd]; rfl))
  have D' := D.same h.same.1 h.same.2
  have four := honest4 ⟨mac, key⟩ (log₂ mac K S key M r₀ k₀) M D' H (P.same h.same.1 h.same.2)
  have m : Second.message4 K r k (trueCh K r k M) (msg3 K r k M) = some (msg4 K r k M) :=
    if_pos (passing_facts M D' H (P.same h.same.1 h.same.2)).2.1
  rw [e₃, e₄, same_ch h.same.1 h.same.2] at four m
  have id' : ((N.taken 2 0).party 2).id 0 = (S, 0) := by simp [n.second]
  have lk : (N.taken 2 0).linkAt mac 2 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.second]
  have rel : Second.isReleased (N.taken 2 0) 2 0 = false := by simp [Second.isReleased, n.second, n.approvals]
  have heard : Second.heard ((N.taken 2 0).upd 2 (·.drop 0)) mac ⟨q, act⟩ 2 0 "3" 8155 (log₂ mac K S key M r₀ k₀)
      (x₃ mac K S key M r₀ k₀) = (N.taken 2 0).upd 2 (·.drop 0) := by
    unfold Second.heard
    rw [flag_same, ite_self]
    simpa [n.second, x₃, Link.seal] using n.sealed _ (List.mem_singleton_self _)
  have fresh : ((N.taken 2 0).party 2).spent 0 = false := by simp [n.second]
  simp only [Second.answeredOut, Second.testOut, fresh, rel, id', lk, show step4 _ _ _ _ (x₃ mac K S key M r₀ k₀) = _ from four, heard,
    rd, Option.getD_some, m, OfNat.one_ne_ofNat, if_false, ne_eq, not_true, Bool.false_eq_true, if_true] at E
  have I := one_item E
  rw [if_pos ⟨_, by simp [n.second]; rfl, rfl, by simp [Stage.attempt]⟩] at I
  refine ⟨_, _, _, _, _, _, forgets (Eq.trans ?_ I), ⟨?_, rfl, rfl, n.names, n.link, n.clean, by simp [log₃]⟩,
    Holding.ends (h.put _ (by exact h.same.1) (by exact h.same.2)) 2, rfl, rfl, rfl, by simp [NonceRec.spend, NonceRec.serve, NonceRec.endBy, h.roles, roleOf],
    by simp [NonceRec.spend, NonceRec.serve, NonceRec.endBy, h.roles, roleOf], rfl⟩
  · unfold cosignFrame
    dsimp only
    rw [if_neg (by simp), read_frame true 0 (by simp) (read_item true 1 (by simp) (by simp) _ (by simp [x₃])), Option.elim_some,
      sem_bind_ok _ _ _ (sem_orEnd_ok (sem_pure ..))]
    rw [if_neg (by simp [frame]), sem_bind_ok _ _ _ (sem_me ..)]
    simp only [n.second, note_session, ne_eq, not_true, or_self, if_false]
    rfl
  · simp only [seal_party, Second.releasing_party_ne _ _ _ (show (1 : Party) ≠ 2 by decide),
      upd_party_ne _ _ _ (show (1 : Party) ≠ 2 by decide)]
    exact n.first
theorem call_finish [Fact (act = true → q = 0)] {n₂ ap} (D : Dealt K r₀ k₀) (H : Shared K) (P : Passing K r₀ k₀ M σ)
    (n : Noted S key N (note S true false true (some ⟨M, 1, rr, [.opened 0 (log₃ mac K S key M r₀ k₀) (msg2 K r₀ k₀ M).2.2], false⟩) 1)
      n₂ ap [(S, "4", log₃ mac K S key M r₀ k₀ ++ body4 (some (msg4 K r₀ k₀ M)))]) (h : Holding r₀ k₀ st r k)
    (a : r.message 0 = some M) (a' : r.challenge 0 = some (trueCh K r₀ k₀ M)) (a'' : r.topHeard = some (msg2 K r₀ k₀ M).2.2)
    (b : k.live 0 = some 0) (d : k.spent 0 = true) (s : r.sent4 = some (some (msg4 K r₀ k₀ M))) :
    ∃ N' st', sem (model ⟨q, act⟩ K) (signing mac ⟨q, act⟩ 1 (frame 0 [item 4 0 (x₄ mac K S key M r₀ k₀)])) N st =
      pure ((.ok (true, sigBytes σ), N'), st') ∧ N'.forged = false := by
  obtain ⟨-, e₂, -, e₄⟩ := same_msgs (K := K) (M := M) h.same.1 h.same.2
  have id' : ((N.taken 1 0).party 1).id 0 = (S, 0) := by simp [n.first]
  have j' : (N.taken 1 0).names.attempt (S, 0) = 0 := n.names
  have lk : (N.taken 1 0).linkAt mac 1 0 = ⟨mac, key⟩ := by simp [Notes.linkAt, n.link, n.first]
  have A : Answers (model ⟨q, act⟩ K) ⟨q, act⟩ K 1 (N.taken 1 0) st 0 r k 0 :=
    ⟨by rw [id', j']; exact h.find, by rw [h.roles]; rfl, apart h.roles (by decide), fun _ _ => rfl⟩
  have rd : read4 (msg2 K r₀ k₀ M).2.2 (x₄ mac K S key M r₀ k₀) = some (msg4 K r₀ k₀ M) := read_msg4 ..
  have E := finishItem_eq (mac := mac) (c := ⟨q, act⟩) (log := log₃ mac K S key M r₀ k₀) (x := x₄ mac K S key M r₀ k₀) A a a' a''
    (by rw [id', j']; exact b) d (fun x => by simp [x₄] at x)
    fun m _ _ _ e => (if_neg (apart h.roles (by decide))).trans (s.trans (by rw [← e, rd]))
  have five := honest5 ⟨mac, key⟩ (log₃ mac K S key M r₀ k₀) M (D.same h.same.1 h.same.2) H (P.same h.same.1 h.same.2)
  rw [e₂, e₄, same_ch h.same.1 h.same.2] at five
  have fl : (N.taken 1 0).flag ⟨q, act⟩ 1 0 "4" (log₃ mac K S key M r₀ k₀ ++
      (x₄ mac K S key M r₀ k₀).take ((x₄ mac K S key M r₀ k₀).length - 32)) = N.taken 1 0 :=
    flag_same (by simpa [n.first, x₄, Link.seal] using n.sealed _ (List.mem_singleton_self _))
  simp only [finishOut, lk, show step5 _ _ _ _ _ _ (x₄ mac K S key M r₀ k₀) = _ from five, fl] at E
  have I := signingItem_release (i := ⟨4, 0, none, x₄ mac K S key M r₀ k₀⟩) (by simp [n.first, Note.steps]) rfl E
  exact ⟨_, _, signing_ends (congrArg Note.session n.first)
    (read_frame false 0 (by simp) (read_item false 4 (by simp) (by simp) _ (by simp [x₄]))) (answers_one (by exact nofun) _ _)
    (I.trans rfl), n.clean⟩

end Refine.Nunatak.Witness
