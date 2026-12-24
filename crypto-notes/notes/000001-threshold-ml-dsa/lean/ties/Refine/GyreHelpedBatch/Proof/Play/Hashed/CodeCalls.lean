import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
/-! # Requests to the crate leave the coins of key generation alone -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {α β : Type}

/-- The moves that can ask for a coin of key generation. -/
def keyCoin : Move c.p lock → Bool | .coin (.inr _, _) | .toss (.inr _) => true | _ => false
abbrev NoKeyCoin (p : Steps c α) : Prop := p.Calls (Sum.elim keyCoin fun _ => false) 0
theorem NoKeyCoin.bind {p : Steps c α} {f : α → Steps c β} (h : NoKeyCoin p) (h' : ∀ a, NoKeyCoin (f a)) : NoKeyCoin (p >>= f) := Prog.Calls.bind_le h h' le_rfl
theorem calm_play {mv : Move c.p lock} (h : keyCoin mv = false) : NoKeyCoin (play mv) := Prog.Calls.call_zero (x := (Sum.inl mv : Call c)) h 0
theorem calm_look (z) : NoKeyCoin (look (c := c) z) := Prog.Calls.call_zero rfl 0
theorem calm_keep (r z) : NoKeyCoin (keep (c := c) r z) := Prog.Calls.call_zero rfl 0
theorem calm_moves {p : Moves c α} (h : p.Calls keyCoin 0) : NoKeyCoin (moves p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => (ih r ((h.2 r).mono (Nat.sub_le _ _))).mono (Nat.zero_le _)⟩
theorem calm_fetch (r : Run c.p) (l) : NoKeyCoin (fetch r l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact NoKeyCoin.bind (by split; exacts [calm_keep .., calm_look _]) fun _ => ih.map
theorem calm_hashed (k : Notes c) (z) : NoKeyCoin (hashed k z) := (calm_look _).bind fun _ => trivial
theorem calm_ite {P : Prop} [Decidable P] {p p' : Steps c α} (h : NoKeyCoin p) (h' : NoKeyCoin p') : NoKeyCoin (if P then p else p') := by split <;> assumption
variable (key : Keys c) (n : ℕ) (e : Entry c) (k : Notes c) (b : Bytes)
theorem calm_hear : NoKeyCoin (hear key n e k b) := by
  have taken (O e v) : (Entry.taken O key n e v).Calls keyCoin 0 := quiet_seq rfl fun _ => trivial
  have one (O k) : (Play.hear O key n e k b).Calls keyCoin 0 := by
    unfold Play.hear
    dsimp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      first
      | trivial
      | exact (taken _ _ _).map
      | exact quiet_seq rfl fun _ => trivial
      | exact quiet_seq rfl fun _ => (taken _ _ _).map
  unfold hear
  dsimp only
  split_ifs <;> first
    | exact (calm_hashed ..).bind fun _ => (calm_fetch ..).bind fun _ => (calm_moves (one ..)).map
    | exact NoKeyCoin.bind trivial fun _ => (calm_fetch ..).bind fun _ => (calm_moves (one ..)).map
theorem calm_speak : NoKeyCoin (speak key n e) := by
  refine (calm_fetch ..).bind fun _ => calm_moves ?_
  unfold Play.speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact quiet_seq rfl fun _ => trivial
    | exact quiet_seq rfl fun _ => by split <;> first | trivial | exact quiet_seq rfl fun _ => trivial
theorem calm_round (ν) : NoKeyCoin (round key n e k ν b) := by
  have send (e' : Entry c) {f : _ → Steps c (Except Abort Bytes × Notes c)} (hf : ∀ r, NoKeyCoin (f r)) : NoKeyCoin (speak key n e' >>= f) :=
    (calm_speak key n e').bind hf
  unfold round
  dsimp only
  split
  · trivial
  · exact calm_ite trivial (calm_ite trivial ((calm_hashed ..).bind fun _ => (calm_play rfl).bind fun _ => send _ fun r => by split <;> trivial))
  · refine (calm_hear key n e k b).bind fun r => ?_
    split
    · refine (calm_moves ?_).bind fun _ => send _ fun r => by split <;> trivial
      unfold toss
      split
      · exact quiet_seq rfl fun _ => quiet_seq rfl fun _ => trivial
      · trivial
    · trivial
  · trivial
  · trivial
theorem calm_linked (n msg) (l : List (List Fq)) : NoKeyCoin (linked k n msg l) := by
  induction l with
  | nil => exact (calm_hashed ..).bind fun _ => trivial
  | cons x l ih => exact ih.bind fun _ => (calm_hashed ..).bind fun _ => trivial
theorem calm_coinAt (x) : NoKeyCoin (coinAt k x) := by
  unfold coinAt
  extract_lets d
  split
  swap
  · exact .pure _ _
  split
  swap
  · exact .pure _ _
  refine calm_ite (.pure _ _) ?_
  extract_lets k' rid K coin
  split
  swap
  · exact .pure _ _
  refine calm_ite (calm_play rfl).map ?_
  split
  swap
  · exact .pure _ _
  exact calm_ite (.pure _ _) ((calm_play rfl).bind fun _ => calm_ite (calm_play rfl).map (.pure _ _))
theorem calm_shim (a : Ask c) (ha) (no : ∀ mv, a ≠ .model mv) : NoKeyCoin (shim key (.inl ⟨a, ha⟩) k) := by
  have party {γ : Type} {x : Option γ} {fits room} {f : γ → Steps c _} (h : ∀ y, NoKeyCoin (f y)) : NoKeyCoin (toParty k x fits room f) := by
    unfold toParty
    split
    · exact calm_ite trivial (calm_ite (h _) trivial)
    · trivial
  have fwd {i r z n S msg replies mv held out goes} (h : keyCoin mv = false) : NoKeyCoin (forward key i r z k n S msg replies mv held out goes) :=
    (calm_play h).bind fun _ => calm_ite ((calm_linked ..).bind fun _ => (calm_fetch ..).bind fun _ => trivial) trivial
  cases a with
  | model mv => exact absurd rfl (no mv)
  | start j r t => exact calm_ite trivial ((calm_play rfl).bind fun v => by
      split
      · exact (calm_keep ..).bind fun _ => trivial
      · trivial)
  | enrol i r =>
    refine calm_ite trivial (Prog.Calls.map (calm_moves ?_))
    simp only [Play.shim]
    split
    · trivial
    split
    · split
      · exact Prog.Calls.bind_le (b := 0) (Prog.Calls.call_zero rfl 0).map (fun _ => trivial) le_rfl
      · trivial
    · trivial
  | round n b => exact party fun e => calm_round ..
  | handOff n b =>
    refine party fun e => ?_
    unfold handOff
    dsimp only
    split
    · trivial
    · exact calm_ite trivial ((calm_hashed ..).bind fun _ => (calm_fetch ..).bind fun _ => (calm_play rfl).bind fun _ => trivial)
    · trivial
  | nonce i r => exact party fun z => (calm_play rfl).bind fun _ => (calm_keep ..).bind fun _ => trivial
  | take i r b =>
    refine party fun z => ?_
    unfold take
    dsimp only
    split
    · trivial
    refine calm_ite trivial ?_
    split
    · trivial
    refine calm_ite trivial ((calm_hashed ..).bind fun _ => ?_)
    split
    · exact (calm_play rfl).bind fun _ => trivial
    · exact (calm_fetch ..).bind fun _ => calm_ite ((calm_play rfl).bind fun _ => trivial) ((calm_play rfl).bind fun _ => trivial)
  | round1 i r msg b =>
    refine party fun z => ?_
    unfold round1
    split <;> (try split) <;> (try split) <;> first | exact .pure _ _ | exact fwd rfl
  | round2 i r b =>
    refine party fun z => ?_
    unfold round2
    split <;> (try split) <;> first | exact .pure _ _ | exact fwd rfl
  | round3 i r b =>
    refine party fun z => ?_
    unfold round3
    split <;> (try split) <;> first | exact .pure _ _ | exact fwd rfl

/-! ## The table -/
variable {u : (s : Spot c) → s.V} {τ : Bool} {ω : Table c.p lock} {w : Where c} {B B' : Back c} {t t' : Trace c}
def NotKey : Oracle c.p lock → Prop | .coin (.inr _, _) => False | _ => True
/-- The coins of key generation in two tables are the same. -/
def KeyCoins (T T' : Tab c) : Prop := ∀ y tag, T' (.coin (.inr y, tag)) = T (.coin (.inr y, tag))
theorem asks_each {ok} {m : ℕ} {f : Fin m → Host c α} (h : ∀ i, AsksOnly ok (f i)) : AsksOnly ok (each m f) := by
  induction m with
  | zero => trivial
  | succ m ih => exact (h 0).bind fun _ => (ih fun i => h _).bind fun _ => trivial
theorem asks_mapM {ok} {ι : Type} {f : ι → Host c α} (h : ∀ i, AsksOnly ok (f i)) (l : List ι) : AsksOnly ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => trivial
theorem asks_ask {ok} {x : Oracle c.p lock} (h : ok x) : AsksOnly ok (ask x : Host c _) := ⟨h, fun _ => trivial⟩
theorem asks_share (a j named) : AsksOnly NotKey (shareOf a j named : Host c _) :=
  (asks_each fun _ => by split_ifs; exacts [trivial, asks_ask trivial, trivial]).bind fun _ => trivial
theorem asks_calm {mv : Move c.p lock} (h : keyCoin mv = false) (g ω s) : AsksOnly NotKey (answerAt g ω mv s) := by
  have proc (mv n) (hn : ∀ m m', mv = .toss m' → n ≠ .inr m) :
      AsksOnly NotKey (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s : Host c _) := by
    unfold procStep
    split <;> split <;> (try split) <;> (try trivial)
    · refine AsksOnly.map _ ?_
      unfold stepPlan
      dsimp only
      split
      · trivial
      split <;> first | trivial | exact (asks_ask trivial).map _
    · refine AsksOnly.map _ ?_
      unfold stepPlan
      dsimp only
      split
      · trivial
      split <;> first | trivial | exact absurd rfl (hn _ _ rfl)
    · split <;> trivial
  cases mv with
  | coin x => obtain ⟨y | y, tag⟩ := x; exacts [(asks_ask trivial).map _, by cases h]
  | oracle x => exact (asks_ask trivial).map _
  | toss n => rcases n with n | n; exacts [proc (.toss (.inl n)) (.inl n) (fun _ _ _ e => by cases e), by cases h]
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ => exact proc _ _ nofun
  | handoff n rq named =>
    simp only [answerAt, answer, answerWith]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try trivial)
    refine AsksOnly.bind (asks_mapM (fun _ => AsksOnly.bind (asks_each fun _ => ?_) fun _ => ?_) _) fun _ => ?_
    · split_ifs; exacts [trivial, asks_ask trivial, trivial]
    all_goals trivial
  | accept i lab named => simp only [answerAt, answer, answerWith]; split <;> (try split) <;> (try split) <;> trivial
  | round1 a j msg =>
    simp only [answerAt, answer, answerWith]
    split <;> (try split) <;> first | trivial | exact (asks_share ..).bind fun _ => (asks_ask trivial).bind fun _ => trivial
  | round2 a j e =>
    simp only [answerAt, answer, answerWith]
    split <;> (try split) <;> first | trivial | exact (asks_share ..).bind fun _ => (asks_ask trivial).bind fun _ => trivial
  | round3 a j psi psi' =>
    simp only [answerAt]
    split <;> (try split) <;> (try trivial)
    show AsksOnly NotKey (ite _ _ _)
    split
    · refine AsksOnly.bind ?_ fun _ => AsksOnly.bind ?_ fun _ => AsksOnly.bind ?_ fun _ => ?_
      all_goals first | trivial | exact asks_ask trivial | exact asks_share ..
    · trivial
  | _ => trivial
theorem cached_calm {P : Host c α} (al : AsksOnly NotKey P) {T T' a} (h : Go u τ (serveT (cached w) P T) t (a, T') t') : KeyCoins T T' :=
  cached_keep (fun T₁ _ => KeyCoins T T₁) (fun x T₁ _ _ _ ok _ i _ y tag => by
    rw [update_of_ne (by rintro rfl; exact ok)]; exact i y tag) al (fun _ _ => rfl) h
theorem back_calm {mv : Move c.p lock} (hm : keyCoin mv = false) {v} (h : Go u τ (back ω w mv B) t (v, B') t') : KeyCoins B.T B'.T := by
  by_cases h1 : isJoin mv
  · cases mv <;> try cases h1
    exact fun _ _ => by rw [(go_join h).1]
  by_cases h3 : third mv
  · cases mv <;> try cases h3
    obtain ⟨-, g, _, e, -⟩ := go_third h
    exact cached_calm (asks_calm rfl ..) e
  · have := ((go_back (by simpa using h1) (by simpa using h3)).1 h).2
    rw [← answerAt_eq (g := 0) (by simpa using h3)] at this
    exact cached_calm (asks_calm hm ..) this
theorem serve_calm {p : Steps c α} (hp : NoKeyCoin p) {a} (h : Go u τ (serveT (serve ω w) p B) t (a, B') t') : KeyCoins B.T B'.T := by
  induction p generalizing B t with
  | ret b => obtain ⟨-, rfl, -⟩ := serves_pure.1 h; exact fun _ _ => rfl
  | draw l k ih => obtain ⟨v, h⟩ := serves_draw.1 h; exact ih v (hp v) h
  | ask x k ih =>
    obtain ⟨v, B₁, t₁, h1, h2⟩ := serves_ask.1 h
    have r := ih v (by simpa using hp.2 v) h2
    rcases x with mv | x
    · have : keyCoin mv = false := by have := hp.1; cases e : keyCoin mv <;> simp_all
      exact fun y tag => (r y tag).trans (back_calm this h1 y tag)
    · obtain ⟨_, -, e⟩ := go_map.1 h1
      cases e; exact r
theorem served_calm {q : Query c} (no : ∀ mv h, q ≠ .inl ⟨.model mv, h⟩) {a} (h : Go u τ (served ω key k q B) t (a, B') t') : KeyCoins B.T B'.T := by
  rcases q with ⟨q, hq⟩ | z | z | z
  · exact serve_calm (calm_shim key k q hq fun mv e => no mv (e ▸ hq) (by subst e; rfl)) h
  · exact serve_calm (calm_hashed k z) h
  · exact serve_calm (calm_look _).map h
  · simp only [served, streamAt] at h
    split at h
    · obtain ⟨⟨_, B₁⟩, _, h1, h⟩ := go_bind.1 h
      obtain ⟨_, _, -, h⟩ := go_bind.1 h
      cases (go_pure.1 h).1
      exact back_calm rfl h1
    · obtain ⟨⟨_, B₁⟩, _, h1, h⟩ := go_bind.1 h
      obtain ⟨_, _, -, h⟩ := go_bind.1 h
      have := serve_calm (calm_coinAt k z) h1
      split at h
      · cases (go_pure.1 h).1; exact this
      · obtain ⟨_, -, e⟩ := go_map.1 h; cases e; exact this
end Refine.GyreHelpedBatch.Play.Hashed
