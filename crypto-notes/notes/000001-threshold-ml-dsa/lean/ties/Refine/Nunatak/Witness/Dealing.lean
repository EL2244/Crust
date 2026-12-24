import Refine.Nunatak.Witness.Batch
/-! # A corrupt dealer that follows the protocol

The adversary holds the dealer's pair keys and pieces. It makes the dealer's message itself, by calls of the oracles, and
carries the signers' messages. Against the byte game's parties both signers then keep the batch. -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Alive Honest)
open _root_.Nunatak.Engine.Delivery (who)

/-- A program of the engine, with a move for each call of an oracle. -/
def viaMoves {α : Type} : Nunatak.Engine.Ask gfField etaMac α → Net α
  | .ret a => .ret a
  | .draw l k => viaMoves (k l.support_nonempty.some)
  | .ask x k => .ask (.oracle x) fun r => viaMoves (k r)
variable (Fw : Prf) (key : Key) (keys : Party → PairKey) (pieces : Party → ModPair)
/-- The dealer's message on the request in x, from its pair keys and pieces. -/
def ownDeal (x : Bytes) : Net Bytes := (readRequest (trOf key.1 key.2) (x.take (x.length - 64))).elim (pure []) fun rq => do
  let seed (J : Piece) (s : Sid) := (Fw (keys (rq.plan.roles (lacking J))) s).1
  let sid ← play' (.oracle (.sid rq))
  let (one, two) ← viaMoves (dealer key.1.2 rq sid (seed 0) (seed 1) (keyPieceAt pieces rq.plan.roles 0)
    (keyPieceAt pieces rq.plan.roles 1))
  pure (le 4 (oneLen rq.plan + 32) ++ oneBytes rq.plan one.1 ++ b32Bytes one.2 ++ twoBytes rq.plan two.1 ++ b32Bytes two.2)
/-- The calls from E₂'s answer x on. -/
def answered (roles : Roles) (x : Bytes) : Net Bool := do
  let some (.ok x) ← play' (.ask (roles 1) (slice x)) | pure false
  let x ← ownDeal Fw key keys pieces x
  let some (some x) ← play' (.dealt (roles 1) (slice x)) | pure false
  turns 43 (roles 2) (roles 1) x
/-- The network of Statement.Completes, with the dealer's message made by ownDeal. -/
def dealing (plan : nunatak.engine.Plan) (roles : Roles) : Net Bool := do
  let some (.ok x) ← play' (.begin (roles 1) plan) | pure false
  let some (.ok x) ← play' (.join (roles 2) plan.roles (slice x)) | pure false
  answered Fw key keys pieces roles x

variable {Y : Scene} {plan : nunatak.engine.Plan} {rq : Request} {B : Books} {u : U} {α β : Type} {p : Party}
theorem Goes.oracle {z} {f : Call.Reply gfField etaMac z → Net α} {Φ}
    (h : ∀ u' : U, Y.host (.inl (.inr z)) u = pure (Y.T.1 z, u') → u'.1.1.runs = u.1.1.runs → Goes Y (f (Y.T.1 z)) B u' Φ) :
    Goes Y (play' (.oracle z) >>= f) B u Φ := by
  refine .move ?_
  rw [show Y.above (.oracle z) B u = Y.host (.inl (.inr z)) u >>= fun r => pure ((r.1, B), r.2) from rfl]
  by_cases s : ∃ rq, z = .sid rq
  · obtain ⟨rq, rfl⟩ := s
    obtain ⟨u', a, -, S, -⟩ := host_sid Y u rq
    rw [a]; exact h u' a S.1.runs
  · obtain ⟨u', a, -, S⟩ := host_oracle Y u z fun rq e => s ⟨rq, e⟩
    rw [a]; exact h u' a S.1.runs
/-- A call of the digest or the MAC is under a key in l, and no call names a request. -/
def Keyed (l : List B32) : Call gfField etaMac → Prop
  | .digest k .. | .mac k _ => k ∈ l
  | .sid _ => False
  | _ => True
def KeyedBy (l : List B32) {α : Type} : Nunatak.Engine.Ask gfField etaMac α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, KeyedBy l (k b)
  | .ask x k => Keyed l x ∧ ∀ r, KeyedBy l (k r)
theorem KeyedBy.bind {l} {q : Nunatak.Engine.Ask gfField etaMac α} {f : α → Nunatak.Engine.Ask gfField etaMac β}
    (h : KeyedBy l q) (hf : ∀ a, KeyedBy l (f a)) : KeyedBy l (q >>= f) := by
  induction q with
  | ret a => exact hf a
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem under_dealer (A rq s) (a b : Sid → Seed gfField etaMac) (x y) :
    KeyedBy (keysOf 0 (a s) ++ keysOf 1 (b s)) (dealer A rq s a b x y) := by
  have k : ∀ z ∈ [(a s).linkMac, (b s).linkMac, (b s).salt], z ∈ keysOf 0 (a s) ++ keysOf 1 (b s) := fun _ => id
  unfold dealer proveFS weightsOf
  repeat' first
    | exact trivial | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨k _ (by simp), fun _ => trivial⟩
    | refine KeyedBy.bind ?_ fun _ => ?_ | dsimp only
theorem Goes.moves {D} (cor : Y.c.active = true) (q : Nunatak.Engine.Ask gfField etaMac β)
    (own : KeyedBy (keysOf 0 (Y.seed rq.plan.roles 0 (Y.name' rq)) ++ keysOf 1 (Y.seed rq.plan.roles 1 (Y.name' rq))) q)
    (t : Tidy Y rq D u) {f : β → Net α} {Φ} (h : ∀ u' : U, u'.1.1.runs = u.1.1.runs → Tidy Y rq D u' → Goes Y (f (val Y.T.1 q)) B u' Φ) :
    Goes Y (viaMoves q >>= f) B u Φ := by
  induction q generalizing u with
  | ret a => exact h u rfl t
  | draw l k ih => exact ih _ (own _) t h
  | ask x k ih =>
    refine Goes.oracle (f := fun r => viaMoves (k r) >>= f) fun u' a e => ih _ (own.2 _)
      (fun i n d => after_eq a (clean_oracle d (t i n d) ?_)) fun u'' e' => h u'' (e'.trans e)
    have x₁ := own.1
    have away {z} (y : z ∈ _) : z ∉ hidAt Y rq := fun w => (List.nodup_append.1 d).2.2 z y z (by rwa [hidAt, if_pos cor] at w) rfl
    cases x <;> first | exact away x₁ | exact x₁
variable (alive : Alive Y.K) (hon : Honest Y.c p)
include alive hon
theorem plays {len} {prog : Act β} {Φ : Option (Except (Option nunatak.Abort) β) → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Φ (some (.ok a)) B u) :
    Leaves (fun r => Φ r.1.1 r.1.2 r.2) ((play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_play, if_pos ⟨l, alive, hon⟩, Delivery.leaves_map]
  exact Delivery.leaves_mono h fun ⟨⟨_, _⟩, _⟩ ⟨_, e, h⟩ => by subst e; exact h
theorem tells {len} {prog : Act Bytes} {Ψ : Code.Said Bytes → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Ψ (some (.ok a)) B u) :
    Leaves (fun r => Ψ r.1.1 r.1.2 r.2) ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_map, Delivery.leaves_map]
  exact plays alive hon (Φ := fun a B u => Ψ (shown (a, B)).1 B u) l h
theorem draws {len} {prog : Act Bytes} {Ψ : Code.Said Bytes → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Ψ (some (.ok a)) B u) : Leaves (fun r => Ψ r.1.1 r.1.2 r.2)
      ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog >>= spare B).serve Y.host u) := by
  rw [serve_seq, Delivery.leaves_bind]
  exact Delivery.leaves_mono (tells alive hon l h) fun _ h => leaves_spare' h
theorem hides {len} {prog : Act β} {Ψ : Option (Option β) → Books → U → Prop} (l : len < 2 ^ 30)
    (h : Passes Y prog B u fun a B u => Ψ (some (some a)) B u) :
    Leaves (fun r => Ψ r.1.1 r.1.2 r.2) ((hide <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_map, Delivery.leaves_map]
  exact plays alive hon (Φ := fun a B u => Ψ (hide (a, B)).1 B u) l h
theorem Goes.gets {x} {f : Option (Option (Option Bytes)) → Net α} {Φ} (l : x.length < 2 ^ 30)
    (h : Passes Y (Batch.exchange p x) B u fun a B u => Goes Y (f (some (some a))) B u Φ) :
    Goes Y (play' (.exchange p (slice x)) >>= f) B u Φ :=
  .move (hides (Ψ := fun a B u => Goes Y (f a) B u Φ) alive hon (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
theorem Goes.begins {f : Code.Said Bytes → Net α} {Φ} (l : plan.old.val = [])
    (h : Passes Y (Batch.begin p plan) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) : Goes Y (play' (.begin p plan) >>= f) B u Φ :=
  .move (draws (Ψ := fun a B u => Goes Y (f a) B u Φ) alive hon (by rw [l]; norm_num) h)
theorem Goes.joins {f : Code.Said Bytes → Net α} {Φ x roles} (l : x.length < 2 ^ 30)
    (h : Passes Y (Batch.join p roles x) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.join p roles (slice x)) >>= f) B u Φ :=
  .move (draws (Ψ := fun a B u => Goes Y (f a) B u Φ) alive hon (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
theorem Goes.requests {f : Code.Said Bytes → Net α} {Φ x} (l : x.length < 2 ^ 30)
    (h : Passes Y (Batch.ask Y.tr p x) B u fun a B u => Goes Y (f (some (.ok a))) B u Φ) :
    Goes Y (play' (.ask p (slice x)) >>= f) B u Φ :=
  .move (tells (Ψ := fun a B u => Goes Y (f a) B u Φ) alive hon (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
theorem Goes.opens {f : Option (Option Bytes) → Net α} {Φ x} (l : x.length < 2 ^ 30)
    (h : Passes Y (Batch.dealt p x) B u fun a B u => Goes Y (f (some (some a))) B u Φ) :
    Goes Y (play' (.dealt p (slice x)) >>= f) B u Φ :=
  .move (hides (Ψ := fun a B u => Goes Y (f a) B u Φ) alive hon (slice_spec l).2 (by rw [(slice_spec l).1]; exact h))
omit hon
variable (hp : IsPlan plan rq.plan) (ok : rq.plan.Ok) (old : rq.plan.old = []) (both : ∀ j, Honest Y.c (signer rq j))
include hp ok old both in
theorem goes_on (n : ℕ) : ∀ k B u, k ≤ (Y.ex rq).T + 11 → (Y.ex rq).T + 11 < k + n → Mid Y plan rq k B u →
    Goes Y (turns n (signer rq (who (k + 1))) (signer rq (who k)) (Y.wire rq k)) B u fun a B u => a = true ∧ Over Y plan rq B u := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro k B u hk hn h
    refine .gets alive (both _) ((Y.wire_length ok k).2.trans_lt (by norm_num))
      (.mono (passes_running hp ok old hk h) fun a B u x => ?_)
    unfold Next at x
    split at x
    · rw [x.1, show who k = who (k + 1 + 1) from (sub_sub_cancel 1 _).symm]
      exact ih (k + 1) B u (by omega) (by omega) x.2
    · rw [x.1]; exact ⟨rfl, x.2⟩
omit alive in
include hp ok old in
theorem goes_deal {keys pieces D} (cor : Y.c = ⟨rq.plan.roles 0, true⟩) (t₀ : Tidy Y rq D u) (k : ∀ p ≠ rq.plan.roles 0, keys p = Y.key p ∧ pieces p = Y.K.piece p) {f : Bytes → Net α} {Φ}
    (h : ∀ u' : U, u'.1.1.runs = u.1.1.runs → Tidy Y rq D u' →
      Goes Y (f (le 4 (partOne Y rq).length ++ partOne Y rq ++ partTwo Y rq)) B u' Φ) :
    Goes Y (ownDeal Y.C.Fw (Y.K.a, image Y.K.a.2 Y.K.s) keys pieces (tagged Y rq) >>= f) B u Φ := by
  have l : (tagged Y rq).length = (requestBytes Y.tr rq).length + 64 := by simp [tagged, b32Bytes_length]
  have t : readRequest Y.tr ((tagged Y rq).take ((tagged Y rq).length - 64)) = some rq := by
    rw [l, Nat.add_sub_cancel, tagged, List.append_assoc, List.take_left' rfl]
    exact the_eq' ⟨⟨ok, hp.once⟩, rfl⟩ fun b hb => (requestBytes_inj ok hb.1.1 hb.2).symm
  have away (J : Piece) (h : J ≠ 2) : rq.plan.roles (lacking J) ≠ rq.plan.roles 0 := fun x =>
    (by decide : ∀ J : Piece, J ≠ 2 → lacking J ≠ 0) J h (rq.plan.roles.injective x)
  have y : le 4 (oneLen rq.plan + 32) ++ oneBytes rq.plan (Y.dealing rq).1.1 ++ b32Bytes (Y.dealing rq).1.2 ++
      twoBytes rq.plan (Y.dealing rq).2.1 ++ b32Bytes (Y.dealing rq).2.2 = le 4 (partOne Y rq).length ++ partOne Y rq ++ partTwo Y rq := by
    rw [partOne_length]; simp only [partOne, partTwo, List.append_assoc]
  rw [← y] at h
  unfold ownDeal
  dsimp only
  rw [show trOf Y.K.a (image Y.K.a.2 Y.K.s) = Y.tr from rfl, t, Option.elim_some, LawfulMonad.bind_assoc]
  refine .oracle fun u₁ a₁ e₁ => ?_
  rw [LawfulMonad.bind_assoc, keyPieceAt, keyPieceAt, (k _ (away 0 (by decide))).1, (k _ (away 0 (by decide))).2,
    (k _ (away 1 (by decide))).1, (k _ (away 1 (by decide))).2]
  refine .moves (by rw [cor]) _ (under_dealer ..) (fun i n d => after_eq a₁ (clean_sid old d i (t₀ i n d))) fun u₂ e₂ t₂ => ?_
  have z := h u₂ (e₂.trans e₁) t₂
  unfold Scene.dealing at z
  exact z
attribute [local irreducible] Nunatak.Engine.Delivery.Ex.tr Nunatak.Engine.Delivery.Ex.T ownDeal
theorem _root_.Refine.Nunatak.Whole.signers {ρ : Roles} (c : Y.c = ⟨ρ 0, true⟩) :
    (∀ r ≠ 0, Honest Y.c (ρ r)) ∧ ∀ r ≠ 0, ¬ Y.c.At ρ r :=
  ⟨fun r h x => by rw [c] at x; exact h (ρ.injective x.2).symm, fun r h x => by
    rw [c] at x; exact h (x.2.symm.trans (ρ.symm_apply_apply 0))⟩
include hp ok old in
theorem goes_answered {keys pieces} (c : Y.c = ⟨rq.plan.roles 0, true⟩)
    (k : ∀ p ≠ rq.plan.roles 0, keys p = Y.key p ∧ pieces p = Y.K.piece p) (a : Joined' Y plan rq B u) :
    Goes Y (answered Y.C.Fw (Y.K.a, image Y.K.a.2 Y.K.s) keys pieces rq.plan.roles (answer' Y rq)) B u fun a B u =>
      a = true ∧ Over Y plan rq B u := by
  have hon := (signers alive c).1
  refine .requests alive (hon 1 (by decide)) (by rw [answer', List.length_append, b32Bytes_length, b32Bytes_length]; omega)
    (.mono (passes_ask old a) ?_)
  rintro _ B u ⟨rfl, a⟩
  refine goes_deal hp ok old c a.tidy k fun u₂ e₂ t₂ => ?_
  have a : Asked Y plan rq (noted' Y rq) B u₂ := ⟨a.one, a.two, a.calm, e₂.trans a.runs, fun i n d =>
    let x := t₂ i n d
    ⟨⟨x.1.slips, x.1.keys, x.1.read, x.1.names, x.1.seeds, fun y => absurd (by rw [c]; exact ⟨rfl, Equiv.symm_apply_apply ..⟩) y⟩, x.2⟩⟩
  have l := twoLen_lt ok
  refine .opens alive (hon 1 (by decide)) (by simp only [List.length_append, le_length, partOne_length, partTwo_length]; omega)
    (.mono (passes_dealt hp ok old a) ?_)
  rintro _ B u ⟨rfl, a⟩
  have T := (Y.ex rq).T_cases
  have w := (Y.wire_length ok 0).2
  have both (j : Signer) : Honest Y.c (signer rq j) := hon _ ((by decide : ∀ j : Signer, roleOf j ≠ 0) j)
  refine .gets alive (hon 2 (by decide)) (by simp only [List.length_append, le_length, partTwo_length]; omega)
    (.mono (passes_joined hp ok old a) fun a B u x => ?_)
  rw [Next, if_pos (Nat.zero_le _)] at x
  rw [x.1]
  exact goes_on alive hp ok old both 42 1 B u (by omega) (by omega) x.2
attribute [local irreducible] answered
variable {m : Plan} {keys : Party → PairKey} {pieces : Party → ModPair} (hm : IsPlan plan m) (mok : m.Ok) (none' : m.old = [])
  (c : Y.c = ⟨m.roles 0, true⟩) (k : ∀ p ≠ m.roles 0, keys p = Y.key p ∧ pieces p = Y.K.piece p)
include hm mok none' c k in
/-- With the dealer's keys and pieces, both signers keep the batch. -/
theorem goes_dealing : Goes Y (dealing Y.C.Fw (Y.K.a, image Y.K.a.2 Y.K.s) keys pieces plan m.roles) noBooks firstU fun a B _ =>
    Noted' plan m a B ∧ B.notes.forged = false := by
  obtain ⟨hon, hc⟩ := signers alive c
  have lp := planBytes_length mok none'
  refine .begins alive (hon 1 (by decide)) (no_old hm none')
    (.mono (passes_begin hm mok none' hc (fun _ => rfl) rfl calm_first rfl clean_first) ?_)
  rintro _ B u ⟨n₁, rfl, s₁, s₂, n, c', z, w⟩
  obtain ⟨B', F, e, j⟩ := join_eq hm mok none' hc s₁ s₂ n c' z w
  refine .joins alive (hon 2 (by decide)) (by rw [List.length_append, b32Bytes_length]; omega) ?_
  rw [Passes, e]
  exact fun n₂ => ⟨_, rfl, Delivery.leaves_mono (goes_answered (rq := ⟨m, n₁, n₂⟩) alive hm mok none' c k (j n₂))
    fun _ x => ⟨⟨x.1, x.2.full⟩, x.2.calm⟩⟩
include hm mok none' c k in
/-- With keys that differ, some run does so with no loss. -/
theorem some_dealing (apart : ∀ n₁ n₂, (keysAt Y ⟨m, n₁, n₂⟩).Nodup) : Some' (fun r => Noted' plan m r.1.1 r.1.2 ∧ ¬ Lost r.1.2 r.2)
    (((dealing Y.C.Fw (Y.K.a, image Y.K.a.2 Y.K.s) keys pieces plan m.roles).serve
      (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) noBooks).serve Y.host firstU) := by
  obtain ⟨hon, hc⟩ := signers alive c
  have lp := planBytes_length mok none'
  have move {B u} {x : Move} {f : x.Reply → Net Bool} {P} (h : Some' (fun r => Some' P
      (((f r.1.1).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) r.1.2).serve Y.host r.2)) (Y.above x B u)) :
      Some' P (((play' x >>= f).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u) := by
    rw [serve_seq, play', serve_call, serve_seq]; exact some_bind h
  have said {len prog B u} {Φ : Bytes → Books → U → Prop} (l : len < 2 ^ 30) (h : Passes Y prog B u Φ) :=
    draws alive (hon 1 (by decide)) (Ψ := fun a B u => ∃ x, a = some (.ok x) ∧ Φ x B u) l (h.mono fun a B u x => ⟨a, rfl, x⟩)
  refine move (some_of_leaves (Delivery.leaves_mono (said (len := plan.old.val.length) (by rw [no_old hm none']; norm_num)
    (passes_begin hm mok none' hc (fun _ => rfl) rfl calm_first rfl clean_first)) ?_))
  rintro ⟨⟨_, B⟩, u⟩ ⟨_, rfl, n₁, rfl, s₁, s₂, n, c', z, w⟩
  obtain ⟨B', F, e, j⟩ := join_eq hm mok none' hc s₁ s₂ n c' z w
  obtain ⟨n₂, ne⟩ := exists_ne n₁
  have l := slice_spec (y := planBytes m ++ b32Bytes n₁) (by rw [List.length_append, b32Bytes_length]; omega)
  refine move ?_
  change Some' _ ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) _ _ B _ >>= spare B).serve Y.host u)
  rw [serve_seq, serve_map, serve_play, if_pos ⟨l.2, alive, hon 2 (by decide)⟩, l.1, e]
  refine ⟨n₂, PMF.mem_support_uniformOfFintype _, some_of_leaves (leaves_spare' (some_of_leaves (Delivery.leaves_mono
    (goes_answered (rq := ⟨m, n₁, n₂⟩) alive hm mok none' c k (j n₂)) fun _ x => ⟨⟨x.1, x.2.full⟩, fun y => y.elim
      (fun f => by rw [x.2.calm] at f; cases f) (x.2.tidy (.inr c) ne.symm (apart ..)).on⟩)))⟩
omit alive
theorem viaMoves_calls (q : Nunatak.Engine.Ask gfField etaMac α) : (viaMoves q).Calls Move.calls 0 := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih _
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem dealing_calls (keys pieces roles) : (dealing Fw key keys pieces plan roles).Calls Move.calls 47 := by
  refine .bind_le (b := 46) ((Prog.Calls.call _).mono (show _ ≤ 1 from le_rfl)) (fun r => ?_) le_rfl
  rcases r with _ | _ | _; exact trivial; exact trivial
  refine .bind_le (b := 45) ((Prog.Calls.call _).mono (show _ ≤ 1 from le_rfl)) (fun r => ?_) le_rfl
  rcases r with _ | _ | _; exact trivial; exact trivial
  unfold answered
  refine .bind_le (b := 44) ((Prog.Calls.call _).mono (show _ ≤ 1 from le_rfl)) (fun r => ?_) le_rfl
  rcases r with _ | _ | x; exact trivial; exact trivial
  refine .bind_le (a := 0) (b := 44) ?_ (fun r => ?_) le_rfl
  · unfold ownDeal
    cases readRequest _ _ with
    | none => trivial
    | some rq => exact ⟨le_rfl, fun _ => Prog.Calls.bind_le (p := viaMoves _) (a := 0) (b := 0) (viaMoves_calls _) (fun _ => trivial) le_rfl⟩
  refine .bind_le (b := 43) ((Prog.Calls.call _).mono (show _ ≤ 1 from le_rfl)) (fun r => ?_) le_rfl
  rcases r with _ | _ | _; exact trivial; exact trivial
  exact turns_calls (w := 1) (fun _ _ => le_rfl) 43 ..

end Refine.Nunatak.Whole
