import Nunatak.Whole.Bound.Witness.Ended
import Nunatak.Engine.Keygen.Proof.Bind.Counts
import Nunatak.Engine.Keygen.Witness.Bind
/-! # The game of the whole with the binding can be played, won and lost

A forger starts two runs, plays the corrupt party and carries all messages between two instances, of one run or of two. It sends
the values of the protocol, and in round 2 it gives each instance that instance's own digest as the corrupt party's. With no ask of
the batches and no bound on its work, it outputs a valid signature and wins. With a signature that holds too many hints it loses.
Beside the game, the corrupt party gets one batch delivered as dealer or signer, and a signature if the values of the seeds pass.
These hold for a digest that is a random oracle or a fixed function, but for the failures of ML-KEM.

The control is a replay. The forger opens the lower honest party's instance of run 0 after round 1, and gives its broadcasts to
the higher party's instance of run 1. It signs only if the pieces of its own two states sum to a short key with the image `t`. With
a constant digest it wins. With a random oracle its win seldom counts, and `Witness.Replay` shows that the instance stops.

**What is left out.** A forger of the game that makes a signing request, so all counts of the batches are met at zero. That the
values of some seeds pass. The work of finding a signature under a known key, which the forgers take by choice. -/
noncomputable section
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (draws chance_eq at_note note_at openAt third_facts peer_of byOracle byFunction)
open Nunatak.Engine.Keygen.Bind.Witness (give plays carried twoRuns against replayed asks)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α β : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)

/-! ## The forgers -/
/-- The pair with party `a`'s instance in run 0 and each other instance in run 1. At `a = c` both instances are those of run 1. -/
def across (a : Party) : ℕ := Nat.pair (if c + 1 = a then 0 else 1) (if c + 2 = a then 0 else 1)
/-- Two runs, and ten rounds between the instances of that pair. It gives the corrupt party's last state. -/
def follow (a : Party) (ρ : Roles) : Bind.Adversary G κ (Raw L) (PState G κ) :=
  twoRuns ρ fun f cs => (·.1) <$> carried c D nm Mac prf expandA (pairAt c (across c a)) 10 ρ f cs
/-- The forger that follows key generation, names that pair, and outputs the signature `out` of the public key on the empty message. -/
def follower (a : Party) (ρ : Roles) (out : Nunatak.Key → Sig) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (across c a, ())) <$> follow c D nm Mac prf expandA a ρ, fun _ pk _ => pure ([], out pk)⟩
/-- The three pieces, read from the states of the corrupt party and of one more party. -/
def held (u : PState G κ × PState G κ) : Party → ModPair :=
  fun p => ((if p = c then u.2 else u.1).kept.map (·.pieces p)).getD 0
/-- A valid signature if these pieces sum to a secret key for `pk`, which is short and has the image `t`, and else one that sets every
hint. -/
def signHeld (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig :=
  let s := keyOf (held c u)
  if size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ pk.2 = image pk.1.2 s then epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  else ⟨[], 0, fun _ => true⟩
/-- The forger that replays to party `i`, and signs only if it holds a secret key. -/
def replayer (i : Party) (ρ : Roles) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c (third i c), ·) <$> twoRuns ρ (replayed c D nm Mac prf expandA i ρ),
    fun u pk _ => pure ([], signHeld c H u pk)⟩
theorem signHeld_valid {u : PState G κ × PState G κ} {x y : Share} (ag : Agree c expandA x y) (he : held c u = piecesOf c x y) :
    verdict H (.of x.key.1 x.key.2) [] (signHeld c H u x.key) := by
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H x.key.1 (s := keyOf (piecesOf c x y)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [signHeld, he, if_pos ag.2.2.2]
  refine epsilon_spec (p := fun σ => verdict H (.of x.key.1 x.key.2) [] σ) ⟨σ, ?_⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))

/-! ## Their calls -/
theorem across_at (a : Party) {i : Party} (hi : i ≠ c) : pairAt c (across c a) i = if i = a then 0 else 1 := by
  unfold pairAt across Bind.pair
  rw [Nat.unpair_pair]
  split
  · next h => rw [h]
  · next h => rw [(((Control.parties c).2.2.2.2.2 i).resolve_left hi).resolve_left h]
section Calls
variable {o : BindCall G κ L → Bool} {l b : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l)
  (hb : ∀ k i bad peer d src xs, (o (.inr (.deliver k i bad peer d src xs))).toNat ≤ b)
theorem fold_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {m : ℕ} {step : α → Prog Q R α} (h : ∀ u, (step u).Calls o m)
    (t : List β) (u : α) : (t.foldlM (fun u _ => step u) u).Calls o (t.length * m) := by
  induction t generalizing u with
  | nil => trivial
  | cons a t ih => exact (h u).bind_le ih (by rw [List.length_cons, Nat.succ_mul]; omega)
include hb in
theorem give_calls (k i src z) : (give (Yb := Raw L) c k i src z).Calls o b := ((Prog.Calls.call _).mono (hb ..)).map
include hl in
theorem plays_calls (p cs st z) : (plays (Yb := Raw L) D nm Mac prf expandA p cs st z).Calls o (l * 216) := by
  refine Bind.oracle_calls hl (Prog.Calls.map (Prog.Calls.bind (a := 16) (b := 200) ?_ fun _ => Bind.act_calls ..))
  refine .ite trivial ?_
  exact Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac prf _ _ p _ _ _))
    (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac prf _ _ p _ _ _))
      (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
include hl hb in
theorem carried_calls (K n ρ f cs) : (carried (Yb := Raw L) c D nm Mac prf expandA K n ρ f cs).Calls o (n * (2 * b + l * 216)) := by
  have one (u) : (Bind.Witness.carry (Yb := Raw L) c D nm Mac prf expandA K cs u).Calls o (2 * b + l * 216) := by
    refine (give_calls c hb ..).bind_le (b := b + l * 216) (fun _ => (give_calls c hb ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  have := fold_calls one (List.range n) (.init c ρ f, fun _ => (fun _ => none, none))
  rwa [List.length_range] at this
theorem twoRuns_calls (ρ) {rest : Str32 → (Party → κ.Coins) → Bind.Adversary G κ (Raw L) α} {m : ℕ}
    (h : ∀ f cs, (rest f cs).Calls o m) : (twoRuns ρ rest).Calls o (2 * (o (.inr (.start ρ))).toNat + m) := fun f cs =>
  (Prog.Calls.call (.inr (.start ρ))).bind_le (fun _ => (Prog.Calls.call (.inr (.start ρ))).bind fun _ => h f cs) (by omega)
include hl hb in
theorem follow_calls (a ρ) : (follow c D nm Mac prf expandA a ρ).Calls o
    (2 * (o (.inr (.start ρ))).toNat + 10 * (2 * b + l * 216)) :=
  twoRuns_calls ρ fun _ _ => (carried_calls c D nm Mac prf expandA hl hb ..).map
include hl hb in
theorem replay_calls (h : ∀ k i, o (.inr (.opens k i)) = false) (i ρ) : (twoRuns ρ (replayed c D nm Mac prf expandA i ρ)).Calls o
    (2 * (o (.inr (.start ρ))).toNat + (14 * b + l * 4752)) := by
  have one (cs ch u) : (against (Yb := Raw L) c D nm Mac prf expandA i cs ch u).Calls o (b + l * 432) := by
    refine (give_calls c hb ..).bind_le (b := l * 216 + l * 216)
      (fun _ => (plays_calls D nm Mac prf expandA hl ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  refine twoRuns_calls ρ fun _ cs => (carried_calls c D nm Mac prf expandA hl hb ..).bind_le (b := 10 * (b + l * 432))
    (fun _ => (Prog.Calls.call_zero (h ..) 0).bind_le (b := 10 * (b + l * 432)) (fun y => ?_) (by omega)) (by omega)
  exact (fold_calls (one cs _) (List.range 10) _).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
end Calls
theorem via_guard {p : Bind.Adversary G κ (Raw L) α} (h : p.Calls (· matches .inr (.share ..) | .inr (.batch ..)) 0) :
    p.via guard = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have : guard x = call x := by rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd h.1 (by simp)
    show guard x >>= _ = _
    rw [this]
    exact congrArg (Prog.ask x) (funext fun r => ih r ((h.2 r).mono (Nat.sub_le _ _)))
theorem quiet_calls {W : World} {σ : Type} {p : Bind.Adversary G κ (Raw L) (ℕ × σ)} {out : σ → Nunatak.Key → Bytes × Sig}
    {o : BindCall G κ L → Bool} {m : ℕ} (h : p.Calls o m) :
    Forger.KeyCalls (X := paired G κ L c) (F := F) (M := M) (W := W) ⟨σ, p, fun u pk _ => pure (out u pk)⟩ o m :=
  fun _ _ => (calls_inl h).bind_le (b := 0) (fun _ => trivial) le_rfl
/-- **The premises on counts are met** by the forger of `winnable`. It starts at most two runs, makes at most 20 deliveries and 2,160 calls
of key generation's oracles, and meets all budgets of the batches, since it asks nothing of them. `one_call` meets the premise on the
digest. -/
theorem met (a : Party) (ρ : Roles) (out : Nunatak.Key → Sig) (m r N : ℕ) (b : Budget) :
    let B := follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out
    Starts c B 2 2 ∧ Generates c B 20 2160 ∧ B.Counts m r ∧ B.Within b ∧ B.Requests N := by
  have z (o m) : (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out).BatchCalls o m := fun _ _ _ => trivial
  refine ⟨⟨(follow_calls c D nm Mac prf expandA (l := 0) (b := 0) ?_ ?_ a ρ).map,
      quiet_calls c (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) ?_ ?_ a ρ).map⟩,
    ⟨quiet_calls c (follow_calls c D nm Mac prf expandA (l := 0) (b := 1) ?_ ?_ a ρ).map,
      quiet_calls c (follow_calls c D nm Mac prf expandA (l := 1) (b := 0) ?_ ?_ a ρ).map⟩, ⟨z _ _, z _ _⟩,
    ⟨z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _⟩, z _ _⟩
  all_goals intros; exact le_rfl

/-! ## An honest run -/
/-- No instance is opened, and each instance of pair `k` passed its check on the digest of the other. -/
def Met (k : ℕ) (s : State G κ L L') : Prop := (∀ r ∈ s, r.note.opened = fun _ => false) ∧
  ∀ i ≠ c, ∃ r, s[pairAt c k i]? = some r ∧ r.note.passed i = some (pairAt c k (third i c))
theorem Met.wins {k : ℕ} {s : State G κ L L'} (h : Met c k s) : Wins c (k, True) (s.map Bind.Run.note) := by
  have shut {k : ℕ} {n : Bind.Note κ} (x : (s.map Bind.Run.note)[k]? = some n) (j : Party) : ¬ n.opened j := by
    obtain ⟨r, er, rfl⟩ := note_at x
    simp [h.1 r (List.mem_of_getElem? er)]
  obtain ⟨r, er, x⟩ := h.2 _ (Control.parties c).1
  exact ⟨trivial, c + 1, _, at_note er, x, shut (at_note er) _, fun _ _ _ y => shut y _⟩
open Bind.Witness in
/-- What holds on every path after an honest run that ended holds but for the failures of ML-KEM. -/
theorem follow_then (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles)
    (next : PState G κ → Bind.Adversary G κ (Raw L) α) (E : α → List (Bind.Note κ) → Prop)
    (h : ∀ own s, Ended c expandA (across c a) own s → Met c (across c a) s →
      Leaves (fun y => E y.1 (y.2.map Bind.Run.note)) ((next own).serve (real c D nm Mac prf expandA dg) s)) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg E (follow c D nm Mac prf expandA a ρ >>= next) := by
  have e₁ : follow c D nm Mac prf expandA a ρ >>= next = twoRuns ρ fun f cs =>
      carried c D nm Mac prf expandA (pairAt c (across c a)) 10 ρ f cs >>= fun u => next u.1 := by
    simp only [follow, twoRuns, bind_assoc, bind_map_left]
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac dg prf expandA ρ a c _ E (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  obtain ⟨S, s, u, d, t, -, ha, fi, ke⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (K := pairAt c (across c a)) hD le_rfl ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also (J := Whole.Witness.Keyed _)
      (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩)) (fun i hi => by
        rw [across_at c a hi]
        split
        · next x => exact ⟨_, rfl, inst_start (by simp [x ▸ hi, x]) _⟩
        · next x => exact ⟨_, rfl, inst_start (by simp [hi, x]) _⟩) (shut_start ρ v₀ v₁)
  simp only [update_self] at d
  rw [serve_seq]
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  exact support_then d (h _ _ ⟨S.1, key, ha, t.own.symm, hk, fun i hi => ⟨(fi i).1, (t.inst i hi).imp fun r x => ⟨x.1, x.2.party⟩⟩⟩
    ⟨t.shut, fun i hi => (t.inst i hi).imp fun r x => ⟨x.1, x.2.passed⟩⟩)
variable [EarlyRule] (strong : Bool)
theorem follower_outside (a : Party) (ρ : Roles) (out) :
    outside c e e' Fw expandA H C strong (follower (κ := κ) c D nm Mac prf expandA H a ρ out) =
      follow c D nm Mac prf expandA a ρ >>= fun _ => (across c a, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ => pure ([], out pk) := by
  rw [outside_eq, follower, via_map, via_guard (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
    (fun _ _ _ _ _ _ _ => le_rfl) a ρ), bind_map_left]
  rfl
/-- **The game can be won**, on a pair from one run (`a = c`) or from two. With the digest a random oracle or any fixed function, a forger
with no bound on its work and no ask of the batches wins, but for the failures of ML-KEM. -/
theorem winnable (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    ∃ out, 1 - 3 * κ.fails ≤ chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ
      (follower c D nm Mac prf expandA H a ρ out) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  refine ⟨out, ?_⟩
  rw [chance_univ, follower_outside]
  refine follow_then c D nm Mac prf expandA dg hd a ρ _ _ fun own s h w => ?_
  obtain ⟨u, v, ag, e₁⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong out h
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [serve_map, e₁]
  refine ⟨epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩, (w.wins c).2⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **The game can be lost**: the same forger with a signature that sets every hint wins only by the failures of ML-KEM. So the two
instances' shares agree, and so do their bytes of the seed at the name 0 under the pair key that they share. -/
theorem losable (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ
      (follower c D nm Mac prf expandA H a ρ fun _ => ⟨[], 0, fun _ => true⟩) ≤ 3 * κ.fails := by
  have h := follow_then c D nm Mac prf expandA dg hd a ρ (fun _ => (across c a, ·) <$> after (X := paired G κ L c) c e e' Fw H expandA C
    strong (across c a) fun pk _ => pure ([], ⟨[], 0, fun _ => true⟩)) (fun y N => ¬ Wins c y N) fun own s h _ => ?_
  · rw [chance_eq, ← Functor.map_map _ Not, Env.pr_not] at h
    rw [chance_univ, follower_outside, chance_eq]
    linarith
  obtain ⟨u, v, -, e₁⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong (fun _ => ⟨[], 0, fun _ => true⟩) h
  rw [serve_map, e₁]
  rintro ⟨hp, -⟩
  have e₂ : (_ ∧ weight (fun _ => true) ≤ 55) = _ :=
    Prog.ret.inj (accepts_pure (Q := Empty) (R := fun _ => Unit) H (.of u.key.1 u.key.2) [] ⟨[], 0, fun _ => true⟩)
  have := (e₂ ▸ hp : _ ∧ weight (fun _ => true) ≤ 55).2
  simp [weight] at this
/-- **A batch runs on the key of a pair, and signs.** For each corrupt party, a pair from one run or from two, and all roles, with the
corrupt party following the protocol as dealer or as either signer, the batch is delivered through the hand-over and gives the
signature if the seeds' values pass, and a win on the pair would count, but for the failures of ML-KEM. The batch runs beside the
game: `batchAndSign` is no forger, since it reads the shares and bytes to state its result. The claim leaves out the chance that the
values pass, slips and faults. -/
theorem delivers (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (first roles : Roles) (n : B32) (msg : Bytes) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun g N => Wins c (across c a, g) N)
      (follow c D nm Mac prf expandA a first >>= batchAndSign c e e' Fw expandA H C (across c a) roles n msg) :=
  follow_then c D nm Mac prf expandA dg hd a first _ _ fun _ _ h w =>
    leaves_mono (signs_ended c e e' Fw D nm Mac prf expandA dg H C roles n msg h) fun _ hy => ⟨hy.1, hy.2 ▸ (w.wins c).2⟩
omit [EarlyRule] in
/-- **A logged signature is no forgery**: with no slip and no fault, the test after the batches (`Whole.after_eq`) refuses a message and
signature that the log holds, in both games. -/
theorem logged_lost (k : PK) {m : Bytes} {σ : Sig} {log : List (Bytes × Option Sig)} (h : (m, some σ) ∈ log) :
    ¬ won H strong k (((m, σ), log, False), False) := by
  rintro (⟨-, x⟩ | x | x)
  · cases strong
    exacts [x (List.mem_map_of_mem (f := Prod.fst) h), x h]
  all_goals exact x

/-! ## The replay -/
open Bind.Witness in
/-- **The control: with a constant digest the replay wins.** Let `i` be the higher honest party. The replayer holds a secret key for the
public key that party `i` of run 1 keeps, signs under it, and the win counts, but with a chance of three times ML-KEM's rate of
failure and `2^-256`. -/
theorem replay_wins (δ : Str64) {i : Party} (hi : i ≠ c) (lt : third i c < i) (ρ : Roles) :
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ chance c e e' Fw D nm Mac prf expandA (byFunction fun _ _ => δ) H C strong Set.univ
      (replayer (κ := κ) c D nm Mac prf expandA H i ρ) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := signHeld c H u pk
  have e₁ : outside c e e' Fw expandA H C strong (replayer (κ := κ) c D nm Mac prf expandA H i ρ) = twoRuns ρ fun f cs =>
      replayed c D nm Mac prf expandA i ρ f cs >>= fun u => (across c (third i c), ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c (third i c)) fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, replayer, via_map, via_guard (replay_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) i ρ), bind_map_left]
    simp only [twoRuns, bind_assoc]
    rfl
  rw [chance_univ, e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac _ prf expandA ρ (third i c) i _ _ Eq (ε := (2 ^ 256)⁻¹) (by simp)
    (fun x => by rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat])
    fun g f cs v₀ v₁ hw ne => ?_)
  obtain ⟨S, S₀, r₀, r, d, ha, j, sh, j₀, -, kp⟩ := replayed_ends (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (dg := byFunction fun _ _ => δ) (fun _ _ => rfl) hi lt (walks_of_leads (Keygen.Wire.Witness.leads hw)) (v₀ := v₀) (v₁ := v₁)
    (by simp [n₁]) (by simp [hi, n₂.symm])
  have ap := apart j₀ j (by simpa [hi, n₂.symm] using ne)
  simp only [update_self] at d
  rw [serve_seq]
  refine support_then d ?_
  have k₁ : pairAt c (across c (third i c)) i = 1 := (across_at c _ hi).trans (if_neg n₂.symm)
  have k₀ : pairAt c (across c (third i c)) (third i c) = 0 := (across_at c _ n₁).trans (if_pos rfl)
  obtain ⟨u, v, hu, hv, ag, w, hw', -, hp⟩ := Whole.Witness.agree_of c expandA ha
  obtain ⟨x, hx, kx, hc⟩ : ∃ x, (S.1 i).kept = some x ∧ x.key = u.key ∧
      ((S.1 (third i c)).kept.map (·.pieces c)).getD 0 = piecesOf c u v c := by
    have pc : piecesOf c u v c = u.pieces c := if_neg h1.symm
    rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨u, hu, rfl, by rw [t1, hv, pc]; exact ag.2.2.1.symm⟩
    · exact ⟨v, hv, ag.1.symm, by rw [t2, hu, pc]; rfl⟩
  have he : held c (S.1 c, S.1 (third i c)) = piecesOf c u v := funext fun p => by
    unfold held
    split
    · next y => rw [y]; exact hc
    · next y => rw [hw']; exact hp p y
  rw [serve_map, after_alone c e e' Fw D nm Mac prf expandA _ H C strong _ hi (r := r) (r' := openAt r₀ (third i c)) (u := x)
    (by rw [k₁]; rfl) (by rw [k₀]; rfl) (j.party ▸ hx) ((congrArg PState.kept j₀.party).trans (kp _))]
  refine ⟨?_, i, r.note, by rw [k₁]; rfl, by rw [k₀]; exact j.passed, by simp [sh], fun a n' p y => ?_⟩
  · simp only [out, kx]
    exact signHeld_valid c expandA H ag he
  · rw [k₁] at p
    rcases a with _ | _ | _
    · obtain ⟨_, _, ⟨⟩, ⟨⟩, -, -, -, z⟩ := p
      exact absurd z ap
    · obtain rfl := Option.some.inj y
      simp [sh]
    · cases y
/-- **With a random oracle the replay seldom counts as a win**: at most `2^-252`, for either honest party `i`. The bound is that of
`opened_any`, and does not show a refusal by itself (`Witness.Replay`). -/
theorem replay_refused {i : Party} (hi : i ≠ c) (ρ : Roles) :
    chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ
      (replayer (κ := κ) c D nm Mac prf expandA H i ρ) ≤ 1 / 2 ^ 252 := by
  have n₁ := (third_facts i c hi).1
  have e₁ : (across c (third i c), ·) <$> twoRuns ρ (replayed (κ := κ) c D nm Mac prf expandA i ρ) =
      opener ρ [third i c] (across c (third i c))
        (sample (unif Str32) >>= fun f => sample (unif (Party → κ.Coins)) >>= fun cs => pure (f, cs))
        (fun t => asks (.start ρ) >>= fun _ => carried c D nm Mac prf expandA (fun _ => 0) 2 ρ t.1 t.2 >>= fun _ => pure t)
        (fun t shown =>
          let y := (shown.headD none).getD (.init c ρ t.1, t.2)
          (List.range 10).foldlM (fun u _ => against c D nm Mac prf expandA i t.2 y.2 u)
            (.init c ρ t.1, .init (third i c) ρ y.1.fresh, fun _ => (fun _ => none, none)) >>= fun u => pure (u.1, u.2.1)) := by
    simp only [opener, twoRuns, replayed, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, map_bind]
    rfl
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} hl hb h := quiet_calls (F := F) (M := M) (W := .plain H expandA) c
    (out := fun u pk => ([], signHeld c H u pk))
    (Prog.Calls.map (f := (across c (third i c), ·)) (replay_calls c D nm Mac prf expandA (o := o) (l := l) (b := b) hl hb h i ρ))
  have a := opened_one c e e' Fw D nm Mac prf expandA byOracle H C strong ρ n₁ ((across_at c _ n₁).trans (if_pos rfl)) _ _ _ _ 2
    (e₁ ▸ calls (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
  rw [← e₁] at a
  have b := Bind.birthday G κ _ L' D nm Mac prf expandA c _
    (outside c e e' Fw expandA H C strong (replayer (κ := κ) c D nm Mac prf expandA H i ρ)) 14 4752
    ((outside_calls c e e' Fw expandA H C strong (o := Bind.isDeliver) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) _
      (calls (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
    (outside_calls c e e' Fw expandA H C strong (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) _
      (calls (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl))
  exact a.trans ((add_le_add_left b _).trans (by norm_num))
end Nunatak.Whole.Bound.Witness
