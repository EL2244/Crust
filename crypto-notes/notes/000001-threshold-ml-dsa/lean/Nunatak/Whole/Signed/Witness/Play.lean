import Nunatak.Whole.Signed.Witness.Reads
import Nunatak.Engine.Keygen.Main
import Nunatak.Engine.Keygen.Witness.Signed
/-! # The game of the whole with signed broadcasts can be played, won and lost, and the signatures are needed

A forger starts one run, plays the corrupt party as the protocol says and carries all messages with their signatures. With no ask
of the batches and no bound on its work, it outputs a valid signature and wins. With a signature that holds too many hints it
loses. As the dealer or a signer of one batch it gets the batch delivered, and a signature if the values of the seeds pass. These
hold but for the failures of ML-KEM.

The control is a planted message. The forger plays two parties against one honest instance, finds a valid signature under the other
honest party's key by a search with no bound, and signs only if the pieces that its two states hold add up to the secret key of
the instance's public key. It wins, and the two forgers against the scheme then win as often together.

**What is left out.** These claims take a signer that draws nothing and always answers with a signature that verifies (`Sure`, which
ML-DSA-65's signer on ideal draws does not meet, see `Witness.Links`), and a digest that draws nothing. The errand that runs a batch is a program over the hand-over and no forger of the game. The claims leave out that the
values of some seeds pass, and the work of finding signatures, which the forgers take by
choice. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (third_facts peer_of)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain Note Forged hostBy)
open Nunatak.Engine.Keygen.Signed.Witness (asks give plays carried against found hostAt Sure result_plain shut_one
  against_rounds oracle_answers)
open Nunatak.Engine.Keygen.Bind.Witness (walks_of_leads support_then)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt paired)
open Nunatak.Whole.Bound.Witness (Ended)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α β : Type} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (ik : Γ.PK)

/-! ## The forgers -/
/-- One run, and ten rounds between its two instances, with `ik` as the corrupt party's key. It gives that party's last state. -/
def follow (ρ : Roles) : Keygen.Signed.Adversary G κ Γ (Raw L) (PState G κ) :=
  Keygen.Signed.Witness.oneRun ρ fun f cs _ _ => (·.1) <$> carried c D nm Mac prf expandA ik 10 ρ f cs
/-- The forger that follows key generation, names that pair, and outputs the signature `out` of the public key on the empty message. -/
def follower (ρ : Roles) (out : Nunatak.Key → Sig) : Forger (signed G κ Γ L c) F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (0, ())) <$> follow c D nm Mac prf expandA ik ρ, fun _ pk _ => pure ([], out pk)⟩
/-- Ten rounds against party `i` alone, with signatures found by a search. It gives the adversary's two last states. -/
def planted [Nonempty Γ.Sig] (i : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) (f' : Str32) (ch : Party → κ.Coins) :
    Keygen.Signed.Adversary G κ Γ (Raw L) (PState G κ × PState G κ) := do
  let pk := (← asks (.key (third i c))).getD ik
  (fun u => (u.1, u.2.1)) <$> (List.range 10).foldlM (fun u _ => against c code D nm Mac prf expandA ik (found pk) i cs ch u)
    (.init c ρ f, .init (third i c) ρ f', fun _ => (fun _ => none, none))
/-- The three pieces, read from the states of the corrupt party and of one more party. -/
def held (u : PState G κ × PState G κ) : Party → ModPair :=
  fun p => ((if p = c then u.2 else u.1).kept.map (·.pieces p)).getD 0
/-- A valid signature on the empty message if `s` is a secret key of ML-DSA-65 for the public key, and else one that sets every hint. -/
def signWith (s : Pair) (pk : Nunatak.Key) : Sig :=
  if size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ pk.2 = image pk.1.2 s then epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  else ⟨[], 0, fun _ => true⟩
/-- The forger that plants its own messages at party `i`, and signs with the sum of the pieces that it holds. -/
def planter [Nonempty Γ.Sig] (i : Party) (ρ : Roles) : Forger (signed G κ Γ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (0, ·) <$> Keygen.Signed.Witness.oneRun ρ (planted c code D nm Mac prf expandA ik i ρ),
    fun u pk _ => pure ([], signWith H (keyOf (held c u)) pk)⟩

/-! ## Their calls -/
section Calls
variable {o : SignCall G κ Γ L → Bool} {l b : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l)
  (hb : ∀ k i bad peer ik d msg xs, (o (.inr (.deliver k i bad peer ik d msg xs))).toNat ≤ b)
theorem fold_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {m : ℕ} {step : α → Prog Q R α} (h : ∀ u, (step u).Calls o m)
    (t : List β) (u : α) : (t.foldlM (fun u _ => step u) u).Calls o (t.length * m) := by
  induction t generalizing u with
  | nil => trivial
  | cons a t ih => exact (h u).bind_le ih (by rw [List.length_cons, Nat.succ_mul]; omega)
include hb in
theorem give_calls (i msg z) : (give (Yb := Raw L) c ik i msg z).Calls o b := ((Prog.Calls.call _).mono (hb ..)).map
include hl in
theorem plays_calls (p cs st z) : (plays (Γ := Γ) (Yb := Raw L) D nm Mac prf expandA p cs st z).Calls o (l * 216) := by
  refine Bind.oracle_calls hl (Prog.Calls.map (Prog.Calls.bind (a := 16) (b := 200) ?_ fun _ => Bind.act_calls ..))
  refine .ite trivial ?_
  exact Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac prf _ _ p _ _ _))
    (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((Bind.arrive_heads ..).via (Bind.lans_calls Mac prf _ _ p _ _ _))
      (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
theorem oneRun_calls (ρ) {rest : _ → _ → _ → _ → Keygen.Signed.Adversary G κ Γ (Raw L) α} {m : ℕ}
    (h : ∀ f cs f' ch, (rest f cs f' ch).Calls o m) : (Keygen.Signed.Witness.oneRun ρ rest).Calls o ((o (.inr (.start ρ))).toNat + m) :=
  fun f cs f' ch => (Prog.Calls.call (R := SignReply G κ Γ L) (.inr (.start ρ))).bind fun _ => h f cs f' ch
include hl hb in
theorem follow_calls (ρ) : (follow c D nm Mac prf expandA ik ρ).Calls o ((o (.inr (.start ρ))).toNat + 10 * (2 * b + l * 216)) := by
  have one (cs u) : (Keygen.Signed.Witness.carry (Yb := Raw L) c D nm Mac prf expandA ik cs u).Calls o (2 * b + l * 216) := by
    refine (give_calls c ik hb ..).bind_le (b := b + l * 216) (fun _ => (give_calls c ik hb ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact oneRun_calls ρ fun _ cs _ _ => (fold_calls (one cs) (List.range 10) _).map
include hl hb in
theorem plant_calls [Nonempty Γ.Sig] (h : ∀ i, o (.inr (.key i)) = false) (i ρ) :
    (Keygen.Signed.Witness.oneRun ρ (planted c code D nm Mac prf expandA ik i ρ)).Calls o ((o (.inr (.start ρ))).toNat + 10 * (b + l * 432)) := by
  have one (fg cs ch u) : (against (Yb := Raw L) c code D nm Mac prf expandA ik fg i cs ch u).Calls o (b + l * 432) := by
    refine (give_calls c ik hb ..).bind_le (b := l * 216 + l * 216)
      (fun _ => (plays_calls D nm Mac prf expandA hl ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact oneRun_calls ρ fun _ cs _ ch => (Prog.Calls.call_zero (h _) 0).bind_le
    (fun _ => (fold_calls (one _ cs ch) (List.range 10) _).map) (zero_add _).le
end Calls
theorem via_guard {p : Keygen.Signed.Adversary G κ Γ (Raw L) α} (h : p.Calls isRead 0) : p.via guard = p :=
  Bound.via_idle (fun x hx => by rcases x with x | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases hx) h
/-- **The premises are met**: the follower starts at most one run, makes at most 20 deliveries and asks for other signatures together, and
at most 2,160 calls of key generation's oracles, and meets all budgets of the batches. -/
theorem met (ρ : Roles) (out : Nunatak.Key → Sig) (m r N : ℕ) (b : Budget) :
    let B := follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H ik ρ out
    Starts c B 1 1 ∧ Generates c B 20 2160 ∧ B.Counts m r ∧ B.Within b ∧ B.Requests N := by
  have z (o m) : (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H ik ρ out).BatchCalls o m := fun _ _ _ => trivial
  have k {o m} (h : (follow c D nm Mac prf expandA ik ρ).Calls o m) :
      (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H ik ρ out).KeyCalls o m :=
    fun _ _ => (calls_inl h.map).bind_le (b := 0) (fun _ => trivial) le_rfl
  refine ⟨⟨(follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) ?_ ?_ ρ).map,
      k (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) ?_ ?_ ρ)⟩,
    ⟨k (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 1) ?_ ?_ ρ),
      k (follow_calls c D nm Mac prf expandA ik (l := 1) (b := 0) ?_ ?_ ρ)⟩, ⟨z _ _, z _ _⟩,
    ⟨z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _⟩, z _ _⟩
  all_goals intros; exact le_rfl

/-! ## An honest run -/
variable {code} in
theorem hostAt_eq (pl : Plain Γ code) (pk sg) : hostAt c code D nm Mac prf expandA dg pk sg =
    hostBy c code pk D nm Mac prf expandA dg fun m => pure (sg m.1 m.2) := by
  funext x s
  rw [hostAt, Keygen.Signed.host_eq c pk D nm Mac prf expandA dg pl, via_bind, oracle_answers]
  refine congrArg _ (funext fun y => ?_)
  rw [via_map]
  rcases y with ⟨_ | _, _⟩ <;> rfl
theorem pair_zero (j : Party) : pairAt c 0 j = 0 := ite_self _
variable {code} {dg} (pl : Plain Γ code) (sure : Sure Γ) (hd : ∀ ik ρ hs, NoDraw (dg ik ρ hs))
include pl sure hd
/-- What holds on every path after an honest run that ended holds but for the failures of ML-KEM. -/
theorem follow_then (ρ : Roles) (next : PState G κ → Keygen.Signed.Adversary G κ Γ (Raw L) α) (E : α → List (Note κ Γ) → Prop)
    (h : ∀ pk sg own s, Ended c expandA 0 own (s.map (·.base)) → Wins c (0, True) (s.map (·.note)) →
      Leaves (fun y => E y.1 (y.2.map (·.note))) ((next own).serve (hostBy c code pk D nm Mac prf expandA dg sg) s)) :
    1 - 3 * κ.fails ≤ Keygen.Signed.chance c code D nm Mac prf expandA dg E (follow c D nm Mac prf expandA ik ρ >>= next) := by
  have e₁ : follow c D nm Mac prf expandA ik ρ >>= next = Keygen.Signed.Witness.oneRun ρ fun f cs _ _ =>
      Keygen.Signed.Witness.carried c D nm Mac prf expandA ik 10 ρ f cs >>= fun u => next u.1 := by
    simp only [follow, Keygen.Signed.Witness.oneRun, bind_assoc, bind_map_left]
  rw [e₁]
  refine Keygen.Signed.Witness.chance_ge c code D nm Mac dg sure prf expandA ρ c _ E fun pk sg g f cs f' ch v hs hw => ?_
  obtain ⟨Dg, hD⟩ := result_plain g (hd (false, update pk c ik) ρ (Honest.Setup.hello ⟨prf, expandA, g, _, _, ρ⟩))
  obtain ⟨S, s, u, d, ⟨⟨r, rfl, inst, shut, -⟩, own, -, -⟩, -, ha, fi, ke⟩ := Keygen.Signed.Witness.carry_rounds (C := D) (nm := nm)
    (Mac := Mac) (code := code) (v := v) pl.1 hs hD le_rfl ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also
      (J := Whole.Witness.Keyed _) (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩))
      fun i hi => by simp [hi]
  simp only [update_self] at d
  rw [serve_seq]
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  refine support_then d ?_
  rw [hostAt_eq c D nm Mac prf expandA dg pl]
  refine h _ _ _ _ ⟨S.1, key, ha, own.symm, hk, fun i hi => ⟨(fi i).1, r.base, by rw [pair_zero]; rfl, (inst i hi).party⟩⟩
    ⟨trivial, c + 1, r.note, by rw [pair_zero]; rfl, .inl ?_, shut_one shut (a := 0) rfl _, fun _ _ _ y => shut_one shut y _⟩
  rw [pair_zero]
  exact (inst _ (Control.parties c).1).passed
variable [EarlyRule] (strong : Bool)
omit pl sure hd in
theorem follower_outside (ρ : Roles) (out) :
    outside c e e' Fw expandA H C strong (follower c D nm Mac prf expandA H ik ρ out) =
      follow c D nm Mac prf expandA ik ρ >>= fun _ => (0, ·) <$>
        after (X := signed G κ Γ L c) c e e' Fw H expandA C strong 0 fun pk _ => pure ([], out pk) := by
  rw [outside_eq, follower, via_map, via_guard (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) (fun _ => le_rfl)
    (fun _ _ _ _ _ _ _ _ => le_rfl) ρ), bind_map_left]
  rfl
/-- **The game can be won.** A forger with no bound on its work and no ask of the batches wins, but for the failures of ML-KEM. -/
theorem winnable (ρ : Roles) : ∃ out,
    1 - 3 * κ.fails ≤ chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ
      (follower c D nm Mac prf expandA H ik ρ out) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  refine ⟨out, ?_⟩
  rw [chance_univ, follower_outside]
  refine follow_then c D nm Mac prf expandA ik pl sure hd ρ _ _ fun pk sg own s h w => ?_
  obtain ⟨u, v, ag, e₁⟩ := Bound.Witness.after_ended c e e' Fw D nm Mac prf expandA Keygen.Signed.flat H C strong out h
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [serve_map, after_up c code e e' Fw D nm Mac prf expandA dg Keygen.Signed.flat H C strong 0 fun key => ([], out key), e₁]
  refine ⟨epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩, w.2⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **The game can be lost**: the same forger with a signature that sets every hint wins only by the failures of ML-KEM. -/
theorem losable (ρ : Roles) : chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ
    (follower c D nm Mac prf expandA H ik ρ fun _ => ⟨[], 0, fun _ => true⟩) ≤ 3 * κ.fails := by
  have h := follow_then c D nm Mac prf expandA ik pl sure hd ρ (fun _ => (0, ·) <$> after (X := signed G κ Γ L c) c e e' Fw H expandA C
    strong 0 fun pk _ => pure ([], ⟨[], 0, fun _ => true⟩)) (fun y N => ¬ Wins c y N) fun pk sg own s h _ => ?_
  · rw [Keygen.Signed.chance, ← Functor.map_map _ Not, Env.pr_not] at h
    rw [chance_univ, follower_outside, Keygen.Signed.chance]
    linarith
  obtain ⟨u, v, -, e₁⟩ := Bound.Witness.after_ended c e e' Fw D nm Mac prf expandA Keygen.Signed.flat H C strong
    (fun _ => ⟨[], 0, fun _ => true⟩) h
  rw [serve_map, after_up c code e e' Fw D nm Mac prf expandA dg Keygen.Signed.flat H C strong 0 fun _ => ([], ⟨[], 0, fun _ => true⟩), e₁]
  rintro ⟨hp, -⟩
  have e₂ : (_ ∧ weight (fun _ => true) ≤ 55) = _ :=
    Prog.ret.inj (accepts_pure (Q := Empty) (R := fun _ => Unit) H (.of u.key.1 u.key.2) [] ⟨[], 0, fun _ => true⟩)
  have := (e₂ ▸ hp : _ ∧ weight (fun _ => true) ≤ 55).2
  simp [weight] at this
/-- **A batch runs on the key of the pair, and signs.** For each corrupt party and all roles, with the corrupt party following the
protocol as dealer or as either signer, the batch is delivered through the hand-over and gives the signature if the seeds' values
pass, and a win on the pair would count, but for the failures of ML-KEM. The claim leaves out the chance that the values pass, slips
and faults. -/
theorem delivers (first roles : Roles) (n : B32) (msg : Bytes) :
    1 - 3 * κ.fails ≤ Keygen.Signed.chance c code D nm Mac prf expandA dg (fun g N => Wins c (0, g) N)
      (follow c D nm Mac prf expandA ik first >>= batchAndSign c e e' Fw expandA H C 0 roles n msg) :=
  follow_then c D nm Mac prf expandA ik pl sure hd first _ _ fun pk sg own s h w => by
    rw [batchAndSign_up, up_serve c code D nm Mac prf expandA dg Keygen.Signed.flat pk sg (batchAndSign_calls ..)]
    exact leaves_map _ (leaves_mono (Bound.Witness.signs_ended c e e' Fw D nm Mac prf expandA _ H C roles n msg h)
      fun _ hy => ⟨hy.1, w.2⟩)

/-! ## The planted message -/
theorem plant_both [Nonempty Γ.Sig] {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Keygen.Signed.chance c code D nm Mac prf expandA dg (fun y N => Wins c y N ∧ Forged N ∧ ¬ Keygen.Signed.Lent N)
      (outside c e e' Fw expandA H C strong (planter c code D nm Mac prf expandA H ik i ρ)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := signWith H (keyOf (held c u)) pk
  have e₁ : outside c e e' Fw expandA H C strong (planter c code D nm Mac prf expandA H ik i ρ) = Keygen.Signed.Witness.oneRun ρ fun f cs f' ch =>
      planted c code D nm Mac prf expandA ik i ρ f cs f' ch >>= fun u => (0, ·) <$>
        after (X := signed G κ Γ L c) c e e' Fw H expandA C strong 0 fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, planter, via_map, via_guard (plant_calls c code D nm Mac prf expandA ik (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ => le_rfl) (fun _ => rfl) i ρ), bind_map_left]
    simp only [Keygen.Signed.Witness.oneRun, bind_assoc]
    rfl
  rw [e₁]
  refine Keygen.Signed.Witness.chance_ge c code D nm Mac dg sure prf expandA ρ (third i c) _ _ fun pk sg g f cs f' ch v hs hw => ?_
  obtain ⟨Dg, hD⟩ := result_plain g (hd (false, update pk c ik) ρ (Honest.Setup.hello ⟨prf, expandA, g, _, _, ρ⟩))
  obtain ⟨S, s, z, d, ⟨⟨r, rfl, j, sh, -, still⟩, own, other, -⟩, -, ha⟩ := against_rounds (C := D) (nm := nm) (Mac := Mac)
    (code := code) (sg := sg) (fg := found (pk (third i c))) (v := v) pl.1 hD hi
    (fun m => Classical.epsilon_spec (p := fun σ => Γ.verify (pk (third i c)) m σ = pure True)
      (let ⟨σ, _, x⟩ := hs _ n₁ m; ⟨σ, x⟩)) (walks_of_leads (Keygen.Wire.Witness.leads hw)) (by simp [hi, n₂.symm])
  simp only [update_self, update_of_ne n₁] at d
  have d' : Honest.result g ((planted c code D nm Mac prf expandA ik i ρ f cs f' ch).serve
      (hostAt c code D nm Mac prf expandA dg pk sg) [Keygen.Signed.Witness.fresh ρ v]) = some ((S.1 c, S.1 (third i c)), [r]) := by
    have key (s) : (asks (.key (third i c))).serve (hostAt c code D nm Mac prf expandA dg pk sg) s =
        pure (some (pk (third i c)), s) := by
      simp only [asks, outerCall, serve_call, hostAt, Keygen.Signed.host, if_neg n₁]; rfl
    simp only [planted, serve_seq, key, pure_bind, Option.getD_some, serve_map, Control.result_map, d, Option.map_some, own, other]
  rw [serve_seq]
  refine support_then d' ?_
  obtain ⟨u, v', hu, hv, ag, w, hw', -, hp⟩ := Whole.Witness.agree_of c expandA ha
  obtain ⟨x, hx, kx, hc⟩ : ∃ x, (S.1 i).kept = some x ∧ x.key = u.key ∧
      ((S.1 (third i c)).kept.map (·.pieces c)).getD 0 = piecesOf c u v' c := by
    have pc : piecesOf c u v' c = u.pieces c := if_neg h1.symm
    rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨u, hu, rfl, by rw [t1, hv, pc]; exact ag.2.2.1.symm⟩
    · exact ⟨v', hv, ag.1.symm, by rw [t2, hu, pc]; rfl⟩
  have he : held c (S.1 c, S.1 (third i c)) = piecesOf c u v' := funext fun p => by
    unfold held
    split
    · next y => rw [y]; exact hc
    · next y => rw [hw']; exact hp p y
  have fo := j.forged.2 ⟨by omega, rfl⟩
  rw [hostAt_eq c D nm Mac prf expandA dg pl, serve_map,
    after_up c code e e' Fw D nm Mac prf expandA dg Keygen.Signed.flat H C strong 0 fun key => ([], out _ key),
    Bound.Witness.after_alone c e e' Fw D nm Mac prf expandA _ H C strong _ hi (r := r.base) (r' := r.base) (u := x)
      (by rw [pair_zero]; rfl) (by rw [pair_zero]; rfl) ((congrArg PState.kept j.party).trans hx) (congrArg PState.kept still)]
  refine ⟨⟨?_, i, r.note, by rw [pair_zero]; rfl, .inr fo, shut_one sh (a := 0) rfl _, fun _ _ _ y => shut_one sh y _⟩,
    ⟨_, List.mem_singleton.2 rfl, i, fo⟩, j.lent⟩
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v')) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  simp only [out, he, kx, signWith, if_pos ag.2.2.2]
  refine epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **The control: a planted message wins.** The pieces that the planter holds add up to the secret key of the key that party `i` keeps, so
it forges, and the win counts, but for the failures of ML-KEM. -/
theorem plant_wins [Nonempty Γ.Sig] {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ
      (planter c code D nm Mac prf expandA H ik i ρ) :=
  (plant_both c e e' Fw D nm Mac prf expandA H C ik pl sure hd strong hi ρ).trans (Env.pr_mono_map _ _ fun _ _ h => ⟨h.1, trivial⟩)
/-- **The terms of EUF-CMA catch it**: for the planter, they add up to at least one less three times ML-KEM's rate of failure. -/
theorem plant_caught [Nonempty Γ.Sig] {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ forgeries c code e e' Fw D nm Mac prf expandA dg H C strong (planter c code D nm Mac prf expandA H ik i ρ) :=
  ((plant_both c e e' Fw D nm Mac prf expandA H C ik pl sure hd strong hi ρ).trans (Env.pr_mono_map _ _ fun _ _ h => h.2)).trans
    (Keygen.signedForges G κ Γ _ L' D nm Mac prf expandA c code dg _ _ pl)
omit sure hd in
/-- **One opened instance.** A forger that opens the instance of an honest party in run 0 at some point of its first stage, and names
a pair with that instance, wins at most with the two terms of EUF-CMA, the chance of a collision of the digest and `n² / 2^255`. -/
theorem opened_one [Nonempty Γ.Sig] {τ₀ τ₁ σ : Type} (ρ : Roles) {j : Party} (hj : j ≠ c) {k : ℕ} (hk : pairAt c k j = 0)
    (p₀ : Keygen.Signed.Adversary G κ Γ (Raw L) τ₀) (p₁ : τ₀ → Keygen.Signed.Adversary G κ Γ (Raw L) τ₁)
    (p₂ : τ₁ → _ → Keygen.Signed.Adversary G κ Γ (Raw L) σ) (rest) (n₁ n : ℕ) :
    let B : Forger (signed G κ Γ L c) F M (.plain H expandA) := ⟨σ, opener ρ [j] k p₀ p₁ p₂, rest⟩
    Starts c B n₁ n → chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤
      forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
        collides c code e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 :=
  opened_one_of c code e e' Fw D nm Mac prf expandA dg H C strong Keygen.signedBinds ρ hj hk p₀ p₁ p₂ rest n₁ n pl
omit pl sure hd [EarlyRule] in
/-- **The premises on the digest are met** by each random oracle and each fixed function: it makes at most one call and draws nothing. -/
theorem one_call (h : (∃ pt, dg = Keygen.Signed.byOracle pt) ∨
    ∃ f : Keygen.Signed.Head Γ → Roles → (Party → Hello κ) → Str64, dg = fun ik => Bind.byFunction (f ik)) (ik ρ hs) :
    (dg ik ρ hs).Calls (fun _ => true) 1 ∧ NoDraw (dg ik ρ hs) := by
  rcases h with ⟨pt, rfl⟩ | ⟨f, rfl⟩
  exacts [⟨Prog.Calls.call_one _, fun _ => trivial⟩, ⟨trivial, trivial⟩]
end Nunatak.Whole.Signed.Witness
